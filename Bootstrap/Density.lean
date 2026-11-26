import Bootstrap.GridProbability
import Bootstrap.Binomial

/-! Averaging the pointwise new-infection probabilities in Theorem 1.3
and the finite Markov bound that transfers the expectation estimate to a
bound in probability. All quantities below are unnormalized integers. -/
namespace Bootstrap.Bernoulli

def moment (a b : Nat) : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | k+1, f => b * moment a b k (fun s => f (prepend false s)) +
              a * moment a b k (fun s => f (prepend true s))

theorem moment_mono {a b k : Nat} {f g : Bits k → Nat}
    (h : ∀ x, f x ≤ g x) : moment a b k f ≤ moment a b k g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (ih (fun s => h (prepend false s))))
      (Nat.mul_le_mul_left _ (ih (fun s => h (prepend true s))))

theorem moment_add (a b k : Nat) (f g : Bits k → Nat) :
    moment a b k (fun x => f x + g x) = moment a b k f + moment a b k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [moment, ih, Nat.mul_add]; omega

@[simp] theorem moment_zero (a b k : Nat) : moment a b k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [moment, ih]

theorem moment_const_mul (a b k c : Nat) (f : Bits k → Nat) :
    moment a b k (fun x => c*f x) = c*moment a b k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [moment, ih, Nat.mul_add]; ac_rfl

open Classical in
theorem weight_eq_moment (a b k : Nat) (E : Bits k → Prop) :
    weight a b k E = moment a b k (fun x => if E x then 1 else 0) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [weight, moment, ih]

/-- Markov's inequality in numerator form, including threshold zero. -/
theorem markov (a b k t : Nat) (f : Bits k → Nat) :
    t * weight a b k (fun x => t ≤ f x) ≤ moment a b k f := by
  classical
  rw [weight_eq_moment, ← moment_const_mul]
  exact moment_mono fun x => by by_cases h : t ≤ f x <;> simp [*]

open Classical in
noncomputable def eventCount (events : V → Bits k → Prop) (vs : List V) (s : Bits k) : Nat :=
  match vs with
  | [] => 0
  | v::ws => (if events v s then 1 else 0) + eventCount events ws s

theorem expected_count (a b k : Nat) (events : V → Bits k → Prop) (vs : List V) :
    moment a b k (eventCount events vs) = (vs.map (fun v => weight a b k (events v))).sum := by
  classical
  induction vs with
  | nil => exact moment_zero a b k
  | cons v ws ih =>
    change moment a b k (fun s => (if events v s then 1 else 0) + eventCount events ws s) = _
    rw [moment_add, ← weight_eq_moment, ih]
    rfl

theorem expected_count_le (a b k M : Nat) (events : V → Bits k → Prop) (vs : List V)
    (bound : ∀ v, v ∈ vs → weight a b k (events v) ≤ M) :
    moment a b k (eventCount events vs) ≤ vs.length * M := by
  rw [expected_count]
  induction vs with
  | nil => simp
  | cons v ws ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hv := bound v (by simp)
    have hw := ih (fun x hx => bound x (by simp [hx]))
    omega

end Bootstrap.Bernoulli

namespace Bootstrap

open Bernoulli

def newlyInfected {d n : Nat} (adj : Site d n → Site d n → Prop)
    (v : Site d n) (s : Bits (sites n d).length) : Prop :=
  closure adj d (seedsOn (sites n d) s) v ∧ ¬ seedsOn (sites n d) s v

/-- The pointwise estimate in the rectangle argument implies a tail estimate
for the total number of new infections, on either graph. -/
theorem density_tail_of_site_bound {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b M t : Nat)
    (bound : ∀ v, weight a b (sites n d).length (newlyInfected adj v) ≤ M) :
    t * weight a b (sites n d).length
        (fun s => t ≤ eventCount (newlyInfected adj) (sites n d) s) ≤ n^d * M := by
  rw [← sites_length]
  exact Nat.le_trans (markov _ _ _ _ _)
    (expected_count_le _ _ _ _ _ _ (fun v _ => bound v))

end Bootstrap
