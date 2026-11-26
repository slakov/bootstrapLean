import Std

/-! Finite iid seed configurations at rational density `a/(a+b)`.
    The weight of an event is its probability times `(a+b)^k`. -/
namespace Bootstrap.Bernoulli

abbrev Bits (k : Nat) := Fin k → Bool

def prepend (b : Bool) (s : Bits k) : Bits (k+1) := Fin.cases b s

@[simp] theorem prepend_zero (b : Bool) (s : Bits k) : prepend b s 0 = b := rfl
@[simp] theorem prepend_succ (b : Bool) (s : Bits k) (i : Fin k) :
    prepend b s i.succ = s i := rfl

open Classical in
noncomputable def weight (a b : Nat) : (k : Nat) → (Bits k → Prop) → Nat
  | 0, E => if E (fun i => Fin.elim0 i) then 1 else 0
  | k+1, E => b * weight a b k (fun s => E (prepend false s)) +
              a * weight a b k (fun s => E (prepend true s))

theorem weight_mono {a b k : Nat} {E F : Bits k → Prop}
    (h : ∀ s, E s → F s) : weight a b k E ≤ weight a b k F := by
  induction k with
  | zero =>
    by_cases he : E (fun i => Fin.elim0 i)
    · simp [weight, he, h _ he]
    · simp [weight, he]
  | succ k ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun s => h (prepend false s))))
      (Nat.mul_le_mul_left _ (ih (fun s => h (prepend true s))))

theorem weight_congr {a b k : Nat} {E F : Bits k → Prop}
    (h : ∀ s, E s ↔ F s) : weight a b k E = weight a b k F :=
  Nat.le_antisymm (weight_mono fun s => (h s).1) (weight_mono fun s => (h s).2)

@[simp] theorem weight_univ (a b k : Nat) :
    weight a b k (fun _ => True) = (a+b)^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    simp only [weight, ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

@[simp] theorem weight_empty (a b k : Nat) : weight a b k (fun _ => False) = 0 := by
  induction k with
  | zero => simp [weight]
  | succ k ih => simp [weight, ih]

theorem weight_le_total (a b k : Nat) (E : Bits k → Prop) :
    weight a b k E ≤ (a+b)^k := by
  rw [← weight_univ]
  exact weight_mono fun _ _ => trivial

theorem weight_add_compl (a b k : Nat) (E : Bits k → Prop) :
    weight a b k E + weight a b k (fun s => ¬ E s) = (a+b)^k := by
  induction k with
  | zero =>
    by_cases h : E (fun i => Fin.elim0 i) <;> simp [weight, h]
  | succ k ih =>
    simp only [weight]
    rw [show ∀ w x y z : Nat, (w+x)+(y+z)=(w+y)+(x+z) by intro w x y z; omega]
    rw [← Nat.mul_add, ← Nat.mul_add, ih, ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

/-- A finite union bound, with no independence assumption on the events. -/
theorem weight_union_le (a b k : Nat) (E F : Bits k → Prop) :
    weight a b k (fun s => E s ∨ F s) ≤ weight a b k E + weight a b k F := by
  induction k with
  | zero =>
    by_cases he : E (fun i => Fin.elim0 i) <;>
      by_cases hf : F (fun i => Fin.elim0 i) <;> simp [weight, he, hf]
  | succ k ih =>
    simp only [weight]
    have h := Nat.add_le_add
      (Nat.mul_le_mul_left b (ih (fun s => E (prepend false s)) (fun s => F (prepend false s))))
      (Nat.mul_le_mul_left a (ih (fun s => E (prepend true s)) (fun s => F (prepend true s))))
    simp only [Nat.mul_add] at h
    omega

def Included (s t : Bits k) : Prop := ∀ i, s i = true → t i = true

def Increasing (E : Bits k → Prop) : Prop := ∀ s t, Included s t → E s → E t

private theorem prepend_included {s t : Bits k} (h : Included s t) {v w : Bool}
    (hvw : v = true → w = true) : Included (prepend v s) (prepend w t) := by
  intro i
  exact Fin.cases hvw (fun j => h j) i

/-- Monotonicity in density for increasing events, with a common denominator.
    The two numerators are `a` and `a+c`. -/
theorem weight_mono_density (a b c k : Nat) (E : Bits k → Prop) (hE : Increasing E) :
    weight a (b+c) k E ≤ weight (a+c) b k E := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    let E₀ := fun s : Bits k => E (prepend false s)
    let E₁ := fun s : Bits k => E (prepend true s)
    have h₀ : Increasing E₀ := fun s t h => hE _ _ (prepend_included h id)
    have h₁ : Increasing E₁ := fun s t h => hE _ _ (prepend_included h id)
    have hstep : weight (a+c) b k E₀ ≤ weight (a+c) b k E₁ :=
      weight_mono fun s => hE _ _ (prepend_included (fun _ => id) (fun _ => rfl))
    change (b+c)*weight a (b+c) k E₀ + a*weight a (b+c) k E₁ ≤
      b*weight (a+c) b k E₀ + (a+c)*weight (a+c) b k E₁
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (ih E₀ h₀))
      (Nat.mul_le_mul_left _ (ih E₁ h₁)))
    simp only [Nat.add_mul]
    have hh := Nat.mul_le_mul_left c hstep
    omega

end Bootstrap.Bernoulli
