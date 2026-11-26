import Bootstrap.Bernoulli

/-! Integer-weight version of the exponential binomial tail estimate used in
the proof of the late-infections proposition. -/
namespace Bootstrap.Bernoulli

def ones : (k : Nat) → Bits k → Nat
  | 0, _ => 0
  | k+1, x => (if x 0 then 1 else 0) + ones k (fun i => x i.succ)

theorem ones_le (x : Bits k) : ones k x ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hh := ih (fun i => x i.succ)
    simp only [ones]
    split <;> omega

def sumBits : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | k+1, f => sumBits k (fun s => f (prepend false s)) + sumBits k (fun s => f (prepend true s))

private theorem sumBits_mul (k c : Nat) (f : Bits k → Nat) :
    sumBits k (fun x => c * f x) = c * sumBits k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sumBits, ih, Nat.mul_add]

theorem sumBits_le (k M : Nat) (f : Bits k → Nat) (h : ∀ x, f x ≤ M) :
    sumBits k f ≤ 2^k * M := by
  induction k with
  | zero => simpa [sumBits] using h (fun i => Fin.elim0 i)
  | succ k ih =>
    have hf := ih (fun s => f (prepend false s)) (fun s => h (prepend false s))
    have ht := ih (fun s => f (prepend true s)) (fun s => h (prepend true s))
    simp only [sumBits, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    exact Nat.add_le_add hf ht

def atom (a b : Nat) : (k : Nat) → Bits k → Nat
  | 0, _ => 1
  | k+1, x => (if x 0 then a else b) * atom a b k (fun i => x i.succ)

theorem atom_eq (a b k : Nat) (s : Bits k) :
    atom a b k s = a^(ones k s) * b^(k - ones k s) := by
  induction k with
  | zero => simp [atom, ones]
  | succ k ih =>
    let t : Bits k := fun i => s i.succ
    have ht := ones_le t
    cases hb : s 0 with
    | false =>
      change (if s 0 then a else b) * atom a b k t =
        a^((if s 0 then 1 else 0) + ones k t) * b^(k+1-((if s 0 then 1 else 0) + ones k t))
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      rw [show k+1-ones k t = (k-ones k t)+1 by omega, Nat.pow_succ]
      ac_rfl
    | true =>
      change (if s 0 then a else b) * atom a b k t =
        a^((if s 0 then 1 else 0) + ones k t) * b^(k+1-((if s 0 then 1 else 0) + ones k t))
      simp only [hb, ↓reduceIte, ih]
      rw [show 1+ones k t = ones k t+1 by omega, Nat.pow_succ,
        show k+1-(ones k t+1) = k-ones k t by omega]
      ac_rfl

open Classical in
theorem weight_eq_sum (a b k : Nat) (E : Bits k → Prop) :
    weight a b k E = sumBits k (fun x => if E x then atom a b k x else 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [weight, sumBits, ih]
    rw [← sumBits_mul, ← sumBits_mul]
    congr 1
    · apply congrArg (sumBits k)
      funext s
      by_cases h : E (prepend false s) <;> simp [atom, h]
    · apply congrArg (sumBits k)
      funext s
      by_cases h : E (prepend true s) <;> simp [atom, h]

/-- If infected bits have smaller weight, the largest weight above level `r`
is attained at level `r`. Summing over all bit strings gives a tail bound. -/
theorem binomial_tail_le (a b k r : Nat) (hab : a ≤ b) :
    weight a b k (fun x => r ≤ ones k x) ≤ 2^k * (a^r * b^(k-r)) := by
  classical
  rw [weight_eq_sum]
  apply sumBits_le
  intro x
  split
  next h =>
    rw [atom_eq]
    let j := ones k x
    have hj : j ≤ k := ones_le x
    change a^j * b^(k-j) ≤ a^r * b^(k-r)
    have hr : r ≤ j := h
    calc
      a^j * b^(k-j) = a^r * (a^(j-r) * b^(k-j)) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show r+(j-r) = j by omega]
      _ ≤ a^r * (b^(j-r) * b^(k-j)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
      _ = _ := by rw [← Nat.pow_add, show j-r+(k-j) = k-r by omega]
  next => exact Nat.zero_le _

/-- At the majority threshold this is `Pr(Bin(2d,p) ≥ d) ≤ (4p(1-p))^d`. -/
theorem majority_tail_le (a b d : Nat) (hab : a ≤ b) :
    weight a b (2*d) (fun x => d ≤ ones (2*d) x) ≤ (4*a*b)^d := by
  have h := binomial_tail_le a b (2*d) d hab
  rw [show 2*d-d = d by omega] at h
  rw [Nat.mul_pow, Nat.mul_pow, show (4:Nat) = 2^2 by decide, ← Nat.pow_mul]
  simpa only [Nat.mul_assoc] using h

end Bootstrap.Bernoulli
