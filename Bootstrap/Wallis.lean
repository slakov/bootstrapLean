import Bootstrap.BinomialRatios

/-! Wallis' product and the sharp central binomial coefficient estimate using
only positive rationals. The cut below defines the constant by Wallis' product. -/
namespace Bootstrap.Wallis

open Faces Bernoulli

def central (n : Nat) := choose (2*n) n

theorem choose_raise (k r : Nat) (hr : r≤k) :
    choose (k+1) (r+1)*(r+1)=choose k r*(k+1) := by
  rw [choose,Nat.add_mul,choose_next,←Nat.mul_add,show k-r+(r+1)=k+1 by omega]

theorem middle_equal (n : Nat) : choose (2*n+1) (n+1)=choose (2*n+1) n := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<n+1 by omega)
  simpa [show 2*n+1-n=n+1 by omega] using choose_next (2*n+1) n

theorem central_halves (n : Nat) :
    central (n+1)=2*choose (2*n+1) n := by
  unfold central
  rw [show 2*(n+1)=(2*n+1)+1 by omega,choose,middle_equal]
  omega

theorem central_step (n : Nat) :
    central (n+1)*(n+1)=2*(2*n+1)*central n := by
  rw [central_halves,←middle_equal,Nat.mul_assoc,choose_raise _ _ (by omega)]
  unfold central
  ac_rfl

theorem central_positive (n : Nat) : 0<central n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have id:=central_step n
    have p:=Nat.mul_pos (show 0<2*(2*n+1) by omega) ih
    by_cases h : central (n+1)=0
    · rw [h,Nat.zero_mul] at id
      omega
    · omega

/-- A positive fraction; order below is ordinary cross multiplication. -/
structure Fraction where
  num : Nat
  den : Nat
  num_pos : 0<num
  den_pos : 0<den

def Fraction.Le (a b : Fraction) : Prop := a.num*b.den ≤ b.num*a.den

theorem Fraction.Le.trans {a b c : Fraction} (h : a.Le b) (g : b.Le c) : a.Le c := by
  apply (Nat.mul_le_mul_right_iff b.den_pos).mp
  calc
    _ = (a.num*b.den)*c.den := by ac_rfl
    _ ≤ (b.num*a.den)*c.den := Nat.mul_le_mul_right _ h
    _ = (b.num*c.den)*a.den := by ac_rfl
    _ ≤ (c.num*b.den)*a.den := Nat.mul_le_mul_right _ g
    _ = _ := by ac_rfl

private theorem le_self (a : Fraction) : a.Le a := Nat.le_refl _

/-- The `n`th Wallis product multiplied by 2. -/
def lower (n : Nat) : Fraction :=
  ⟨2*16^n,(2*n+1)*(central n)^2,Nat.mul_pos (by decide) (Nat.pow_pos (by decide)),
    Nat.mul_pos (by omega) (Nat.pow_pos (central_positive n))⟩

/-- Elementary upper endpoint `16^n / (n*choose(2n,n)^2)` for `n>0`. -/
def upper (n : Nat) (p : 0<n) : Fraction :=
  ⟨16^n,n*(central n)^2,Nat.pow_pos (by decide),Nat.mul_pos p (Nat.pow_pos (central_positive n))⟩

private theorem square_step (n : Nat) :
    (central (n+1))^2*(n+1)^2 = (2*(2*n+1))^2*(central n)^2 := by
  rw [←Nat.mul_pow,central_step,Nat.mul_pow]

theorem lower_increasing (n : Nat) : (lower n).Le (lower (n+1)) := by
  unfold Fraction.Le lower
  dsimp only
  rw [Nat.pow_succ 16]
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (show 0<n+1 by omega) (n:=2))).mp
  calc
    _ = 2*16^n*(2*(n+1)+1)*((central (n+1))^2*(n+1)^2) := by ac_rfl
    _ = _ := by rw [square_step]
    _ ≤ 2*16^n*(2*(n+1)+1)*((2*(2*n+1))^2*(central n)^2) +
        2*16^n*4*(2*n+1)*(central n)^2 := Nat.le_add_right _ _
    _ = _ := by grind only

theorem upper_decreasing (n : Nat) (hn : 0<n) :
    (upper (n+1) (by omega)).Le (upper n hn) := by
  unfold Fraction.Le upper
  dsimp only
  rw [Nat.pow_succ 16]
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (show 0<n+1 by omega) (n:=2))).mp
  calc
    _ ≤ (16^n*16*(n*(central n)^2))*((n+1)^2) + 16^n*4*(n+1)*(central n)^2 :=
      Nat.le_add_right _ _
    _ = 16^n*(n+1)*((2*(2*n+1))^2*(central n)^2) := by grind only
    _ = _ := by rw [←square_step]; ac_rfl

theorem lower_le_upper (n : Nat) (hn : 0<n) : (lower n).Le (upper n hn) := by
  change (2*16^n)*(n*(central n)^2) ≤ 16^n*((2*n+1)*(central n)^2)
  grind only

/-- The quotient of successive endpoints is the classical Wallis factor
`(2n+2)^2/((2n+1)(2n+3))`. Together with `lower 0=2`, this identifies
the defining sequence as twice the ordinary Wallis partial products. -/
theorem wallis_product_step (n : Nat) :
    (lower (n+1)).num*(lower n).den*((2*n+1)*(2*n+3)) =
      (lower n).num*(lower (n+1)).den*(4*(n+1)^2) := by
  dsimp only [lower]
  rw [Nat.pow_succ 16]
  calc
    _ = 2*16^n*(2*(n+1)+1)*4*((2*(2*n+1))^2*(central n)^2) := by grind only
    _ = _ := by rw [←square_step]; ac_rfl

private theorem lower_mono {n m : Nat} (h : n≤m) : (lower n).Le (lower m) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
  induction j with
  | zero => exact le_self _
  | succ j ih => exact (ih (by omega)).trans (lower_increasing _)

theorem upper_anti {n m : Nat} (hn : 0<n) (h : n≤m) :
    (upper m (by omega)).Le (upper n hn) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
  induction j with
  | zero => exact le_self _
  | succ j ih => exact (upper_decreasing (n+j) (by omega)).trans (ih (by omega))

theorem all_lower_le_upper (m n : Nat) (hn : 0<n) : (lower m).Le (upper n hn) := by
  by_cases h : m≤n
  · exact (lower_mono h).trans (lower_le_upper n hn)
  · exact (lower_le_upper m (by omega)).trans (upper_anti hn (by omega))

/-- A nonnegative rational `u/v` is strictly below the Wallis constant π
when it is below some partial product multiplied by two. -/
def BelowPi (u v : Nat) : Prop := ∃ m, u*(lower m).den < v*(lower m).num

/-- The finite central binomial coefficient enclosure. -/
theorem central_wallis_enclosure (n : Nat) (positive : 0<n) (u v : Nat) :
    (u*((2*n+1)*(central n)^2)<v*(2*16^n) → BelowPi u v) ∧
    (BelowPi u v → u*(n*(central n)^2)<v*16^n) := by
  refine ⟨fun h=>⟨n,h⟩,?_⟩
  rintro ⟨m,small⟩
  have hi:=all_lower_le_upper m n positive
  let L:=lower m
  let U:=upper n positive
  change u*U.den<v*U.num
  apply (Nat.mul_lt_mul_right L.den_pos).mp
  calc
    _ = (u*L.den)*U.den := by ac_rfl
    _ < (v*L.num)*U.den := Nat.mul_lt_mul_of_pos_right small U.den_pos
    _ = v*(L.num*U.den) := by ac_rfl
    _ ≤ v*(U.num*L.den) := Nat.mul_le_mul_left _ hi
    _ = _ := by ac_rfl

/-- Rational-cut form of `16^n / (n * choose(2n,n)^2) → π`: for every
relative tolerance `1/K`, the upper endpoint divided by `1+1/K` is
strictly below π and the upper endpoint is at least π, eventually. -/
theorem central_wallis_asymptotic (K : Nat) : ∃ D, ∀ n, D≤n →
    BelowPi (K*16^n) ((K+1)*(n*(central n)^2)) ∧ ¬BelowPi (16^n) (n*(central n)^2) := by
  refine ⟨K+1,?_⟩
  intro n hn
  have p : 0<n := by omega
  constructor
  · apply ((central_wallis_enclosure n p _ _).1)
    calc
      _ = (K*(2*n+1))*(16^n*(central n)^2) := by ac_rfl
      _ < ((K+1)*(2*n))*(16^n*(central n)^2) := by
        apply Nat.mul_lt_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (central_positive n)))
        grind only
      _ = _ := by ac_rfl
  · intro h
    have bad := (central_wallis_enclosure n p _ _).2 h
    rw [Nat.mul_comm (16^n)] at bad
    exact Nat.lt_irrefl _ bad

end Bootstrap.Wallis
