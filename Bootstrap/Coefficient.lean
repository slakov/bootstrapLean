import Bootstrap.FineInversion

/-! The maximum and marked value in the figure of the refined coefficient.
Since the height ratio is H/d, it suffices to use rational arguments. -/
namespace Bootstrap.FineInversion

/-- Clearing the positive denominator gives the factorization measuring
the distance of the squared coefficient below its maximum 4/27. -/
theorem coefficient_identity (ρ : Rat) (h : ρ≤1) :
    (4-27*sigmaSquared 1 ρ)*(2-ρ)^3=(1-2*ρ)^2*(5-ρ) := by
  have w : 0<2-ρ := by grind
  have eq₁ := Rat.div_mul_cancel (a:=1-ρ) (Rat.ne_of_gt w)
  have eq₂ := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt w)
  unfold sigmaSquared criticalCurve
  simp only [Rat.mul_one]
  grind

/-- The squared coefficient is at most 4/27, with equality precisely at 1/2. -/
theorem coefficient_maximum (ρ : Rat) (h : ρ≤1) :
    27*sigmaSquared 1 ρ≤4 ∧ (27*sigmaSquared 1 ρ=4 ↔ 2*ρ=1) := by
  have eq := coefficient_identity ρ h
  have w : 0<2-ρ := by grind
  have c : 0<(2-ρ)*(2-ρ)*(2-ρ) := Rat.mul_pos (Rat.mul_pos w w) w
  have last : 0<5-ρ := by grind
  have sq : 0≤(1-2*ρ)*(1-2*ρ) := by
    by_cases hp : 0≤1-2*ρ
    · exact Rat.mul_nonneg hp hp
    · have hi : 0≤2*ρ-1 := by grind
      have := Rat.mul_nonneg hi hi
      grind
  have pos := Rat.mul_nonneg sq (Rat.le_of_lt last)
  constructor
  · apply Rat.not_lt.mp
    intro bad
    have neg := Rat.mul_lt_mul_of_pos_right (show 4-27*sigmaSquared 1 ρ<0 by grind) c
    grind
  · constructor
    · intro equal
      by_cases hi : 2*ρ=1
      · exact hi
      · have nonzero : 0<(1-2*ρ)*(1-2*ρ) := by
          by_cases hp : 1<2*ρ
          · have p : 0<2*ρ-1 := by grind
            have := Rat.mul_pos p p
            grind
          · have p : 0<1-2*ρ := by grind
            exact Rat.mul_pos p p
        have posprod := Rat.mul_pos nonzero last
        rw [equal, show (4:Rat)-4=0 by decide +kernel, Rat.zero_mul, Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at eq
        exact False.elim ((Rat.not_lt.mpr (Rat.le_refl (a:=0))) (eq.symm ▸ posprod))
    · intro e
      have half : ρ=1/2 := by grind
      rw [half]
      decide +kernel

theorem marked_coefficient : sigmaSquared 1 (2/3) = (3/8:Rat)^2 := by decide +kernel

end Bootstrap.FineInversion
