import Paper.Density
import Bootstrap.Tower

/-! A polynomial starting side with any real exponent is covered by the
integer-exponent version, at every tower height. -/
namespace Bootstrap.Paper

/-- Iterated base-two exponentials, with a real argument at height zero. -/
noncomputable def realTower : ℕ → ℝ → ℝ
  | 0, x => x
  | h+1, x => (2:ℝ)^realTower h x

theorem tower_side {n H d : ℕ} (hd : 1≤d) (A : ℝ) (side : (n:ℝ) ≤ realTower H ((d:ℝ)^A)) :
    n ≤ iterTower H (d^⌈A⌉₊) := by
  have mono : ∀ h, realTower h ((d:ℝ)^A) ≤ ((iterTower h (d^⌈A⌉₊):ℕ):ℝ) := by
    intro h
    induction h with
    | zero =>
      change (d:ℝ)^A ≤ ((d^⌈A⌉₊:ℕ):ℝ)
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd) (Nat.le_ceil _)
    | succ h ih =>
      change (2:ℝ)^realTower h ((d:ℝ)^A) ≤ ((2^iterTower h (d^⌈A⌉₊):ℕ):ℝ)
      push_cast
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ih
  exact_mod_cast side.trans (mono H)

end Bootstrap.Paper
