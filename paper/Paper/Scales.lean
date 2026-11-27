import Paper.RealValues
import Bootstrap.FineLowerBalance
import Bootstrap.FineScale
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bootstrap.Paper
open Real

private theorem harmonic_agrees (n : ℕ) : LogScale.harmonic n = harmonic n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [LogScale.harmonic, harmonic_succ, ih, one_div]

/-- The integer used by the finite estimates differs from the natural logarithm by at most one. -/
theorem log_bounds {n : ℕ} (hn : 0 < n) :
    Real.log n - 1 ≤ (FineScale.L n : ℝ) ∧ (FineScale.L n : ℝ) ≤ Real.log n + 1 := by
  have eq : FineScale.L n = ⌊harmonic n⌋₊ := by
    change (LogScale.harmonic n).floor.toNat = _
    rw [harmonic_agrees]; rfl
  rw [eq]
  have hp : 0 ≤ harmonic n := by unfold harmonic; positivity
  have h₁ : ((⌊harmonic n⌋₊ : ℕ) : ℚ) ≤ harmonic n := Nat.floor_le hp
  have h₂ := Nat.lt_floor_add_one (harmonic n)
  have l : (((⌊harmonic n⌋₊ : ℕ) : ℝ)) ≤ (harmonic n : ℝ) := by exact_mod_cast h₁
  have u : (harmonic n : ℝ) < ((⌊harmonic n⌋₊ : ℕ) : ℝ)+1 := by exact_mod_cast h₂
  have bound := harmonic_le_one_add_log n
  have low := log_add_one_le_harmonic n
  have mono : Real.log n ≤ Real.log (n+1 : ℕ) :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n)
  constructor <;> linarith

/-- Compare the dyadic scale with exactly sqrt(d / log d), on both sides. -/
theorem shift_bounds : ∃ D : ℕ, ∀ d ≥ D, 1 ≤ Real.log d ∧
    (FineLower.shiftScale d : ℝ) ≤ 2 * √((d:ℝ)/Real.log d) ∧
    √((d:ℝ)/Real.log d) ≤ 4 * (FineLower.shiftScale d : ℝ) := by
  obtain ⟨D, hD⟩ := FineLower.shift_budgets 1
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨large, _, _, _, _, _, lo, hi⟩ := hD d hd
  let s := (FineLower.shiftScale d : ℝ)
  let j := d.log2
  have jl : 4 ≤ j := (Nat.le_log2 (by omega : d ≠ 0)).mpr (by omega)
  have jp : (4:ℝ) ≤ j := by exact_mod_cast jl
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pl : (2:ℝ)^j ≤ d := by exact_mod_cast Nat.log2_self_le (by omega : d ≠ 0)
  have pu : (d:ℝ) ≤ 2^(j+1) := by exact_mod_cast Nat.le_of_lt (Nat.lt_log2_self (n:=d))
  have ll := Real.log_le_log (by positivity) pl
  have lu := Real.log_le_log dp pu
  rw [Real.log_pow] at ll lu
  have l2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have u2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  push_cast at lu
  have logs : 1 ≤ Real.log d ∧ Real.log d ≤ (j:ℝ)+1 ∧ (j:ℝ)+1 ≤ 3*Real.log d := by
    have a := mul_le_mul_of_nonneg_left l2.le (Nat.cast_nonneg (α:=ℝ) j)
    have b := mul_le_mul_of_nonneg_left u2.le (show (0:ℝ) ≤ j+1 by positivity)
    exact ⟨by linarith, by linarith, by linarith⟩
  have bl : s*s*((j:ℝ)+1) ≤ 2*(d:ℝ) := by dsimp only [s,j]; exact_mod_cast lo
  have bu : (d:ℝ) ≤ 4*(s*s*((j:ℝ)+1)) := by dsimp only [s,j]; exact_mod_cast hi
  have lp : 0 < Real.log d := by linarith [logs.1]
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have wl := mul_le_mul_of_nonneg_left logs.2.1 (mul_self_nonneg s)
  have wu := mul_le_mul_of_nonneg_left logs.2.2 (mul_self_nonneg s)
  have dl : s*s ≤ 2*((d:ℝ)/Real.log d) := by
    rw [← mul_div_assoc, le_div_iff₀ lp]; linarith
  have du : (d:ℝ)/Real.log d ≤ 12*(s*s) := by rw [div_le_iff₀ lp]; linarith
  have sq := Real.sq_sqrt (show 0 ≤ (d:ℝ)/Real.log d by positivity)
  have pos := Real.sqrt_nonneg ((d:ℝ)/Real.log d)
  refine ⟨logs.1, ?_, ?_⟩ <;> nlinarith [sq_nonneg (s+√((d:ℝ)/Real.log d))]

/-- Convert an explicit base-two probability bound to a natural exponential. -/
theorem dyadic_exp {P : ProductPolynomial.UnitReal} {n : ℕ} {z : ℝ}
    (prob : ProductPolynomial.AtMost P (1/((2^n:ℕ):ℚ))) (hz : z ≤ (n:ℝ)/2) :
    value P ≤ Real.exp (-z) := by
  apply (value_atMost prob).trans
  push_cast
  rw [one_div, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_nat_mul, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have l2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr l2)]

end Bootstrap.Paper
