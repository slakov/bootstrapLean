import Bootstrap.OneSidedReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Interpret the project's rational Cauchy probabilities as ordinary real
numbers by taking the supremum of their rational lower bounds. -/
namespace Bootstrap.Paper
open ProductPolynomial RealCritical OneSidedReal

private def lowerSet (p : UnitReal) : Set ℝ :=
  {x | ∃ r : ℚ, ∃ hr : ProductPolynomial.Unit r, x = (r : ℝ) ∧ Le (ofRat r hr) p}

private theorem lower_nonempty (p : UnitReal) : (lowerSet p).Nonempty :=
  ⟨0, 0, ⟨by decide, by decide⟩, by simp, le_zero_left p⟩

private theorem lower_bdd (p : UnitReal) : BddAbove (lowerSet p) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, hr, rfl, _⟩
  exact_mod_cast hr.2

/-- Numerical value in mathlib's real line, for both densities and probabilities. -/
noncomputable def value (p : UnitReal) : ℝ := sSup (lowerSet p)

theorem value_mono {p q : UnitReal} (h : Le p q) : value p ≤ value q := by
  apply csSup_le (lower_nonempty p)
  rintro _ ⟨r, hr, rfl, hp⟩
  exact le_csSup (lower_bdd q) ⟨r, hr, rfl, RealCritical.le_trans hp h⟩

@[simp] theorem value_rat (r : ℚ) (hr : ProductPolynomial.Unit r) : value (ofRat r hr) = (r : ℝ) := by
  apply _root_.le_antisymm
  · apply csSup_le (lower_nonempty _)
    rintro _ ⟨s, hs, rfl, h⟩
    exact_mod_cast const_le h
  · exact le_csSup (lower_bdd _) ⟨r, hr, rfl, const_mono Rat.le_refl⟩

theorem value_atMost {p : UnitReal} {r : ℚ} (h : AtMost p r) : value p ≤ (r : ℝ) := by
  apply csSup_le (lower_nonempty p)
  rintro _ ⟨s, hs, rfl, hp⟩
  suffices s ≤ r by exact_mod_cast this
  induction p using Quotient.inductionOn with | _ p =>
  change NameLE (constant s hs) p at hp
  by_contra! bad
  have pos : (0 : ℚ) < (s-r)/3 := by linarith
  obtain ⟨i, hi⟩ := hp _ pos
  obtain ⟨j, hj⟩ := h _ pos
  have a : s ≤ p.val (i+j)+(s-r)/3 := hi _ (by omega)
  have b := hj (i+j) (by omega)
  linarith

theorem value_unit (p : UnitReal) : 0 ≤ value p ∧ value p ≤ 1 := by
  have lo := value_mono (le_zero_left p)
  have hi := value_mono (le_one_right p)
  simpa using And.intro lo hi

theorem value_half {p : UnitReal} {K : ℕ} {hK : 0<K} (h : Compact p K hK) :
    value p ≤ 1/2 := by
  have hi := value_mono h.2
  simpa [RealCritical.half] using hi

theorem value_anchor (a b : ℕ) (h : 0<a+b) :
    value (rat a b h) = (a:ℝ)/(a+b) := by simp [rat, frac]

end Bootstrap.Paper
