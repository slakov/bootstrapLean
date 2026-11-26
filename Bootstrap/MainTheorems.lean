import Bootstrap.LeadingUpper
import Bootstrap.BoxAboveHalf
import Bootstrap.RealDensity

/-! First-order tower transition and first crossing for the canonical
half-filling cut. These theorems take no probabilistic estimates as input. -/
namespace Bootstrap

theorem tower_transition (g : GridKind) : UniformTowerCurve g := by
  cases g with
  | torus => exact LeadingUpper.torus_transition
  | box => exact Upper.box_curve LeadingUpper.leading_box Upper.box_above_half

/-- At density one quarter the first crossing is bracketed between the
two towers with slopes 2/3−e/t and 2/3+e/t. -/
theorem quarter_crossing (e t : Nat) (he : 0<e) (small : 3*e<2*t) :
    ∃ D, ∀ d, D ≤ d →
      ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) 1 3) f ∧
        tower ((2*t-3*e)*d/(3*t)) < f ∧ f ≤ tower (ceilQuot ((2*t+3*e)*d) (3*t)) ∧
        (2*t-3*e)*d/(3*t) < height f ∧ height f ≤ ceilQuot ((2*t+3*e)*d) (3*t) :=
  quarter_firstCrossing (tower_transition .torus) e t he small

end Bootstrap
