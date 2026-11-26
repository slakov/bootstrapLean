import Bootstrap.GridProbability
import Bootstrap.Tower

/-! Rational-cut formulation of the first-order uniform tower curve.
The uniform estimate is a proposition. The reduction below takes its two
probabilistic bounds as hypotheses. -/
namespace Bootstrap

inductive GridKind where
  | box
  | torus

def GridKind.adj (g : GridKind) (d n : Nat) : Site d n → Site d n → Prop :=
  match g with
  | .box => boxAdj
  | .torus => torusAdj

def GridKind.admissible (g : GridKind) (d n : Nat) : Prop :=
  3 ≤ n ∧ (g = .box → d ≤ n)

structure Fraction where
  num : Nat
  den : Nat

/-- `x + 1/m < y`, after clearing the positive denominators. -/
def belowBy (m : Nat) (x y : Fraction) : Prop :=
  (m*x.num + x.den)*y.den < m*y.num*x.den

def towerCurve (d n : Nat) : Fraction :=
  let h := min (height n) d
  ⟨d-h, 2*d-h⟩

/-- Lower side of the critical-density estimate, uniformly in the side and
in rational seed densities. -/
def UniformLower (g : GridKind) : Prop :=
  ∀ m, 0 < m → ∃ D, ∀ d, D ≤ d → 0 < d → ∀ n, g.admissible d n →
    ∀ a b, 0 < a+b → belowBy m ⟨a,a+b⟩ (towerCurve d n) →
      ¬ AtLeastHalf (g.adj d n) a b

/-- Upper side of the critical-density estimate. -/
def UniformUpper (g : GridKind) : Prop :=
  ∀ m, 0 < m → ∃ D, ∀ d, D ≤ d → 0 < d → ∀ n, g.admissible d n →
    ∀ a b, 0 < a+b → belowBy m (towerCurve d n) ⟨a,a+b⟩ →
      AtLeastHalf (g.adj d n) a b

/-- Uniform critical-density convergence in the tower regime of Theorem 1.1.
Use `g = .torus` or `g = .box`. -/
def UniformTowerCurve (g : GridKind) : Prop :=
  ∀ m, 0 < m → ∃ D, ∀ d, D ≤ d → 0 < d → ∀ n, g.admissible d n →
    ∀ a b, 0 < a+b →
      (belowBy m ⟨a,a+b⟩ (towerCurve d n) → ¬ AtLeastHalf (g.adj d n) a b) ∧
      (belowBy m (towerCurve d n) ⟨a,a+b⟩ → AtLeastHalf (g.adj d n) a b)

theorem uniformTowerCurve_iff (g : GridKind) :
    UniformTowerCurve g ↔ UniformLower g ∧ UniformUpper g := by
  constructor
  · intro h
    constructor
    · intro m hm
      obtain ⟨D, hD⟩ := h m hm
      exact ⟨D, fun d hd hp n hn a b hab => (hD d hd hp n hn a b hab).1⟩
    · intro m hm
      obtain ⟨D, hD⟩ := h m hm
      exact ⟨D, fun d hd hp n hn a b hab => (hD d hd hp n hn a b hab).2⟩
  · rintro ⟨lower, upper⟩ m hm
    obtain ⟨dl, hl⟩ := lower m hm
    obtain ⟨du, hu⟩ := upper m hm
    refine ⟨max dl du, ?_⟩
    intro d hd hp n hn a b hab
    exact ⟨hl d (by omega) hp n hn a b hab, hu d (by omega) hp n hn a b hab⟩

theorem firstCrossing_of_curve_tests (d a b lo hi m : Nat)
    (valid : 3 ≤ tower hi)
    (uniform : ∀ n, 3 ≤ n →
      (belowBy m ⟨a,a+b⟩ (towerCurve d n) → ¬ AtLeastHalf (GridKind.torus.adj d n) a b) ∧
      (belowBy m (towerCurve d n) ⟨a,a+b⟩ → AtLeastHalf (GridKind.torus.adj d n) a b))
    (loGap : ∀ n, 3 ≤ n → n ≤ tower lo → belowBy m ⟨a,a+b⟩ (towerCurve d n))
    (hiGap : belowBy m (towerCurve d (tower hi)) ⟨a,a+b⟩) :
    ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a b) f ∧
      tower lo < f ∧ f ≤ tower hi ∧ lo < height f ∧ height f ≤ hi :=
  firstCrossing_bracket (fun n hn hb => (uniform n hn).1 (loGap n hn hb))
    valid ((uniform _ valid).2 hiGap)

end Bootstrap
