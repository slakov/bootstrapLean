import Bootstrap.LineMixture
import Bootstrap.Poisson

/-! Poisson approximation for a random number of active corner lines.
The bound holds simultaneously for all subsets of the nonnegative integers. -/
namespace Bootstrap.CornerEdges
open ProductPolynomial Poisson

def density (a b : Nat) := (a:Rat)/((a+b:Nat):Rat)
def interiorRate (b mass n : Nat) := ((b^(n-2):Nat):Rat)/((mass^(n-2):Nat):Rat)

theorem unit_ratio (A B : Nat) (pos : 0<B) (fit : A≤B) : ProductPolynomial.Unit ((A:Rat)/(B:Rat)) := by
  have pb : (0:Rat)<B := by exact_mod_cast pos
  have le : (A:Rat)≤B := by exact_mod_cast fit
  have eq := Rat.div_mul_cancel (a:=(A:Rat)) (Rat.ne_of_gt pb)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ pb; rw [eq,Rat.zero_mul]; exact Rat.natCast_nonneg
  · apply Rat.le_of_mul_le_mul_right _ pb; rw [eq,Rat.one_mul]; exact le

def Typical (r u e : Rat) (m : Nat) : Prop :=
  Close e ((m:Rat)*r) u ∧ (m:Rat)*r*r ≤ e

/-- A bound at a single dimension, for every event of the line count.
The three contributions are the good-endpoint approximation, the Euler
approximation to the Poisson law, and atypical exposed endpoints. -/
theorem count_poisson_bound {d n : Nat} (hn : 2≤n) (a b i : Nat) (mass : 0<a+b)
    (μ : Mean) (e : Rat) (he : 0≤e) (E : Nat → Prop) :
    let r := interiorRate b (a+b) n
    let k := (sites n (d+1)).length
    let p := density a b
    let M := eulerSize μ i
    let q := eulerP μ i
    Close ((e+e+(M:Rat)*q*q) + eval p k (fun s => ¬Typical r (μ.val i) e (endpointCount hn s)))
      (eval p k (fun s => E (emptyCount hn s))) ((lawName μ E).val i) := by
  let r := interiorRate b (a+b) n
  let M := eulerSize μ i
  let q := eulerP μ i
  have rp : ProductPolynomial.Unit r := unit_ratio _ _ (Nat.pow_pos mass) (Nat.pow_le_pow_left (by omega) _)
  have qp := euler_unit μ i
  have qnn : 0≤(M:Rat)*q*q := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg qp.1) qp.1
  apply integrate_conditional hn a b mass (density a b) rfl (unit_ratio _ _ mass (by omega))
    _ _ ((lawName μ E).unit i) (by grind) E
  intro m typ
  have mean : Close e ((m:Rat)*r) ((M:Rat)*q) := by simpa only [euler_mean,M,q] using typ.1
  have result := binomial_close m M r q e E rp qp mean
  have tail := typ.2
  obtain ⟨h₁,h₂⟩ := result
  change Close _ (prob m r E) (prob M q E)
  constructor <;> grind

/-- Convergence in total variation under concentration of the conditional
mean and negligibility of the conditional squared Bernoulli probabilities. -/
theorem poisson_from_typical (n a b : Nat → Nat) (μ : Mean) (hn : ∀ d, 2≤n d)
    (mass : ∀ d, 0<a d+b d)
    (concentrates : ∀ e : Rat, 0<e → ∃ D, ∀ d, D≤d →
      let p := density (a d) (b d)
      let r := interiorRate (b d) (a d+b d) (n d)
      eval p (sites (n d) (d+1)).length
        (fun s => ¬Typical r (μ.val d) e (endpointCount (d:=d) (hn d) s)) ≤ e) :
    ∀ e : Rat, 0<e → ∃ D, ∀ d, D≤d → ∀ E : Nat → Prop,
      Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length
        (fun s => E (emptyCount (hn d) s))) ((lawName μ E).val d) := by
  intro e he
  have pos : 0 < e/4 := (Rat.lt_div_iff (by decide : (0:Rat)<4)).2 (by simpa using he)
  have eq := Rat.div_mul_cancel (a:=e) (b:=4) (by decide)
  obtain ⟨D,conc⟩ := concentrates _ pos
  obtain ⟨S,rare⟩ := euler_rare μ _ pos
  refine ⟨D+S,?_⟩
  intro d hd E
  have h := count_poisson_bound (d:=d) (hn d) (a d) (b d) d (mass d) μ (e/4) (Rat.le_of_lt pos) E
  have c := conc d (by omega)
  have r := rare d (by omega)
  obtain ⟨hl,hr⟩ := h
  constructor <;> grind

end Bootstrap.CornerEdges
