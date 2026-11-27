import Paper.Towers
import Paper.Local
import Paper.Lower

/-! The three numbered estimates at ordinary real densities and with the
quantifier order of Section 4 of the preprint. -/
namespace Bootstrap.Paper
open ProductPolynomial Bernoulli RealFine Faces

/-- Proposition 4.3. The constants 10001, 1/131072 and 12 are absolute.
The dimension cutoff may depend on the fixed lower density and starting exponent. -/
theorem proposition_4_3 (p₀ A : ℝ) (hp₀ : 0 < p₀) :
    ∃ D : ℕ, ∀ d n H : ℕ, D ≤ d → (hn : 3 ≤ n) → H ≤ d →
    (n:ℝ) ≤ realTower H ((d:ℝ)^A) →
    ∀ x : ℝ, (lo : p₀ ≤ x) → (hi : x ≤ 1/2) →
    let p := density x (hp₀.le.trans lo) (by linarith)
    let N : ℝ := 2*d-H
    (d:ℝ)-H-N*x ≥ Real.sqrt (N*x*(1-x)*Real.log d)+10001*Real.sqrt ((d:ℝ)/Real.log d) →
    ∀ g : GridKind, let sites' := sites n d
    value (probability p sites'.length (fillEvent (g.adj d n))) ≤
      Real.exp (-((d:ℝ)/Real.log d)^(5/2:ℝ)/131072) ∧
    value (expectation p (n^d) (Nat.pow_pos (by omega)) sites'.length
      (eventCount (newlyInfected (g.adj d n)) sites') (RealDensity.density_bounded (g.adj d n))) ≤
      12/Real.sqrt ((d:ℝ)*Real.log d) := by
  obtain ⟨K,hK,low,_⟩ := compact_parameter hp₀ (by norm_num : (0:ℝ)<1)
  obtain ⟨D,run⟩ := lower_estimate K ⌈A⌉₊ hK
  refine ⟨D+2,?_⟩
  intro d n H hd hn hH side x lo hi p N test g sites'
  have bin := compact_density (hp₀.le.trans lo) hi hK (low.trans lo)
  have res := run d n H (by omega) hn hH (tower_side (by omega) A side) p bin
    (by simpa [LowerTest,p,N] using test) g
  have nonneg : 0 ≤ (d:ℝ)/Real.log d := div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤d by omega)))
  have powEq : (Real.sqrt ((d:ℝ)/Real.log d))^5 = ((d:ℝ)/Real.log d)^(5/2:ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (((d:ℝ)/Real.log d)^(1/2:ℝ)) 5, ← Real.rpow_mul nonneg]; norm_num
  exact ⟨by simpa only [powEq,neg_div] using res.1,res.2⟩

/-- The local asymptotic conclusions in the last sentence of Proposition 4.3
use this same logarithmic window; compose with the three real late-infection
theorems listed in the manuscript index. -/
theorem proposition_4_3_local_window (A x : ℝ) (hx : 0<x) (hi : x<1/2) (n : ℕ→ℕ)
    (window : ∃ D, ∀ d ≥ D, ∃ H ≤ d, (n d:ℝ) ≤ realTower H ((d:ℝ)^A) ∧ LowerTest d H x) :
    ∃ K, ∃ hK : 0<K, let p := density x hx.le (by linarith)
      OneSidedReal.Compact p K hK ∧ RealFineLate.Window K ⌈A⌉₊ p n := by
  obtain ⟨K,hK,lo,_⟩ := compact_parameter hx (by norm_num : (0:ℝ)<1)
  have hc := compact_density hx.le hi.le hK lo
  refine ⟨K,hK,hc,local_window K ⌈A⌉₊ hK _ hc n ?_⟩
  obtain ⟨D,run⟩ := window
  refine ⟨D+1,?_⟩
  intro d hd
  obtain ⟨H,hH,side,test⟩ := run d (by omega)
  exact ⟨H,hH,tower_side (by omega) A side,by simpa using test⟩

open OneSidedReal LateInfections LateInfections.Real RealCritical Multiscale

/-- The local conclusions of 4.3 at fixed density, in the same forms as Proposition 2.5. -/
structure FixedLocal (p : UnitReal) (n : ℕ → ℕ) (side : ∀ d, 3 ≤ n d) : Prop where
  torus_wallis :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∀ J : Nat, 0 < J → ∃ D N, ∀ d, D ≤ d → ∀ x : Site d (n d), ∀ i, N ≤ i →
      let r:=q.val i
      let E:=fun s=>AfterOne (Multiscale.seedSet s) x
      let l:=2*d-(if n d=3 then 1 else 0)
      let den:=(1-r)^2*(4*r*(1-r))^l
      let num:=2*r*(1-2*r)*(eventName q _ E).val i
      wallisBelow ((J:Rat)*den) (((J+1:Nat):Rat)*num) ∧
        ¬wallisBelow (((J+1:Nat):Rat)*den) ((J:Rat)*num)
  torus_first_round :
    ∃ c D, 0 < c ∧ ∀ d, D ≤ d → let C:=2^(d/c); let adj:=torusAdj (d:=d) (n:=n d)
      let hn : 0<n d:=by have:=side d; omega
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj))
  box_first_round :
    ∃ c D, 0 < c ∧ ∀ d, D ≤ d → let C:=2^(d/c); let adj:=boxAdj (d:=d) (n:=n d)
      let hn : 0<n d:=by have:=side d; omega
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj))

theorem proposition_4_3_fixed (A x : ℝ) (hx : 0<x) (hi : x<1/2) (n : ℕ→ℕ) (side : ∀ d, 3 ≤ n d)
    (test : ∃ D, ∀ d ≥ D, ∃ H ≤ d, (n d:ℝ) ≤ realTower H ((d:ℝ)^A) ∧ LowerTest d H x) :
    FixedLocal (density x hx.le (by linarith)) n side := by
  obtain ⟨K,hK,hc,win⟩ := proposition_4_3_local_window A x hx hi n test
  have strict := density_below_half hx.le hi
  exact ⟨RealFineLate.torus_wallis K ⌈A⌉₊ hK _ hc strict n side win,
    RealFineLate.torus_first_round K ⌈A⌉₊ hK _ hc strict n side win,
    RealFineLate.box_first_round K ⌈A⌉₊ hK _ hc strict n (fun d => by have := side d; omega) win⟩

/-- Lemma 4.4, on the torus and on a rectangle with frozen exterior seeds. -/
theorem lemma_4_4 (p₀ α : ℝ) (hp₀ : 0<p₀) (hα : 0<α) :
    ∃ B S : ℕ, ∀ s k ell : ℕ, S ≤ s → s = k+ell → α*s ≤ k →
    ∀ x : ℝ, (lo : p₀ ≤ x) → (hi : x ≤ 1/2) →
    let p := density x (hp₀.le.trans lo) (by linarith)
    let N : ℝ := 2*k+ell
    (k ≤ N*x+Real.sqrt (N*x*(1-x)*(Real.log s-B)) ∨
      (k:ℝ)-N*x ≤ Real.sqrt (x*s*(Real.log s-B))) →
    ∃ t : ℕ, t ≤ height s+3 ∧ (t:ℝ) ≤ 17+2*Real.log (Real.log (Real.log s)) ∧
    (∀ n, 3 ≤ n → ∀ v : Site k n, value
      (modelProbability p (fun bits : Node k n ell → Bool => ¬BaseEstimate.torusProcess bits t (physical ell v)))
      ≤ Real.exp (-(Real.log s)^3/4096)) ∧
    (∀ n, 3 ≤ n → ∀ lo hi v : Site k n, (∀ i, (lo i).val < (hi i).val) → rectangle lo hi v →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) → value
      (modelProbability p (fun bits : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) bits t (physical ell v)))
      ≤ Real.exp (-(Real.log s)^3/4096)) := by
  obtain ⟨K,hK,low,dim⟩ := compact_parameter hp₀ hα
  obtain ⟨B,S,run⟩ := local_estimate K hK
  obtain ⟨D,logLarge⟩ := LogScale.diverges (B+2)
  refine ⟨B,S+D+1,?_⟩
  intro s k ell hs sz hk x lo hi p N test
  have kr : (0:ℝ)<K := by exact_mod_cast hK
  have dims := mul_le_mul_of_nonneg_right dim (Nat.cast_nonneg (α:=ℝ) s)
  have clear : (s:ℝ) ≤ K*k := by
    rw [mul_comm (K:ℝ)]
    apply (div_le_iff₀ kr).mp
    simpa [div_eq_inv_mul,mul_comm] using dims.trans hk
  have full : (k:ℝ) ≤ N*x+Real.sqrt (N*x*(1-x)*(Real.log s-B)) := by
    rcases test with first | simpler
    · exact first
    · have lg : (B:ℝ)+2 ≤ FineScale.L s := by exact_mod_cast logLarge s (by omega)
      have zpos : 0 ≤ Real.log s-B := by linarith [(log_bounds (n:=s) (by omega)).2]
      apply simpler_local_test (hp₀.le.trans lo) zpos
      simpa [sz,N] using simpler
  exact run s k ell (by omega) sz (by exact_mod_cast clear) p (compact_density _ hi hK (low.trans lo))
    (by simpa [p,N] using full)

/-- Proposition 4.5 with the exact positive-part ceiling, including equality
in the zero-height case and the same bound on every admissible torus. -/
theorem proposition_4_5 (p₀ : ℝ) (hp₀ : 0<p₀) :
    ∃ B Cs D : ℕ, 0<Cs ∧ ∀ d n : ℕ, D ≤ d → 3 ≤ n →
    ∀ x : ℝ, (lo : p₀ ≤ x) → (hi : x ≤ 1/2) →
    let p := density x (hp₀.le.trans lo) (by linarith)
    let A := ((1-2*x)*d-Real.sqrt (x*d*(Real.log d-B)))/(1-x)
    (tower (⌈A⌉₊+height d+2) ≤ n → ∀ g : GridKind, value (failure p g d n) ≤ Real.exp (-(d:ℝ))) ∧
    (A ≤ 0 → value (failure p .torus d n) ≤ Real.exp (-(d:ℝ)) ∧
      (Cs*d ≤ n → value (failure p .box d n) ≤ Real.exp (-(d:ℝ)))) := by
  obtain ⟨K,hK,low,_⟩ := compact_parameter hp₀ (by norm_num : (0:ℝ)<1)
  obtain ⟨B,Cs,D,hCs,run⟩ := sufficient_height K hK
  refine ⟨B,Cs,D,hCs,?_⟩
  intro d n hd hn x lo hi p A
  simpa only [p,value_density,A] using run d n hd hn p (compact_density _ hi hK (low.trans lo))

end Bootstrap.Paper
