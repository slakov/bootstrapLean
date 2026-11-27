import Paper.Upper
import Bootstrap.RealFineLate

namespace Bootstrap.Paper
open ProductPolynomial OneSidedReal FineScale Real Bernoulli

/-- The manuscript's signed deficit at a real seed density, with an
absolute coefficient for the next-order slack. -/
def LowerTest (d H : ℕ) (p : ℝ) : Prop :=
  let N : ℝ := 2*d-H
  (d:ℝ)-H-N*p ≥ √(N*p*(1-p)*Real.log d) + 10001*√((d:ℝ)/Real.log d)

/-- Absorb a unit change of logarithm in the next-order window. -/
private theorem variance_shift {v d l L : ℝ} (v0 : 0 ≤ v) (vd : v ≤ d) (lp : 0 < l)
    (L0 : 0 ≤ L) (hl : L ≤ l+1) :
    √(v*L) ≤ √(v*l)+√(d/l) := by
  have posD : 0 ≤ d := v0.trans vd
  have cross : √(v*l)*√(d/l) = √(v*d) := by
    rw [← Real.sqrt_mul (by positivity), show v*l*(d/l)=v*d by field_simp]
  have vBound : v ≤ √(v*d) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [mul_nonneg v0 (sub_nonneg.mpr vd)]
  have sq₁ := Real.sq_sqrt (mul_nonneg v0 L0)
  have sq₂ := Real.sq_sqrt (mul_nonneg v0 lp.le)
  have sq₃ := Real.sq_sqrt (div_nonneg posD lp.le)
  have bound := mul_le_mul_of_nonneg_left hl v0
  have order : (√(v*L))^2 ≤ (√(v*l)+√(d/l))^2 := by
    nlinarith [Real.sqrt_nonneg (d/l), sq_nonneg (√(d/l))]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp order

theorem lower_cut_with_extra {d H K : ℕ} (extra : ℕ) {p : UnitReal} (hd : 0<d) (hH : H ≤ d)
    {hK : 0<K} (compact : Compact p K hK) (logLarge : 1 ≤ Real.log d)
    (scale : (FineLower.shiftScale d:ℝ) ≤ 2*√((d:ℝ)/Real.log d)) (test :
      let N : ℝ := 2*d-H
      let x := value p
      (d:ℝ)-H-N*x ≥ √(N*x*(1-x)*Real.log d)+10001*√((d:ℝ)/Real.log d)+extra) :
    Cut false K p (fun a b => a*(2*d-H)+FineInversion.root ((2*d-H)*a*b*L d)
      +5000*(a+b)*FineLower.shiftScale d+extra*(a+b) ≤ (a+b)*(d-H)) := by
  intro a b ha ab _ side
  let m : ℝ := a+b
  let q : ℝ := a/m
  let x := value p
  let N : ℝ := 2*d-H
  let V := N*x*(1-x)
  have mp : 0 < m := by dsimp [m]; positivity
  have qa : q*m = a := div_mul_cancel₀ _ mp.ne'
  have qb : (1-q)*m = b := by dsimp [m] at qa ⊢; linarith
  have qx : q ≤ x := (value_anchor a b (by omega)).symm.trans_le (value_mono (p:=rat a b (by omega)) (q:=p) side)
  have x0 := (value_unit p).1
  have xh := value_half compact
  have n0 : 0 ≤ N := by
    dsimp [N]
    have z : (H:ℝ) ≤ d := by exact_mod_cast hH
    linarith
  have v0 : 0 ≤ V := by dsimp [V,x]; exact mul_nonneg (mul_nonneg n0 x0) (by linarith)
  have vd : V ≤ d := by
    have maxV : x*(1-x) ≤ 1/2 := by nlinarith only [show x ≤ 1/2 from xh,sq_nonneg x]
    have bound := mul_le_mul_of_nonneg_left maxV n0
    dsimp [V,N] at *; nlinarith only [bound,Nat.cast_nonneg (α:=ℝ) H]
  have rootShift := variance_shift v0 vd (by linarith) (Nat.cast_nonneg (L d)) (log_bounds hd).2
  let r := FineInversion.root ((2*d-H)*a*b*L d)
  have rt := (FineInversion.root_spec ((2*d-H)*a*b*L d)).1
  have r2 : (r:ℝ)^2 ≤ N*a*b*L d := by
    have e : ((2*d-H:ℕ):ℝ) = N := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [← e]; exact_mod_cast rt
  have prodLe := mul_le_mul_of_nonneg_left (variance_mono qx xh) n0
  have lCap := mul_le_mul_of_nonneg_right prodLe (Nat.cast_nonneg (α:=ℝ) (L d))
  have scaleCap := mul_le_mul_of_nonneg_right lCap (sq_nonneg m)
  have scaled : N*a*b*L d ≤ (V*(L d:ℝ))*m^2 := by
    calc N*a*b*L d = (N*(q*(1-q))*(L d:ℝ))*m^2 := by
           conv_lhs => rw [← qa, ← qb]
           ring
         _ ≤ _ := by dsimp only [V]; convert scaleCap using 1; ring
  have rsqrt := Real.sq_sqrt (mul_nonneg v0 (Nat.cast_nonneg (L d)))
  have rle : (r:ℝ) ≤ √(V*L d)*m := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,rsqrt]; exact r2.trans scaled
  have nx := mul_le_mul_of_nonneg_left qx n0
  change (d:ℝ)-H-N*x ≥ √(V*Real.log d)+10001*√((d:ℝ)/Real.log d)+extra at test
  have all : N*q+√(V*L d)+5000*(FineLower.shiftScale d:ℝ)+extra ≤ d-H := by linarith
  have raw := mul_le_mul_of_nonneg_right all mp.le
  have aN : N*q*m = N*a := by rw [mul_assoc,qa]
  have answer : (a:ℝ)*N+r+5000*m*FineLower.shiftScale d+extra*m ≤ m*(d-H) := by nlinarith only [raw,rle,aN]
  have ncast : ((2*d-H:ℕ):ℝ) = N := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hcast : ((d-H:ℕ):ℝ) = d-(H:ℝ) := Nat.cast_sub hH
  dsimp only [m] at answer
  rw [← ncast,← hcast] at answer
  exact_mod_cast answer

private theorem lower_cut {d H K : ℕ} {p : UnitReal} (hd : 0<d) (hH : H ≤ d)
    {hK : 0<K} (compact : Compact p K hK) (logLarge : 1 ≤ Real.log d)
    (scale : (FineLower.shiftScale d:ℝ) ≤ 2*√((d:ℝ)/Real.log d)) (test : LowerTest d H (value p)) :
    Cut false K p (fun a b => a*(2*d-H)+FineInversion.root ((2*d-H)*a*b*L d)
      +5000*(a+b)*FineLower.shiftScale d ≤ (a+b)*(d-H)) := by
  simpa only [Nat.zero_mul,Nat.add_zero] using lower_cut_with_extra 0 hd hH compact logLarge scale
    (by simpa [LowerTest] using test)

/-- The same analytic hypothesis supplies the window in all three
fixed-density local conclusions of Proposition 4.3. -/
theorem local_window (K A : ℕ) (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (n : ℕ → ℕ) (test : ∃ D, ∀ d ≥ D, ∃ H ≤ d, n d ≤ iterTower H (d^A) ∧ LowerTest d H (value p)) :
    RealFineLate.Window K A p n := by
  obtain ⟨D, hD⟩ := test
  obtain ⟨S, hs⟩ := shift_bounds
  refine ⟨D+S+1, ?_⟩
  intro d hd a b ha ab cap side
  obtain ⟨H,hH,sz,condition⟩ := hD d (by omega)
  have sc := hs d (by omega)
  exact ⟨H,hH,sz,lower_cut (by omega) hH compact sc.1 sc.2.1 condition a b ha ab cap side⟩

/-- Proposition 4.3 on either graph. The fifth power of the square root
is the exponent (d/log d)^(5/2). All numerical constants are absolute. -/
theorem lower_estimate (K A : ℕ) (hK : 0<K) :
    ∃ D : ℕ, ∀ d n H, D ≤ d → (hn : 3 ≤ n) → H ≤ d → n ≤ iterTower H (d^A) →
    ∀ p : UnitReal, Compact p K hK → LowerTest d H (value p) →
    ∀ g : GridKind, let sites' := sites n d
    value (probability p sites'.length (fillEvent (g.adj d n))) ≤
      Real.exp (-(√((d:ℝ)/Real.log d)^5/131072)) ∧
    value (expectation p (n^d) (Nat.pow_pos (by omega)) sites'.length
      (eventCount (newlyInfected (g.adj d n)) sites')
      (RealDensity.density_bounded (g.adj d n))) ≤ 12/√((d:ℝ)*Real.log d) := by
  obtain ⟨D, ready⟩ := RealFine.lower K A hK
  obtain ⟨E,win⟩ := shift_bounds
  obtain ⟨F,bud⟩ := FineLower.shift_budgets 1
  refine ⟨D+E+F+1,?_⟩
  intro d n H hd hn hH size p compact test g sites'
  have hpos : 0 < d := by omega
  have sc := win d (by omega)
  have result := ready d n H (by omega) hn hH size p compact (lower_cut hpos hH compact sc.1 sc.2.1 test) g
  let s := FineLower.shiftScale d
  let w := √((d:ℝ)/Real.log d)
  have s2 : 2 ≤ s := (bud d (by omega)).2.1
  have big : 32 ≤ s^5 := by simpa using Nat.pow_le_pow_left s2 5
  have floorBd : s^5 ≤ 64*(s^5/32) := by omega
  have pr : w^5 ≤ (4*(s:ℝ))^5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) sc.2.2 _
  constructor
  · apply dyadic_exp result.1
    have fr : (s:ℝ)^5 ≤ 64*((s^5/32:ℕ):ℝ) := by exact_mod_cast floorBd
    change w^5/131072 ≤ _
    nlinarith only [pr,fr]
  · apply (value_atMost result.2.2).trans
    push_cast
    have dp : (0:ℝ) < d := by exact_mod_cast hpos
    have lp : 0 < Real.log d := by linarith [sc.1]
    have pair : w*√((d:ℝ)*Real.log d) = d := by
      dsimp [w]; rw [← Real.sqrt_mul (by positivity), show (d:ℝ)/Real.log d*(d*Real.log d)=d^2 by field_simp,Real.sqrt_sq dp.le]
    rw [div_le_div_iff₀ dp (Real.sqrt_pos.2 (mul_pos dp lp))]
    have bound := mul_le_mul_of_nonneg_right sc.2.1 (Real.sqrt_nonneg ((d:ℝ)*Real.log d))
    change (s:ℝ)*_ ≤ 2*w*_ at bound
    nlinarith only [bound,pair]

end Bootstrap.Paper
