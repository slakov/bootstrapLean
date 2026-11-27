import Paper.Scales
import Bootstrap.RealFine

/-! The local filling and sufficient-height estimates at their printed
real logarithmic cutoffs. The integer height is allowed to be zero. -/
namespace Bootstrap.Paper
open ProductPolynomial OneSidedReal RealFine FineScale Faces FineSchedule

theorem variance_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1/2) :
    x*(1-x) ≤ y*(1-y) := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-x-y by linarith)]

private theorem root_sub {a b J z : ℕ} (hab : 0 < b) :
    ceilQuot (a-FineInversion.root z) b ≤ J ↔ a-J*b ≤ FineInversion.root z := by
  rw [ceilQuot_le_iff hab]; omega

/-- 4.4: the condition uses the paper's variance, real density and natural logarithm. -/
theorem local_filling (K : ℕ) (hK : 0 < K) :
    ∃ B S : ℕ, ∀ s k ell, S ≤ s → s = k+ell → s ≤ K*k →
    ∀ p : UnitReal, Compact p K hK →
    let N : ℝ := 2*k+ell
    let x := value p
    k ≤ N*x + Real.sqrt (N*x*(1-x)*(Real.log s-B)) →
    let t := stages (L s)+1
    t ≤ height s+3 ∧ t ≤ ((L s).log2+1).log2+7 ∧
    (∀ n, 3 ≤ n → ∀ v : Site k n, AtMost
      (modelProbability p (fun bits : Node k n ell → Bool => ¬BaseEstimate.torusProcess bits t (physical ell v)))
      (1/((2^errorExponent s:ℕ):ℚ))) ∧
    (∀ n, 3 ≤ n → ∀ lo hi v : Site k n, (∀ i, (lo i).val < (hi i).val) → rectangle lo hi v →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) → AtMost
      (modelProbability p (fun bits : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) bits t (physical ell v)))
      (1/((2^errorExponent s:ℕ):ℚ))) := by
  obtain ⟨S, ready⟩ := RealFine.local_filling K hK
  obtain ⟨D, large⟩ := LogScale.diverges (FineLocal.margin K+3)
  refine ⟨FineLocal.margin K+1, S+D+1, ?_⟩
  intro s k ell hs size dim p compact N x test
  apply ready s k ell (by omega) size dim p compact
  intro a b ha ab _ side
  let m : ℝ := a+b
  let q : ℝ := a/m
  have mp : 0 < m := by dsimp [m]; positivity
  have ea : q*m = a := div_mul_cancel₀ _ mp.ne'
  have eb : (1-q)*m = b := by dsimp [m] at ea ⊢; linarith
  have pq : x ≤ q := (value_mono side).trans_eq (value_anchor ..)
  have qh : q ≤ 1/2 := by
    apply (div_le_iff₀ mp).2
    have ab' : (a:ℝ) ≤ b := by exact_mod_cast ab
    dsimp [m]; linarith
  have x0 := (value_unit p).1
  have var := variance_mono pq qh
  have nl : 0 ≤ N := by dsimp [N]; positivity
  have lbig : FineLocal.margin K+3 ≤ L s := large s (by omega)
  have lb := log_bounds (n:=s) (by omega)
  let z := Real.log s - ((FineLocal.margin K+1 : ℕ):ℝ)
  have z0 : 0 ≤ z := by
    dsimp [z]; push_cast
    have lg : (FineLocal.margin K:ℝ)+3 ≤ L s := by exact_mod_cast lbig
    linarith
  let t0 := L s - FineLocal.margin K
  have tz : z ≤ (t0:ℝ) := by dsimp [t0,z]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have v0 : 0 ≤ x*(1-x) := mul_nonneg x0 (by linarith [value_half compact])
  have vq : 0 ≤ q*(1-q) := v0.trans var
  have comp := mul_le_mul var tz z0 vq
  have bounds := mul_le_mul_of_nonneg_left comp nl
  have hsq := Real.sq_sqrt (show 0 ≤ N*x*(1-x)*z by nlinarith [mul_nonneg (mul_nonneg nl v0) z0])
  have nx := mul_le_mul_of_nonneg_left pq nl
  by_cases neg : (a+b)*k ≤ a*(2*k+ell)
  · simp [Nat.sub_eq_zero_of_le neg]
  have gap : 0 ≤ (k:ℝ)-N*q := by
    apply nonneg_of_mul_nonneg_left (b:=m) _ mp
    have ng : (a:ℝ)*(2*k+ell) ≤ (a+b)*k := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge neg)
    dsimp only [N,m] at *; nlinarith only [ng, congrArg (fun y : ℝ => (2*k+ell)*y) ea]
  have small : (k:ℝ)-N*q ≤ Real.sqrt (N*x*(1-x)*z) := by linarith
  have squared := sq_le_sq' (by linarith [Real.sqrt_nonneg (N*x*(1-x)*z)]) small
  have scaled := mul_le_mul_of_nonneg_right (show ((k:ℝ)-N*q)^2 ≤ N*(q*(1-q)*t0) by nlinarith only [squared,hsq,bounds]) (sq_nonneg m)
  have result : (((a:ℝ)+b)*k-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*t0 := by
    calc
      _ = (((k:ℝ)-N*q)*m)^2 := by dsimp [N]; rw [sub_mul]; rw [mul_assoc,ea]; dsimp [m]; ring
      _ ≤ (N*(q*(1-q)*t0))*m^2 := by simpa only [mul_pow] using scaled
      _ = _ := by rw [show N*(q*(1-q)*t0)*m^2=(q*m)*((1-q)*m)*N*t0 by ring,ea,eb]
  exact_mod_cast (show (((a+b)*k-a*(2*k+ell) : ℕ):ℝ)^2 ≤ a*b*(2*(k:ℝ)+ell)*t0 by
    rw [Nat.cast_sub (by omega)]; push_cast; exact result)

/-- The unrounded test holds at height j exactly when the formal ceiling
is at most j, after adjusting the absolute logarithmic offset. -/
private theorem depth_le {d j a b B : ℕ} (ha : 0<a) (ab : a≤b) (hd : 0<d)
    (large : B+3 ≤ L d) {x : ℝ} (x0 : 0 ≤ x) (upper : x ≤ (a:ℝ)/(a+b))
    (budget : (1-2*x)*d-(1-x)*j ≤ Real.sqrt (x*d*(Real.log d-(B+2)))) :
    CreditScale.depth a b d B ≤ j := by
  have hb : 0<b := by omega
  apply (root_sub hb).2
  apply FineInversion.root_le_iff.mpr
  by_cases z : (b-a)*d ≤ j*b
  · simp [Nat.sub_eq_zero_of_le z]
  let m : ℝ := a+b
  let q : ℝ := a/m
  have mp : 0 < m := by dsimp [m]; positivity
  have ea : q*m = a := div_mul_cancel₀ _ mp.ne'
  have eb : (1-q)*m = b := by dsimp [m] at ea ⊢; linarith
  have ab' : (a:ℝ) ≤ b := by exact_mod_cast ab
  have gap : j ≤ d := by
    by_contra! h
    have := Nat.mul_le_mul_left b h.le
    have := Nat.mul_le_mul_right d (Nat.sub_le b a)
    rw [Nat.mul_comm j b] at z; omega
  let w := Real.log d-((B:ℝ)+2)
  let t := L d-(B+1)
  have logB := log_bounds hd
  have large' : (B:ℝ)+3 ≤ L d := by exact_mod_cast large
  have w0 : 0 ≤ w := by dsimp [w]; linarith
  have wt : w ≤ (t:ℝ) := by dsimp [w,t]; rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have gd : (j:ℝ) ≤ d := by exact_mod_cast gap
  have q0 : 0 ≤ q := x0.trans upper
  let D := (1-2*q)*d-(1-q)*j
  have easier : D ≤ (1-2*x)*d-(1-x)*j := by
    dsimp [D]; nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show (0:ℝ) ≤ 2*d-j by linarith)]
  have eD : D*m = ((b:ℝ)-a)*d-j*b := by
    dsimp [D]; rw [sub_mul, mul_right_comm _ (d:ℝ), mul_right_comm _ (j:ℝ), eb]
    have id : (1-2*q)*m = (b:ℝ)-a := by linarith only [ea,eb, show m=(a:ℝ)+b from rfl]
    rw [id]; ring
  have nonneg : 0 ≤ D := by
    apply nonneg_of_mul_nonneg_left (b:=m) _ mp
    rw [eD]
    have raw := Nat.le_of_lt (Nat.lt_of_not_ge z)
    have rr : (j:ℝ)*b ≤ ((b-a:ℕ):ℝ)*d := by exact_mod_cast raw
    rw [Nat.cast_sub ab] at rr; linarith
  have sq := sq_le_sq' (by linarith [Real.sqrt_nonneg (x*d*w)]) (easier.trans budget)
  have exactSq := Real.sq_sqrt (show 0 ≤ x*d*w by positivity)
  have step := mul_le_mul_of_nonneg_right (mul_le_mul upper wt w0 q0) (Nat.cast_nonneg (α:=ℝ) d)
  have bound : D^2 ≤ q*d*t := by nlinarith only [sq,exactSq,step]
  have sized := mul_le_mul_of_nonneg_right bound (sq_nonneg m)
  rw [← mul_pow, eD] at sized
  have eq : q*d*t*m^2 = (a:ℝ)*m*d*t := by rw [show q*d*t*m^2=(q*m)*m*d*t by ring,ea]
  rw [eq] at sized
  exact_mod_cast (show ((((b-a)*d-j*b:ℕ):ℝ))^2 ≤ (a:ℝ)*(a+b)*d*t by
    rw [Nat.cast_sub (by omega)]; push_cast [Nat.cast_sub ab]; exact sized)

/-- Proposition 4.5. The natural ceiling already truncates negative heights to zero. -/
theorem sufficient_height (K : ℕ) (hK : 0 < K) :
    ∃ B Cs D : ℕ, 0 < Cs ∧ ∀ d n, D ≤ d → 3 ≤ n →
    ∀ p : UnitReal, Compact p K hK →
    let x := value p
    let A := ((1-2*x)*d-Real.sqrt (x*d*(Real.log d-B)))/(1-x)
    (tower (⌈A⌉₊+height d+2) ≤ n →
      ∀ g : GridKind, value (RealFine.failure p g d n) ≤ Real.exp (-(d:ℝ))) ∧
    (A ≤ 0 → value (RealFine.failure p .torus d n) ≤ Real.exp (-(d:ℝ)) ∧
      (Cs*d ≤ n → value (RealFine.failure p .box d n) ≤ Real.exp (-(d:ℝ)))) := by
  obtain ⟨B,Cs,D,cpos,ready⟩ := RealFine.upper K hK
  obtain ⟨D₁,logs⟩ := LogScale.diverges (B+3)
  refine ⟨B+2,Cs,D+D₁+1,cpos,?_⟩
  intro d n hd hn p compact x A
  have pos : 0 < 1-x := by have := value_half compact; dsimp [x]; linarith
  have cmp (j : ℕ) (hj : A ≤ (j:ℝ)) :
      Cut true K p (fun a b => CreditScale.depth a b d B ≤ j) := by
    intro a b ha ab _ side
    apply depth_le ha ab (by omega) (logs d (by omega)) (value_unit p).1
      ((value_mono side).trans_eq (value_anchor ..))
    dsimp only [A] at hj
    have hh := (div_le_iff₀ pos).mp hj
    push_cast at hh
    linarith
  have convert {P : UnitReal} (h : AtMost P (1/((4^d:ℕ):ℚ))) : value P ≤ Real.exp (-(d:ℝ)) := by
    apply (value_atMost h).trans
    push_cast
    rw [one_div, Real.exp_neg, ← Real.exp_one_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _)
  have applyTests := ready d n (by omega) hn p compact
  constructor
  · intro side g
    apply convert (applyTests.1 ?_ g)
    intro a b ha ab cap above
    exact (tower_mono (by have := cmp _ (Nat.le_ceil A) a b ha ab cap above; omega)).trans side
  · intro z
    have zero : Cut true K p (fun a b => CreditScale.depth a b d B = 0) := by
      intro a b ha ab cap above
      exact Nat.eq_zero_of_le_zero (cmp 0 (by simpa using z) a b ha ab cap above)
    exact ⟨convert (applyTests.2 zero).1,fun h => convert ((applyTests.2 zero).2 h)⟩

end Bootstrap.Paper
