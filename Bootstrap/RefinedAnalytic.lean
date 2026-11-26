import Bootstrap.RefinedCritical
import Bootstrap.LogLikelihood

/-! The refined threshold with independent reciprocal-integral and
square-root mesh sizes. The estimates hold simultaneously at every
precision, so the displayed center can be read in the real completion. -/
namespace Bootstrap.RefinedCritical
open FineInversion FineScale RealCritical ProductPolynomial

/-- Approximate sqrt(x) from below with absolute error less than 1/k. -/
def sqrtAt (x : Rat) (k : Nat) : Rat := rootRat (x*(k:Rat)*k)/k

theorem sqrtAt_spec (x : Rat) {k : Nat} (kx : 0<k) (xp : 0≤x) :
    0≤sqrtAt x k ∧ sqrtAt x k*sqrtAt x k≤x ∧ x<(sqrtAt x k+1/(k:Rat))*(sqrtAt x k+1/(k:Rat)) := by
  let s := sqrtAt x k
  let r := rootRat (x*(k:Rat)*k)
  have kp := Rat.natCast_pos.mpr kx
  have eq : s*(k:Rat)=r := Rat.div_mul_cancel (Rat.ne_of_gt kp)
  have inv := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt kp)
  have base := rootRat_bounds (x:=x*(k:Rat)*k) (Rat.mul_nonneg (Rat.mul_nonneg xp Rat.natCast_nonneg) Rat.natCast_nonneg)
  change 0≤r ∧ r*r≤x*(k:Rat)*k ∧ x*(k:Rat)*k<(r+1)*(r+1) at base
  have sp : 0≤s := by apply Rat.le_of_mul_le_mul_right (c:=(k:Rat)) _ kp; rw [Rat.zero_mul,eq]; exact base.1
  refine ⟨sp,?_,?_⟩
  · apply Rat.le_of_mul_le_mul_right (c:=(k:Rat)) _ kp
    apply Rat.le_of_mul_le_mul_right (c:=(k:Rat)) _ kp
    change s*s*(k:Rat)*k≤_
    rw [show s*s*(k:Rat)*k=(s*k)*(s*k) by grind,eq]
    exact base.2.1
  · apply Classical.byContradiction
    intro bad
    have ne := Rat.not_lt.mp bad
    have b₁ := Rat.mul_le_mul_of_nonneg_right ne (Rat.le_of_lt kp)
    have b₂ := Rat.mul_le_mul_of_nonneg_right b₁ (Rat.le_of_lt kp)
    have main : ((s+1/(k:Rat))*(s+1/(k:Rat)))*(k:Rat)*k=(r+1)*(r+1) := by
      have h : (s+1/(k:Rat))*(k:Rat)=r+1 := by rw [Rat.add_mul,eq,inv]
      rw [←h]; grind
    change ((s+1/(k:Rat))*(s+1/(k:Rat)))*(k:Rat)*k≤_ at b₂
    rw [main] at b₂
    exact Rat.not_lt.mpr b₂ base.2.2

/-- At mesh M the logarithm is the lower Riemann sum of 1/x from 1 to d.
The square root is evaluated separately, to precision 1/k. -/
def analyticCenter (d h M k : Nat) : Rat :=
  let q := criticalCurve d h
  q-sqrtAt (q*d*LogLikelihood.meshLog M d) k/(2*(d:Rat)-h)

private theorem sq_order {x y : Rat} (yp : 0≤y) (sq : x*x≤y*y) : x≤y := by
  apply Classical.byContradiction
  intro fail
  have gt := Rat.not_le.mp fail
  have a := Rat.mul_lt_mul_of_pos_right gt (show 0<x by grind)
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt gt) yp
  grind

private theorem root_change {Z X Y P r s : Rat} (zp : 0≤Z) (pp : 0≤P) (rp : 0≤r)
    (cap : Z≤P*P*X) (le : Y≤X+1) (low : Z*X≤(r+1)*(r+1)) (high : s*s≤Z*Y) :
    s≤r+1+P := by
  have a := Rat.mul_le_mul_of_nonneg_right cap zp
  have b := Rat.mul_le_mul_of_nonneg_left low (Rat.mul_nonneg pp pp)
  have bound : Z≤P*(r+1) := sq_order (Rat.mul_nonneg pp (by grind)) (by grind)
  have close := Rat.mul_le_mul_of_nonneg_left le zp
  have non := Rat.mul_nonneg pp (by grind : 0≤r+1)
  have pos := Rat.mul_nonneg pp pp
  apply sq_order (by grind)
  grind

private theorem sqrt_one {x : Rat} (xp : 0≤x) {k : Nat} (kp : 0<k) :
    0≤sqrtAt x k ∧ sqrtAt x k*sqrtAt x k≤x ∧ x≤(sqrtAt x k+1)*(sqrtAt x k+1) := by
  obtain ⟨a,b,c⟩ := sqrtAt_spec x kp xp
  have kr := Rat.natCast_pos.mpr kp
  have ko : 1≤(k:Rat) := by exact_mod_cast (show 1≤k by omega)
  have eq := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt kr)
  have iv : 1/(k:Rat)≤1 := by apply Rat.le_of_mul_le_mul_right (c:=(k:Rat)) _ kr; rw [Rat.one_mul,eq]; exact ko
  have ip : 0≤1/(k:Rat) := by apply Rat.le_of_mul_le_mul_right (c:=(k:Rat)) _ kr; rw [Rat.zero_mul,eq]; decide
  let s := sqrtAt x k
  have order : s+1/(k:Rat)≤s+1 := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right order (show 0≤s+1/(k:Rat) by change 0≤sqrtAt x k+_; grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left order (show 0≤s+1 by change 0≤sqrtAt x k+_; grind)
  exact ⟨a,b,Rat.le_trans (Rat.le_of_lt c) (Rat.le_trans h₁ h₂)⟩

/-- Uniform comparison of the integer logarithm square root and the
arbitrary-mesh logarithm square root at any infection density. -/
theorem root_proximity {d M k : Nat} {p : Rat} (hp : Unit p)
    (hd : 0<d) (hm : 0<M) (hk : 0<k) (hl : 2≤L d) (hu : 1≤unit d) :
    Close (5*(unit d:Rat)) (rootRat (p*d*(L d))) (sqrtAt (p*d*LogLikelihood.meshLog M d) k) := by
  let D : Rat := d
  let U : Rat := unit d
  let X : Rat := L d
  let Y := LogLikelihood.meshLog M d
  let Z := p*D
  let r := rootRat (Z*X)
  let s := sqrtAt (Z*Y) k
  have dp := Rat.natCast_pos.mpr hd
  have dx := (unit_window d (by omega) (by omega)).2
  have dc : D≤4*U*U*X := by
    dsimp only [D,U,X]
    exact_mod_cast (show d≤4*unit d*unit d*L d by simpa only [Nat.pow_two,Nat.mul_assoc] using dx)
  have x2 : 2≤X := by dsimp only [X]; exact_mod_cast hl
  have u1 : 1≤U := by dsimp only [U]; exact_mod_cast hu
  have approx := LogLikelihood.mesh_floor_bounds M d hm hd
  change X-1≤Y ∧ Y≤X+1 at approx
  have yp : 0≤Y := by grind
  have zp : 0≤Z := Rat.mul_nonneg hp.1 (Rat.le_of_lt dp)
  have zd : Z≤D := by have v := Rat.mul_le_mul_of_nonneg_right hp.2 (Rat.le_of_lt dp); simpa only [Rat.one_mul] using v
  have rt := rootRat_bounds (Rat.mul_nonneg zp (show 0≤X by grind))
  change 0≤r ∧ r*r≤Z*X ∧ Z*X<(r+1)*(r+1) at rt
  have st := sqrt_one (Rat.mul_nonneg zp yp) hk
  change 0≤s ∧ s*s≤Z*Y ∧ Z*Y≤(s+1)*(s+1) at st
  have uu := Rat.mul_nonneg (show 0≤U by grind) (show 0≤U by grind)
  have capX : Z≤(4*U)*(4*U)*X := by
    have h := Rat.mul_nonneg uu (show 0≤X by grind)
    grind
  have capY : Z≤(4*U)*(4*U)*Y := by
    have bound := Rat.mul_le_mul_of_nonneg_left (show X≤2*Y by grind) uu
    have yPos := Rat.mul_nonneg uu yp
    grind
  have p₀ : 0≤4*U := by grind
  have p₁ := root_change zp p₀ rt.1 capX approx.2 (Rat.le_of_lt rt.2.2) st.2.1
  have p₂ := root_change zp p₀ st.1 capY (by grind : X≤Y+1) st.2.2 rt.2.1
  change r≤s+5*U ∧ s≤r+5*U
  grind

theorem center_change {d h M k : Nat} (hd : 0<d) (hh : h≤d) (hm : 0<M) (hk : 0<k)
    (hl : 2≤L d) (hu : 1≤unit d) :
    Close (radius d h 5) (center d h) (analyticCenter d h M k) := by
  let D : Rat := d
  let H : Rat := h
  let w := 2*D-H
  let q := criticalCurve D H
  let U : Rat := unit d
  let X : Rat := L d
  let Y := LogLikelihood.meshLog M d
  let Z := q*D
  let r := rootRat (Z*X)
  let s := sqrtAt (Z*Y) k
  have dp : 0<D := Rat.natCast_pos.mpr hd
  have le : H≤D := by dsimp [H,D]; exact_mod_cast hh
  have wp : 0<w := by dsimp only [w]; grind
  have eq : q*w=D-H := Rat.div_mul_cancel (Rat.ne_of_gt wp)
  have qp : 0≤q := by apply Rat.le_of_mul_le_mul_right (c:=w) _ wp; rw [eq,Rat.zero_mul]; grind
  have q1 : q≤1 := by apply Rat.le_of_mul_le_mul_right (c:=w) _ wp; rw [eq,Rat.one_mul]; dsimp only [w]; grind
  have near := root_proximity (p:=q) ⟨qp,q1⟩ hd hm hk hl hu
  change r≤s+5*U ∧ s≤r+5*U at near
  have e₁ := Rat.div_mul_cancel (a:=r) (Rat.ne_of_gt wp)
  have e₂ := Rat.div_mul_cancel (a:=s) (Rat.ne_of_gt wp)
  have er := Rat.div_mul_cancel (a:=5*U) (Rat.ne_of_gt wp)
  change Close (5*U/w) (q-r/w) (q-s/w)
  unfold Close
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=w) _ wp <;> grind

private theorem within_shift (x : UnitReal) {a b u v : Rat} (old : RealCritical.Within x a u) (close : Close v a b) :
    RealCritical.Within x b (u+v) := by
  obtain ⟨name,ref,h⟩ := old
  refine ⟨name,ref,fun e ep => ?_⟩
  obtain ⟨N,cut⟩ := h e ep
  refine ⟨N,fun i hi => ?_⟩
  have a := cut i hi
  unfold Close at *; grind

/-- The refined critical estimate at every positive pair of mesh sizes
for the ordinary natural logarithm and nonnegative square root. -/
theorem analytic_uniform (R : Nat) (hR : 0<R) :
    ∃ C, ∀ s t : Nat, 0<t → t<s → ∃ D, ∀ d n, D≤d → (hd : 0<d) → (hn : 3≤n) →
      d≤R*(d-height n) → ∀ M k : Nat, 0<M → 0<k →
      RealCritical.Within (critical (torusAdj (d:=d) (n:=n)) hd (by omega))
        (analyticCenter d (height n) M k) (radius d (height n) C) ∧
      (s*d≤t*n → RealCritical.Within (critical (boxAdj (d:=d) (n:=n)) hd (by omega))
        (analyticCenter d (height n) M k) (radius d (height n) C)) := by
  obtain ⟨C,both⟩ := uniform R hR
  obtain ⟨E,logs⟩ := LogScale.diverges 2
  obtain ⟨G,us⟩ := unit_dominates 1 0
  refine ⟨C+5,fun s t ht slope => ?_⟩
  obtain ⟨S,done⟩ := both s t ht slope
  refine ⟨S+E+G,?_⟩
  intro d n large hd hn room M k hm hk
  have hh : height n≤d := by
    apply Classical.byContradiction; intro bad
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at room; omega
  have u := us d (by omega)
  have close := center_change hd hh hm hk (logs d (by omega)) (by simpa using u)
  have original := done d n (by omega) hd hn room
  have add : radius d (height n) C+radius d (height n) 5=radius d (height n) (C+5) := by
    unfold radius
    rw [Rat.natCast_add]
    simp only [Rat.div_def]; grind
  rw [←add]
  exact ⟨within_shift _ original.1 close,fun size => within_shift _ (original.2 size) close⟩

/-- The square of the stated error radius times d ln d is at most 2C²,
at every reciprocal-integral mesh. -/
theorem radius_bound {d h M C : Nat} (hd : 0<d) (hh : h≤d) (hm : 0<M)
    (hl : 1≤L d) (hu : 1≤unit d) :
    radius d h C*radius d h C*((d:Rat)*LogLikelihood.meshLog M d) ≤ 2*(C:Rat)*C := by
  let w := 2*(d:Rat)-h
  let U : Rat := unit d
  let l : Rat := L d
  let Y := LogLikelihood.meshLog M d
  let e := radius d h C
  have dp := Rat.natCast_pos.mpr hd
  have le : (h:Rat)≤(d:Rat) := by exact_mod_cast hh
  have wp : 0<w := by dsimp only [w]; grind
  have wbound : (d:Rat)≤w := by dsimp only [w]; grind
  have dsq₁ := Rat.mul_le_mul_of_nonneg_right wbound (Rat.le_of_lt dp)
  have dsq₂ := Rat.mul_le_mul_of_nonneg_left wbound (Rat.le_of_lt wp)
  have dsq : (d:Rat)*d≤w*w := Rat.le_trans dsq₁ dsq₂
  have bound := (unit_window d hl hu).1
  have h : U*U*l≤(d:Rat) := by dsimp only [U,l]; exact_mod_cast (show unit d*unit d*L d≤d by simpa only [Nat.pow_two] using bound)
  have l1 : 1≤l := by dsimp only [l]; exact_mod_cast hl
  have logCap := (LogLikelihood.mesh_floor_bounds M d hm hd).2
  change Y≤l+1 at logCap
  have uu := Rat.mul_nonneg (Rat.natCast_nonneg (a:=unit d)) (Rat.natCast_nonneg (a:=unit d))
  have y := Rat.mul_le_mul_of_nonneg_left (show Y≤2*l by grind) uu
  change U*U*Y≤U*U*(2*l) at y
  have m := Rat.mul_le_mul_of_nonneg_right (show U*U*Y≤2*d by grind) (Rat.le_of_lt dp)
  have cc := Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=C))
  have final := Rat.mul_le_mul_of_nonneg_left (show (U*U*Y)*(d:Rat)≤2*(w*w) by grind) cc
  have eq : e*w=(C:Rat)*U := Rat.div_mul_cancel (Rat.ne_of_gt wp)
  change e*e*((d:Rat)*Y)≤_
  apply Rat.le_of_mul_le_mul_right (c:=w*w) _ (Rat.mul_pos wp wp)
  rw [show e*e*((d:Rat)*Y)*(w*w)=(e*w)*(e*w)*((d:Rat)*Y) by grind,eq]
  grind

end Bootstrap.RefinedCritical
