import Bootstrap.BalanceLower
import Bootstrap.FineUpper
import Bootstrap.RealCritical

/-! Inversion of the finite lower and upper filling tests at a variable
density. All error constants are independent of the denominators used for
the trial densities and of the side of the graph. -/
namespace Bootstrap.RefinedCritical
open FineInversion FineScale RealCritical ProductPolynomial

def center (d h : Nat) : Rat :=
  let q := criticalCurve d h
  q-rootRat (q*d*(L d))/(2*(d:Rat)-h)

def radius (d h C : Nat) : Rat := (C:Rat)*unit d/(2*(d:Rat)-h)

private theorem square_order {x y : Rat} (ypos : 0≤y) (sq : x*x≤y*y) : x≤y := by
  by_cases le : x≤y
  · exact le
  · have gt := Rat.not_le.mp le
    have h₁ := Rat.mul_lt_mul_of_pos_right gt (show 0<x by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt gt) ypos
    grind

theorem rootRat_mono {x y : Rat} (le : x≤y) : rootRat x≤rootRat y := by
  have floorle := Int.toNat_le_toNat (Rat.floor_monotone le)
  have roots : root x.floor.toNat≤root y.floor.toNat :=
    root_le_iff.mpr (Nat.le_trans (root_spec _).1 floorle)
  unfold rootRat
  exact_mod_cast roots

/-- Clearing an arbitrary integer denominator commutes with rounding the
square root to within one unit of the normalized root. -/
theorem normalized_correction (a b d l : Nat) (mass : 0<a+b) :
    let m : Rat := ((a+b:Nat):Rat)
    let p := (a:Rat)/m
    rootRat (p*d*l)-1 ≤ (correction a b d l:Rat)/m ∧
      (correction a b d l:Rat)/m ≤ rootRat (p*d*l)+1 := by
  let m : Rat := ((a+b:Nat):Rat)
  let p := (a:Rat)/m
  let x := p*d*l
  let s : Rat := (correction a b d l:Rat)
  let t := rootRat x
  have mp : 0<m := Rat.natCast_pos.mpr mass
  have mo : 1≤m := by dsimp only [m]; exact_mod_cast (show 1≤a+b by omega)
  have peq : p*m=(a:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have xp : 0≤x := by
    have hp := (rat_unit a b mass).1
    exact Rat.mul_nonneg (Rat.mul_nonneg hp Rat.natCast_nonneg) Rat.natCast_nonneg
  have he := rootRat_bounds xp
  change 0≤t ∧ t*t≤x ∧ x<(t+1)*(t+1) at he
  have lo : s*s ≤ (a:Rat)*m*d*l := by
    dsimp only [s,m]
    exact_mod_cast (show correction a b d l*correction a b d l≤a*(a+b)*d*l by
      simpa only [Nat.pow_two] using (root_spec (a*(a+b)*d*l)).1)
  have hi : (a:Rat)*m*d*l < (s+1)*(s+1) := by
    dsimp only [s,m]
    exact_mod_cast (show a*(a+b)*d*l<(correction a b d l+1)*(correction a b d l+1) by
      simpa only [Nat.pow_two] using (root_spec (a*(a+b)*d*l)).2)
  have eq : x*(m*m)=(a:Rat)*m*d*l := by dsimp only [x]; rw [←peq]; grind
  have lc := Rat.mul_le_mul_of_nonneg_right he.2.1 (Rat.mul_nonneg (Rat.le_of_lt mp) (Rat.le_of_lt mp))
  have hc := Rat.mul_lt_mul_of_pos_right he.2.2 (Rat.mul_pos mp mp)
  have sp : 0≤s := Rat.natCast_nonneg
  have a₁ : t*m≤s+1 := square_order (by grind) (by grind)
  have a₂ : s≤(t+1)*m := square_order (Rat.mul_nonneg (by grind) (Rat.le_of_lt mp)) (by grind)
  change t-1≤s/m ∧ s/m≤t+1
  have div := Rat.div_mul_cancel (a:=s) (Rat.ne_of_gt mp)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=m) _ mp <;> grind

/-- The integer hypotheses in the two global estimates are exactly the
normalized balance comparisons, up to one unit of root rounding. -/
theorem integer_tests {d h a b c : Nat} (mass : 0<a+b) (ab : a≤b) :
    let p := (a:Rat)/((a+b:Nat):Rat)
    let f := deficit d h p-rootRat (p*d*(L d))
    (((c:Rat)*unit d+1≤f) →
      b*h+correction a b d (L d)+c*(a+b)*unit d≤(b-a)*d) ∧
    ((f≤ -((c:Rat)*unit d)-1) →
      (b-a)*d+c*(a+b)*unit d ≤ b*h+correction a b d (L d)) := by
  let m : Rat := ((a+b:Nat):Rat)
  let p := (a:Rat)/m
  let r : Rat := (correction a b d (L d):Rat)
  let t := rootRat (p*d*(L d))
  have mp : 0<m := Rat.natCast_pos.mpr mass
  have em : m=(a:Rat)+(b:Rat) := by exact_mod_cast rfl
  have peq : p*m=(a:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have re := Rat.div_mul_cancel (a:=r) (Rat.ne_of_gt mp)
  have norm := normalized_correction a b d (L d) mass
  change t-1≤r/m ∧ r/m≤t+1 at norm
  have lb := Rat.mul_le_mul_of_nonneg_right norm.1 (Rat.le_of_lt mp)
  have ub := Rat.mul_le_mul_of_nonneg_right norm.2 (Rat.le_of_lt mp)
  have eq : deficit d h p*m = ((b:Rat)-a)*d-(b:Rat)*h := by unfold deficit; grind
  have ba : ((b-a:Nat):Rat)=(b:Rat)-a := by
    have e : ((b-a:Nat):Rat)+(a:Rat)=(b:Rat) := by exact_mod_cast Nat.sub_add_cancel ab
    grind
  rw [←ba] at eq
  have E : (c:Rat)*unit d*m=(c:Rat)*m*unit d := by grind
  have sub (x y z : Rat) : (x-y)*z=x*z-y*z := by grind
  constructor
  · intro f
    change (c:Rat)*unit d+1≤deficit d h p-t at f
    have scaled := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt mp)
    rw [sub,eq] at scaled
    rw [re,Rat.add_mul,Rat.one_mul] at ub
    rw [Rat.add_mul,Rat.one_mul,E] at scaled
    have combine {P Q X Y Z F : Rat} (h : X+P≤Y-Q-Z) (g : F≤Z+P) : Q+F+X≤Y := by grind
    have lr : (b:Rat)*h+r+(c:Rat)*m*unit d≤((b-a:Nat):Rat)*d := combine scaled ub
    dsimp only [m,r] at lr
    exact_mod_cast lr
  · intro f
    change deficit d h p-t ≤ -((c:Rat)*unit d)-1 at f
    have scaled := Rat.mul_le_mul_of_nonneg_right f (Rat.le_of_lt mp)
    rw [sub,eq] at scaled
    rw [re,sub,Rat.one_mul] at lb
    have rewriteNeg : (-((c:Rat)*unit d)-1)*m = -((c:Rat)*m*unit d)-m := by grind
    rw [rewriteNeg] at scaled
    have combine {P Q X Y Z F : Rat} (h : Y-Q-Z≤ -X-P) (g : Z-P≤F) : Y+X≤Q+F := by grind
    have lr : ((b-a:Nat):Rat)*d+(c:Rat)*m*unit d≤(b:Rat)*h+r := combine scaled lb
    dsimp only [m,r] at lr
    exact_mod_cast lr

/-- A subcritical and a supercritical rational test bracket the real
critical density of the finite graph. -/
theorem cut_within {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n)
    {z e : Rat} (lu : Unit (z-e)) (hu : Unit (z+e))
    (low : ¬HalfFills adj (ofRat (z-e) lu)) (high : HalfFills adj (ofRat (z+e) hu)) :
    RealCritical.Within (critical adj hd hn) z e := by
  let I : Dyadic.Intervals := ⟨lowerDyadicIndex adj,fun j => (dyadic_bracket adj hd hn j).1,dyadic_nested adj⟩
  let x := Dyadic.endpointName I false
  have l : Le (ofRat (z-e) lu) (critical adj hd hn) :=
    (le_total _ _).resolve_right (fun bad => low ((critical_le_iff adj hd hn _).mp bad))
  have u : Le (critical adj hd hn) (ofRat (z+e) hu) := (critical_le_iff adj hd hn _).mpr high
  change NameLE (constant (z-e) lu) x at l
  change NameLE x (constant (z+e) hu) at u
  refine ⟨x,rfl,fun h hp => ?_⟩
  obtain ⟨A,left⟩ := l h hp
  obtain ⟨B,right⟩ := u h hp
  refine ⟨A+B,fun i hi => ?_⟩
  have a := left i (by omega); have b := right i (by omega)
  change z-e≤x.val i+h at a
  change x.val i≤z+e+h at b
  unfold Close; grind


private theorem trial_room {D H R V C U : Rat}
    (dp : 0<D) (hp : 0≤H) (room : D≤R*(D-H)) (hh : H≤D)
    (rp : 1≤R) (cp : 0≤C) (_u1 : 1≤U) (bigU : 12*R≤U)
    (bigL : 2*R*(C+1)≤V) (lo : U*U*V≤D) (hi : D≤4*U*U*V) :
    let w := 2*D-H
    let q := criticalCurve D H
    let t := rootRat (q*D*V)
    let z := q-t/w
    let e := C*U/w
    1≤(4*R)*(z-e) ∧ z+e≤1/2 ∧ 0≤e := by
  let w := 2*D-H
  let q := criticalCurve D H
  let t := rootRat (q*D*V)
  have wp : 0<w := by dsimp [w]; grind
  have rwpos : 0<R := by grind
  have up : 0≤U := by grind
  have c1 : 0≤C+1 := by grind
  have rv := Rat.mul_le_mul_of_nonneg_right rp c1
  have vp : 0≤V := by grind
  have cv : C≤V := by grind
  have eq : q*w=D-H := Rat.div_mul_cancel (Rat.ne_of_gt wp)
  have qlo : 1≤2*R*q := by
    apply Rat.le_of_mul_le_mul_right (c:=w) _ wp
    have eq' : 2*R*q*w=2*R*(D-H) := by rw [←eq,Rat.mul_assoc (2*R)]
    rw [eq',Rat.one_mul]; dsimp [w]; grind
  have qp : 0≤q := by apply Rat.le_of_mul_le_mul_right (c:=w) _ wp; rw [eq,Rat.zero_mul]; grind
  have qhi : q≤1/2 := by
    apply Rat.le_of_mul_le_mul_right (c:=w) _ wp
    rw [eq]; apply Rat.le_of_mul_le_mul_right (c:=2) _ (by decide)
    have e : (1/2:Rat)*w*2=w := by rw [Rat.mul_comm (1/2:Rat) w,Rat.mul_assoc,Rat.div_mul_cancel (by decide),Rat.mul_one]
    rw [e]; dsimp only [w]; grind
  have vpD := Rat.mul_nonneg (Rat.le_of_lt dp) vp
  have ss := rootRat_bounds (x:=q*D*V) (Rat.mul_nonneg (Rat.mul_nonneg qp (Rat.le_of_lt dp)) vp)
  change 0≤t ∧ t*t≤q*D*V ∧ q*D*V<(t+1)*(t+1) at ss
  have tcap : t≤2*U*V := by
    have a := Rat.mul_le_mul_of_nonneg_right (show q≤1 by grind) vpD
    have b := Rat.mul_le_mul_of_nonneg_right hi vp
    apply square_order (Rat.mul_nonneg (by grind) vp)
    grind
  have cover : (4*R)*(t+C*U)≤D := by
    have a := Rat.mul_le_mul_of_nonneg_right cv up
    have b := Rat.mul_le_mul_of_nonneg_left (show t+C*U≤3*U*V by grind) (show 0≤4*R by grind)
    have c := Rat.mul_le_mul_of_nonneg_right bigU (Rat.mul_nonneg up vp)
    grind
  have paid : C*U≤t := by
    have b := Rat.mul_le_mul_of_nonneg_right qlo (show 0≤V by grind)
    have b' := Rat.mul_le_mul_of_nonneg_left bigL qp
    have c := Rat.mul_le_mul_of_nonneg_right qlo c1
    have qv : C+1≤q*V := by grind
    have vbig : C+1≤V := by grind
    have qpos := Rat.mul_nonneg qp vp
    have a := Rat.mul_le_mul_of_nonneg_right lo qpos
    have b₁ := Rat.mul_le_mul_of_nonneg_right qv vp
    have b₂ := Rat.mul_le_mul_of_nonneg_left vbig c1
    have b₃ := Rat.mul_le_mul_of_nonneg_left (show (C+1)*(C+1)≤q*V*V by grind) (Rat.mul_nonneg up up)
    have cU : (C+1)*U≤t+1 := square_order (by grind) (by grind)
    grind
  have te := Rat.div_mul_cancel (a:=t) (Rat.ne_of_gt wp)
  have ce := Rat.div_mul_cancel (a:=C*U) (Rat.ne_of_gt wp)
  have sube : 0≤C*U/w := by apply Rat.le_of_mul_le_mul_right (c:=w) _ wp; rw [Rat.zero_mul,ce]; exact Rat.mul_nonneg cp up
  refine ⟨?_,?_,sube⟩
  · apply Rat.le_of_mul_le_mul_right (c:=w) _ wp
    have r := Rat.mul_le_mul_of_nonneg_right qlo (Rat.le_of_lt wp)
    change 1*w≤4*R*(q-t/w-C*U/w)*w
    have ext : 4*R*(q-t/w-C*U/w)*w=2*(2*R*q*w)-(4*R)*(t+C*U) := by grind
    rw [ext]; dsimp only [w] at *; grind
  · apply Rat.le_of_mul_le_mul_right (c:=w) _ wp
    change (q-t/w+C*U/w)*w≤1/2*w
    have cmp := Rat.mul_le_mul_of_nonneg_right qhi (Rat.le_of_lt wp)
    grind

/-- Every trial in the critical bracket has infection density between
1/(4R) and 1/2, uniformly over H/d ≤ 1−1/R. -/
theorem trial_range (R C : Nat) (hR : 0<R) : ∃ S, ∀ d h, S≤d → d≤R*(d-h) →
    1≤(4*(R:Rat))*(center d h-radius d h C) ∧
    center d h+radius d h C≤1/2 ∧ 0≤radius d h C := by
  obtain ⟨A,u⟩ := unit_dominates (12*R) 0
  obtain ⟨B,l⟩ := LogScale.diverges (2*R*(C+1))
  refine ⟨A+B+1,?_⟩
  intro d h hd room
  have hh : h≤d := by apply Classical.byContradiction; intro e; rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at room; omega
  have hu := u d (by omega)
  simp only [Nat.pow_zero,Nat.mul_one] at hu
  have lv := l d (by omega)
  change 2*R*(C+1)≤L d at lv
  have lp : 0<L d := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) lv
  have up : 0<unit d := by omega
  obtain ⟨lo,hi⟩ := unit_window d lp up
  have cast : ((d-h:Nat):Rat)=(d:Rat)-h := by
    have eq : ((d-h:Nat):Rat)+(h:Rat)=(d:Rat) := by exact_mod_cast Nat.sub_add_cancel hh
    grind
  have room' : (d:Rat)≤(R:Rat)*((d:Rat)-h) := by rw [←cast]; exact_mod_cast room
  have lo' : (unit d:Rat)*unit d*L d≤(d:Rat) := by exact_mod_cast (show unit d*unit d*L d≤d by simpa only [Nat.pow_two] using lo)
  have hi' : (d:Rat)≤4*(unit d:Rat)*unit d*L d := by
    exact_mod_cast (show d≤4*unit d*unit d*L d by simpa only [Nat.pow_two,Nat.mul_assoc] using hi)
  exact trial_room (D:=d) (H:=h) (C:=C) (R:=R) (V:=L d) (U:=unit d)
    (by exact_mod_cast (show 0<d by omega)) Rat.natCast_nonneg room' (by exact_mod_cast hh)
    (by exact_mod_cast (show 1≤R by omega)) Rat.natCast_nonneg
    (by exact_mod_cast (show 1≤unit d by omega)) (by exact_mod_cast hu) (by exact_mod_cast lv) lo' hi'

private theorem trial_shift {d h c : Nat} (hd : 0<d) (hh : h≤d)
    (wpay : L d+3≤unit d) (low : 0≤center d h-radius d h (c+3))
    (err : 0≤radius d h (c+3)) :
    let z := center d h
    let e := radius d h (c+3)
    (c:Rat)*unit d+1 ≤ deficit d h (z-e)-rootRat ((z-e)*d*(L d)) ∧
    deficit d h (z+e)-rootRat ((z+e)*d*(L d)) ≤ -((c:Rat)*unit d)-1 := by
  let z := center d h
  let e := radius d h (c+3)
  let q := criticalCurve d h
  let w := 2*(d:Rat)-h
  let DL : Rat := (d:Rat)*L d
  have dp : 0<(d:Rat) := by exact_mod_cast hd
  have hd' : (h:Rat)≤(d:Rat) := by exact_mod_cast hh
  have wp : 0<w := by dsimp [w]; grind
  have div := Rat.div_mul_cancel (a:=rootRat (q*d*(L d))) (Rat.ne_of_gt wp)
  have shift : w*(q-z)=rootRat (q*d*(L d)) := by change w*(q-(q-_/w))=_; grind
  have qp : 0≤q := by
    have eq : q*w=(d:Rat)-h := Rat.div_mul_cancel (Rat.ne_of_gt wp)
    apply Rat.le_of_mul_le_mul_right (c:=w) _ wp; rw [Rat.zero_mul,eq]; grind
  have vpos : 0≤(L d:Rat) := Rat.natCast_nonneg
  have DLpos := Rat.mul_nonneg (Rat.le_of_lt dp) vpos
  change 0≤z-e at low
  change 0≤e at err
  have zp : 0≤z := by grind
  have init := rounded_corrected_balance dp hd' vpos
    (Rat.mul_nonneg (Rat.mul_nonneg zp (Rat.le_of_lt dp)) vpos)
    (Rat.mul_nonneg (Rat.mul_nonneg qp (Rat.le_of_lt dp)) vpos) shift
  have le₁ := Rat.mul_le_mul_of_nonneg_right (show z-e≤z by grind) DLpos
  have le₂ := Rat.mul_le_mul_of_nonneg_right (show z≤z+e by grind) DLpos
  rw [←Rat.mul_assoc,←Rat.mul_assoc] at le₁ le₂
  have l₁ := rootRat_mono le₁
  have l₂ := rootRat_mono le₂
  have we : e*w=((c:Rat)+3)*unit d := by
    change (((c+3:Nat):Rat)*unit d/w)*w=_
    rw [Rat.div_mul_cancel (Rat.ne_of_gt wp)]; simp only [Rat.natCast_add]; rfl
  have vpay : (L d:Rat)+3≤(unit d:Rat) := by exact_mod_cast wpay
  have lower : deficit d h (z-e)=deficit d h z+e*w := by unfold deficit; dsimp only [w]; grind
  have upper : deficit d h (z+e)=deficit d h z-e*w := by unfold deficit; dsimp only [w]; grind
  change _≤deficit d h (z-e)-_ ∧ deficit d h (z+e)-_≤_
  rw [lower,upper,we]
  grind

private theorem trial_weights (R : Nat) (hr : 0<R) {p : Rat}
    (lower : 1≤4*(R:Rat)*p) (upper : p≤1/2) :
    ∃ a b : Nat, 0<a ∧ a≤b ∧ a+b≤(4*R)*a ∧ (a:Rat)/((a+b:Nat):Rat)=p := by
  have Rp : 0<4*(R:Rat) := by have h := Rat.natCast_pos.mpr hr; grind
  have pp : 0<p := by
    apply Classical.byContradiction
    intro fail
    have neg := Rat.mul_le_mul_of_nonneg_left (Rat.not_lt.mp fail) (Rat.le_of_lt Rp)
    grind
  obtain ⟨a,b,mass,eq⟩ := weights_of_rat (Rat.le_of_lt pp) (by grind)
  let m : Rat := ((a+b:Nat):Rat)
  have mp : 0<m := Rat.natCast_pos.mpr mass
  have e : p*m=(a:Rat) := by rw [←eq]; exact Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have ap : 0<(a:Rat) := e ▸ Rat.mul_pos pp mp
  have high := Rat.mul_le_mul_of_nonneg_right upper (Rat.le_of_lt mp)
  have hc := Rat.mul_le_mul_of_nonneg_right high (by decide : (0:Rat)≤2)
  have ne : (1/2:Rat)*m*2=m := by rw [Rat.mul_comm (1/2:Rat) m,Rat.mul_assoc,Rat.div_mul_cancel (by decide),Rat.mul_one]
  rw [ne,e] at hc
  have hc' : a*2≤a+b := by dsimp only [m] at hc; exact_mod_cast hc
  have low := Rat.mul_le_mul_of_nonneg_right lower (Rat.le_of_lt mp)
  rw [Rat.one_mul,Rat.mul_assoc (4*(R:Rat)),e] at low
  exact ⟨a,b,by exact_mod_cast ap,by omega,by dsimp only [m] at low; exact_mod_cast low,eq⟩

/-- Theorem 4.1. For each compact range H/d≤1−1/R there is a single
error constant for the torus and every box side/dimension ratio s/t>1.
The center is (d−H)/(2d−H) minus the rounded square root of
pρ d L divided by 2d−H. The radius is C floor(sqrt(d/L))/(2d−H).
The dimension cutoff may depend on the side/dimension ratio. -/
theorem uniform (R : Nat) (hR : 0<R) :
    ∃ C, ∀ s t : Nat, 0<t → t<s → ∃ D, ∀ d n, D≤d → (hd : 0<d) → (hn : 3≤n) →
      d≤R*(d-height n) →
      RealCritical.Within (critical (torusAdj (d:=d) (n:=n)) hd (by omega))
        (center d (height n)) (radius d (height n) C) ∧
      (s*d≤t*n → RealCritical.Within (critical (boxAdj (d:=d) (n:=n)) hd (by omega))
        (center d (height n)) (radius d (height n) C)) := by
  obtain ⟨A,upper⟩ := FineUpper.slope_balance (4*R) (by omega)
  obtain ⟨F,lower⟩ := BalanceLower.below (4*R)
  let c := max A 100000
  obtain ⟨E,range⟩ := trial_range R (c+3) hR
  obtain ⟨G,pay⟩ := unit_dominates 4 1
  refine ⟨c+3,fun s t ht slope => ?_⟩
  obtain ⟨D₀,hi⟩ := upper s t ht slope
  refine ⟨D₀+E+F+G+1,?_⟩
  intro d n large hd hn room
  let h := height n
  let z := center d h
  let e := radius d h (c+3)
  obtain ⟨rlo,rhi,ep⟩ := range d h (by omega) room
  change 1≤4*(R:Rat)*(z-e) at rlo
  change z+e≤1/2 at rhi
  change 0≤e at ep
  have plus := Rat.mul_le_mul_of_nonneg_left (show z-e≤z+e by grind) (show 0≤4*(R:Rat) by have hr := Rat.natCast_nonneg (a:=R); grind)
  obtain ⟨a,b,ap,ab,am,ae⟩ := trial_weights R hR rlo (by grind)
  obtain ⟨u,v,up,uv,um,ue⟩ := trial_weights R hR (Rat.le_trans rlo plus) rhi
  have hh : h≤d := by
    apply Classical.byContradiction; intro bad; change d≤R*(d-h) at room
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero] at room; omega
  have cost := pay d (by omega)
  rw [Nat.pow_one] at cost
  have cap := log_cap d
  have pa : 0<a+b := by omega
  have pu : 0<u+v := by omega
  have lowUnit := rat_unit a b pa
  have highUnit := rat_unit u v pu
  rw [ae] at lowUnit; rw [ue] at highUnit
  have shift := trial_shift (c:=c) hd hh (by omega) lowUnit.1 ep
  change (c:Rat)*unit d+1 ≤ deficit d h (z-e)-rootRat ((z-e)*d*(L d)) ∧
    deficit d h (z+e)-rootRat ((z+e)*d*(L d)) ≤ -((c:Rat)*unit d)-1 at shift
  have il := (integer_tests (d:=d) (h:=h) (c:=c) pa ab).1
  have iu := (integer_tests (d:=d) (h:=h) (c:=c) pu uv).2
  rw [ae] at il; rw [ue] at iu
  have bigLow := il shift.1
  have bigHigh := iu shift.2
  have cheaper {a b : Nat} (le : a≤b) (x : Nat) : a*x*unit d≤b*x*unit d :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
  have lcost := cheaper (Nat.le_max_right A 100000) (a+b)
  have hcost := cheaper (Nat.le_max_left A 100000) (u+v)
  change 100000*(a+b)*unit d≤c*(a+b)*unit d at lcost
  change A*(u+v)*unit d≤c*(u+v)*unit d at hcost
  have no := lower d n a b (by omega) hn ap ab am (by change b*h+_+_≤_; omega)
  have yes := hi d n u v (by omega) hn up uv um (by change _≤v*h+_; omega)
  have obtainCut (adj : Site d n → Site d n → Prop) (low : ¬AtLeastHalf adj a b)
      (high : AtLeastHalf adj u v) : RealCritical.Within (critical adj hd (by omega)) z e := by
    apply cut_within adj hd (by omega) lowUnit highUnit
    · have bad : ¬HalfFills adj (ofRat _ (rat_unit a b pa)) := fun pr => low ((halfFills_rational adj a b pa).mp pr)
      simpa only [ae] using bad
    · have good := (halfFills_rational adj u v pu).mpr high
      simpa only [ue] using good
  exact ⟨obtainCut torusAdj (no .torus) yes.1,fun size => obtainCut boxAdj (no .box) (yes.2 size)⟩

end Bootstrap.RefinedCritical
