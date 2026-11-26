import Bootstrap.RealLinear

/-! Bridge between positive finite real limits of the usual side/dimension
quotient and the dyadic aspect formulation. Finite positive reals can be
recorded as a power-of-two multiple of a real in the unit interval. -/
namespace Bootstrap.RealLinear
open RealCritical ProductPolynomial

private def frac (i j : Nat) : Rat := (i:Rat)/((2^j:Nat):Rat)

private theorem frac_unit {i j : Nat} (fit : i≤2^j) : ProductPolynomial.Unit (frac i j) := by
  have hp : 0<i+(2^j-i) := by rw [Nat.add_sub_of_le fit]; exact Nat.two_pow_pos j
  simpa only [frac,Nat.add_sub_of_le fit] using rat_unit i (2^j-i) hp

private theorem frac_double (i j : Nat) : frac (2*i) (j+1)=frac i j := by
  let z := ((2^j:Nat):Rat)
  have zp : 0<z := by dsimp [z]; exact_mod_cast Nat.two_pow_pos j
  let w := ((2^(j+1):Nat):Rat)
  have wp : 0<w := by dsimp [w]; exact_mod_cast Nat.two_pow_pos (j+1)
  have dw : w=z*2 := by dsimp [w,z]; exact_mod_cast Nat.pow_succ 2 j
  have lo : frac i j*z=(i:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt zp)
  have up : frac (2*i) (j+1)*w=((2*i:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wp)
  have eq : frac i j*w=((2*i:Nat):Rat) := by rw [dw,←Rat.mul_assoc,lo,Rat.natCast_mul]; grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ wp <;> rw [up,eq] <;> exact Rat.le_refl

open Classical in
/-- Binary bisection of the real number p itself. -/
noncomputable def aspectIndex (p : UnitReal) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let k := aspectIndex p j
    if AtMost p (frac (2*k+1) (j+1)) then 2*k else 2*k+1

private theorem aspect_step (p : UnitReal) (j : Nat) :
    2*aspectIndex p j≤aspectIndex p (j+1) ∧ aspectIndex p (j+1)+1≤2*(aspectIndex p j+1) := by
  simp only [aspectIndex]; split <;> omega

private theorem aspect_fit (p : UnitReal) (j : Nat) : aspectIndex p j<2^j := by
  induction j with
  | zero => change 0<1; decide
  | succ j ih => have := (aspect_step p j).2; rw [Nat.pow_succ]; omega

noncomputable def realIntervals (p : UnitReal) : Dyadic.Intervals :=
  ⟨aspectIndex p,aspect_fit p,aspect_step p⟩

private theorem constant_equal {a b : Rat} (ha : ProductPolynomial.Unit a) (hb : ProductPolynomial.Unit b)
    (eq : a=b) : ofRat a ha=ofRat b hb := by cases eq; rfl

/-- Every real point of the Cauchy completion has a binary expansion
with all its intervals containing that point. -/
theorem real_brackets (p : UnitReal) (j : Nat) :
    let k := aspectIndex p j
    Le (ofRat (frac k j) (frac_unit (Nat.le_of_lt (aspect_fit p j)))) p ∧
    Le p (ofRat (frac (k+1) j) (frac_unit (aspect_fit p j))) := by
  classical
  induction j with
  | zero =>
    have a : frac 0 0=0 := by change (0:Rat)/1=0; simpa only [Rat.mul_one] using Rat.div_mul_cancel (a:=0) (b:=1) (by decide)
    have b : frac 1 0=1 := by change (1:Rat)/1=1; simpa only [Rat.mul_one] using Rat.div_mul_cancel (a:=1) (b:=1) (by decide)
    exact ⟨(constant_equal _ _ a).symm ▸ le_zero_left p,(constant_equal _ _ b).symm ▸ le_one_right p⟩
  | succ j ih =>
    let k := aspectIndex p j
    have fit : k<2^j := aspect_fit p j
    have mm : 2*k+1≤2^(j+1) := by rw [Nat.pow_succ]; omega
    let mid := ofRat _ (frac_unit mm)
    have eqv : (Le p mid) ↔ AtMost p (frac (2*k+1) (j+1)) := by
      induction p using Quotient.inductionOn with | _ q => rfl
    by_cases cut : AtMost p (frac (2*k+1) (j+1))
    · have yes : aspectIndex p (j+1)=2*k := by simp only [aspectIndex,show aspectIndex p j=k by rfl,cut,if_true]
      have up := eqv.2 cut
      have id : frac (aspectIndex p (j+1)) (j+1)=frac k j := by rw [yes,frac_double]
      have id' : frac (aspectIndex p (j+1)+1) (j+1)=frac (2*k+1) (j+1) := by rw [yes]
      exact ⟨(constant_equal _ _ id).symm ▸ ih.1,(constant_equal _ _ id').symm ▸ up⟩
    · have no : aspectIndex p (j+1)=2*k+1 := by simp only [aspectIndex,show aspectIndex p j=k by rfl,cut,if_false]
      have lo := (le_total p mid).resolve_left (fun f => cut (eqv.1 f))
      have id : frac (aspectIndex p (j+1)) (j+1)=frac (2*k+1) (j+1) := by rw [no]
      have id' : frac (aspectIndex p (j+1)+1) (j+1)=frac (k+1) j := by rw [no,show 2*k+1+1=2*(k+1) by omega,frac_double]
      exact ⟨(constant_equal _ _ id).symm ▸ lo,(constant_equal _ _ id').symm ▸ ih.2⟩

end Bootstrap.RealLinear

namespace Bootstrap.RealLinear
open ProductPolynomial RealCritical

theorem first_positive (p : UnitReal) (pos : Above p 0) : ∃j, 0<aspectIndex p j := by
  obtain ⟨q,eq,e,ep,N,hN⟩ := pos
  have small : 0<e/3 := (Rat.lt_div_iff (by decide)).2 (by simpa using ep)
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  obtain ⟨j,hj⟩ := inv_tends_zero _ small
  refine ⟨j,?_⟩
  apply Classical.byContradiction
  intro ng
  have z : aspectIndex p j=0 := by omega
  have up := (real_brackets p j).2
  have eqv : frac (aspectIndex p j+1) j=1/((2^j:Nat):Rat) := by rw [z]; rfl
  rw [←eq] at up
  obtain ⟨D,hD⟩ := (up : NameLE q (constant _ _)) _ small
  have a := hD (max N D) (Nat.le_max_right ..)
  change q.val _≤frac _ j+_ at a
  rw [eq,eqv] at a
  have b := hN (max N D) (Nat.le_max_left ..)
  have c := hj j (Nat.le_refl _)
  grind

theorem growIndex (p : UnitReal) (j k : Nat) : 2^k*aspectIndex p j≤aspectIndex p (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := (aspect_step p (j+k)).1
    have eq : 2^(k+1)*aspectIndex p j=2*(2^k*aspectIndex p j) := by rw [Nat.pow_succ]; ac_rfl
    rw [eq]; exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) step

/-- Positive real aspect ratio 2ᴴp, with p an arbitrary strictly positive
point of the complete real unit interval. -/
noncomputable def scaledAspect (p : UnitReal) (pos : Above p 0) (H : Nat) : Aspect where
  idx j := aspectIndex p (j+H)
  nested j := by simpa only [Nat.succ_add] using aspect_step p (j+H)
  positive K := by
    obtain ⟨j,hj⟩ := first_positive p pos
    refine ⟨j+K,?_⟩
    rw [Nat.add_assoc]
    apply Nat.le_trans _ (growIndex p j (K+H))
    have le : K≤2^(K+H) := Nat.le_trans (by omega : K≤K+H) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.le_trans le (Nat.le_mul_of_pos_right _ hj)

/-- Standard convergence of the side/dimension ratio to 2ᴴp, written
against any representative Cauchy sequence for p. -/
def RatioConverges (n : Nat → Nat) (H : Nat) (p : UnitReal) : Prop :=
  ∃q : Name, Quotient.mk _ q=p ∧ ∀e : Rat, 0<e → ∃D, ∀d, D≤d →
    Close e ((n d:Rat)/((d+1:Nat):Rat)) (((2^H:Nat):Rat)*q.val d)

private theorem ratio_tube (x y f lo up δ t S R : Rat) (kt : Rat) (dt : Rat)
    (tpos : 0≤t) (rpos : 0≤R) (dpos : 0≤dt)
    (scale : t*S=R) (err : δ*R+δ*R=1)
    (lhs : lo*R=kt) (rhs : up*R=kt+1)
    (bottom : lo≤f+δ) (top : f≤up+δ) (dist : Close (S*δ) y (S*f)) (value : y*dt=x) :
    kt*dt≤t*x+dt ∧ t*x≤(kt+2)*dt := by
  obtain ⟨a,b⟩ := dist
  have bl := Rat.mul_le_mul_of_nonneg_right bottom rpos
  have tp := Rat.mul_le_mul_of_nonneg_right top rpos
  have aa := Rat.mul_le_mul_of_nonneg_right a tpos
  have bb := Rat.mul_le_mul_of_nonneg_right b tpos
  have L : kt≤t*y+1 := by grind
  have U : t*y≤kt+2 := by grind
  have LL := Rat.mul_le_mul_of_nonneg_right L dpos
  have UU := Rat.mul_le_mul_of_nonneg_right U dpos
  constructor
  · calc
      _ ≤ (t*y+1)*dt := LL
      _ = _ := by rw [Rat.add_mul,Rat.mul_assoc,value,Rat.one_mul]
  · calc
      _ = (t*y)*dt := by rw [Rat.mul_assoc,value]
      _ ≤ _ := UU

theorem hasAspect_of_converges (n : Nat → Nat) (p : UnitReal) (pos : Above p 0) (H : Nat)
    (conv : RatioConverges n H p) : HasAspect n (scaledAspect p pos H) := by
  obtain ⟨q,eq,hq⟩ := conv
  intro j
  let k := aspectIndex p (j+H)
  let t := ((2^j:Nat):Rat)
  let S := ((2^H:Nat):Rat)
  let R := ((2^(j+H):Nat):Rat)
  let δ := 1/(2*R)
  have tp : 0<t := by dsimp [t]; exact_mod_cast Nat.two_pow_pos j
  have sp : 0<S := by dsimp [S]; exact_mod_cast Nat.two_pow_pos H
  have rp : 0<R := by dsimp [R]; exact_mod_cast Nat.two_pow_pos (j+H)
  have scale : t*S=R := by dsimp only [t,S,R]; exact_mod_cast (Nat.pow_add 2 j H).symm
  have rp2 := Rat.mul_pos (by decide : (0:Rat)<2) rp
  have dp : 0<δ := (Rat.lt_div_iff rp2).2 (by rw [Rat.zero_mul]; decide)
  have dd : δ*(2*R)=1 := Rat.div_mul_cancel (Rat.ne_of_gt rp2)
  have err : δ*R+δ*R=1 := by grind
  obtain ⟨D,hD⟩ := hq _ (Rat.mul_pos sp dp)
  let lo := frac k (j+H)
  let up := frac (k+1) (j+H)
  have bracket := real_brackets p (j+H)
  have lunit : ProductPolynomial.Unit lo := frac_unit (Nat.le_of_lt (aspect_fit p (j+H)))
  have uunit : ProductPolynomial.Unit up := frac_unit (aspect_fit p (j+H))
  have lowerB : Le (ofRat lo lunit) (Quotient.mk _ q) := by rw [eq]; exact bracket.1
  have upperB : Le (Quotient.mk _ q) (ofRat up uunit) := by rw [eq]; exact bracket.2
  obtain ⟨A,hA⟩ := (lowerB : NameLE (constant _ _) q) _ dp
  obtain ⟨B,hB⟩ := (upperB : NameLE q (constant _ _)) _ dp
  refine ⟨A+B+D,fun d hd => ?_⟩
  let dt := ((d+1:Nat):Rat)
  let y := (n d:Rat)/dt
  have dtp : (0:Rat)<dt := by dsimp [dt]; exact_mod_cast (show 0<d+1 by omega)
  have left : lo*R=(k:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt rp)
  have right : up*R=(k:Rat)+1 := by
    have h : up*R=((k+1:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt rp)
    simpa using h
  obtain ⟨l,u⟩ := ratio_tube (n d:Rat) y (q.val d) lo up δ t S R (k:Rat) dt
    (Rat.le_of_lt tp) (Rat.le_of_lt rp) (Rat.le_of_lt dtp) scale err left right
    (hA d (by omega)) (hB d (by omega)) (hD d (by omega)) (Rat.div_mul_cancel (Rat.ne_of_gt dtp))
  dsimp only [dt,t] at l u
  have lowNat : k*(d+1)≤2^j*n d+(d+1) := by exact_mod_cast l
  have hiNat : 2^j*n d≤(k+2)*(d+1) := by exact_mod_cast u
  change (k-1)*(d+1)≤_ ∧ _≤_
  exact ⟨by rw [Nat.sub_mul,Nat.one_mul]; omega,hiNat⟩

/-- Linear box threshold from the usual real side/dimension limit. -/
theorem real_linear_box_limit (n : Nat → Nat) (hn : ∀d, 2≤n d) (p : UnitReal) (pos : Above p 0)
    (H : Nat) (conv : RatioConverges n H p) :
    Converges (fun d => critical (boxAdj (d:=d+1) (n:=n d)) (by omega) (by have := hn d; omega))
      (linearThreshold (scaledAspect p pos H)) :=
  linear_box_limit _ n hn (hasAspect_of_converges n p pos H conv)

end Bootstrap.RealLinear
