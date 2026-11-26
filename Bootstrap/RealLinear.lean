import Bootstrap.RealCritical
import Bootstrap.LinearLower
import Bootstrap.LinearUpper

/-! The linear-side critical limit on ordinary boxes. A positive, finite
aspect ratio is represented by nested dyadic intervals [k/2ʲ,(k+1)/2ʲ].
This representation permits arbitrary irrational aspect ratios. -/
namespace Bootstrap.RealLinear
open Bernoulli ProductPolynomial RealCritical

/-- The dyadic expansion of any positive finite aspect ratio. Growth of
the indices expresses strict positivity. -/
structure Aspect where
  idx : Nat → Nat
  nested : ∀ j, 2*idx j≤idx (j+1) ∧ idx (j+1)+1≤2*(idx j+1)
  positive : ∀K, ∃j, K≤idx j

/-- Ordinary convergence of n(d)/(d+1) to the represented aspect. The
extra grid interval on each side includes sequences converging to a dyadic
endpoint from either direction. -/
def HasAspect (n : Nat → Nat) (A : Aspect) : Prop :=
  ∀j, ∃D, ∀d, D≤d →
    (A.idx j-1)*(d+1)≤2^j*n d ∧ 2^j*n d≤(A.idx j+2)*(d+1)

/-- The strict upper rational cut of max(1/2,1−2^(−1/α)).
The power test checks 2ᵗ(1−p)ˢ<1 at a rational slope s/t below α. -/
def UpperCut (A : Aspect) (a b : Nat) : Prop :=
  b<a ∧ ∃ j, 0<A.idx j-1 ∧ 2^(2^j)*b^(A.idx j-1)<(a+b)^(A.idx j-1)

private theorem double_cut (A : Aspect) (a b : Nat) : UpperCut A (2*a) (2*b) ↔ UpperCut A a b := by
  unfold UpperCut
  have eq : 2*a+2*b=2*(a+b) := (Nat.mul_add ..).symm
  have hh (s t : Nat) : 2^t*(2*b)^s<(2*a+2*b)^s ↔ 2^t*b^s<(a+b)^s := by
    rw [eq,Nat.mul_pow,Nat.mul_pow,Nat.mul_left_comm (2^t)]
    exact Nat.mul_lt_mul_left (Nat.two_pow_pos s)
  simp only [hh,Nat.mul_lt_mul_left (by decide : 0<2)]

open Classical in
private noncomputable def cutIndex (A : Aspect) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let l := cutIndex A j
    if UpperCut A (2*l+1) (2^(j+1)-(2*l+1)) then 2*l else 2*l+1

private theorem cut_step (A : Aspect) (j : Nat) :
    2*cutIndex A j≤cutIndex A (j+1) ∧ cutIndex A (j+1)+1≤2*(cutIndex A j+1) := by
  simp only [cutIndex]
  split <;> omega

private theorem cut_bracket (A : Aspect) (j : Nat) :
    cutIndex A j<2^j ∧ ¬UpperCut A (cutIndex A j) (2^j-cutIndex A j) ∧
      UpperCut A (cutIndex A j+1) (2^j-(cutIndex A j+1)) := by
  classical
  induction j with
  | zero =>
    have yes : UpperCut A 1 0 := by
      obtain ⟨j,hj⟩ := A.positive 2
      have pos : 0<A.idx j-1 := by omega
      exact ⟨by decide,j,pos,by simp [Nat.zero_pow pos]⟩
    exact ⟨by change 0<1; decide,fun h => by have hbad : 1<0 := h.1; omega,yes⟩
  | succ j ih =>
    let l := cutIndex A j
    have sz : l<2^j := ih.1
    have db (x : Nat) : UpperCut A (2*x) (2^(j+1)-2*x) ↔ UpperCut A x (2^j-x) := by
      have e : 2^(j+1)-2*x=2*(2^j-x) := by rw [Nat.pow_succ,Nat.mul_sub]; omega
      rw [e]; exact double_cut A x _
    have neg : ¬UpperCut A (2*l) (2^(j+1)-2*l) := fun h => ih.2.1 ((db _).1 h)
    have yes := (db (l+1)).2 ih.2.2
    have eq : 2*(l+1)=2*l+1+1 := by omega
    rw [eq] at yes
    change (if UpperCut A (2*l+1) (2^(j+1)-(2*l+1)) then 2*l else 2*l+1) < 2^(j+1) ∧ _
    by_cases h : UpperCut A (2*l+1) (2^(j+1)-(2*l+1))
    · simp only [cutIndex,show cutIndex A j=l by rfl,h,if_true]
      exact ⟨by rw [Nat.pow_succ]; omega,neg,True.intro⟩
    · simp only [cutIndex,show cutIndex A j=l by rfl,h,if_false]
      exact ⟨by rw [Nat.pow_succ]; omega,id,yes⟩

private theorem upper_eventual (A : Aspect) (a b : Nat) (h : UpperCut A a b)
    (n : Nat → Nat) (asp : HasAspect n A) :
    ∃D, ∀d, D≤d → AtLeastHalf (boxAdj (d:=d+1) (n:=n d)) a b := by
  obtain ⟨hb,j,pos,gap⟩ := h
  by_cases bz : b=0
  · subst b; exact ⟨0,fun _ _ => atLeastHalf_one _ _ hb⟩
  have mass : 0<a+b := by omega
  obtain ⟨D,hi⟩ := LinearUpper.linear_failure a b 2 (A.idx j-1) (2^j) (by omega) (by omega) pos (Nat.two_pow_pos j) (by omega) gap
  obtain ⟨E,low⟩ := asp j
  refine ⟨D+E,fun d hd => ?_⟩
  have bound := hi (d+1) (n d) (by omega) (low d (by omega)).1
  have sp := weight_add_compl a b (sites (n d) (d+1)).length (fillEvent boxAdj)
  rw [←sites_length (n d) (d+1)] at bound
  exact ⟨mass,by unfold fillWeight; omega⟩

private theorem low_half (A : Aspect) (a b : Nat) (lt : a<b)
    (n : Nat → Nat) (hn : ∀d, 2≤n d) (asp : HasAspect n A) :
    ∃D, ∀d, D≤d → ¬AtLeastHalf (boxAdj (d:=d+1) (n:=n d)) a b := by
  obtain ⟨D,hD⟩ := asp 0
  let v := b+1
  obtain ⟨E,hE⟩ := GrowthHeight.sublinear_overhead v (A.idx 0+2) (by dsimp [v]; omega)
  obtain ⟨c,_,F,hc,_,bound⟩ := subcritical_bounds .box a b 1 (v*(a+b)) (by omega) (by omega) (by decide) (Nat.mul_pos (by dsimp [v]; omega) (by omega))
  refine ⟨D+E+F+c,fun d hd => ?_⟩
  have side := (hD d (by omega)).2
  simp only [Nat.pow_zero,Nat.one_mul] at side
  have H := hE (d+1) (n d) (by omega) side
  have H' : v*height (n d)≤1*(d+1) := by rw [Nat.mul_add] at H; omega
  have gap : a*v+b*1<b*v := by
    have m := Nat.mul_le_mul_right v (show a+1≤b by omega)
    rw [Nat.succ_mul] at m
    dsimp [v] at m ⊢; omega
  have fill := (bound (d+1) (n d) (by omega) (hn d) (gap_gives_deficit gap H')).1
  have enough : 2≤(d+1)^3/c := (Nat.le_div_iff_mul_le hc).2 (by
    have pp : (d+1)^2≥d+1 := by simpa using Nat.pow_le_pow_right (n:=d+1) (by omega) (by decide : 1≤2)
    rw [show (d+1)^3=(d+1)^2*(d+1) by rw [Nat.pow_succ]]
    have bb := Nat.mul_le_mul_right (d+1) (Nat.le_trans (by omega : 2≤d+1) pp)
    omega)
  have pow := Nat.pow_le_pow_right (n:=2) (by decide) enough
  change 4≤2^((d+1)^3/c) at pow
  intro h
  have hi := h.2
  have cap := Nat.le_trans (Nat.mul_le_mul_right (fillWeight (boxAdj (d:=d+1) (n:=n d)) a b) pow) fill
  have positive : 0<(a+b)^(sites (n d) (d+1)).length := Nat.pow_pos (by omega)
  omega

private theorem lower_eventual (A : Aspect) (a b : Nat) (ha : 0<a)
    (h : ¬ UpperCut A a b) (n : Nat → Nat) (hn : ∀d, 2≤n d) (asp : HasAspect n A) :
    ∃D, ∀d, D≤d → ¬AtLeastHalf (boxAdj (d:=d+1) (n:=n d)) (a-1) (b+1) := by
  by_cases half : b<a
  · let C := (a+b)^4
    obtain ⟨j,large⟩ := A.positive (C*(b+1)+2)
    let s := A.idx j-1
    let t := 2^j
    have pos : 0<s := by dsimp [s]; omega
    have upper : (a+b)^s≤2^t*b^s := by
      apply Classical.byContradiction; intro ng
      exact h ⟨half,j,pos,Nat.lt_of_not_ge ng⟩
    have amp : C*b^s<(b+1)^s := by
      apply disjoint_trials_rare (v:=1) (by omega)
      simp only [Nat.mul_one]; dsimp only [s]; omega
    have big : (a+b)^(s+4)<2^t*(b+1)^(s+4) := by
      rw [Nat.pow_add,Nat.pow_add]
      calc
        _ ≤ (2^t*b^s)*C := Nat.mul_le_mul_right C upper
        _ = 2^t*(C*b^s) := by ac_rfl
        _ < 2^t*(b+1)^s := Nat.mul_lt_mul_of_pos_left amp (Nat.two_pow_pos _)
        _ ≤ 2^t*((b+1)^s*(b+1)^4) := by
          apply Nat.mul_le_mul_left; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have eq : a-1+(b+1)=a+b := by omega
    obtain ⟨F,cut⟩ := linear_box_below_half (a-1) (b+1) (s+4) t (by omega) (Nat.two_pow_pos j) (eq ▸ big) n hn (by
      obtain ⟨D,hD⟩ := asp j
      refine ⟨D+(A.idx j+2),fun d hd => ?_⟩
      have b := (hD d (by omega)).2
      have eq' : s+4=(A.idx j+2)+1 := by dsimp [s]; omega
      rw [eq',Nat.succ_mul]; rw [Nat.mul_succ] at b
      exact Nat.le_trans b (by omega))
    exact ⟨F,cut⟩
  · exact low_half A (a-1) (b+1) (by omega) n hn asp

end Bootstrap.RealLinear

namespace Bootstrap.RealLinear
open Bernoulli ProductPolynomial RealCritical

/-- Bisection of the rational powers defining the linear-limit formula. -/
noncomputable def powerIntervals (A : Aspect) : Dyadic.Intervals :=
  ⟨cutIndex A,fun j => (cut_bracket A j).1,cut_step A⟩

/-- Real value of max{1/2,1−2^(−1/α)}, evaluated by bisection of its
rational-power cut, without a transcendental-function dependency. -/
noncomputable def linearThreshold (A : Aspect) : UnitReal := Quotient.mk _ (Dyadic.endpointName (powerIntervals A) false)

/-- A rational interval of length at most e that contains both reals. -/
def CommonInterval (p q : UnitReal) (e : Rat) : Prop :=
  ∃l u : Rat, ∃hl : ProductPolynomial.Unit l, ∃hu : ProductPolynomial.Unit u, u-l≤e ∧
    Le (ofRat l hl) p ∧ Le p (ofRat u hu) ∧ Le (ofRat l hl) q ∧ Le q (ofRat u hu)

/-- Metric convergence on the real unit interval via arbitrarily short
closed rational intervals. -/
def Converges (f : Nat → UnitReal) (q : UnitReal) : Prop :=
  ∀e : Rat, 0<e → ∃D, ∀d, D≤d → CommonInterval (f d) q e

private theorem const_le {x y : Rat} {hx : ProductPolynomial.Unit x} {hy : ProductPolynomial.Unit y} (ord : x≤y) :
    Le (ofRat x hx) (ofRat y hy) := le_eventually 0 (fun _ _ => ord)

private theorem q_critical_upper {d n : Nat} (hd : 0<d) (hn : 0<n) (a b : Nat) (pos : 0<a+b)
    (pass : AtLeastHalf (boxAdj (d:=d) (n:=n)) a b) :
    Le (critical boxAdj hd hn) (ofRat _ (rat_unit a b pos)) :=
  (critical_le_iff _ hd hn _).2 ((halfFills_rational _ a b pos).2 pass)

private theorem q_critical_lower {d n : Nat} (hd : 0<d) (hn : 0<n) (a b : Nat) (pos : 0<a+b)
    (no : ¬AtLeastHalf (boxAdj (d:=d) (n:=n)) a b) :
    Le (ofRat _ (rat_unit a b pos)) (critical boxAdj hd hn) :=
  (le_total _ _).resolve_left (fun h => no ((halfFills_rational _ a b pos).1 ((critical_le_iff _ hd hn _).1 h)))

/-- The linear-side clause of Theorem 1.1 for every positive finite dyadic
real aspect α and every side sequence tending to α. The limit is the real
point built from the rational power cut of max{1/2,1−2^(−1/α)}. -/
theorem linear_box_limit (A : Aspect) (n : Nat → Nat) (hn : ∀d, 2≤n d) (asp : HasAspect n A) :
    Converges (fun d => critical (boxAdj (d:=d+1) (n:=n d)) (by omega) (by have := hn d; omega)) (linearThreshold A) := by
  intro e he
  have ep : 0<e/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  obtain ⟨j,hj⟩ := inv_tends_zero _ ep
  let k := cutIndex A j
  let z := 2^j
  let l := k-1
  let u := k+1
  let L := (l:Rat)/(z:Rat)
  let U := (u:Rat)/(z:Rat)
  let I := powerIntervals A
  obtain ⟨sz,no,yes⟩ := cut_bracket A j
  change k<z at sz
  have zp : 0<z := Nat.two_pow_pos j
  have zrat : (0:Rat)<z := by exact_mod_cast zp
  have sumL : l+(z-l)=z := by dsimp [l]; omega
  have sumU : u+(z-u)=z := by dsimp [u]; omega
  have hL : ProductPolynomial.Unit L := by simpa only [sumL,L] using rat_unit l (z-l) (by omega)
  have hU : ProductPolynomial.Unit U := by simpa only [sumU,U] using rat_unit u (z-u) (by omega)
  have Lu : L*(z:Rat)=(l:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt zrat)
  have Uu : U*(z:Rat)=(u:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt zrat)
  have width : U-L≤e := by
    have err := hj j (Nat.le_refl _)
    change 1/(z:Rat)≤e/2 at err
    have s₁ := Rat.mul_le_mul_of_nonneg_right err (Rat.le_of_lt zrat)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt zrat)] at s₁
    have span : (u:Rat)≤(l:Rat)+2 := by exact_mod_cast (show u≤l+2 by dsimp [u,l]; omega)
    have split := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
    have q : (e/2*(z:Rat))*2=e*(z:Rat) := by grind
    apply Rat.le_of_mul_le_mul_right _ zrat
    have prod := Rat.mul_le_mul_of_nonneg_right s₁ (by decide : (0:Rat)≤2)
    rw [q] at prod
    have factor : (U-L)*(z:Rat)=(u:Rat)-(l:Rat) := by grind
    rw [factor]; grind
  have bands := dyadic_limits I j
  have test : Le (ofRat L hL) (linearThreshold A) := by
    apply le_trans _ bands.1
    apply const_le
    change (l:Rat)/(z:Rat)≤(k:Rat)/(z:Rat)
    apply (ratio_mono zrat zrat).2
    exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (Rat.le_of_lt zrat)
  have upper : Le (linearThreshold A) (ofRat U hU) := bands.2
  obtain ⟨D,hi⟩ := upper_eventual A u (z-u) yes n asp
  have low : ∃E, ∀d, E≤d → Le (ofRat L hL)
      (critical (boxAdj (d:=d+1) (n:=n d)) (by omega) (by have := hn d; omega)) := by
    by_cases zero : k=0
    · have ez : L=0 := by
        have h : l=0 := by dsimp [l]; omega
        dsimp only [L]; rw [h]; change (0:Rat)/(z:Rat)=0
        have a := Rat.div_mul_cancel (a:=0) (Rat.ne_of_gt zrat)
        apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ zrat <;> rw [a,Rat.zero_mul] <;> exact Rat.le_refl
      refine ⟨0,fun _ _ => le_trans (const_le (y:=0) (by rw [ez]; exact Rat.le_refl)) (le_zero_left _)⟩
    · obtain ⟨E,lo⟩ := lower_eventual A k (z-k) (by omega) no n hn asp
      refine ⟨E,fun d hd => ?_⟩
      have eq : z-k+1=z-l := by dsimp [l]; omega
      have lo' := lo d hd
      rw [eq] at lo'
      simpa only [sumL,L] using q_critical_lower (by omega : 0<d+1) (by have := hn d; omega : 0<n d) l (z-l) (by omega) lo'
  obtain ⟨E,lo⟩ := low
  refine ⟨D+E,fun d hd => ⟨L,U,hL,hU,width,lo d (by omega),?_,test,upper⟩⟩
  simpa only [sumU,U] using q_critical_upper (by omega : 0<d+1) (by have := hn d; omega : 0<n d) u (z-u) (by omega) (hi d (by omega))

/-- When 2≤n=o(d), the real ordinary-box critical density converges to one. -/
theorem sublinear_box_limit (n : Nat → Nat) (hn : ∀d, 2≤n d) (sub : SublinearSide n) :
    Converges (fun d => critical (boxAdj (d:=d+1) (n:=n d)) (by omega) (by have := hn d; omega)) (ofRat 1 (by constructor <;> decide)) := by
  intro e he
  obtain ⟨j,hj⟩ := inv_tends_zero e he
  let z := 2^j
  have zp : 0<z := Nat.two_pow_pos j
  have zrat : (0:Rat)<z := by exact_mod_cast zp
  let x := (z-1:Nat)
  let L := (x:Rat)/(z:Rat)
  have eq : x+1=z := by dsimp [x]; omega
  have hL : ProductPolynomial.Unit L := by simpa only [eq,L] using rat_unit x 1 (by omega)
  obtain ⟨D,hD⟩ := sublinear_box_threshold x 1 (by decide) n hn sub
  have width : 1-L≤e := by
    have h := hj j (Nat.le_refl _)
    change 1/(z:Rat)≤e at h
    have lim := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt zrat)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt zrat)] at lim
    have mul : L*(z:Rat)=(x:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt zrat)
    have add : (x:Rat)+1=(z:Rat) := by exact_mod_cast eq
    apply Rat.le_of_mul_le_mul_right _ zrat
    have factor : (1-L)*(z:Rat)=(z:Rat)-(x:Rat) := by grind
    rw [factor]; grind
  refine ⟨D,fun d hd => ⟨L,1,hL,by constructor <;> decide,width,?_,le_one_right _,le_one_right _,le_one_right _⟩⟩
  simpa only [eq,L] using q_critical_lower (by omega : 0<d+1) (by have := hn d; omega : 0<n d) x 1 (by omega) (hD d hd)

end Bootstrap.RealLinear

namespace Bootstrap.RealLinear

/-- Rational strict inequality s/t<α against the dyadic lower endpoints. -/
def slopeBelow (A : Aspect) (s t : Nat) : Prop := ∃j, s*2^j<A.idx j*t

private theorem scale_slope {A : Aspect} (j h : Nat) : 2^h*A.idx j ≤ A.idx (j+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step := (A.nested (j+h)).1
    have mul := Nat.mul_le_mul_left 2 ih
    have eq : 2^(h+1)*A.idx j=2*(2^h*A.idx j) := by rw [Nat.pow_succ]; ac_rfl
    rw [eq]; exact Nat.le_trans mul step

private theorem slope_round {A : Aspect} {s t : Nat} (hs : 0<s) (h : slopeBelow A s t) :
    ∃j, 0<A.idx j-1 ∧ s*2^j≤(A.idx j-1)*t := by
  obtain ⟨j,hj⟩ := h
  let F := 2^t
  have gt : t≤F := Nat.le_of_lt Nat.lt_two_pow_self
  have h₁ := Nat.mul_le_mul_left F (show s*2^j+1≤A.idx j*t from hj)
  have h₂ := Nat.mul_le_mul_right t (scale_slope (A:=A) j t)
  have eq : F*(s*2^j)=s*2^(j+t) := by dsimp [F]; rw [Nat.pow_add]; ac_rfl
  have sum : s*2^(j+t)+t≤A.idx (j+t)*t := by
    calc
      _ ≤ F*(s*2^j)+F := by rw [eq]; exact Nat.add_le_add_left gt _
      _ = F*(s*2^j+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ _ := h₁
      _ = (F*A.idx j)*t := by ac_rfl
      _ ≤ _ := h₂
  have sp := Nat.mul_pos hs (Nat.two_pow_pos (j+t))
  have big : 1<A.idx (j+t) := by
    by_cases le : A.idx (j+t)≤1
    · have cap := Nat.mul_le_mul_right t le; rw [Nat.one_mul] at cap; omega
    · omega
  exact ⟨j+t,by omega,by rw [Nat.sub_mul,Nat.one_mul]; omega⟩

private theorem larger_slope (a b s t v w : Nat) (hs : 0<s) (ht : 0<t) (hw : 0<w)
    (gap : 2^t*b^s<(a+b)^s) (ord : s*w≤v*t) : 2^w*b^v<(a+b)^v := by
  have pos : 0<a+b := by
    by_cases z : a+b=0
    · rw [z,Nat.zero_pow hs] at gap; omega
    · omega
  let k := v*t-s*w
  have ek : s*w+k=v*t := Nat.add_sub_of_le ord
  have cmp := Nat.pow_lt_pow_left gap (Nat.ne_of_gt hw)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at cmp
  have full := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left (2^(t*w)*b^(s*w)) (Nat.pow_le_pow_left (by omega : b≤a+b) k))
    (Nat.mul_lt_mul_of_pos_right cmp (Nat.pow_pos pos (n:=k)))
  apply (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt ht)).1
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←ek,Nat.pow_add b,Nat.pow_add (a+b),Nat.mul_comm w t,Nat.mul_assoc] at *
  exact full

/-- Identification of the bisection test with the defining strict rational
cut of p>max{1/2,1−2^(−1/α)} for arbitrary real α>0. Both the rational
slope and its denominator can be chosen freely. -/
theorem upperCut_iff (A : Aspect) (a b : Nat) : UpperCut A a b ↔ b<a ∧
    ∃s t : Nat, 0<s ∧ 0<t ∧ slopeBelow A s t ∧ 2^t*b^s<(a+b)^s := by
  constructor
  · rintro ⟨half,j,hj,gap⟩
    refine ⟨half,A.idx j-1,2^j,hj,Nat.two_pow_pos j,⟨j,?_⟩,gap⟩
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · rintro ⟨half,s,t,hs,ht,below,gap⟩
    obtain ⟨j,hj,ord⟩ := slope_round hs below
    exact ⟨half,j,hj,larger_slope a b s t _ _ hs ht (Nat.two_pow_pos j) gap ord⟩

end Bootstrap.RealLinear
