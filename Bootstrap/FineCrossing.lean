import Bootstrap.RealAspect
import Bootstrap.BalanceLower
import Bootstrap.FineUpper

/-! The refined first-crossing height for prescribed densities, including
irrational densities in the real Cauchy completion. -/
namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion

/-- Uniform sublinear error and integer square-root room on any compact
subinterval of (0,1/2), independent of the rational denominators. -/
private theorem scalar (K C : Nat) (kp : 0<K) : ∃D, ∀d a b, D≤d → a≤b → a+b≤K*a → a+b≤K*(b-a) →
    let m := a+b
    let r := correction a b d (L d)
    let E := C*m*unit d
    r+E+2*m≤(b-a)*d ∧ (C+4)*m*unit d≤r ∧ 0<unit d ∧ d*L d≤2^d ∧ d≤2^d := by
  obtain ⟨Z,hZ⟩ := unit_dominates (K*(C+4)+4) 0
  obtain ⟨P,hP⟩ := LogScale.diverges (K*(C+4)^2+1)
  obtain ⟨J,hJ⟩ := Bootstrap.eventual_poly_le_two_pow 2 2
  refine ⟨Z+P+J+1,?_⟩
  intro d a b hd ab prop gap
  let m := a+b
  let U := unit d
  let l := L d
  let r := correction a b d l
  have up : K*(C+4)+4≤U := by simpa [U] using hZ d (by omega)
  have lim : K*(C+4)^2+1≤l := hP d (by omega)
  have uPos : 0<U := by omega
  have lPos : 0<l := by omega
  have ⟨lo,hi⟩ := unit_window d lPos uPos
  change U^2*l≤d at lo
  change d≤4*(U^2*l) at hi
  have rhi : r≤2*m*U*l := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).1
    calc
      _ ≤ a*m*d*l := (root_spec _).1
      _ ≤ m*m*(4*(U^2*l))*l := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by dsimp [m]; omega)) hi)
      _ = _ := by rw [Nat.pow_two,Nat.pow_two]; grind
  have lr : (C+4)*m*U≤r := by
    apply root_le_iff.2
    have ll : K*(C+4)^2≤l*l := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ lPos)
    calc
      ((C+4)*m*U)^2 = (C+4)^2*U^2*(m*m) := by rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two m]; ac_rfl
      _ ≤ (C+4)^2*U^2*((K*a)*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ prop)
      _ = (a*m)*(U^2)*(K*(C+4)^2) := by ac_rfl
      _ ≤ (a*m)*U^2*(l*l) := Nat.mul_le_mul_left _ ll
      _ = a*m*(U^2*l)*l := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
  have pad : r+C*m*U+2*m≤(b-a)*d := by
    have Ulo : 1≤U*l := Nat.mul_pos uPos lPos
    have base : C*m*U≤C*m*(U*l) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ lPos)
    have extra : 2*m≤2*m*(U*l) := Nat.le_mul_of_pos_right _ Ulo
    calc
      _ ≤ (2*m*U*l+C*m*(U*l))+2*m*(U*l) := Nat.add_le_add (Nat.add_le_add rhi base) extra
      _ = m*((C+4)*(U*l)) := by grind
      _ ≤ (K*(b-a))*((C+4)*(U*l)) := Nat.mul_le_mul_right _ gap
      _ = (b-a)*((K*(C+4))*(U*l)) := by ac_rfl
      _ ≤ (b-a)*(U*(U*l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [Nat.pow_two,Nat.mul_assoc] using lo)
  have ld : l≤d+2 := Nat.le_trans (log_cap d) (by have := Nat.log2_le_self d; omega)
  have dlt : d*l≤2^d := by
    calc
      _ ≤ (d+1)*(2*(d+1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2*(d+1)^2 := by rw [Nat.pow_two]; ac_rfl
      _ ≤ _ := hJ d (by omega)
  exact ⟨pad,lr,uPos,dlt,Nat.le_of_lt Nat.lt_two_pow_self⟩

/-- A fixed rational case, with the integer square root and exact canonical
logarithmic width. -/
theorem rational_height (a b : Nat) (ap : 0<a) (ab : a<b) : ∃D C, ∀d, D≤d → ∃f,
    IsFirstSide (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) a b) f ∧
    (b-a)*d≤b*height f+correction a b d (L d)+C*unit d ∧
    b*height f+correction a b d (L d)≤(b-a)*d+C*unit d ∧
    AtLeastHalf (torusAdj (d:=d) (n:=tower ((b-a)*d/b))) a b := by
  let K := a+b
  have kp : 0<K := by dsimp [K]; omega
  have compact : a+b≤K*a := Nat.le_mul_of_pos_right _ ap
  obtain ⟨D,low⟩ := BalanceLower.below K
  obtain ⟨A,_,S,_,high⟩ := FineUpper.from_balance K kp
  let B := max 100000 A * (a+b)
  apply prescribed_density a b B ap ab
  refine ⟨D+S+1,fun d hd => ⟨?_,?_⟩⟩
  · intro n hn h
    apply low d n a b (by omega) hn ap (by omega) compact _ .torus
    have small := Nat.mul_le_mul_right (unit d) (Nat.mul_le_mul_right (a+b) (Nat.le_max_left 100000 A))
    exact Nat.le_trans (Nat.add_le_add_left small _) h
  · intro n hn h
    apply FineUpper.half (g:=.torus) (by omega : 0<d) (by omega)
    refine (high d n a b (by omega) hn ap (by omega) compact ?_).1
    have small := Nat.mul_le_mul_right (unit d) (Nat.mul_le_mul_right (a+b) (Nat.le_max_right 100000 A))
    exact Nat.le_trans (Nat.add_le_add_left small _) h

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear

private theorem high_interior (p : UnitReal) (cut : Below p (1/2)) :
    ∃j, 2*(aspectIndex p j+1)<2^j := by
  induction p using Quotient.inductionOn with | _ p =>
  obtain ⟨q,_,ltq,N,hN⟩ := below_rep cut
  let e := (1/2-q)/3
  have ep : 0<e := (Rat.lt_div_iff (by decide)).2 (by grind)
  have split : e*3=1/2-q := Rat.div_mul_cancel (by decide)
  obtain ⟨j,hj⟩ := inv_tends_zero e ep
  let P : UnitReal := Quotient.mk _ p
  let I := realIntervals P
  have lb := (real_brackets P j).1
  change NameLE (constant (Dyadic.lower I j) _) p at lb
  obtain ⟨M,hM⟩ := lb e ep
  have H := hM (M+N) (by omega)
  change Dyadic.lower I j≤p.val (M+N)+e at H
  have Q := hN (M+N) (by omega)
  have width := (Dyadic.bounds I j).2.2.2
  have small := hj j (Nat.le_refl _)
  have upper : Dyadic.upper I j<1/2 := by grind
  have cross := RealCritical.strict_cross (Nat.two_pow_pos j) (by decide : 0<2) upper
  refine ⟨j,?_⟩
  simpa only [Nat.one_mul,Nat.mul_comm _ 2] using cross

private theorem grow_upper (p : UnitReal) (j v : Nat) :
    aspectIndex p (j+v)+1≤2^v*(aspectIndex p j+1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have n := ((realIntervals p).next (j+v)).2
    have cap := Nat.mul_le_mul_left 2 ih
    rw [Nat.pow_succ]
    exact Nat.le_trans n (Nat.le_trans cap (Nat.le_of_eq (by ac_rfl)))

theorem compact (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃K J, 0<K ∧ ∀j, J≤j →
      let a := aspectIndex p j
      let m := 2^j
      0<a ∧ 2*(a+1)<m ∧ m≤K*a ∧ m≤K*(m-2*(a+1)) := by
  obtain ⟨i,low⟩ := first_positive p pos
  obtain ⟨k,hi⟩ := high_interior p small
  let K := 2^i+2^k
  have ip := Nat.two_pow_pos i
  refine ⟨K,i+k,by dsimp [K]; omega,fun j hj => ?_⟩
  let a := aspectIndex p j
  let m := 2^j
  have j₁ : i+(j-i)=j := Nat.add_sub_of_le (by omega)
  have j₂ : k+(j-k)=j := Nat.add_sub_of_le (by omega)
  have e₁ : 2^i*2^(j-i)=m := by rw [←Nat.pow_add,j₁]
  have e₂ : 2^k*2^(j-k)=m := by rw [←Nat.pow_add,j₂]
  have low' := growIndex p i (j-i)
  rw [j₁] at low'
  have la : 2^(j-i)≤a := Nat.le_trans (Nat.le_mul_of_pos_right _ low) low'
  have hi' := grow_upper p k (j-k)
  rw [j₂] at hi'
  have bump := Nat.mul_le_mul_right (2^(j-k)) hi
  rw [Nat.succ_mul,e₂] at bump
  have up := Nat.mul_le_mul_left 2 hi'
  have rearr : 2*(2^(j-k)*(aspectIndex p k+1))=2*(aspectIndex p k+1)*2^(j-k) := by ac_rfl
  rw [rearr] at up
  have gap : 2^(j-k)≤m-2*(a+1) := by dsimp only [a]; omega
  have gpos := Nat.two_pow_pos (j-k)
  refine ⟨Nat.lt_of_lt_of_le (Nat.two_pow_pos _) la,by omega,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq e₁.symm) (Nat.mul_le_mul (by dsimp [K]; omega : 2^i≤K) la)
  · exact Nat.le_trans (Nat.le_of_eq e₂.symm) (Nat.mul_le_mul (by dsimp [K]; omega : 2^k≤K) gap)

private theorem shift_root {a b d l : Nat} (mass : 0<a+b) (bp : 0<b) (small : d*l≤a+b) :
    correction (a+1) (b-1) d l≤correction a b d l+(a+b)+1 := by
  let m := a+b
  let x := a*m*d*l
  have eq : (a+1)+(b-1)=m := by dsimp [m]; omega
  have inc : (a+1)*m*d*l=x+m*(d*l) := by dsimp [x]; grind
  change root ((a+1)*((a+1)+(b-1))*d*l) ≤ root x+m+1
  rw [eq,inc]
  by_cases h : root (x+m*(d*l))≤root x+m+1
  · exact h
  · have rs := root_le_iff.1 (show root x+m+2≤root (x+m*(d*l)) by omega)
    have small' := Nat.mul_le_mul_left m small
    change m*(d*l)≤m*m at small'
    have rootBound := (root_spec x).2
    have cap : (root x+1)^2+m*m≤(root x+m+2)^2 := by
      have gg : (root x+1)^2+m*m≤((root x+1)+m)^2 := by
        simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega
      exact Nat.le_trans gg (Nat.pow_le_pow_left (by omega) _)
    omega

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear

private theorem mesh_orders (p : UnitReal) (j : Nat) :
    let a := aspectIndex p j
    let m := 2^j
    let b := m-a
    ∃ ha : 0<a+b, ∃ hb : 0<a+1+(b-1),
      Le (ofRat _ (rat_unit a b ha)) p ∧ Le p (ofRat _ (rat_unit (a+1) (b-1) hb)) := by
  let I := realIntervals p
  let a := aspectIndex p j
  let m := 2^j
  let b := m-a
  have fit : a<m := I.fit j
  have ml : a+b=m := by dsimp [b]; omega
  have mh : a+1+(b-1)=m := by dsimp [b]; omega
  have mp : 0<m := Nat.two_pow_pos _
  refine ⟨by change 0<a+b; omega,by change 0<a+1+(b-1); omega,?_,?_⟩
  · change Le (ofRat ((a:Rat)/((a+b:Nat):Rat)) _) p
    simpa only [ml] using (real_brackets p j).1
  · change Le p (ofRat (((a+1:Nat):Rat)/((a+1+(b-1):Nat):Rat)) _)
    simpa only [mh] using (real_brackets p j).2

private theorem med_mono {d n : Nat} (adj : Site d n → Site d n → Prop) {p q : UnitReal} (h : Le p q) :
    HalfFills adj p → HalfFills adj q :=
  fun f => le_trans f (probability_mono _ _ _ _ (fillEvent_increasing adj) h)

/-- Arbitrary-real inverse formula. The integer square-root term has an
error below one in the cleared units. The same crossing side satisfies
the estimate at every dyadic precision j≥d for the parameter p. -/
theorem real_height (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃D C, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (torusAdj (d:=d) (n:=n)) p) f ∧
      ∀ j, d≤j →
        let a := aspectIndex p j
        let m := 2^j
        let b := m-a
        let S := correction a b d (L d)
        (b-a)*d≤b*height f+S+C*m*unit d ∧ b*height f+S≤(b-a)*d+C*m*unit d := by
  obtain ⟨K,J,kp,comp⟩ := compact p pos small
  obtain ⟨B,low⟩ := BalanceLower.below K
  obtain ⟨A,_,E,_,high⟩ := FineUpper.from_balance K kp
  let C := max A 100000+5
  obtain ⟨S,hS⟩ := scalar K C kp
  refine ⟨J+B+E+S+2,C+1,fun d hd => ?_⟩
  let P := fun n => HalfFills (torusAdj (d:=d) (n:=n)) p
  have bracket (j : Nat) (hj : d≤j) :
      let a := aspectIndex p j
      let m := 2^j
      let b := m-a
      let R := correction a b d (L d)
      ∃ f, IsFirstSide P f ∧ (b-a)*d≤b*height f+R+(C+1)*m*unit d ∧ b*height f+R≤(b-a)*d+(C+1)*m*unit d := by
    let a := aspectIndex p j
    let m := 2^j
    let b := m-a
    let U := unit d
    let r := correction a b d (L d)
    obtain ⟨ap,fit,dens,gap⟩ := comp j (by omega)
    change 2*(a+1)<m at fit
    change m≤K*a at dens
    change m≤K*(m-2*(a+1)) at gap
    have ml : a+b=m := by dsimp [b]; omega
    have mh : a+1+(b-1)=m := by dsimp [b]; omega
    have ab : a+1≤b-1 := by dsimp [b]; omega
    have rGap : a+b≤K*(b-a) := Nat.le_trans (Nat.le_of_eq ml) (Nat.le_trans gap (Nat.mul_le_mul_left _ (by dsimp [b]; omega)))
    obtain ⟨room,_,up,exp,de⟩ := hS d a b (by omega) (by omega) (by rwa [ml]) rGap
    change r+C*(a+b)*U+2*(a+b)≤(b-a)*d at room
    rw [ml] at room
    have mp : 0<m := Nat.two_pow_pos _
    have dm : d≤m := Nat.le_trans de (Nat.pow_le_pow_right (by decide) hj)
    have shift := shift_root (a:=a) (b:=b) (d:=d) (l:=L d) (by omega) (by omega)
      (by rw [ml]; exact Nat.le_trans exp (Nat.pow_le_pow_right (by decide) hj))
    rw [ml] at shift
    change correction (a+1) (b-1) d (L d)≤r+m+1 at shift
    have mU : m≤m*U := Nat.le_mul_of_pos_right _ up
    have pay : 100000*m*U+2*d+m+1≤C*m*U := by
      have ell := Nat.mul_le_mul_right U (Nat.mul_le_mul_right m (show 100000+5≤C by dsimp [C]; omega))
      have expand : (100000+5)*m*U=100000*m*U+5*(m*U) := by grind
      rw [expand] at ell; omega
    obtain ⟨hl,hh,pL,pU⟩ := mesh_orders p j
    have tests : BalanceTests a b d (L d) (C*m*U) P := by
      constructor
      · intro n hn req passes
        have ref := (halfFills_rational (torusAdj (d:=d) (n:=n)) (a+1) (b-1) hh).1 (med_mono _ pU passes)
        apply low d n (a+1) (b-1) (by omega) hn (by omega) ab (by rw [mh]; exact Nat.le_trans dens (Nat.mul_le_mul_left _ (by omega))) _ .torus ref
        rw [mh]
        change b*height n+r+C*m*U≤(b-a)*d at req
        have hmono := Nat.mul_le_mul_right (height n) (Nat.sub_le b 1)
        have eq : ((b-1)-(a+1))*d+2*d=(b-a)*d := by rw [←Nat.add_mul]; congr 1; omega
        change (b-1)*height n+_+100000*m*U≤_
        omega
      · intro n hn req
        apply med_mono (torusAdj (d:=d) (n:=n)) pL
        apply (halfFills_rational _ a b hl).2
        apply FineUpper.half (g:=.torus) (by omega) (by omega)
        apply (high d n a b (by omega) hn ap (by omega) (by rwa [ml]) ?_).1
        rw [ml]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right U (Nat.mul_le_mul_right m (show A≤C by dsimp [C]; omega))) _) req
    obtain ⟨f,hf,_,_,x,y⟩ := FineInversion.first_crossing P (by omega) (by omega) tests
    have expand : (C+1)*m*U=C*m*U+m*U := by grind
    refine ⟨f,hf,?_,?_⟩
    · change (b-a)*d≤b*height f+r+_; change (b-a)*d≤b*height f+r+_ at x
      change _≤_+(C+1)*m*U; rw [expand]; omega
    · change b*height f+r≤_+(C+1)*m*U; rw [expand]
      change b*height f+r≤(b-a)*d+C*m*U+b at y
      have bm : b≤m := Nat.sub_le _ _
      change b*height f+r≤(b-a)*d+(C*m*U+m*U)
      omega
  obtain ⟨f,hf,_⟩ := bracket d (Nat.le_refl _)
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨g,hg,bounds⟩ := bracket j hj
  exact firstSide_unique hg hf ▸ bounds

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear

/-- The exact floor of ((1−2p)/(1−p))d. Its closed rational cut also
covers the case that the product is an integer. -/
def IsLeadingHeight (p : UnitReal) (d h : Nat) : Prop :=
  h≤d ∧ AtMost p (curveAt h d) ∧ ∀i, i≤d → AtMost p (curveAt i d) → i≤h

private theorem upper_cut {p : UnitReal} {r s : Rat} {hr : Unit r} (ord : Le p (ofRat r hr)) (rs : r≤s) :
    AtMost p s := by
  induction p using Quotient.inductionOn with | _ p =>
  intro e he
  obtain ⟨M,hM⟩ := (ord : NameLE p (constant r hr)) e he
  refine ⟨M,fun i hi => ?_⟩
  have h := hM i hi
  change p.val i≤r+e at h
  grind

theorem leading_exists (p : UnitReal) (d : Nat) (hd : 0<d) (hp : Below p (1/2)) :
    ∃h, IsLeadingHeight p d h := by
  have eq : curveAt 0 d=1/2 := by
    have nz : (d:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hd
    have pp : ((d+d:Nat):Rat)≠0 := by exact_mod_cast (show d+d≠0 by omega)
    change ((d-0:Nat):Rat)/((d+(d-0):Nat):Rat)=1/2
    simp only [Nat.sub_zero]
    have hh := Rat.div_mul_cancel (a:=(d:Rat)) pp
    have hhalf := Rat.div_mul_cancel (a:=(1:Rat)) (b:=2) (by decide)
    have pos : (0:Rat)<((d+d:Nat):Rat) := by exact_mod_cast (show 0<d+d by omega)
    apply Rat.le_antisymm
    · apply (ratio_mono pos (by decide)).2
      rw [Rat.natCast_add]; grind
    · apply (ratio_mono (by decide) pos).2
      rw [Rat.natCast_add]; grind
  have cut : AtMost p (curveAt 0 d) := by
    rw [eq]
    obtain ⟨e,he,h⟩ := hp
    induction p using Quotient.inductionOn with | _ p =>
    intro v hv
    obtain ⟨M,hM⟩ := h v hv
    exact ⟨M,fun i hi => by have z := hM i hi; grind⟩
  obtain ⟨h,h₁,h₂⟩ := Box.exists_max_on (C:=fun i => i≤d ∧ AtMost p (curveAt i d))
    (fun i => i) ⟨0,Nat.zero_le _,cut⟩ d (fun _ hi => hi.1)
  exact ⟨h,h₁.1,h₁.2,fun i hi ci => h₂ i ⟨hi,ci⟩⟩

private theorem tail_transfer {p : UnitReal} {a b d n : Nat} {g : GridKind} (mass : 0<a+b)
    (order : Le (ofRat _ (rat_unit a b mass)) p) (tail : FineUpper.tail g a b d n) :
    AtMost (probability p _ (fun s => ¬fillEvent (g.adj d n) s)) (1/((4^d:Nat):Rat)) := by
  let E := fillEvent (g.adj d n)
  let k := (sites n d).length
  let q := (a:Rat)/((a+b:Nat):Rat)
  let c := ((4^d:Nat):Rat)
  have inc := probability_mono _ _ k E (fillEvent_increasing _) order
  have t := (RealDensity.scaled_eval_iff a b k (4^d) 1 mass (fun s => ¬E s)).2 (by
    simpa only [k,E,Nat.one_mul,sites_length,Nat.mul_comm (4^d)] using tail)
  have cp : 0<c := by dsimp only [c]; exact_mod_cast (Nat.pow_pos (by decide : 0<4) : 0<4^d)
  have rat : eval q k (fun s => ¬E s)≤1/c := by
    apply Rat.le_of_mul_le_mul_right (c:=c) _ cp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt cp),Rat.mul_comm]; exact t
  rw [eval_compl] at rat
  induction p using Quotient.inductionOn with | _ p =>
  change NameLE (eventName (constant q _) k E) (eventName p k E) at inc
  intro e he
  obtain ⟨M,hM⟩ := inc e he
  refine ⟨M,fun i hi => ?_⟩
  have h := hM i hi
  rw [eventName_val,eventName_val] at h
  change eval q k E≤eval (p.val i) k E+e at h
  change (eventName p k (fun s => ¬E s)).val i≤1/c+e
  rw [eventName_val,eval_compl]; grind

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear

private theorem at_floor {p : UnitReal} {d h j : Nat} (hd : 0<d) (floor : IsLeadingHeight p d h)
    (fit : 2*(aspectIndex p j+1)<2^j) :
    let a := aspectIndex p j
    let m := 2^j
    let b := m-a
    ((b-1)-(a+1))*d ≤ (b-1)*(h+1) := by
  let a := aspectIndex p j
  let m := 2^j
  let b := m-a
  have fit' : 2*(a+1)<m := fit
  have mh : a+1+(b-1)=m := by dsimp only [b]; omega
  have H := h+1
  change ((b-1)-(a+1))*d≤(b-1)*(h+1)
  by_cases hi : h+1≤d
  · by_cases already : ((b-1)-(a+1))*d ≤ (b-1)*(h+1)
    · exact already
    · obtain ⟨_,M,_,upper⟩ := mesh_orders p j
      have pcut : AtMost p (curveAt (h+1) d) := by
        apply upper_cut upper
        change ((a+1:Nat):Rat)/((a+1+(b-1):Nat):Rat)≤((d-(h+1):Nat):Rat)/((d+(d-(h+1)):Nat):Rat)
        rw [mh]
        apply (ratio_mono (by exact_mod_cast Nat.two_pow_pos j) (by exact_mod_cast (show 0<d+(d-(h+1)) by omega))).2
        have ab : ((b-1)-(a+1))+(a+1)=b-1 := by dsimp only [b]; omega
        have diff : (d-(h+1))+(h+1)=d := by omega
        have e₁ := congrArg (fun z : Nat => z*d) ab
        have e₂ := congrArg (fun z : Nat => (b-1)*z) diff
        change (((b-1)-(a+1))+(a+1))*d=(b-1)*d at e₁
        rw [Nat.add_mul] at e₁
        change (b-1)*((d-(h+1))+(h+1))=(b-1)*d at e₂
        rw [Nat.mul_add] at e₂
        have e₃ := congrArg (fun z : Nat => z*(d-(h+1))) mh
        change ((a+1)+(b-1))*(d-(h+1))=m*(d-(h+1)) at e₃
        rw [Nat.add_mul] at e₃
        have final : (a+1)*(d+(d-(h+1)))≤(d-(h+1))*m := by
          rw [Nat.mul_add,Nat.mul_comm _ m]; omega
        exact_mod_cast final
      exact False.elim (by have zz := floor.2.2 _ hi pcut; omega)
  · exact Nat.mul_le_mul (Nat.sub_le _ _) (by omega)

private theorem exp_le_tower (h : Nat) : 2^h≤tower h := by
  cases h with
  | zero => decide
  | succ h =>
    rw [tower_succ]
    have strong (k : Nat) : k+1≤tower k := by
      induction k with
      | zero => decide
      | succ k ih => have z := tower_lt_succ k; omega
    exact Nat.pow_le_pow_right (by decide) (strong h)

/-- At the tower of the exact leading height the real product law has
failure probability at most 4^(−d), on both grids. -/
theorem leading_fills (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃D, ∀d, D≤d → ∃h, IsLeadingHeight p d h ∧ ∀g : GridKind,
      AtMost (probability p _ (fun s => ¬fillEvent (g.adj d (tower h)) s)) (1/((4^d:Nat):Rat)) := by
  obtain ⟨K,J,kp,comp⟩ := compact p pos small
  obtain ⟨A,B,E,bp,high⟩ := FineUpper.from_balance K kp
  obtain ⟨S,hS⟩ := scalar K A kp
  obtain ⟨V,v⟩ := Bootstrap.eventual_poly_le_two_pow (B*K) 1
  refine ⟨J+E+S+K*(V+4)+2,fun d hd => ?_⟩
  obtain ⟨h,hh⟩ := leading_exists p d (by omega) small
  refine ⟨h,hh,fun g => ?_⟩
  let a := aspectIndex p d
  let m := 2^d
  let b := m-a
  obtain ⟨ap,fit,dens,gap⟩ := comp d (by omega)
  change 2*(a+1)<m at fit
  change m≤K*a at dens
  change m≤K*(m-2*(a+1)) at gap
  have ml : a+b=m := by dsimp [b]; omega
  have ab : a≤b := by dsimp [b]; omega
  have gap' : m≤K*((b-1)-(a+1)) := by
    have e : m-2*(a+1)=(b-1)-(a+1) := by dsimp only [b]; omega
    rw [←e]; exact gap
  have gf : m≤K*(b-a) := Nat.le_trans gap' (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨_,large,up,_,dm⟩ := hS d a b (by omega) ab (by rwa [ml]) (by rwa [ml])
  rw [ml] at large
  have anchor := at_floor (j:=d) (by omega) hh fit
  change ((b-1)-(a+1))*d≤(b-1)*(h+1) at anchor
  have mpos : 0<m := Nat.two_pow_pos _
  have lin : d≤K*(h+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=m) _ mpos
    calc
      m*d ≤ (K*((b-1)-(a+1)))*d := Nat.mul_le_mul_right _ gap'
      _ = K*(((b-1)-(a+1))*d) := Nat.mul_assoc ..
      _ ≤ K*((b-1)*(h+1)) := Nat.mul_le_mul_left _ anchor
      _ ≤ K*(m*(h+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by dsimp only [b]; omega))
      _ = m*(K*(h+1)) := by ac_rfl
  have hLarge : V+2≤h := by
    by_cases hf : V+2≤h
    · exact hf
    · have lt := Nat.mul_le_mul_left K (show h+1≤V+4 by omega)
      omega
  have cap : B*d≤tower h := by
    calc
      B*d ≤ B*(K*(h+1)) := Nat.mul_le_mul_left B lin
      _ = B*K*(h+1)^1 := by simp [Nat.mul_assoc]
      _ ≤ 2^h := v _ (by omega)
      _ ≤ tower h := exp_le_tower _
  have side : 3≤tower h := Nat.le_trans (by decide : 3≤tower 2) (tower_mono (by omega))
  have balance : (b-a)*d+A*(a+b)*unit d≤b*height (tower h)+correction a b d (L d) := by
    rw [height_tower,ml]
    have split : ((b-1)-(a+1))*d+2*d=(b-a)*d := by rw [←Nat.add_mul]; congr 1; dsimp only [b]; omega
    have cmp := Nat.le_trans anchor (Nat.mul_le_mul_right _ (Nat.sub_le b 1))
    rw [Nat.mul_add,Nat.mul_one] at cmp
    have bm : b≤m := Nat.sub_le _ _
    have ug : m≤m*unit d := Nat.le_mul_of_pos_right _ up
    have expand : (A+4)*m*unit d=A*m*unit d+4*(m*unit d) := by grind
    rw [expand] at large
    change d≤m at dm
    omega
  obtain ⟨mass,_,pL,_⟩ := mesh_orders p d
  apply tail_transfer mass pL
  obtain ⟨tor,box⟩ := high d (tower h) a b (by omega) side ap ab (by rwa [ml]) balance
  cases g with
  | torus => exact tor
  | box => exact box cap

end Bootstrap.FineCrossing
