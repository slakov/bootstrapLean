import Bootstrap.RealDensity
import Bootstrap.CriticalCut
import Bootstrap.LeadingUpper
import Bootstrap.BoxAboveHalf

/-! Real critical probability of the finite graph, its half-filling law,
and the uniform estimate for the tower curve. -/
namespace Bootstrap.RealCritical
open Bernoulli ProductPolynomial

/-- Rational numbers in the unit interval embed as constant Cauchy names. -/
def constant (r : Rat) (hr : Unit r) : Name :=
  ⟨fun _ => r, fun _ => hr, fun e he => ⟨0,fun _ _ _ _ => by unfold Close; grind⟩⟩

def ofRat (r : Rat) (hr : Unit r) : UnitReal := Quotient.mk _ (constant r hr)

/-- Closed order in the rational Cauchy completion. -/
def NameLE (p q : Name) : Prop := ∀ e : Rat, 0<e → ∃ N, ∀ i, N≤i → p.val i≤q.val i+e

private theorem order_congr_one {p p' q q' : Name} (hp : Same p p') (hq : Same q q') (hh : NameLE p q) : NameLE p' q' := by
  intro e he
  have pos : 0<e/3 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  obtain ⟨P,pP⟩ := hp _ pos
  obtain ⟨Q,pQ⟩ := hq _ pos
  obtain ⟨H,pH⟩ := hh _ pos
  exact ⟨P+Q+H,fun i hi => by
    have a := (pP i (by omega)).2
    have b := (pQ i (by omega)).1
    have c := pH i (by omega)
    grind⟩

def Le (p q : UnitReal) : Prop := Quotient.liftOn₂ p q NameLE (fun _ _ _ _ hp hq =>
  propext ⟨order_congr_one hp hq,order_congr_one (Setoid.symm hp) (Setoid.symm hq)⟩)

theorem le_eventually {p q : Name} (N : Nat) (h : ∀i, N≤i → p.val i≤q.val i) :
    NameLE p q := fun e he => ⟨N,fun i hi => by have := h i hi; grind⟩

theorem le_trans {p q r : UnitReal} (pq : Le p q) (qr : Le q r) : Le p r := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  induction r using Quotient.inductionOn with | _ r =>
  change NameLE p q at pq
  change NameLE q r at qr
  intro e he
  have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have split := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  obtain ⟨P,hP⟩ := pq _ pos
  obtain ⟨Q,hQ⟩ := qr _ pos
  exact ⟨P+Q,fun i hi => by have := hP i (by omega); have := hQ i (by omega); grind⟩

theorem le_antisymm {p q : UnitReal} (pq : Le p q) (qp : Le q p) : p=q := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  apply Quotient.sound
  intro e he
  obtain ⟨P,hP⟩ := (pq : NameLE p q) e he
  obtain ⟨Q,hQ⟩ := (qp : NameLE q p) e he
  exact ⟨P+Q,fun i hi => ⟨hP i (by omega),hQ i (by omega)⟩⟩

theorem ratio_mono {x a y b : Rat} (ha : 0<a) (hb : 0<b) : x/a≤y/b ↔ x*b≤y*a := by
  have h₁ := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt ha)
  have h₂ := Rat.div_mul_cancel (a:=y) (Rat.ne_of_gt hb)
  have p := Rat.mul_pos ha hb
  have e₁ : x/a*(a*b)=x*b := by grind
  have e₂ : y/b*(a*b)=y*a := by grind
  constructor
  · intro h
    have r := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
    rwa [e₁,e₂] at r
  · intro h
    apply Rat.le_of_mul_le_mul_right (c:=a*b) _ p
    rwa [e₁,e₂]

theorem inv_tends_zero (e : Rat) (he : 0<e) :
    ∃ N, ∀ j, N≤j → 1/((2^j:Nat):Rat)≤e := by
  refine ⟨e.den,?_⟩
  intro j hj
  have z : (0:Rat)<((2^j:Nat):Rat) := by exact_mod_cast Nat.two_pow_pos j
  have ed : (0:Rat)<(e.den:Rat) := by exact_mod_cast Nat.zero_lt_of_ne_zero e.den_nz
  have ep : 0<e.num := by have nn := Rat.num_nonneg.mpr (Rat.le_of_lt he); have nz : e.num≠0 := fun h => Rat.ne_of_gt he (Rat.num_eq_zero.mp h); omega
  have ep' : (1:Rat)≤(e.num:Rat) := by exact_mod_cast ep
  have ii : e.den≤2^j := Nat.le_trans hj (Nat.le_of_lt Nat.lt_two_pow_self)
  have ii' : (e.den:Rat)≤((2^j:Nat):Rat) := by exact_mod_cast ii
  have hmul := Rat.mul_le_mul_of_nonneg_right ep' (Rat.le_of_lt z)
  have e_eq : (e.num:Rat)/(e.den:Rat)=e := by simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den e
  rw [←e_eq]
  apply (ratio_mono z ed).2
  rw [Rat.one_mul] at hmul ⊢
  exact Rat.le_trans ii' hmul

namespace Dyadic

/-- Nested dyadic subintervals of the real unit interval. -/
structure Intervals where
  index : Nat → Nat
  fit : ∀j, index j<2^j
  next : ∀j, 2*index j≤index (j+1) ∧ index (j+1)+1≤2*(index j+1)

noncomputable def lower (I : Intervals) (j : Nat) : Rat :=
  (I.index j:Rat)/((2^j:Nat):Rat)

noncomputable def upper (I : Intervals) (j : Nat) : Rat :=
  ((I.index j+1:Nat):Rat)/((2^j:Nat):Rat)

theorem bounds (I : Intervals) (j : Nat) :
    0≤lower I j ∧ lower I j≤upper I j ∧ upper I j≤1 ∧ upper I j-lower I j=1/((2^j:Nat):Rat) := by
  let l := I.index j
  let m := ((2^j:Nat):Rat)
  have mp : 0<m := by dsimp [m]; exact_mod_cast Nat.two_pow_pos j
  have sz : l+1≤2^j := I.fit j
  have su : ((l+1:Nat):Rat)≤m := by dsimp only [m]; exact_mod_cast sz
  have ll : ((l+1:Nat):Rat)=(l:Rat)+1 := by simp
  have lo : lower I j*m=(l:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have up : upper I j*m=((l+1:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have inv : (1/m)*m=1 := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have low : (0:Rat)≤(l:Rat) := Rat.natCast_nonneg
  refine ⟨Rat.le_of_mul_le_mul_right (c:=m) (by rwa [Rat.zero_mul,lo]) mp,Rat.le_of_mul_le_mul_right (c:=m) (by rw [lo,up]; exact_mod_cast Nat.le_succ l) mp,
    Rat.le_of_mul_le_mul_right (c:=m) (by rwa [up,Rat.one_mul]) mp,?_⟩
  change upper I j-lower I j=1/m
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=m) _ mp <;> grind

theorem step (I : Intervals) (j : Nat) :
    lower I j≤lower I (j+1) ∧ upper I (j+1)≤upper I j := by
  have h := I.next j
  have p : (0:Rat)<((2^j:Nat):Rat) := by exact_mod_cast Nat.two_pow_pos j
  have p' : (0:Rat)<((2^(j+1):Nat):Rat) := by exact_mod_cast Nat.two_pow_pos (j+1)
  constructor
  · apply (ratio_mono p p').2
    exact_mod_cast (show I.index j * 2^(j+1) ≤ I.index (j+1)*2^j by
      rw [Nat.pow_succ, Nat.mul_comm (2^j) 2,←Nat.mul_assoc,Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_right _ h.1)
  · apply (ratio_mono p' p).2
    exact_mod_cast (show (I.index (j+1)+1)*2^j ≤ (I.index j+1)*2^(j+1) by
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,←Nat.mul_assoc,Nat.mul_comm _ 2]
      exact Nat.mul_le_mul_right _ h.2)

theorem nested (I : Intervals) {j i : Nat} (le : j≤i) :
    lower I j≤lower I i ∧ upper I i≤upper I j := by
  induction le with
  | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | step h ih => exact ⟨Rat.le_trans ih.1 (step I _).1,Rat.le_trans (step I _).2 ih.2⟩

noncomputable def endpointName (I : Intervals) (right : Bool) : Name where
  val i := if right then upper I i else lower I i
  unit i := by obtain ⟨a,b,c,_⟩ := bounds I i; cases right <;> simp [ProductPolynomial.Unit] <;> grind
  cauchy := by
    intro e he
    obtain ⟨D,hD⟩ := inv_tends_zero e he
    refine ⟨D,?_⟩
    intro i j hi hj
    obtain ⟨_,sl,_,w⟩ := bounds I D
    have a := nested I hi
    have b := nested I hj
    have wl := hD D (Nat.le_refl _)
    have li := (bounds I i).2.1
    have lj := (bounds I j).2.1
    cases right <;> simp only [Bool.false_eq_true,if_false,if_true] <;> unfold Close <;> grind

end Dyadic

private noncomputable def lower {d n : Nat} (adj : Site d n → Site d n → Prop) (j : Nat) : Rat :=
  (lowerDyadicIndex adj j:Rat)/((2^j:Nat):Rat)

private noncomputable def upper {d n : Nat} (adj : Site d n → Site d n → Prop) (j : Nat) : Rat :=
  ((lowerDyadicIndex adj j+1:Nat):Rat)/((2^j:Nat):Rat)

private noncomputable def graphIntervals {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n) : Dyadic.Intervals :=
  ⟨lowerDyadicIndex adj,fun j => (dyadic_bracket adj hd hn j).1,dyadic_nested adj⟩

private theorem bounds {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n) (j : Nat) :
    0≤lower adj j ∧ lower adj j≤upper adj j ∧ upper adj j≤1 ∧ upper adj j-lower adj j=1/((2^j:Nat):Rat) :=
  Dyadic.bounds (graphIntervals adj hd hn) j

private noncomputable def endpointName {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0<d) (hn : 0<n) (right : Bool) : Name :=
  Dyadic.endpointName (graphIntervals adj hd hn) right

/-- Critical density in the real unit interval, constructed by nested dyadic
bisection of the half-filling cut on a nonempty positive-dimensional graph. -/
noncomputable def critical {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0<d) (hn : 0<n) : UnitReal := Quotient.mk _ (endpointName adj hd hn false)

private theorem endpoints_same {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0<d) (hn : 0<n) : Same (endpointName adj hd hn false) (endpointName adj hd hn true) := by
  intro e he
  obtain ⟨D,hD⟩ := inv_tends_zero e he
  refine ⟨D,fun i hi => ?_⟩
  change Close e (lower adj i) (upper adj i)
  obtain ⟨_,lp,_,w⟩ := bounds adj hd hn i
  have err := hD i hi
  unfold Close
  grind

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial Bernoulli

def half : UnitReal := ofRat (1/2) (by
  have h := Rat.div_mul_cancel (a:=1) (b:=2) (by decide)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=2) _ (by decide) <;> simp only [h,Rat.zero_mul,Rat.one_mul] <;> decide)

/-- Half filling for an arbitrary real Bernoulli parameter. -/
def HalfFills {d n : Nat} (adj : Site d n → Site d n → Prop) (p : UnitReal) : Prop :=
  Le half (probability p _ (fillEvent adj))

theorem half_iff_rat {d n : Nat} (adj : Site d n → Site d n → Prop) (a b : Nat) (pos : 0<a+b) :
    AtLeastHalf adj a b ↔ 1/2 ≤ eval ((a:Rat)/((a+b:Nat):Rat)) _ (fillEvent adj) := by
  let z := (((a+b)^(sites n d).length:Nat):Rat)
  let w := (fillWeight adj a b : Rat)
  let r := eval ((a:Rat)/((a+b:Nat):Rat)) (sites n d).length (fillEvent adj)
  have zp : 0<z := by dsimp [z]; exact_mod_cast (Nat.pow_pos pos : 0<(a+b)^(sites n d).length)
  have wz : z*r=w := by simpa only [z,w,r,Rat.natCast_pow] using eval_eq_weight a b _ pos (fillEvent adj)
  have split : (1/2:Rat)*2=1 := Rat.div_mul_cancel (by decide)
  have m := Rat.mul_pos zp (by decide : (0:Rat)<2)
  have ll : (1/2:Rat)*(z*2)=z := by grind
  have rr : r*(z*2)=2*w := by grind
  constructor
  · rintro ⟨_,h⟩
    apply Rat.le_of_mul_le_mul_right (c:=z*2) _ m
    rw [ll,rr]
    dsimp only [z,w]; exact_mod_cast h
  · intro h
    have hh := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt m)
    change (1/2:Rat)*(z*2)≤r*(z*2) at hh
    rw [ll,rr] at hh
    dsimp only [z,w] at hh
    exact ⟨pos,by exact_mod_cast hh⟩

private theorem endpoint_half {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n) (j : Nat) :
    eval (lower adj j) _ (fillEvent adj)<1/2 ∧ 1/2≤eval (upper adj j) _ (fillEvent adj) := by
  obtain ⟨sz,left,right⟩ := dyadic_bracket adj hd hn j
  let l := lowerDyadicIndex adj j
  let m := 2^j
  change l<m at sz
  have mp : 0<m := Nat.two_pow_pos j
  have sl : l+(m-l)=m := by omega
  have sr : l+1+(m-(l+1))=m := by omega
  have liff := half_iff_rat adj l (m-l) (by omega)
  have riff := half_iff_rat adj (l+1) (m-(l+1)) (by omega)
  rw [sl] at liff
  rw [sr] at riff
  exact ⟨by change eval ((l:Rat)/(m:Rat)) _ _ < 1/2; apply Classical.byContradiction; intro h; exact left (liff.2 (by grind)),
    riff.1 right⟩

/-- The actual iid filling probability is exactly one half at the real
critical density. -/
theorem critical_half {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n) :
    probability (critical adj hd hn) _ (fillEvent adj) = half := by
  apply le_antisymm
  · apply le_eventually (p:=eventName (endpointName adj hd hn false) _ _) (q:=constant (1/2) _) 0
    intro i _
    rw [eventName_val]
    exact Rat.le_of_lt (endpoint_half adj hd hn i).1
  · have eq : critical adj hd hn = Quotient.mk _ (endpointName adj hd hn true) := Quotient.sound (endpoints_same adj hd hn)
    rw [eq]
    apply le_eventually (q:=eventName (endpointName adj hd hn true) _ _) (p:=constant (1/2) _) 0
    intro i _
    rw [eventName_val]
    exact (endpoint_half adj hd hn i).2

private noncomputable def minName (p q : Name) : Name where
  val i := if p.val i≤q.val i then p.val i else q.val i
  unit i := by split <;> first | exact p.unit i | exact q.unit i
  cauchy := by
    intro e he
    obtain ⟨P,hP⟩ := p.cauchy e he
    obtain ⟨Q,hQ⟩ := q.cauchy e he
    refine ⟨P+Q,fun i j hi hj => ?_⟩
    obtain ⟨a,b⟩ := hP i j (by omega) (by omega)
    obtain ⟨c,f⟩ := hQ i j (by omega) (by omega)
    split <;> split <;> unfold Close <;> grind

theorem probability_mono (p q : UnitReal) (k : Nat) (E : Bits k → Prop) (inc : Increasing E) (ord : Le p q) :
    Le (probability p k E) (probability q k E) := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  have same : Same p (minName p q) := by
    intro e he
    obtain ⟨D,hD⟩ := (ord : NameLE p q) e he
    refine ⟨D,fun i hi => ?_⟩
    have hh := hD i hi
    dsimp only [minName]
    split <;> unfold Close <;> grind
  have eq : Quotient.mk _ p = Quotient.mk _ (minName p q) := Quotient.sound same
  rw [eq]
  apply le_eventually (p:=eventName (minName p q) k E) (q:=eventName q k E) 0
  intro i _
  rw [eventName_val,eventName_val]
  apply eval_density_mono ((minName p q).unit i) (q.unit i) _ _ inc
  dsimp only [minName]; split <;> grind

/-- The entire real half-filling cut is the closed upper interval with
left endpoint the dyadic critical density. -/
theorem critical_le_iff {d n : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d) (hn : 0<n) (p : UnitReal) :
    Le (critical adj hd hn) p ↔ HalfFills adj p := by
  constructor
  · intro h
    unfold HalfFills
    rw [←critical_half adj hd hn]
    exact probability_mono _ _ _ _ (fillEvent_increasing adj) h
  · intro h
    induction p using Quotient.inductionOn with | _ p =>
    change NameLE (constant (1/2) _) (eventName p _ (fillEvent adj)) at h
    intro e he
    obtain ⟨D,hD⟩ := p.cauchy e he
    refine ⟨D,fun i hi => ?_⟩
    change lower adj i≤p.val i+e
    apply Classical.byContradiction
    intro ng
    let a := eval (lower adj i) _ (fillEvent adj)
    have less : a<1/2 := (endpoint_half adj hd hn i).1
    have eps : 0<(1/2-a)/2 := (Rat.lt_div_iff (by decide)).mpr (by grind)
    obtain ⟨M,hM⟩ := h _ eps
    let j := max D M
    have hv := hM j (Nat.le_max_right ..)
    change 1/2≤(eventName p _ (fillEvent adj)).val j+_ at hv
    rw [eventName_val] at hv
    obtain ⟨leq,_⟩ := hD j i (Nat.le_max_left ..) hi
    have lowUnit := (endpointName adj hd hn false).unit i
    have cmp : eval (p.val j) _ (fillEvent adj) ≤ a := eval_density_mono (p.unit j) lowUnit (by
      change p.val j≤lower adj i; grind) _ (fillEvent_increasing adj)
    have halfdiff := Rat.div_mul_cancel (a:=1/2-a) (b:=2) (by decide)
    grind

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial Bernoulli

def value (x : Fraction) : Rat := (x.num:Rat)/(x.den:Rat)

private theorem belowBy_iff (x y : Fraction) (m : Nat) (hm : 0<m) (hx : 0<x.den) (hy : 0<y.den) :
    belowBy m x y ↔ value x+1/(m:Rat)<value y := by
  let A := (x.den:Rat)
  let B := (y.den:Rat)
  let M := (m:Rat)
  have ap : 0<A := by dsimp [A]; exact_mod_cast hx
  have bp : 0<B := by dsimp [B]; exact_mod_cast hy
  have mp : 0<M := by dsimp [M]; exact_mod_cast hm
  have xpos : value x*A=(x.num:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt ap)
  have ypos : value y*B=(y.num:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt bp)
  have inv : (1/M)*M=1 := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  let z := M*A*B
  have zp : 0<z := Rat.mul_pos (Rat.mul_pos mp ap) bp
  have xeq : (value x+1/M)*z=(M*x.num+A)*B := by dsimp [z]; grind
  have yeq : value y*z=M*y.num*A := by dsimp [z]; grind
  constructor
  · intro h
    have hh : (M*x.num+A)*B<M*y.num*A := by dsimp only [M,A,B]; exact_mod_cast h
    change value x+1/M<value y
    apply Classical.byContradiction
    intro ng
    have rev : value y≤value x+1/M := by grind
    have := Rat.mul_le_mul_of_nonneg_right rev (Rat.le_of_lt zp)
    rw [xeq,yeq] at this
    grind
  · intro h
    have scaled := Rat.mul_lt_mul_of_pos_right h zp
    change (value x+1/M)*z<value y*z at scaled
    rw [xeq,yeq] at scaled
    dsimp only [M,A,B] at scaled
    unfold belowBy
    exact_mod_cast scaled

/-- Closed radius-e interval around the rational point r in the real
completion. The vanishing extra tolerance accommodates every name for an
endpoint of the interval. -/
def Within (p : UnitReal) (r e : Rat) : Prop :=
  ∃ q : Name, Quotient.mk _ q=p ∧ ∀ h : Rat, 0<h → ∃ N, ∀i, N≤i → Close (e+h) (q.val i) r

/-- Uniform convergence of the real critical density to the tower curve.
The same dimension bound applies to all admissible side lengths. -/
theorem uniform_critical (g : GridKind) (m : Nat) (hm : 0<m) :
    ∃D, ∀d, D≤d → ∀ hd : 0<d, ∀n, ∀hn : g.admissible d n,
      Within (critical (g.adj d n) hd (by have := hn.1; omega)) (value (towerCurve d n)) (1/(m:Rat)) := by
  have curve : UniformTowerCurve g := by
    cases g with
    | box => exact Upper.box_curve LeadingUpper.leading_box Upper.box_above_half
    | torus => exact LeadingUpper.torus_transition
  obtain ⟨D,hD⟩ := curve m hm
  refine ⟨D,fun d hd hp n hn => ?_⟩
  have np : 0<n := by have := hn.1; omega
  let adj := g.adj d n
  let r := value (towerCurve d n)
  have den : 0<(towerCurve d n).den := by dsimp [towerCurve]; have := Nat.min_le_right (height n) d; omega
  refine ⟨endpointName adj hp np false,rfl,fun h hh => ?_⟩
  obtain ⟨N,hN⟩ := inv_tends_zero h hh
  refine ⟨N,fun i hi => ?_⟩
  let l := lowerDyadicIndex adj i
  let z := 2^i
  have zp : 0<z := Nat.two_pow_pos i
  obtain ⟨sz,no,yes⟩ := dyadic_bracket adj hp np i
  change l<z at sz
  have sl : l+(z-l)=z := by omega
  have sr : (l+1)+(z-(l+1))=z := by omega
  have lo := (hD d hd hp n hn l (z-l) (by omega)).2
  have up := (hD d hd hp n hn (l+1) (z-(l+1)) (by omega)).1
  rw [sl, belowBy_iff _ _ _ hm den zp] at lo
  rw [sr, belowBy_iff _ _ _ hm zp den] at up
  have low : ¬ r+1/(m:Rat)<lower adj i := fun h => no (lo h)
  have high : ¬ upper adj i+1/(m:Rat)<r := fun h => up h yes
  have width := (bounds adj hp np i).2.2.2
  have small := hN i hi
  change Close (1/(m:Rat)+h) (lower adj i) r
  unfold Close
  grind

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial Bernoulli

private theorem const_order {x y : Rat} (h : ∀ e : Rat, 0<e → x≤y+e) : x≤y := by
  apply Classical.byContradiction
  intro ng
  have eq := Rat.div_mul_cancel (a:=x-y) (b:=2) (by decide)
  have pos : 0<(x-y)/2 := (Rat.lt_div_iff (by decide)).2 (by grind)
  have := h _ pos
  grind

theorem rat_unit (a b : Nat) (pos : 0<a+b) : ProductPolynomial.Unit ((a:Rat)/((a+b:Nat):Rat)) := by
  have hp : (0:Rat)<((a+b:Nat):Rat) := by exact_mod_cast pos
  have hd := Rat.div_mul_cancel (a:=(a:Rat)) (Rat.ne_of_gt hp)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=((a+b:Nat):Rat)) _ hp
  · rw [hd,Rat.zero_mul]; exact Rat.natCast_nonneg
  · rw [hd,Rat.one_mul]; exact_mod_cast Nat.le_add_right a b

theorem halfFills_rational {d n : Nat} (adj : Site d n → Site d n → Prop) (a b : Nat) (pos : 0<a+b) :
    HalfFills adj (ofRat _ (rat_unit a b pos)) ↔ AtLeastHalf adj a b := by
  rw [half_iff_rat adj a b pos]
  let p := (a:Rat)/((a+b:Nat):Rat)
  let x := constant p (rat_unit a b pos)
  change NameLE (constant (1/2) _) (eventName x _ (fillEvent adj)) ↔ _
  constructor
  · intro h
    apply const_order
    intro e he
    obtain ⟨D,hD⟩ := h e he
    have hb := hD D (Nat.le_refl _)
    rw [eventName_val] at hb
    exact hb
  · intro h
    apply le_eventually 0
    intro i _
    rw [eventName_val]
    exact h

/-- A strict lower rational cut on the real parameter. -/
def Above (p : UnitReal) (r : Rat) : Prop :=
  ∃ q : Name, Quotient.mk _ q=p ∧ ∃ e : Rat, 0<e ∧ ∃N, ∀i, N≤i → r+e≤q.val i

theorem above_rep (p : Name) (r : Rat) (h : Above (Quotient.mk _ p) r) :
    ∃ q : Rat, r<q ∧ ∃N, ∀ i, N≤i → q≤p.val i := by
  obtain ⟨q,eq,e,he,D,hD⟩ := h
  have same : Same q p := Quotient.exact eq
  have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  have split := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  obtain ⟨N,hN⟩ := same _ pos
  exact ⟨r+e/2,by grind,D+N,fun i hi => by have a:=hD i (by omega); have b:=(hN i (by omega)).1; grind⟩

theorem strict_cross {a b c d : Nat} (hb : 0<b) (hd : 0<d)
    (h : (a:Rat)/(b:Rat)<(c:Rat)/(d:Rat)) : a*d<c*b := by
  have bp : (0:Rat)<b := by exact_mod_cast hb
  have dp : (0:Rat)<d := by exact_mod_cast hd
  apply Classical.byContradiction
  intro ng
  have nat : c*b≤a*d := by omega
  have rev := (ratio_mono (x:=(c:Rat)) (y:=(a:Rat)) dp bp).2 (by exact_mod_cast nat)
  grind

private theorem rational_parameters (q : Rat) (lo : 0<q) (hi : q<1/2) :
    ∃ a c : Nat, 0<a ∧ 0<c ∧ (a:Rat)/((a+(a+c):Nat):Rat)=q := by
  have sh := Rat.div_mul_cancel (a:=1) (b:=2) (by decide)
  obtain ⟨a,b,pos,eq⟩ := weights_of_rat (Rat.le_of_lt lo) (by grind)
  have ha : 0<a := by
    by_cases az : a=0
    · rw [az] at eq; simp at eq; grind
    · omega
  have hi' : (a:Rat)/((a+b:Nat):Rat)<((1:Nat):Rat)/((2:Nat):Rat) := by rwa [eq]
  have m := strict_cross pos (by decide) hi'
  simp only [Nat.one_mul,Nat.mul_two] at m
  refine ⟨a,b-a,ha,by omega,?_⟩
  rwa [Nat.add_sub_of_le (by omega : a≤b)]

/-- Parameter on the inverse tower curve at height ratio h/t, for h≤t. -/
def curveAt (h t : Nat) : Rat := ((t-h:Nat):Rat)/((t+(t-h):Nat):Rat)

private theorem curve_bounds (h t : Nat) (ht : 0<t) : 0≤curveAt h t ∧ curveAt h t≤1/2 := by
  have hp : 0<t+(t-h) := by omega
  have dp : (0:Rat)<((t+(t-h):Nat):Rat) := by exact_mod_cast hp
  have mul : curveAt h t*((t+(t-h):Nat):Rat)=((t-h:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt dp)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.zero_mul,mul]; exact Rat.natCast_nonneg
  · apply (ratio_mono dp (by decide : (0:Rat)<2)).2
    rw [Rat.one_mul]
    exact_mod_cast (show (t-h)*2≤t+(t-h) by omega)

private theorem lower_slope (a c h t : Nat) (pos : 0<a+(a+c)) (ht : 0<t) (hh : h≤t)
    (ltp : (a:Rat)/((a+(a+c):Nat):Rat)<curveAt h t) : h*(a+c)<c*t := by
  have cross := strict_cross pos (by omega : 0<t+(t-h)) ltp
  have lhs : a*(t+(t-h))=a*t+(t-h)*a := by grind
  have rhs : (t-h)*(a+(a+c))=(t-h)*a+(t-h)*(a+c) := by grind
  have eq : (t-h)*(a+c)+h*(a+c)=(a+c)*t := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hh,Nat.mul_comm]
  rw [lhs,rhs] at cross
  rw [Nat.add_mul] at eq
  omega

private theorem upper_slope (a c h t : Nat) (pos : 0<a+(a+c)) (ht : 0<t) (hh : h≤t)
    (ltp : curveAt h t<(a:Rat)/((a+(a+c):Nat):Rat)) : c*t<h*(a+c) := by
  have cross := strict_cross (by omega : 0<t+(t-h)) pos ltp
  have lhs : a*(t+(t-h))=a*t+(t-h)*a := by grind
  have rhs : (t-h)*(a+(a+c))=(t-h)*a+(t-h)*(a+c) := by grind
  have eq : (t-h)*(a+c)+h*(a+c)=(a+c)*t := by
    rw [←Nat.add_mul,Nat.sub_add_cancel hh,Nat.mul_comm]
  rw [lhs,rhs] at cross
  rw [Nat.add_mul] at eq
  omega

/-- Corollary 1.2 for every real p strictly between zero and one half. For
each rational bracket l/t < ρₚ < u/t in [0,1], expressed by the equivalent
strict upper/lower cuts on p, the first crossing exists in all sufficiently
large dimensions and its height and side satisfy the displayed brackets. -/
theorem first_crossing (p : UnitReal) (l u t : Nat) (ht : 0<t) (hl : l≤t) (hu : u≤t)
    (left : Below p (curveAt l t)) (right : Above p (curveAt u t)) :
    ∃D, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (GridKind.torus.adj d n) p) f ∧
      tower (l*d/t)<f ∧ f≤tower (ceilQuot (u*d) t) ∧ l*d/t<height f ∧ height f≤ceilQuot (u*d) t := by
  induction p using Quotient.inductionOn with | _ p =>
  obtain ⟨qhi,hp,hhi,M,hM⟩ := below_rep left
  obtain ⟨qlo,hlo,N,hN⟩ := above_rep p _ right
  have lp : 0<qlo := by have := (curve_bounds u t ht).1; grind
  have hp' : qhi<1/2 := by have := (curve_bounds l t ht).2; grind
  have lp' : qlo<1/2 := by have a := hM (max M N) (Nat.le_max_left ..); have b := hN (max M N) (Nat.le_max_right ..); grind
  obtain ⟨A,C,hA,hC,eA⟩ := rational_parameters qhi hp hp'
  obtain ⟨B,E,hB,hE,eB⟩ := rational_parameters qlo lp lp'
  have hiord := lower_slope A C l t (by omega) ht hl (eA ▸ hhi)
  have loord := upper_slope B E u t (by omega) ht hu (eB ▸ hlo)
  have posA : 0<A+(A+C) := by omega
  have posB : 0<B+(B+E) := by omega
  have big : C*t<t*(A+C) := by rw [Nat.mul_comm t]; exact Nat.mul_lt_mul_of_pos_right (by omega) ht
  obtain ⟨D₁,h₁⟩ := firstCrossing_of_uniform LeadingUpper.torus_transition A C l t t hA hC ht hiord big
  obtain ⟨D₂,h₂⟩ := firstCrossing_of_uniform LeadingUpper.torus_transition B E 0 u t hB hE ht
    (by rw [Nat.zero_mul]; exact Nat.mul_pos hE ht) loord
  let hi := ofRat _ (rat_unit A (A+C) posA)
  let lo := ofRat _ (rat_unit B (B+E) posB)
  have high : Le (Quotient.mk _ p) hi := le_eventually M (fun i h => eA ▸ hM i h)
  have low : Le lo (Quotient.mk _ p) := le_eventually N (fun i h => eB ▸ hN i h)
  refine ⟨max D₁ D₂,fun d hd => ?_⟩
  obtain ⟨fhi,ph,lb,_,_,_⟩ := h₁ d (by omega)
  obtain ⟨flo,pl,_,ub,_,_⟩ := h₂ d (by omega)
  have transport {n : Nat} {x y : UnitReal} (cmp : Le x y) (pass : HalfFills (GridKind.torus.adj d n) x) :
      HalfFills (GridKind.torus.adj d n) y :=
    le_trans pass (probability_mono x y _ _ (fillEvent_increasing _) cmp)
  have pass : HalfFills (GridKind.torus.adj d flo) (Quotient.mk _ p) :=
    transport low ((halfFills_rational _ B (B+E) posB).2 pl.2.1)
  obtain ⟨f,pf⟩ := exists_firstSide (P:=fun n => HalfFills (GridKind.torus.adj d n) (Quotient.mk _ p)) ⟨flo,pl.1,pass⟩
  have lft : tower (l*d/t)<f := Nat.lt_of_lt_of_le lb (ph.2.2 _ pf.1 ((halfFills_rational _ A (A+C) posA).1 (transport high pf.2.1)))
  have rgt := Nat.le_trans (pf.2.2 _ pl.1 pass) ub
  exact ⟨f,pf,lft,rgt,lt_height_iff.mpr lft,height_le_iff.mpr rgt⟩

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial

/-- Existence of the least side for all sufficiently large dimensions at
every real density strictly between zero and one half. -/
theorem first_crossing_exists (p : UnitReal) (lo : Above p 0) (hi : Below p (1/2)) :
    ∃D, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (GridKind.torus.adj d n) p) f := by
  have left : curveAt 0 1=1/2 := rfl
  have right : curveAt 1 1=0 := by change (0:Rat)/1=0; simpa only [Rat.mul_one] using Rat.div_mul_cancel (a:=0) (b:=1) (by decide)
  obtain ⟨D,h⟩ := first_crossing p 0 1 1 (by decide) (by decide) (by decide) (left ▸ hi) (right ▸ lo)
  exact ⟨D,fun d hd => by obtain ⟨f,hf,_⟩ := h d hd; exact ⟨f,hf⟩⟩

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial

theorem le_total (p q : UnitReal) : Le p q ∨ Le q p := by
  induction p using Quotient.inductionOn with | _ p =>
  induction q using Quotient.inductionOn with | _ q =>
  by_cases ord : NameLE p q
  · exact Or.inl ord
  · apply Or.inr
    apply Classical.byContradiction
    intro rev
    change ¬NameLE q p at rev
    unfold NameLE at ord rev
    simp only [Classical.not_forall,not_exists] at ord rev
    obtain ⟨e,ep,he⟩ := ord
    obtain ⟨f,fp,hf⟩ := rev
    have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using ep)
    have split := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
    obtain ⟨P,hP⟩ := p.cauchy _ pos
    obtain ⟨Q,hQ⟩ := q.cauchy _ pos
    obtain ⟨i,hi,ile⟩ := he (P+Q)
    obtain ⟨j,hj,jle⟩ := hf (P+Q)
    have p₁ := (hP i j (by omega) (by omega)).1
    have q₁ := (hQ j i (by omega) (by omega)).1
    grind

theorem le_zero_left (p : UnitReal) : Le (ofRat 0 (by constructor <;> decide)) p := by
  induction p using Quotient.inductionOn with | _ p =>
  exact le_eventually 0 (fun i _ => (p.unit i).1)

theorem le_one_right (p : UnitReal) : Le p (ofRat 1 (by constructor <;> decide)) := by
  induction p using Quotient.inductionOn with | _ p =>
  exact le_eventually 0 (fun i _ => (p.unit i).2)

theorem dyadic_limits (I : Dyadic.Intervals) (j : Nat) :
    Le (ofRat (Dyadic.lower I j) ((Dyadic.endpointName I false).unit j)) (Quotient.mk _ (Dyadic.endpointName I false)) ∧
    Le (Quotient.mk _ (Dyadic.endpointName I false)) (ofRat (Dyadic.upper I j) ((Dyadic.endpointName I true).unit j)) := by
  constructor
  · exact le_eventually j (fun _ hi => (Dyadic.nested I hi).1)
  · exact le_eventually j (fun i hi => Rat.le_trans (Dyadic.bounds I i).2.1 (Dyadic.nested I hi).2)

end Bootstrap.RealCritical

namespace Bootstrap.RealCritical
open ProductPolynomial

/-- A real density strictly between the curve and one half has a fixed
rational lower bound whose inverse-curve height is still below h/t. -/
theorem above_curve_anchor (p : Name) (h t : Nat) (ht : 0<t) (hh : h≤t)
    (low : Above (Quotient.mk _ p) (curveAt h t)) (high : Below (Quotient.mk _ p) (1/2)) :
    ∃a c N : Nat, 0<a ∧ 0<c ∧ c*t<h*(a+c) ∧
    ∀i,N≤i → (a:Rat)/((a+(a+c):Nat):Rat)≤p.val i := by
  obtain ⟨q,hq,N,lower⟩ := above_rep p _ low
  obtain ⟨v,_,below,M,upper⟩ := below_rep high
  have lo : 0<q := by have e := (curve_bounds h t ht).1; grind
  have hi : q<1/2 := by have e:=lower (N+M) (by omega); have f:=upper (N+M) (by omega); grind
  obtain ⟨a,c,ap,cp,eq⟩ := rational_parameters q lo hi
  exact ⟨a,c,N,ap,cp,by simpa only [Nat.mul_comm] using upper_slope a c h t (by omega) ht hh (eq ▸ hq),
    fun i hi => eq ▸ lower i hi⟩

end Bootstrap.RealCritical
