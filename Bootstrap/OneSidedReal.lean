import Bootstrap.RealAspect

/-! One-sided rational approximations to points of a closed real interval.
Their finite event probabilities and normalized expectations pass to
the limit without any assumption that the observable is monotone. -/
namespace Bootstrap.OneSidedReal
open ProductPolynomial RealCritical RealLinear Bernoulli

def frac (a b : Nat) := (a:Rat)/((a+b:Nat):Rat)
def rat (a b : Nat) (h : 0<a+b) : UnitReal := ofRat (frac a b) (rat_unit a b h)

def lowerBound (K : Nat) := (1:Rat)/(K:Rat)

theorem unitLower (K : Nat) (hK : 0<K) : ProductPolynomial.Unit (lowerBound K) := by
  simpa only [lowerBound,show 1+(K-1)=K by omega] using rat_unit 1 (K-1) (by omega)

def Compact (p : UnitReal) (K : Nat) (hK : 0<K) : Prop :=
  Le (ofRat (lowerBound K) (unitLower K hK)) p ∧ Le p half

/-- For 'above', compare the real p with upper rationals, including its
endpoint if rational. 'Below' uses the reverse closed rational rays. -/
def Side (above : Bool) (p q : UnitReal) := if above then Le p q else Le q p

theorem const_le {x y : Rat} {hx : ProductPolynomial.Unit x} {hy : ProductPolynomial.Unit y}
    (h : Le (ofRat x hx) (ofRat y hy)) : x≤y := by
  apply Classical.byContradiction
  intro ng
  have eq := Rat.div_mul_cancel (a:=x-y) (b:=2) (by decide)
  have pos : 0<(x-y)/2 := (Rat.lt_div_iff (by decide)).2 (by grind)
  obtain ⟨D,hD⟩ := (h : NameLE (constant x hx) (constant y hy)) _ pos
  have cap : x≤y+(x-y)/2 := hD D (Nat.le_refl _)
  grind

theorem const_mono {x y : Rat} {hx : ProductPolynomial.Unit x} {hy : ProductPolynomial.Unit y}
    (h : x≤y) : Le (ofRat x hx) (ofRat y hy) :=
  le_eventually (p:=constant x hx) (q:=constant y hy) 0 (fun _ _ => h)

theorem inside_name (p : UnitReal) (f : Nat→Rat)
    (inside : ∀ j, let I := realIntervals p; Dyadic.lower I j≤f j ∧ f j≤Dyadic.upper I j) :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∀ j, q.val j=f j := by
  let I := realIntervals p
  have tube (j i : Nat) (h : j≤i) : Dyadic.lower I j≤f i ∧ f i≤Dyadic.upper I j := by
    have ii := inside i; have nest := Dyadic.nested I h
    exact ⟨Rat.le_trans nest.1 ii.1,Rat.le_trans ii.2 nest.2⟩
  let q : Name := {
    val := f
    unit := fun j => ⟨Rat.le_trans (Dyadic.bounds I j).1 (inside j).1,
      Rat.le_trans (inside j).2 (Dyadic.bounds I j).2.2.1⟩
    cauchy := by
      intro e he
      obtain ⟨J,hJ⟩ := inv_tends_zero e he
      refine ⟨J,fun i j hi hj => ?_⟩
      have a := tube J i hi; have b := tube J j hj
      have w := (Dyadic.bounds I J).2.2.2; have small := hJ J (Nat.le_refl _)
      unfold Close; grind }
  refine ⟨q,?_,fun _ => rfl⟩
  induction p using Quotient.inductionOn with | _ p =>
  apply Quotient.sound
  intro e he
  have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  have halfE := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  obtain ⟨J,hJ⟩ := inv_tends_zero _ pos
  have w := (Dyadic.bounds I J).2.2.2; have small := hJ J (Nat.le_refl _)
  obtain ⟨lo,hi⟩ := real_brackets (Quotient.mk _ p) J
  change NameLE (constant (Dyadic.lower I J) _) p at lo
  change NameLE p (constant (Dyadic.upper I J) _) at hi
  obtain ⟨A,hA⟩ := lo _ pos
  obtain ⟨B,hB⟩ := hi _ pos
  refine ⟨J+A+B,fun i large => ?_⟩
  have li : Dyadic.lower I J≤p.val i+e/2 := hA i (by omega)
  have ui : p.val i≤Dyadic.upper I J+e/2 := hB i (by omega)
  have middle := tube J i (by omega)
  change Close e (f i) (p.val i)
  unfold Close; grind

/-- Every real point in the compact interval has a rational name on
either prescribed side, with every approximant in the same interval.
Clipping also covers either endpoint, including p=1/2. -/
theorem representation (p : UnitReal) (K : Nat) (hK : 0<K) (compact : Compact p K hK) (above : Bool) :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∀ i, ∃ a b : Nat, ∃ ha : 0<a,
      a≤b ∧ a+b≤K*a ∧ frac a b=q.val i ∧ Side above p (rat a b (by omega)) := by
  let I := realIntervals p
  let l := lowerBound K
  let h := (1/2:Rat)
  let f (i : Nat) := if above then (if Dyadic.upper I i≤h then Dyadic.upper I i else h)
    else (if Dyadic.lower I i≤l then l else Dyadic.lower I i)
  have between : l≤h := const_le (le_trans compact.1 compact.2)
  have bds (i : Nat) : Dyadic.lower I i≤h ∧ l≤Dyadic.upper I i := by
    obtain ⟨lo,hi⟩ := real_brackets p i
    exact ⟨const_le (le_trans lo compact.2),const_le (le_trans compact.1 hi)⟩
  have inside (i : Nat) : Dyadic.lower I i≤f i ∧ f i≤Dyadic.upper I i := by
    have lhi := (Dyadic.bounds I i).2.1
    have caps := bds i
    cases above <;> simp only [f,Bool.false_eq_true,if_false,if_true] <;> split <;> grind
  obtain ⟨q,eq,values⟩ := inside_name p f inside
  refine ⟨q,eq,fun i => ?_⟩
  have limits : l≤f i ∧ f i≤h := by
    have caps := bds i
    cases above <;> simp only [f,Bool.false_eq_true,if_false,if_true] <;> split <;> grind
  obtain ⟨a,b,mass,fr⟩ := weights_of_rat (q.unit i).1 (q.unit i).2
  have fEq : frac a b=f i := fr.trans (values i)
  have bp : (0:Rat)<((a+b:Nat):Rat) := by exact_mod_cast mass
  have kpos : (0:Rat)<(K:Rat) := by exact_mod_cast hK
  have dlo : a+b≤K*a := by
    have lb : (1:Rat)/(K:Rat)≤(a:Rat)/((a+b:Nat):Rat) := by rw [←fEq] at limits; exact limits.1
    have cross := (ratio_mono kpos bp).1 lb
    rw [Rat.one_mul,Rat.mul_comm] at cross
    exact_mod_cast cross
  have dhi : a≤b := by
    have ub : (a:Rat)/((a+b:Nat):Rat)≤1/2 := by rw [←fEq] at limits; exact limits.2
    have cross := (ratio_mono bp (by decide : (0:Rat)<2)).1 ub
    rw [Rat.one_mul] at cross
    have hh : a*2≤a+b := by exact_mod_cast cross
    omega
  have ap : 0<a := by
    by_cases z : a=0
    · rw [z,Nat.mul_zero] at dlo; omega
    · omega
  refine ⟨a,b,ap,dhi,dlo,fr,?_⟩
  obtain ⟨lo,hi⟩ := real_brackets p i
  have uu := Dyadic.bounds I i
  have lu : ProductPolynomial.Unit (Dyadic.lower I i) := ⟨uu.1,Rat.le_trans uu.2.1 uu.2.2.1⟩
  have ru : ProductPolynomial.Unit (Dyadic.upper I i) := ⟨Rat.le_trans uu.1 uu.2.1,uu.2.2.1⟩
  cases above
  · change Le (ofRat _ _) p
    by_cases ord : Dyadic.lower I i≤l
    · have val : frac a b=l := fEq.trans (by simp [f,ord])
      rw [show ofRat (frac a b) (rat_unit a b mass)=ofRat l (unitLower K hK) by congr 1]
      exact compact.1
    · have val : frac a b=Dyadic.lower I i := fEq.trans (by simp [f,ord])
      change Le (ofRat (frac a b) _) p
      rw [show ofRat (frac a b) (rat_unit a b mass)=ofRat (Dyadic.lower I i) lu by congr 1]
      exact lo
  · change Le p (ofRat _ _)
    by_cases ord : Dyadic.upper I i≤h
    · have val : frac a b=Dyadic.upper I i := fEq.trans (by simp [f,ord])
      rw [show ofRat (frac a b) (rat_unit a b mass)=ofRat (Dyadic.upper I i) ru by congr 1]
      exact hi
    · have val : frac a b=h := fEq.trans (by simp [f,ord])
      rw [show ofRat (frac a b) (rat_unit a b mass)=half by unfold half; congr 1]
      exact compact.2

/-- A closed one-sided parameter test, expressed by its rational cuts within
the compact interval. Coincident endpoints are included. -/
def Cut (above : Bool) (K : Nat) (p : UnitReal) (test : Nat→Nat→Prop) :=
  ∀ a b (ha : 0<a), a≤b → a+b≤K*a → Side above p (rat a b (by omega)) → test a b

private theorem div_bound {v : Rat} {h c : Nat} (hc : 0<c) (hh : (c:Rat)*v≤(h:Rat)) :
    v≤(h:Rat)/(c:Rat) := by
  have pos : (0:Rat)<c := by exact_mod_cast hc
  apply Rat.le_of_mul_le_mul_right (c:=(c:Rat)) _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm]
  exact hh

/-- Transfer a finite-event upper bound from a rational cut to real p. -/
theorem event_bound {p : UnitReal} {K c h : Nat} {above : Bool} (hK : 0<K)
    (compact : Compact p K hK) (hc : 0<c) {N : Nat} (E : Bits N→Prop)
    (bound : Cut above K p (fun a b => c*weight a b N E≤h*(a+b)^N)) :
    AtMost (probability p N E) ((h:Rat)/(c:Rat)) := by
  obtain ⟨q,eq,vals⟩ := representation p K hK compact above
  rw [←eq]
  apply atMost_of_eventually (p:=eventName q N E) 0
  intro i _
  obtain ⟨a,b,ha,ab,range,eqv,side⟩ := vals i
  have raw := bound a b ha ab range side
  have scaled :=  (RealDensity.scaled_eval_iff a b N c h (by omega) E).2 raw
  rw [eventName_val,←eqv]
  exact div_bound hc scaled

/-- Transfer a normalized expectation bound for any finite-valued function. -/
theorem mean_bound {p : UnitReal} {K c h : Nat} {above : Bool} (hK : 0<K)
    (compact : Compact p K hK) (hc : 0<c) {N v : Nat} (hv : 0<v)
    (f : Bits N→Nat) (cap : ∀s, f s≤v)
    (bound : Cut above K p (fun a b => c*moment a b N f≤h*v*(a+b)^N)) :
    AtMost (expectation p v hv N f cap) ((h:Rat)/(c:Rat)) := by
  obtain ⟨q,eq,vals⟩ := representation p K hK compact above
  rw [←eq]
  apply atMost_of_eventually (p:=meanName q v hv N f cap) 0
  intro i _
  obtain ⟨a,b,ha,ab,range,eqv,side⟩ := vals i
  have raw := bound a b ha ab range side
  have law := meanName_eq_moment q i a b (by omega) eqv.symm v hv N f cap
  let z := (((a+b)^N*v:Nat):Rat)
  have zp : 0<z := by dsimp only [z]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega : 0<a+b) (n:=N)) hv
  have clear : z*(meanName q v hv N f cap).val i=(moment a b N f:Rat) := by
    simpa only [z,Rat.natCast_mul,Rat.natCast_pow] using law
  have scaled : (c:Rat)*(moment a b N f:Rat) ≤ (h:Rat)*z := by
    dsimp only [z]
    exact_mod_cast (show c*moment a b N f ≤h*((a+b)^N*v) from by
      rw [Nat.mul_comm ((a+b)^N),←Nat.mul_assoc]; exact raw)
  apply div_bound hc
  apply Rat.le_of_mul_le_mul_right (c:=z) _ zp
  grind only

end Bootstrap.OneSidedReal
