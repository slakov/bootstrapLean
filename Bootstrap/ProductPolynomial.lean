import Bootstrap.Density

/-! Continuous extension of the finite iid event polynomial to the real unit
interval, constructed as bounded rational Cauchy sequences modulo null
difference. All event probabilities have the same representatives as the
Bernoulli polynomial obtained by conditioning on one seed at a time. -/
namespace Bootstrap.ProductPolynomial

open Bernoulli

def Unit (p : Rat) : Prop := 0≤p ∧ p≤1

def Close (e x y : Rat) : Prop := x≤y+e ∧ y≤x+e

def blend (p f g : Rat) : Rat := (1-p)*f+p*g

theorem blend_unit {p f g : Rat} (hp : Unit p) (hf : Unit f) (hg : Unit g) : Unit (blend p f g) := by
  obtain ⟨p0,p1⟩ := hp
  obtain ⟨f0,f1⟩ := hf
  obtain ⟨g0,g1⟩ := hg
  have hq : 0 ≤ 1-p := by grind
  have a := Rat.mul_nonneg hq f0
  have b := Rat.mul_nonneg p0 g0
  have c := Rat.mul_le_mul_of_nonneg_left f1 hq
  have d := Rat.mul_le_mul_of_nonneg_left g1 p0
  unfold Unit blend
  grind

private theorem product_perturb {e x y z w : Rat} (hp : Unit x) (hw : Unit w)
    (he : 0≤e) (hx : x≤y+e) (hz : z≤w+e) : x*z ≤ y*w+2*e := by
  have h₁ := Rat.mul_le_mul_of_nonneg_left hz hp.1
  have h₂ := Rat.mul_le_mul_of_nonneg_right hx hw.1
  have h₃ := Rat.mul_le_mul_of_nonneg_right hp.2 he
  have h₄ := Rat.mul_le_mul_of_nonneg_left hw.2 he
  grind

private theorem complement_unit {p : Rat} (h : Unit p) : Unit (1-p) := by
  obtain ⟨h₁,h₂⟩ := h
  constructor <;> grind

theorem blend_close {p q f f' g g' e : Rat} (ep : 0≤e)
    (hp : Unit p) (hq : Unit q) (hf : Unit f) (hf' : Unit f') (hg : Unit g) (hg' : Unit g')
    (pq : Close e p q) (ff : Close e f f') (gg : Close e g g') :
    Close (4*e) (blend p f g) (blend q f' g') := by
  obtain ⟨p₁,p₂⟩ := pq
  have a := product_perturb (complement_unit hp) hf' ep
    (by grind : 1-p ≤ 1-q+e) ff.1
  have b := product_perturb hp hg' ep p₁ gg.1
  have c := product_perturb (complement_unit hq) hf ep
    (by grind : 1-q ≤ 1-p+e) ff.2
  have d := product_perturb hq hg ep p₂ gg.2
  unfold Close blend
  grind

open Classical in
noncomputable def eval (p : Rat) : (k : Nat) → (Bits k → Prop) → Rat
  | 0,E => if E (fun i => Fin.elim0 i) then 1 else 0
  | k+1,E => blend p (eval p k (fun u => E (prepend false u))) (eval p k (fun u => E (prepend true u)))

theorem eval_unit {p : Rat} (hp : Unit p) {k : Nat} (E : Bits k → Prop) : Unit (eval p k E) := by
  induction k with
  | zero => simp only [eval]; split <;> constructor <;> decide
  | succ k ih => exact blend_unit hp (ih _) (ih _)

theorem eval_compl (p : Rat) (k : Nat) (E : Bits k → Prop) :
    eval p k (fun s => ¬E s)=1-eval p k E := by
  induction k with
  | zero => by_cases h : E (fun i => Fin.elim0 i) <;> simp [eval,h] <;> grind
  | succ k ih =>
    change blend p (eval p k (fun u => ¬E (prepend false u))) (eval p k (fun u => ¬E (prepend true u)))=1-blend p _ _
    rw [ih (fun u => E (prepend false u)),ih (fun u => E (prepend true u))]
    unfold blend; grind

theorem eval_eq_weight (a b k : Nat) (positive : 0 < a+b) (E : Bits k → Prop) :
    let p := (a:Rat)/((a+b:Nat):Rat)
    ((a+b:Nat):Rat)^k * eval p k E = (weight a b k E : Rat) := by
  let W := ((a+b:Nat):Rat)
  let p := (a:Rat)/W
  have hw : W≠0 := by dsimp only [W]; exact_mod_cast (Nat.ne_of_gt positive)
  have wp : W*p = (a:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel hw
  have wq : W*(1-p) = (b:Rat) := by
    have wh : W = (a:Rat)+b := Rat.natCast_add ..
    grind
  induction k with
  | zero => simp [eval,weight]; split <;> simp
  | succ k ih =>
    have I₁ := ih (fun u => E (prepend false u))
    have I₂ := ih (fun u => E (prepend true u))
    change W^k*eval p k _ = _ at I₁ I₂
    change W^(k+1)*((1-p)*eval p k _+p*eval p k _) = _
    simp only [weight,Rat.natCast_add,Rat.natCast_mul]
    rw [Rat.pow_succ]
    grind

private theorem blend_mono {p f g f' g' : Rat} (hp : Unit p) (hf : f≤f') (hg : g≤g') :
    blend p f g ≤ blend p f' g' := by
  have a := Rat.mul_le_mul_of_nonneg_left hf (complement_unit hp).1
  have b := Rat.mul_le_mul_of_nonneg_left hg hp.1
  unfold blend
  grind

theorem eval_mono {p : Rat} (hp : Unit p) {k : Nat} {E F : Bits k → Prop}
    (sub : ∀ u, E u → F u) : eval p k E ≤ eval p k F := by
  induction k with
  | zero =>
    simp only [eval]
    split <;> split <;> first | decide | exact (by grind)
  | succ k ih => exact blend_mono hp (ih (fun u => sub (prepend false u))) (ih (fun u => sub (prepend true u)))

theorem eval_density_mono {p q : Rat} (hp : Unit p) (hq : Unit q) (pq : p ≤ q)
    {k : Nat} (E : Bits k → Prop) (inc : Increasing E) : eval p k E ≤ eval q k E := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    let E₀ := fun (u : Bits k) => E (prepend false u)
    let E₁ := fun (u : Bits k) => E (prepend true u)
    have hinc (z : Bool) : Increasing (fun (u : Bits k) => E (prepend z u)) := by
      intro u v huv
      apply inc
      exact Fin.cases (fun h => h) huv
    have order : eval q k E₀ ≤ eval q k E₁ := eval_mono hq (fun u => inc _ _
      (Fin.cases (fun _ => rfl) (fun _ h => h)))
    have smaller := blend_mono hp (ih _ (hinc false)) (ih _ (hinc true))
    have h := Rat.mul_nonneg (show 0 ≤ q-p by grind) (show 0 ≤ eval q k E₁-eval q k E₀ by grind)
    apply Rat.le_trans smaller
    change blend p (eval q k E₀) (eval q k E₁) ≤ blend q (eval q k E₀) (eval q k E₁)
    unfold blend
    grind

/-- A name for an arbitrary real number in [0,1]. -/
structure Name where
  val : Nat → Rat
  unit : ∀ i, Unit (val i)
  cauchy : ∀ e : Rat, 0<e → ∃ N, ∀ i j, N≤i → N≤j → Close e (val i) (val j)

/-- Equivalence in the rational Cauchy completion. -/
def Same (p q : Name) : Prop := ∀ e : Rat, 0<e → ∃ N, ∀ i, N≤i → Close e (p.val i) (q.val i)

private theorem same_refl (p : Name) : Same p p := by
  intro e he
  exact ⟨0,fun i _ => by unfold Close; grind⟩

private theorem same_symm {p q : Name} (h : Same p q) : Same q p := by
  intro e he
  obtain ⟨N,hn⟩ := h e he
  exact ⟨N,fun i hi => And.symm (hn i hi)⟩

private theorem same_trans {p q r : Name} (a : Same p q) (b : Same q r) : Same p r := by
  intro e he
  have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have half : e/2+e/2=e := by have := Rat.div_mul_cancel (a := e) (b := 2) (by decide); grind
  obtain ⟨M,hm⟩ := a _ pos
  obtain ⟨N,hn⟩ := b _ pos
  refine ⟨max M N,?_⟩
  intro i hi
  obtain ⟨x,y⟩ := hm i (by omega)
  obtain ⟨z,w⟩ := hn i (by omega)
  unfold Close
  grind

instance : Setoid Name := ⟨Same,⟨same_refl,fun h => same_symm h,fun h k => same_trans h k⟩⟩

/-- The real unit interval, as a quotient by equality of Cauchy limits. -/
abbrev UnitReal := Quotient (inferInstance : Setoid Name)

private noncomputable def blendName (p f g : Name) : Name where
  val i := blend (p.val i) (f.val i) (g.val i)
  unit i := blend_unit (p.unit i) (f.unit i) (g.unit i)
  cauchy := by
    intro e he
    have pos : 0<e/4 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
    obtain ⟨P,hP⟩ := p.cauchy _ pos
    obtain ⟨F,hF⟩ := f.cauchy _ pos
    obtain ⟨G,hG⟩ := g.cauchy _ pos
    refine ⟨P+F+G,?_⟩
    intro i j hi hj
    have h := blend_close (Rat.le_of_lt pos) (p.unit i) (p.unit j) (f.unit i) (f.unit j)
      (g.unit i) (g.unit j) (hP i j (by omega) (by omega)) (hF i j (by omega) (by omega))
      (hG i j (by omega) (by omega))
    exact (show 4*(e/4)=e by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)) ▸ h

private noncomputable def atomName (v : Bool) : Name where
  val _ := if v then 1 else 0
  unit _ := by cases v <;> constructor <;> decide
  cauchy := by intro e he; exact ⟨0,fun i j _ _ => by unfold Close; grind⟩

open Classical in
noncomputable def eventName (p : Name) : (k : Nat) → (Bits k → Prop) → Name
  | 0,E => atomName (decide (E (fun i => Fin.elim0 i)))
  | k+1,E => blendName p (eventName p k (fun u => E (prepend false u))) (eventName p k (fun u => E (prepend true u)))

theorem eventName_val (p : Name) (k : Nat) (E : Bits k → Prop) (i : Nat) :
    (eventName p k E).val i = eval (p.val i) k E := by
  induction k with
  | zero => by_cases h : E (fun i => Fin.elim0 i) <;> simp [eventName,atomName,eval,h]
  | succ k ih => simp only [eventName,blendName,eval,ih]

private theorem blend_same {p q f f' g g' : Name} (a : Same p q) (b : Same f f') (c : Same g g') :
    Same (blendName p f g) (blendName q f' g') := by
  intro e he
  have pos : 0<e/4 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  obtain ⟨P,hP⟩ := a _ pos
  obtain ⟨F,hF⟩ := b _ pos
  obtain ⟨G,hG⟩ := c _ pos
  refine ⟨P+F+G,?_⟩
  intro i hi
  have h := blend_close (Rat.le_of_lt pos) (p.unit i) (q.unit i) (f.unit i) (f'.unit i)
    (g.unit i) (g'.unit i) (hP i (by omega)) (hF i (by omega)) (hG i (by omega))
  exact (show 4*(e/4)=e by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (by decide)) ▸ h

theorem eventName_same {p q : Name} (h : Same p q) (k : Nat) (E : Bits k → Prop) :
    Same (eventName p k E) (eventName q k E) := by
  induction k with
  | zero => exact same_refl _
  | succ k ih => exact blend_same h (ih _) (ih _)

/-- The real iid probability, defined independently of the name of the seed
density. The recursion `eval` identifies its representative polynomial. -/
noncomputable def probability (p : UnitReal) (k : Nat) (E : Bits k → Prop) : UnitReal :=
  Quotient.liftOn p (fun q => Quotient.mk _ (eventName q k E)) (fun _ _ h => Quotient.sound (eventName_same h k E))

end Bootstrap.ProductPolynomial

namespace Bootstrap.ProductPolynomial

private def NameLe (p : Name) (r : Rat) : Prop :=
  ∀ e : Rat, 0<e → ∃ N, ∀ i, N≤i → p.val i ≤ r+e

private theorem NameLe_mono {p q : Name} {r : Rat} (same : Same p q) (lep : NameLe p r) : NameLe q r := by
  intro e he
  have pos : 0<e/2 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have hhalf := Rat.div_mul_cancel (a := e) (b := 2) (by decide)
  obtain ⟨P,hP⟩ := lep _ pos
  obtain ⟨Q,hQ⟩ := same _ pos
  refine ⟨P+Q,?_⟩
  intro i hi
  have a := hP i (by omega)
  have b := (hQ i (by omega)).2
  grind

/-- Closed comparison between a real unit-interval element and a rational. -/
def AtMost (p : UnitReal) (r : Rat) : Prop :=
  Quotient.liftOn p (fun q => NameLe q r) (fun _ _ h =>
    propext ⟨NameLe_mono h,NameLe_mono (same_symm h)⟩)

theorem atMost_of_eventually {p : Name} {r : Rat} (N : Nat) (le : ∀ i, N≤i → p.val i ≤ r) :
    AtMost (Quotient.mk _ p) r := by
  intro e he
  exact ⟨N,fun i hi => by have := le i hi; grind⟩

/-- Strict rational upper cut of a real number in the completion. -/
def Below (p : UnitReal) (r : Rat) : Prop := ∃ e : Rat, 0<e ∧ AtMost p (r-e)

theorem below_rep {p : Name} {r : Rat} (h : Below (Quotient.mk _ p) r) :
    ∃ q : Rat, 0<q ∧ q<r ∧ ∃ N, ∀ i, N≤i → p.val i≤q := by
  obtain ⟨e,he,hb⟩ := h
  change NameLe p (r-e) at hb
  have pos : 0<e/4 := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have split := Rat.div_mul_cancel (a := e) (b := 4) (by decide)
  obtain ⟨D,hD⟩ := hb _ pos
  have hD₀ := hD D (Nat.le_refl _)
  have pos₀ := (p.unit D).1
  exact ⟨r-e/4,by grind,by grind,D,fun i hi => by have hh := hD i hi; grind⟩

/-- Every rational point in the open unit interval has positive integer
infection and health weights. -/
theorem weights_of_rat {p : Rat} (hp : 0≤p) (hu : p≤1) :
    ∃ a b : Nat, 0<a+b ∧ (a:Rat)/((a+b:Nat):Rat)=p := by
  have hpos : 0≤p.num := Rat.num_nonneg.mpr hp
  let a := p.num.toNat
  have natnum : (a : Int)=p.num := Int.toNat_of_nonneg hpos
  have le : a≤p.den := by
    have h := (Rat.le_iff p 1).mp hu
    simp at h
    omega
  refine ⟨a,p.den-a,?_,?_⟩
  · rw [Nat.add_sub_of_le le]; exact Nat.zero_lt_of_ne_zero p.den_nz
  · rw [Nat.add_sub_of_le le]
    have h : (a:Rat)=(p.num:Rat) := by exact_mod_cast natnum
    rw [h]
    simpa only [Rat.divInt_eq_div, Rat.intCast_natCast] using Rat.num_divInt_den p

end Bootstrap.ProductPolynomial

namespace Bootstrap.ProductPolynomial
open Bernoulli

private def constName (r : Rat) (h : Unit r) : Name :=
  ⟨fun _ => r,fun _ => h,fun e he => ⟨0,fun _ _ _ _ => by unfold Close; grind⟩⟩

private theorem ratio_unit {x v : Nat} (bound : x≤v) (pos : 0<v) : Unit ((x:Rat)/(v:Rat)) := by
  have vp : (0:Rat)<v := by exact_mod_cast pos
  have mul := Rat.div_mul_cancel (a:=(x:Rat)) (Rat.ne_of_gt vp)
  constructor
  · apply Rat.le_of_mul_le_mul_right (c:=(v:Rat)) _ vp
    rw [Rat.zero_mul,mul]
    exact Rat.natCast_nonneg
  · apply Rat.le_of_mul_le_mul_right (c:=(v:Rat)) _ vp
    rw [Rat.one_mul,mul]
    exact_mod_cast bound

/-- The expected value of an observable f/v in the finite iid product law,
represented by conditioning on each seed in turn. -/
noncomputable def meanName (p : Name) (v : Nat) (hv : 0<v) :
    (k : Nat) → (f : Bits k → Nat) → (∀s, f s≤v) → Name
  | 0, f, bound => constName ((f (fun i => Fin.elim0 i):Rat)/(v:Rat)) (ratio_unit (bound _) hv)
  | k+1, f, bound =>
    blendName p (meanName p v hv k (fun s => f (prepend false s)) (fun _ => bound _))
      (meanName p v hv k (fun s => f (prepend true s)) (fun _ => bound _))

theorem mean_same {p q : Name} (pq : Same p q) (v : Nat) (hv : 0<v) (k : Nat)
    (f : Bits k → Nat) (bound : ∀s, f s≤v) : Same (meanName p v hv k f bound) (meanName q v hv k f bound) := by
  induction k with
  | zero => exact same_refl _
  | succ k ih => exact blend_same pq (ih _ _) (ih _ _)

/-- Real expectation of an integer-valued observable divided by its
positive normalization v. -/
noncomputable def expectation (p : UnitReal) (v : Nat) (hv : 0<v) (k : Nat)
    (f : Bits k → Nat) (bound : ∀s, f s≤v) : UnitReal :=
  Quotient.liftOn p (fun q => Quotient.mk _ (meanName q v hv k f bound))
    (fun _ _ h => Quotient.sound (mean_same h v hv k f bound))

/-- The expectation polynomial agrees with the normalized finite first moment
at every rational density. -/
theorem meanName_eq_moment (p : Name) (i a b : Nat) (positive : 0<a+b)
    (eq : p.val i=(a:Rat)/((a+b:Nat):Rat)) (v : Nat) (hv : 0<v) (k : Nat)
    (f : Bits k → Nat) (bound : ∀s, f s≤v) :
    ((a+b:Nat):Rat)^k*(v:Rat)*(meanName p v hv k f bound).val i = (moment a b k f:Rat) := by
  let w := ((a+b:Nat):Rat)
  have wn : w≠0 := by dsimp [w]; exact_mod_cast Nat.ne_of_gt positive
  have vn : (v:Rat)≠0 := by exact_mod_cast Nat.ne_of_gt hv
  have wp : w*p.val i=(a:Rat) := by rw [eq,Rat.mul_comm]; exact Rat.div_mul_cancel wn
  have wq : w*(1-p.val i)=(b:Rat) := by
    have h : w = (a:Rat)+b := Rat.natCast_add ..
    grind
  induction k with
  | zero => simp only [Rat.pow_zero,Rat.one_mul,meanName,constName,moment]
            rw [Rat.mul_comm,Rat.div_mul_cancel vn]
  | succ k ih =>
    have off := ih (fun s => f (prepend false s)) (fun s => bound _)
    have on := ih (fun s => f (prepend true s)) (fun s => bound _)
    change w^k*_*_=_ at off on
    change w^(k+1)*_*((1-p.val i)*_ + p.val i*_) = _
    simp only [moment,Rat.pow_succ,Rat.natCast_add,Rat.natCast_mul]
    grind

theorem scaled_mean_iff (p : Name) (i a b : Nat) (positive : 0<a+b)
    (eq : p.val i=(a:Rat)/((a+b:Nat):Rat)) (v : Nat) (hv : 0<v) (k c : Nat)
    (f : Bits k → Nat) (bound : ∀s, f s≤v) :
    (c:Rat)*(meanName p v hv k f bound).val i ≤ 1 ↔ c*moment a b k f≤v*(a+b)^k := by
  let z := (((a+b)^k*v:Nat):Rat)
  let r := (meanName p v hv k f bound).val i
  have zp : (0:Rat)<z := by dsimp [z]; exact_mod_cast Nat.mul_pos (Nat.pow_pos positive (n:=k)) hv
  have zm : z*r = (moment a b k f:Rat) := by
    simpa only [z,r,Rat.natCast_mul,Rat.natCast_pow] using meanName_eq_moment p i a b positive eq v hv k f bound
  have eqm : z*((c:Rat)*r)=(c:Rat)*(moment a b k f:Rat) := by grind
  constructor
  · intro h
    have hh := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt zp)
    change z*((c:Rat)*r)≤z*1 at hh
    rw [eqm,Rat.mul_one] at hh
    dsimp only [z] at hh
    rw [Nat.mul_comm v]
    exact_mod_cast hh
  · intro h
    rw [Nat.mul_comm v] at h
    have lm : (c:Rat)*(moment a b k f:Rat)≤z := by dsimp [z]; exact_mod_cast h
    apply Rat.le_of_mul_le_mul_left (c:=z) _ zp
    change z*((c:Rat)*r)≤z*1
    rwa [eqm,Rat.mul_one]

end Bootstrap.ProductPolynomial
