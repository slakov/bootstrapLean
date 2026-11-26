import Bootstrap.NaturalGrowth
import Bootstrap.OneSidedReal
import Bootstrap.RealFixedRate

/-! The natural-exponential dimension-growth theorem at arbitrary real
densities. Each starting inequality is assumed at the actual parameter.
Upper dyadic approximants can only reduce the failure of every rectangle. -/
namespace Bootstrap.RealGrowth
open ProductPolynomial RealCritical OneSidedReal Bernoulli Faces NaturalGrowth

/-- A decreasing dyadic rational representation of p, never falling below
a fixed rational lower bound known to hold at p. -/
theorem upper_name (p : UnitReal) (u v : Nat) (hu : 0<u) (floor : Le (rat u v (by omega)) p) :
    ∃ q : Name, Quotient.mk _ q=p ∧ (∀ i l, i≤l → q.val l≤q.val i) ∧
    ∀ i, ∃ a b, ∃ mass : 0<a+b, (a+b)*u≤(u+v)*a ∧ frac a b=q.val i ∧ Le p (rat a b mass) := by
  let I := RealLinear.realIntervals p
  obtain ⟨q,eq,hq⟩ := inside_name p (Dyadic.upper I) (fun i=>⟨(Dyadic.bounds I i).2.1,Rat.le_refl⟩)
  refine ⟨q,eq,fun i l il=>by rw [hq i,hq l]; exact (Dyadic.nested I il).2,?_⟩
  intro i
  obtain ⟨a,b,mass,rep⟩ := weights_of_rat (q.unit i).1 (q.unit i).2
  have top := (RealLinear.real_brackets p i).2
  have ident : rat a b mass=ofRat (Dyadic.upper I i) ⟨Rat.le_trans (Dyadic.bounds I i).1 (Dyadic.bounds I i).2.1,(Dyadic.bounds I i).2.2.1⟩ := by
    unfold rat
    congr 1
    exact rep.trans (hq i)
  change Le p (ofRat (Dyadic.upper I i) _) at top
  have ord : Le p (rat a b mass) := ident ▸ top
  have ratio := const_le (le_trans floor ord)
  have cmp := (ratio_mono (a:=((u+v:Nat):Rat)) (b:=((a+b:Nat):Rat))
    (by exact_mod_cast (show 0<u+v by omega)) (by exact_mod_cast mass)).mp ratio
  have nat : u*(a+b)≤a*(u+v) := by exact_mod_cast cmp
  exact ⟨a,b,mass,by simpa only [Nat.mul_comm] using nat,rep,ord⟩

/-- The actual probability is at most exp(-j/r). Rational upper bounds
on each positive r-th root express this closed comparison in the completion. -/
def RealBound (P : UnitReal) (r j : Nat) : Prop :=
  ∀ m A B, 0<m → 0<B → B^r*(den m)^j≤A^r*(num m)^j → AtMost P ((A:Rat)/(B:Rat))

theorem coefficient {W Z r j m A B : Nat} (h : ExpBound W Z r j) (rp : 0<r)
    (hm : 0<m) (cap : B^r*(den m)^j≤A^r*(num m)^j) : W*B≤Z*A := by
  apply (Nat.pow_le_pow_iff_left (by omega : r≠0)).mp
  apply Nat.le_of_mul_le_mul_right (c:=(num m)^j) _ (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos m)))
  calc
    _ = (W^r*(num m)^j)*B^r := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (Z^r*(den m)^j)*B^r := Nat.mul_le_mul_right _ (h m hm)
    _ = Z^r*(B^r*(den m)^j) := by ac_rfl
    _ ≤ _ := by rw [Nat.mul_pow,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cap

/-- An increasing sequence with a closed rational upper bound has that
bound already at each term. -/
theorem term_le {q : Name} {r : Rat} (mon : ∀ i l, i≤l → q.val i≤q.val l)
    (h : AtMost (Quotient.mk _ q) r) (i : Nat) : q.val i≤r := by
  by_cases yes : q.val i≤r
  · exact yes
  let e := (q.val i-r)/2
  have pos : 0<e := (Rat.lt_div_iff (by decide)).mpr (by grind)
  have half := Rat.div_mul_cancel (a:=q.val i-r) (b:=2) (by decide)
  obtain ⟨N,cut⟩ := h e pos
  have le := cut (i+N) (by omega)
  have inc := mon i (i+N) (by omega)
  dsimp [e] at le
  grind

theorem frequency {q : Name} (mon : ∀ i l, i≤l → q.val l≤q.val i)
    {k ell S : Nat} (w : Fin k → Fin (S+1)) : ∀ i l, i≤l →
    eval (q.val i) _ (RealFixedRate.failure ell w) ≤ eval (q.val l) _ (RealFixedRate.failure ell w) := by
  intro i l il
  obtain ⟨a,b,hab,ab⟩ := weights_of_rat (q.unit l).1 (q.unit l).2
  obtain ⟨u,v,huv,uv⟩ := weights_of_rat (q.unit i).1 (q.unit i).2
  have h := (ratio_mono (a:=((a+b:Nat):Rat)) (b:=((u+v:Nat):Rat))
    (by exact_mod_cast hab) (by exact_mod_cast huv)).mp (by rw [ab,uv]; exact mon i l il)
  have ord : a*(u+v)≤u*(a+b) := by exact_mod_cast h
  rw [←ab,←uv]
  exact RealFixedRate.move a b u v k ell S _ hab huv (Nat.le_refl _) w (by simpa only [Nat.mul_comm] using ord)

theorem transfer_initial (q : Name) (mon : ∀ i l, i≤l → q.val l≤q.val i) (i a b : Nat)
    (mass : 0<a+b) (rep : frac a b=q.val i) {k ell S j T : Nat} (fit : (ell+1)*(2*S+2)^k≤T)
    (base : ∀ w : Fin k → Fin (S+1), RealBound (probability (Quotient.mk _ q) _ (RealFixedRate.failure ell w)) 1 j) :
    ExpBound (maxFailure a b k ell S T) ((a+b)^T) 1 j := by
  intro m hm
  simp only [Nat.pow_one]
  apply maxFailure_mul_le
  intro w
  have bp := Nat.pow_pos (n:=j) (show 0<num m from Nat.pow_pos (Nat.succ_pos m))
  have h := base w m ((den m)^j) ((num m)^j) hm bp (by simp only [Nat.pow_one,Nat.mul_comm,Nat.le_refl])
  have freq := frequency (ell:=ell) mon w
  have up := term_le (q:=eventName q _ (RealFixedRate.failure ell w))
    (fun i l il=>by simp only [eventName_val]; exact freq i l il) h i
  rw [eventName_val,←rep] at up
  exact (RealFixedRate.compare_fraction (Nat.pow_pos mass) bp _ (RealFixedRate.evaluated a b k ell S T mass fit w)).1.mp up

/-- Proposition 3.3, both bounds at the actual real parameter. The fixed
lower reference density may be any positive rational. -/
theorem growth (u v : Nat) (hu : 0<u) :
    ∃ D₀, ∀ d S, D₀≤d → 1000*d≤S → ∀ p : UnitReal, Le (rat u v (by omega)) p →
    ∀ (base : Nat → Nat → Prop) [DecidableRel base], (∀ ell, base 0 ell) →
    (∀ k ell, k+ell≤d → base k ell → ∀ w : Fin k→Fin (S+1),
      RealBound (probability p _ (RealFixedRate.failure ell w)) 1 (100*d)) →
    ∀ k ell n, k+ell≤d → let R := radius d S (Growth.stepsToBase base k ell)
      R≤n →
      (∀ w : Fin k→Fin (R+1), RealBound (probability p _ (RealFixedRate.failure ell w)) 1 (100*d)) ∧
      ∀ w : Fin k→Fin (n+1), RealBound (probability p _ (RealFixedRate.failure ell w)) R (5*d*n) := by
  obtain ⟨E,run⟩ := NaturalGrowth.growth (u+v)
  refine ⟨E+1,?_⟩
  intro d S large wide p lower base inst zero initial k ell n dim R side
  obtain ⟨q,eq,mon,numers⟩ := upper_name p u v hu lower
  rw [←eq] at initial ⊢
  let T := (ell+1)*(2*n+2)^k
  have bounds (i : Nat) : ∃ a b, 0<a+b ∧ frac a b=q.val i ∧
      ExpBound (maxFailure a b k ell R T) ((a+b)^T) 1 (100*d) ∧
      ExpBound (maxFailure a b k ell n T) ((a+b)^T) R (5*d*n) := by
    obtain ⟨a,b,pos,cmp,rep,_⟩ := numers i
    have den : a+b≤(u+v)*a := Nat.le_trans (Nat.le_mul_of_pos_right _ hu) cmp
    have ap : 0<a := by by_cases yes : a=0 <;> simp_all <;> omega
    refine ⟨a,b,pos,rep,?_⟩
    exact run a b d S (by omega) wide ap den base zero (fun k' ell' T' sub yes fit =>
      transfer_initial q mon i a b pos rep fit (initial k' ell' sub yes)) k ell n T dim side (Nat.le_refl _)
  have lift (s r j : Nat) (hr : 0<r) (fit : (ell+1)*(2*s+2)^k≤T) (law : ∀ i, ∃ a b, 0<a+b ∧ frac a b=q.val i ∧
      ExpBound (maxFailure a b k ell s T) ((a+b)^T) r j) (w : Fin k→Fin (s+1)) :
      RealBound (probability (Quotient.mk _ q) _ (RealFixedRate.failure ell w)) r j := by
    intro m A B hm hp cap
    apply atMost_of_eventually (p:=eventName q _ _) 0
    intro i _
    obtain ⟨a,b,mass,rep,bd⟩ := law i
    rw [eventName_val,←rep]
    apply (RealFixedRate.compare_fraction (Nat.pow_pos mass) hp _ (RealFixedRate.evaluated a b k ell s T mass fit w)).1.mpr
    exact Nat.le_trans (Nat.mul_le_mul_right _ (individual_le_max a b k ell s T w)) (coefficient bd hr hm cap)
  have rp : 0<R := by have hR := radius_start (S:=S) (by omega : 0<d) (Growth.stepsToBase base k ell); change S≤R at hR; omega
  have first := lift R 1 (100*d) (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*R+2≤2*n+2) k))
  refine ⟨first (fun i => by obtain ⟨a,b,pos,rep,x,_⟩ := bounds i; exact ⟨a,b,pos,rep,x⟩),?_⟩
  exact lift n R (5*d*n) rp (Nat.le_refl _) (fun i => by obtain ⟨a,b,pos,rep,_,y⟩ := bounds i; exact ⟨a,b,pos,rep,y⟩)

/-- The dimension cutoff is uniform for all p bounded below by any
fixed positive real parameter. -/
theorem growth_real (pMin : UnitReal) (positive : Above pMin 0) :
    ∃ D₀, ∀ d S, D₀≤d → 1000*d≤S → ∀ p : UnitReal, Le pMin p →
    ∀ (base : Nat → Nat → Prop) [DecidableRel base], (∀ ell, base 0 ell) →
    (∀ k ell, k+ell≤d → base k ell → ∀ w : Fin k→Fin (S+1),
      RealBound (probability p _ (RealFixedRate.failure ell w)) 1 (100*d)) →
    ∀ k ell n, k+ell≤d → let R := radius d S (Growth.stepsToBase base k ell)
      R≤n →
      (∀ w : Fin k→Fin (R+1), RealBound (probability p _ (RealFixedRate.failure ell w)) 1 (100*d)) ∧
      ∀ w : Fin k→Fin (n+1), RealBound (probability p _ (RealFixedRate.failure ell w)) R (5*d*n) := by
  obtain ⟨i,ipos⟩ := RealLinear.first_positive pMin positive
  let I := RealLinear.realIntervals pMin
  let u := I.index i
  let v := 2^i-u
  have fit := I.fit i
  change u<2^i at fit
  have hu : 0<u := ipos
  have tot : u+v=2^i := Nat.add_sub_of_le (Nat.le_of_lt fit)
  have low := (RealLinear.real_brackets pMin i).1
  have same : frac u v=Dyadic.lower I i := by unfold frac Dyadic.lower; rw [tot]
  have lo : Le (rat u v (by omega)) pMin := by
    change Le (ofRat (Dyadic.lower I i) _) pMin at low
    unfold rat
    simpa only [same] using low
  obtain ⟨D,apply⟩ := growth u v hu
  exact ⟨D,fun d S large wide p pp => apply d S large wide p (le_trans lo pp)⟩

end Bootstrap.RealGrowth
