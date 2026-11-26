import Bootstrap.RealLate
import Bootstrap.CompactFirst
import Bootstrap.CompactComponents
import Bootstrap.CompactBox

/-! Exponential late/first-round comparison and expected new infections
for ordinary boxes and tori at arbitrary real seed probability. -/
namespace Bootstrap.LateInfections.Real
open Bernoulli ProductPolynomial RealCritical Multiscale

/-- Order of two positively scaled real quantities, tested on arbitrary
rational Cauchy representatives and every positive rational tolerance. -/
def ScaledLE (a b : Nat) (p q : UnitReal) : Prop :=
  ∀ r s : Name, Quotient.mk _ r=p → Quotient.mk _ s=q → ∀ e : Rat, 0<e →
    ∃ N, ∀ i, N≤i → (a:Rat)*r.val i≤(b:Rat)*s.val i+e

theorem scaledLE_eventually (a b : Nat) (r s : Name) (N : Nat)
    (bound : ∀ i, N≤i → (a:Rat)*r.val i≤(b:Rat)*s.val i) :
    ScaledLE a b (Quotient.mk _ r) (Quotient.mk _ s) := by
  intro u v sameR sameS e ep
  have nearU : Same u r:=Quotient.exact sameR
  have nearV : Same v s:=Quotient.exact sameS
  let z:Rat:=(a:Rat)+(b:Rat)+1
  have an : (0:Rat)≤a:=Rat.natCast_nonneg
  have bn : (0:Rat)≤b:=Rat.natCast_nonneg
  have zp : 0<z:=by dsimp [z]; grind
  let delta:=e/z
  have dp : 0<delta:=(Rat.lt_div_iff zp).mpr (by simpa using ep)
  have fix : delta*z=e:=Rat.div_mul_cancel (Rat.ne_of_gt zp)
  obtain ⟨A,nu⟩:=nearU _ dp
  obtain ⟨B,nv⟩:=nearV _ dp
  refine ⟨A+B+N,?_⟩
  intro i hi
  have x:=Rat.mul_le_mul_of_nonneg_left (nu i (by omega)).1 an
  have y:=Rat.mul_le_mul_of_nonneg_left (nv i (by omega)).2 bn
  have w:=bound i (by omega)
  dsimp only [z] at fix
  grind only

def firstEvent {d n : Nat} (adj : Site d n→Site d n→Prop) (x : Site d n) (s : Inputs d n) :=
  round adj d (seedSet s) 1 x ∧ ¬seedSet s x

def lateEvent {d n : Nat} (adj : Site d n→Site d n→Prop) (x : Site d n) (s : Inputs d n) :=
  closure adj d (seedSet s) x ∧ ¬round adj d (seedSet s) 1 x

noncomputable def average {d n : Nat} (p : UnitReal) (hn : 0<n) (E : Site d n→Inputs d n→Prop) : UnitReal :=
  expectation p (n^d) (Nat.pow_pos hn) _ (eventCount E (sites n d))
    (fun s=>by rw [← sites_length]; exact RealDensity.count_le E _ s)

theorem event_le_of_weight {i a b k I J : Nat} (p : Name) (pos : 0<a+b)
    (eq : p.val i=(a:Rat)/((a+b:Nat):Rat)) (E F : Bits k→Prop) (bound : I*weight a b k E≤J*weight a b k F) :
    (I:Rat)*(eventName p k E).val i≤(J:Rat)*(eventName p k F).val i := by
  let W:=((a+b:Nat):Rat)^k
  have wp : 0<W:=Rat.pow_pos (by exact_mod_cast pos)
  have e :=eval_eq_weight a b k pos E
  have f :=eval_eq_weight a b k pos F
  have hm : (I:Rat)*(weight a b k E:Rat)≤(J:Rat)*(weight a b k F:Rat):=by exact_mod_cast bound
  rw [eventName_val,eventName_val,eq]
  apply Rat.le_of_mul_le_mul_left (c:=W) _ wp
  dsimp only [W]
  rw [←e,←f] at hm
  grind only

private theorem new_split {d n : Nat} (adj : Site d n→Site d n→Prop) (a b : Nat) (x : Site d n) :
    weight a b _ (newlyInfected adj x) = weight a b _ (firstEvent adj x) + weight a b _ (lateEvent adj x) := by
  classical
  simp only [weight_eq_moment,←moment_add]
  apply congrArg (moment a b _)
  funext s
  let A:=seedSet s
  have f : round adj d A 1 x → closure adj d A x := fun h=>⟨1,h⟩
  have i : A x → round adj d A 1 x := fun h=>Or.inl h
  simp only [newlyInfected,firstEvent,lateEvent]
  by_cases hc : closure adj d A x <;> by_cases hr : round adj d A 1 x <;>
    by_cases h : A x <;> simp_all [A,seedSet]

theorem counts_from_site {d n a b C : Nat} (adj : Site d n→Site d n→Prop)
    (site : ∀ x, C*weight a b _ (lateEvent adj x)≤weight a b _ (firstEvent adj x)) :
    let vs:=sites n d
    let E:=moment a b vs.length (eventCount (newlyInfected adj) vs)
    let F:=moment a b vs.length (eventCount (firstEvent adj) vs)
    F≤E ∧ C*E≤(C+1)*F := by
  have point (x : Site d n) :
      weight a b _ (firstEvent adj x)≤weight a b _ (newlyInfected adj x) ∧
      C*weight a b _ (newlyInfected adj x)≤(C+1)*weight a b _ (firstEvent adj x) := by
    rw [new_split,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    have v:=site x
    omega
  dsimp only
  rw [expected_count,expected_count]
  have sum (vs : List (Site d n)) :
      (vs.map (fun x=>weight a b _ (firstEvent adj x))).sum≤(vs.map (fun x=>weight a b _ (newlyInfected adj x))).sum ∧
      C*(vs.map (fun x=>weight a b _ (newlyInfected adj x))).sum≤(C+1)*(vs.map (fun x=>weight a b _ (firstEvent adj x))).sum := by
    induction vs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      have h:=point x
      omega
  exact sum _

theorem mean_le_of_moment {d n i a b I J : Nat} (p : Name) (hn : 0<n) (pos : 0<a+b)
    (eq : p.val i=(a:Rat)/((a+b:Nat):Rat)) (E F : Site d n→Inputs d n→Prop)
    (bound : I*moment a b _ (eventCount E (sites n d))≤J*moment a b _ (eventCount F (sites n d))) :
    let name (X : Site d n→Inputs d n→Prop):=meanName p (n^d) (Nat.pow_pos hn) _ (eventCount X (sites n d))
      (fun s=>by rw [←sites_length]; exact RealDensity.count_le X _ s)
    (I:Rat)*(name E).val i≤(J:Rat)*(name F).val i := by
  let W:=((a+b:Nat):Rat)^(sites n d).length*(n^d:Nat)
  have wp : 0<W:=Rat.mul_pos (Rat.pow_pos (by exact_mod_cast pos)) (by exact_mod_cast Nat.pow_pos hn (n:=d))
  have castBound : (I:Rat)*(moment a b _ (eventCount E (sites n d)):Rat)≤
      (J:Rat)*(moment a b _ (eventCount F (sites n d)):Rat) := by exact_mod_cast bound
  let record (X : Site d n→Inputs d n→Prop):=meanName_eq_moment p i a b pos eq (n^d) (Nat.pow_pos hn) _ (eventCount X (sites n d))
    (fun s=>by rw [←sites_length]; exact RealDensity.count_le X _ s)
  rw [←record E,←record F] at castBound
  apply Rat.le_of_mul_le_mul_left (c:=W) _ wp
  dsimp only [W]
  grind only

/-- Exact finite transfer from a uniform rational estimate of late additions
to the real site probability and the ratio of expected total to first-round
additions. The hypothesis can vary with dimension and approximation index. -/
theorem real_from_site {d n C : Nat} (q : Name) (adj : Site d n→Site d n→Prop) (hn : 0<n)
    (N : Nat) (uniform : ∀ i, N≤i → ∃ a b : Nat, 0<a+b ∧ q.val i=(a:Rat)/((a+b:Nat):Rat) ∧
      ∀ x, C*weight a b _ (lateEvent adj x)≤weight a b _ (firstEvent adj x)) :
    let p:UnitReal:=Quotient.mk _ q
    (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
    ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
    ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj)) := by
  refine ⟨fun x=>scaledLE_eventually _ _ _ _ N ?_,scaledLE_eventually _ _ _ _ N ?_,
    scaledLE_eventually _ _ _ _ N ?_⟩
  · intro i hi
    obtain ⟨a,b,pos,eq,main⟩:=uniform i hi
    exact event_le_of_weight q pos eq _ _ (by simpa only [Nat.one_mul] using main x)
  · intro i hi
    obtain ⟨a,b,pos,eq,main⟩:=uniform i hi
    exact mean_le_of_moment q hn pos eq _ _ (by simpa only [Nat.one_mul] using (counts_from_site adj main).1)
  · intro i hi
    obtain ⟨a,b,pos,eq,main⟩:=uniform i hi
    exact mean_le_of_moment q hn pos eq _ _ (counts_from_site adj main).2


theorem uniform_sites (g : GridKind) (A B H : Nat) (ab : A<B) (hH : 0<H) (n : Nat→Nat)
    (side : ∀ d, (match g with | .box=>2 | .torus=>3)≤n d) (gap : StrictHeightGap A B n) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*weight a b _ (lateEvent (g.adj d (n d)) x)≤weight a b _ (firstEvent (g.adj d (n d)) x) := by
  let T:=fun (a b _ : Nat)=>(A+B)*a≤(a+b)*A
  cases g with
  | torus =>
    obtain ⟨c,D,cp,bound⟩:=first_uniform_from_pairs H hH n side T (by
      obtain ⟨S,pairs⟩:=compact_equivalent A B H (Nat.le_of_lt ab) (by omega) hH n side gap 1
      exact ⟨S,fun a b law d hd ord x=>by simpa using (pairs a b law ord d hd x).1⟩)
    exact ⟨c,D,cp,fun a b law ord d hd x=>bound a b law d hd ord x⟩
  | box =>
    let m (d : Nat):=max 3 (n d)
    have sg : StrictHeightGap A B m := by
      obtain ⟨u,v,S,hv,sep,hg⟩:=gap
      have us : 0<u := by
        have ht:=hg S (Nat.le_refl _)
        have hh:=height_mono (side S)
        rw [show height 2=1 by decide] at hh
        by_cases zero : u=0
        · rw [zero,Nat.zero_mul] at ht
          exact False.elim (Nat.not_le_of_lt (Nat.mul_pos hv (by omega)) ht)
        · omega
      refine ⟨u,v,S+2*v,hv,sep,?_⟩
      intro d hd
      by_cases hn : 3≤n d
      · simpa [m,Nat.max_eq_right hn] using hg d (by omega)
      · have h : m d=3 := Nat.max_eq_left (by omega)
        rw [h,show height 3=2 by decide]
        have u' := Nat.le_mul_of_pos_left d us
        omega
    obtain ⟨c,D,cp,main⟩:=compact_box_from_component H hH m (fun d=>Nat.le_max_left ..) T (fun Z=> by
      obtain ⟨M,S,m2,comp⟩:=component_uniform A B H Z (Nat.le_of_lt ab) (by omega) hH m (fun d=>Nat.le_max_left ..) sg
      exact ⟨M,S,m2,fun a b law d hd order x=>comp a b law order d hd x⟩)
    refine ⟨c,D,cp,?_⟩
    intro a b law order d hd x
    by_cases hn : 3≤n d
    · have eq : m d=n d:=Nat.max_eq_right hn
      have z:=main a b law d hd order
      rw [eq] at z
      exact z x
    · have eq : n d=2 := by have two : 2≤n d:=side d; omega
      have zero : boxLateWeight a b x=0 := by
        unfold boxLateWeight
        rw [←weight_empty a b (sites (n d) d).length]
        apply weight_congr
        intro s
        revert x s
        rw [eq]
        exact fun y v=>⟨binary_no_late (seedSet v) y,False.elim⟩
      change 2^(d/c)*boxLateWeight a b x≤firstRoundWeight boxAdj d x a b
      simp [zero]
  

/-- Proposition 2.5 at every real density in the strict-height-gap range,
for either graph, including the binary box and all boundary sites. -/
theorem first_round_dominates (g : GridKind) (p : UnitReal) (pos : Above p 0) (n : Nat→Nat)
    (side : ∀ d, (match g with | .box=>2 | .torus=>3)≤n d) (gap : RealDensity.StrictGap p n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let adj:=g.adj d (n d)
      let C:=2^(d/c)
      let hn : 0<n d:=by cases g <;> have:=side d <;> simp at this <;> omega
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj)) := by
  induction p using Quotient.inductionOn with | _ q =>
  obtain ⟨A,B,H,N,ab,hH,hg,cover⟩:=compact_anchors q n pos gap
  obtain ⟨c,D,cp,bound⟩:=uniform_sites g A B H ab hH n side hg
  refine ⟨c,D,cp,?_⟩
  intro d hd
  apply real_from_site q _ _ N
  intro i hi
  obtain ⟨a,b,law,order,rat⟩:=cover i hi
  exact ⟨a,b,Nat.lt_of_lt_of_le law.pos (Nat.le_add_right ..),rat,bound a b law order d hd⟩

/-- An independent uninfected centre together with at least d infected
neighbours among 2d iid sites. Its probability is (1-p) times the tail. -/
def centralTest (d : Nat) (s : Bits (2*d+1)) :=
  s 0=false ∧ d≤ones (2*d) (fun i=>s i.succ)

private theorem central_weight (a b d : Nat) :
    weight a b _ (centralTest d)=b*binomialTailWeight a b (2*d) d := by
  rw [weight]
  simp [centralTest,binomialTailWeight]

/-- The first-round fraction on the real torus equals the product of the
uninfected-centre probability and the binomial tail in Proposition 2.5. -/
theorem torus_first_binomial (p : UnitReal) (d n : Nat) (hn : 3≤n) :
    average p (by omega : 0<n) (firstEvent (torusAdj (d:=d))) =
      probability p (2*d+1) (centralTest d) := by
  induction p using Quotient.inductionOn with | _ q =>
  apply Quotient.sound
  let V:=n^d
  let k:=(sites n d).length
  let adj:=torusAdj (d:=d) (n:=n)
  let E:=eventCount (firstEvent adj) (sites n d)
  have vp : 0<V:=Nat.pow_pos (by omega)
  have card : k=V:=sites_length .. 
  have len : 2*d+1≤V := by
    have aux (j : Nat) : 2*j+1≤3^j := by
      induction j with
      | zero => decide
      | succ j ih => rw [Nat.pow_succ]; omega
    exact Nat.le_trans (aux _) (Nat.pow_le_pow_left hn _)
  let name:=meanName q V vp k E (fun s=>by dsimp only [V]; rw [←sites_length]; exact RealDensity.count_le _ _ s)
  have eq (i : Nat) : name.val i=(eventName q _ (centralTest d)).val i := by
    obtain ⟨a,b,pos,rat⟩:=weights_of_rat (q.unit i).1 (q.unit i).2
    let s:=a+b
    let m:=2*d+1
    let R:=weight a b m (centralTest d)
    let F:=R*s^(V-m)
    have fixed (x : Site d n) : weight a b k (firstEvent adj x)=F := by
      change firstRoundWeight torusAdj d x a b=_
      rw [torus_firstRoundWeight d n a b hn]
      dsimp only [F,R,s,m,V]
      rw [central_weight]
    have natEq : moment a b k E=V*F := by
      dsimp only [E]
      rw [expected_count]
      have sum (vs : List (Site d n)) :
          (vs.map (fun x=>weight a b k (firstEvent adj x))).sum=vs.length*F := by
        induction vs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.succ_mul]; rw [fixed,Nat.add_comm]
      exact (sum _).trans (congrArg (· * F) card)
    have del:=meanName_eq_moment q i a b pos rat.symm V vp k E (fun s=>by dsimp only [V]; rw [←sites_length]; exact RealDensity.count_le _ _ s)
    change (s:Rat)^k*(V:Rat)*name.val i=(moment a b k E:Rat) at del
    have event:=eval_eq_weight a b m pos (centralTest d)
    change (s:Rat)^m*eval _ _ _=(R:Rat) at event
    rw [eventName_val,←rat]
    have split : (s:Rat)^k=(s:Rat)^m*(s:Rat)^(V-m) := by simp only [←Rat.natCast_pow,←Rat.natCast_mul,←Nat.pow_add,card,show m+(V-m)=V by dsimp only [m]; omega]
    have sp : (0:Rat)<s:=by exact_mod_cast pos
    have vv : (0:Rat)<V:=by exact_mod_cast vp
    have c : (s:Rat)^k*(V:Rat)*name.val i=(s:Rat)^k*(V:Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) m (centralTest d) := by
      rw [del,natEq,Rat.natCast_mul]
      dsimp only [F]
      rw [Rat.natCast_mul,Rat.natCast_pow,←event,split]
      grind only
    have nz:=Rat.mul_pos (Rat.pow_pos (n:=k) sp) vv
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [c]; exact Rat.le_refl) nz)
      (Rat.le_of_mul_le_mul_left (by rw [c]; exact Rat.le_refl) nz)
  intro eps he
  refine ⟨0,?_⟩
  intro i _
  change Close eps (name.val i) _
  rw [eq]
  have h:= (Rat.add_le_add_left (c:=(eventName q _ (centralTest d)).val i)).mpr (Rat.le_of_lt he)
  rw [Rat.add_zero] at h
  exact ⟨h,h⟩

/-- The polynomial for the healthy centre and independent binomial test. -/
theorem central_binomial_probability (p : Name) (d i : Nat) :
    (eventName p (2*d+1) (centralTest d)).val i =
      (1-p.val i)*eval (p.val i) (2*d) (fun s=>d≤ones (2*d) s) := by
  have zero (k : Nat) : eval (p.val i) k (fun _=>False)=0 := by
    induction k with
    | zero => simp [eval]
    | succ k ih => simp [eval,blend,ih,Rat.add_zero]
  rw [eventName_val,eval]
  simp [centralTest,blend,zero,Rat.add_zero]

/-- The torus expected-fraction conclusion with the binomial reference
appearing directly on both sides of the estimate. -/
theorem torus_expected_binomial (p : UnitReal) (positive : Above p 0) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : RealDensity.StrictGap p n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let E:=average (d:=d) p (by have:=side d; omega : 0<n d) (newlyInfected torusAdj)
      let F:=probability p (2*d+1) (centralTest d)
      let C:=2^(d/c)
      ScaledLE 1 1 F E ∧ ScaledLE C (C+1) E F := by
  obtain ⟨c,D,cp,all⟩:=first_round_dominates .torus p positive n side gap
  refine ⟨c,D,cp,?_⟩
  intro d hd
  have bounds:=(all d hd).2
  change ScaledLE 1 1 (average p _ (firstEvent torusAdj)) _ ∧
    ScaledLE _ _ _ (average p _ (firstEvent torusAdj)) at bounds
  rwa [torus_first_binomial p d _ (side d)] at bounds

end Bootstrap.LateInfections.Real
