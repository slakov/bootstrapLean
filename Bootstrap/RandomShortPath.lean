import Bootstrap.ShortPath
import Bootstrap.RealCritical

/-! Lemma 3.2 for an arbitrary random subset. A law assigns a Cauchy
name of a real probability to each event on an arbitrary sample space.
Only finite subadditivity and monotonicity are needed. Multiplicativity
on separated sites is stated as equality in the real completion. -/
namespace Bootstrap.ShortPath
open ProductPolynomial RealCritical

/-- Closed upper cut of a real event probability, allowing bounds above one. -/
def AtMost (x : Name) (q : Rat) : Prop :=
  ∀ e : Rat, 0<e → ∃ N, ∀i, N≤i → x.val i≤q+e

structure ProbabilityLaw (Ω : Type) where
  prob : (Ω → Prop) → Name
  empty : AtMost (prob (fun _ => False)) 0
  mono : ∀ A B, (∀x, A x → B x) → NameLE (prob A) (prob B)
  union : ∀ A B, ∀ e : Rat, 0<e → ∃ N, ∀i, N≤i →
    (prob (fun s => A s ∨ B s)).val i ≤ (prob A).val i+(prob B).val i+e

private theorem split_pos {e : Rat} (h : 0<e) : 0<e/3 :=
  (Rat.lt_div_iff (by decide)).mpr (by simpa using h)

theorem AtMost.weaken {x : Name} {a b : Rat} (h : AtMost x a) (le : a≤b) : AtMost x b := by
  intro e ep
  obtain ⟨N,bound⟩ := h e ep
  exact ⟨N,fun i hi => by have f := bound i hi; grind⟩

theorem AtMost.dominate {x y : Name} {q : Rat} (order : NameLE x y) (upper : AtMost y q) :
    AtMost x q := by
  intro e ep
  obtain ⟨A,cmp⟩ := order _ (split_pos ep)
  obtain ⟨B,bound⟩ := upper _ (split_pos ep)
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  exact ⟨A+B,fun i hi => by have a := cmp i (by omega); have b := bound i (by omega); grind⟩

theorem AtMost.congr {x y : Name} (same : Same x y) (q : Rat) : AtMost x q ↔ AtMost y q :=
  ⟨AtMost.dominate (fun e ep => by obtain ⟨N,h⟩ := same e ep; exact ⟨N,fun i hi => (h i hi).2⟩),
   AtMost.dominate (fun e ep => by obtain ⟨N,h⟩ := same e ep; exact ⟨N,fun i hi => (h i hi).1⟩)⟩

private theorem union_cut {Ω : Type} (law : ProbabilityLaw Ω) {A B : Ω → Prop} {a b : Rat}
    (hA : AtMost (law.prob A) a) (hB : AtMost (law.prob B) b) :
    AtMost (law.prob (fun s => A s ∨ B s)) (a+b) := by
  intro e ep
  have p := split_pos ep
  obtain ⟨G,union⟩ := law.union A B _ p
  obtain ⟨H,low⟩ := hA _ p
  obtain ⟨I,high⟩ := hB _ p
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  exact ⟨G+H+I,fun i hi => by
    have h := union i (by omega); have l := low i (by omega); have u := high i (by omega); grind⟩

private theorem union_cuts {Ω V : Type} (law : ProbabilityLaw Ω) (xs : List V) (E : V → Ω → Prop)
    (q : Rat) (bounds : ∀v ∈ xs, AtMost (law.prob (E v)) q) :
    AtMost (law.prob (fun s => ∃v ∈ xs, E v s)) ((xs.length:Rat)*q) := by
  induction xs with
  | nil =>
    change AtMost _ (0*q)
    rw [Rat.zero_mul]
    exact AtMost.dominate (law.mono _ _ (by rintro w ⟨v,h,_⟩; cases h)) law.empty
  | cons v vs ih =>
    have bound := union_cut law (bounds v (by simp)) (ih (fun u hu => bounds u (List.mem_cons_of_mem _ hu)))
    apply AtMost.dominate (law.mono _ _ (fun s h => ?_))
      (AtMost.weaken bound (by simp only [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]; grind))
    obtain ⟨u,mem,hit⟩ := h
    rcases List.mem_cons.mp mem with eq | contains
    · exact Or.inl (eq ▸ hit)
    · exact Or.inr ⟨u,contains,hit⟩

def marked {Ω V : Type} (S : Ω → V → Prop) (xs : List V) (s : Ω) := ∀v ∈ xs, S s v

/-- Membership events factor jointly on every separated list of vertices. -/
def IndependentSites {Ω V : Type} (law : ProbabilityLaw Ω) (S : Ω → V → Prop)
    (nbr : V → List V) (r : Nat) : Prop :=
  ∀ x xs, (x::xs).Pairwise (fun u v => v ∉ ball nbr r u) → ∀ e : Rat, 0<e → ∃ N, ∀i, N≤i →
    Close e ((law.prob (marked S (x::xs))).val i)
      ((law.prob (fun s => S s x)).val i*(law.prob (marked S xs)).val i)

private theorem multiply_cuts {a b z : Name} {p q : Rat} (hp : Unit p)
    (pa : AtMost a p) (pb : AtMost b q)
    (eq : ∀ e : Rat, 0<e → ∃ N, ∀i, N≤i → Close e (z.val i) (a.val i*b.val i)) :
    AtMost z (p*q) := by
  intro e ep
  have t := split_pos ep
  obtain ⟨A,l⟩ := pa _ t
  obtain ⟨B,h⟩ := pb _ t
  obtain ⟨G,g⟩ := eq _ t
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  refine ⟨A+B+G,fun i hi => ?_⟩
  have f := (g i (by omega)).1
  have step₁ := Rat.mul_le_mul_of_nonneg_right (l i (by omega)) (b.unit i).1
  have step₂ := Rat.mul_le_mul_of_nonneg_left (h i (by omega)) hp.1
  have err₁ := Rat.mul_le_mul_of_nonneg_left (b.unit i).2 (Rat.le_of_lt t)
  have err₂ := Rat.mul_le_mul_of_nonneg_right hp.2 (Rat.le_of_lt t)
  grind

private theorem marked_cuts {Ω V : Type} (law : ProbabilityLaw Ω) (S : Ω → V → Prop)
    {nbr : V → List V} {r : Nat} (ind : IndependentSites law S nbr r) {p : Rat} (hp : Unit p)
    (each : ∀x, AtMost (law.prob (fun s => S s x)) p) (xs : List V)
    (sep : xs.Pairwise (fun u v => v ∉ ball nbr r u)) : AtMost (law.prob (marked S xs)) (p^xs.length) := by
  induction xs with
  | nil =>
    intro e he; refine ⟨0,fun i _ => ?_⟩
    have h := ((law.prob (marked S [])).unit i).2
    simp only [List.length_nil,Rat.pow_zero]; grind
  | cons x xs ih =>
    have cut := multiply_cuts hp (each x) (ih (List.pairwise_cons.mp sep).2) (ind x xs sep)
    simpa only [List.length_cons,Rat.pow_succ,Rat.mul_comm p] using cut

/-- The probability of a far connection is bounded by the number of
listed path prefixes times the product cap for the alternate vertices. -/
theorem random_path_bound {Ω V : Type} (law : ProbabilityLaw Ω) (S : Ω → V → Prop)
    (verts : List V) (nbr : V → List V) {r u D : Nat} (hverts : ∀x, x ∈ verts)
    (hD : ∀x, (nbr x).length≤D) (hr : 0<r) (hu : 0<u)
    (ind : IndependentSites law S nbr r) {p : Rat} (hp : Unit p)
    (each : ∀x, AtMost (law.prob (fun s => S s x)) p) :
    AtMost (law.prob (fun s => FarConnection nbr (S s) ((u-1)*r)))
      (((verts.length*(D+1)^(r*u):Nat):Rat)*p^((u+2)/2)) := by
  let pool := pathPool verts nbr r u
  let m := (u+2)/2
  let E (xs : List V) (s : Ω) := (alternate xs).length=m ∧
    (alternate xs).Pairwise (fun x y => y ∉ ball nbr r x) ∧ marked S (alternate xs) s
  have bound (xs : List V) (_ : xs ∈ pool) : AtMost (law.prob (E xs)) (p^m) := by
    by_cases pass : (alternate xs).length=m ∧ (alternate xs).Pairwise (fun x y => y ∉ ball nbr r x)
    · have cap := marked_cuts law S ind hp each (alternate xs) pass.2
      rw [pass.1] at cap
      exact AtMost.dominate (law.mono _ _ (fun _ h => h.2.2)) cap
    · have cap := AtMost.dominate (law.mono (E xs) _ (fun _ h => pass ⟨h.1,h.2.1⟩)) law.empty
      exact AtMost.weaken cap (Rat.pow_nonneg (n:=m) hp.1)
  have covered : ∀s, FarConnection nbr (S s) ((u-1)*r) → ∃xs ∈ pool, E xs s :=
    fun s h => certificate_cover verts nbr hverts hr hu (S s) h
  have size : (pool.length:Rat)≤((verts.length*(D+1)^(r*u):Nat):Rat) := by exact_mod_cast pool_size verts nbr r u D hD
  exact AtMost.weaken (AtMost.dominate (law.mono _ _ covered) (union_cuts law pool E _ bound))
    (Rat.mul_le_mul_of_nonneg_right size (Rat.pow_nonneg (n:=m) hp.1))

private theorem ratio_power {N M : Nat} (mp : 0<M) (m : Nat) :
    ((N:Rat)/M)^m*((M^m:Nat):Rat)=((N^m:Nat):Rat) := by
  let p := (N:Rat)/M
  have eq : p*M=(N:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr mp))
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.pow_succ,Rat.pow_succ,Rat.natCast_mul]
    change p^m*p*(((M^m:Nat):Rat)*M)=_
    rw [show p^m*p*(((M^m:Nat):Rat)*M)=(p^m*((M^m:Nat):Rat))*(p*M) by grind,eq]
    change p^m*((M^m:Nat):Rat)=((N^m:Nat):Rat) at ih
    rw [ih]

/-- Lemma 3.2 for any real-valued law on any sample space. Write
p=e⁻ᴽ for the common upper bound on the site probabilities. For every
rational upper cut N/M of p with (D+1)^(8t) N/M ≤ 1, the conclusion
gives a rational upper cut W/T of the connection probability satisfying
(W/T)^(8t) ≤ |F|^(8t) (N/M)^a. This is the closed rational-cut
form of the asserted real bound, including equality at the branching limit. -/
theorem arbitrary_short_path {Ω V : Type} (law : ProbabilityLaw Ω) (S : Ω → V → Prop)
    (verts : List V) (nbr : V → List V) {D t a : Nat} (hverts : ∀x, x ∈ verts)
    (hD : ∀x, (nbr x).length≤D) (ht : 0<t) (ha : 0<a)
    (ind : IndependentSites law S nbr (2*t)) (p : Name)
    (site : ∀x, NameLE (law.prob (fun s => S s x)) p) :
    ∀ N M : Nat, 0<M → AtMost p ((N:Rat)/M) → (D+1)^(8*t)*N≤M →
    ∃ W T : Nat, 0<T ∧ AtMost (law.prob (fun s => FarConnection nbr (S s) (a-1))) ((W:Rat)/T) ∧
      W^(8*t)*M^a≤(verts.length*T)^(8*t)*N^a := by
  intro N M mp qcap branch
  let r := 2*t
  let u := (a-1)/r+1
  let m := (u+2)/2
  let B := (D+1)^r
  let T := M^m
  let W := verts.length*(B^u*N^m)
  let q : Rat := (N:Rat)/M
  have rx : 0<r := Nat.mul_pos (by decide) ht
  have ux : 0<u := Nat.zero_lt_succ _
  have bx : 0<B := Nat.pow_pos (by omega)
  have tx : 0<T := Nat.pow_pos mp
  have br : B^4*N≤M := by
    change ((D+1)^r)^4*N≤M
    rw [←Nat.pow_mul,show r*4=8*t by dsimp only [r]; omega]
    exact branch
  have nm : N≤M := Nat.le_trans (by simpa using Nat.mul_le_mul_right N (Nat.pow_pos (n:=4) bx)) br
  have gp := Rat.natCast_pos.mpr mp
  have eq : q*M=(N:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt gp)
  have inUnit : Unit q := by
    constructor <;> apply Rat.le_of_mul_le_mul_right (c:=(M:Rat)) _ gp
    · rw [eq,Rat.zero_mul]; exact Rat.natCast_nonneg
    · rw [eq,Rat.one_mul]; exact_mod_cast nm
  have prefixBound := random_path_bound law S verts nbr hverts hD rx ux ind inUnit (fun x => AtMost.dominate (site x) qcap)
  let C := verts.length*B^u
  have cut : AtMost (law.prob (fun s => FarConnection nbr (S s) ((u-1)*r))) ((C:Rat)*q^m) := by
    simpa only [C,B,Nat.pow_mul] using prefixBound
  have eq' : (C:Rat)*q^m=(W:Rat)/T := by
    have tpos := Rat.natCast_pos.mpr tx
    have close := Rat.div_mul_cancel (a:=(W:Rat)) (Rat.ne_of_gt tpos)
    have msum := ratio_power (N:=N) mp m
    change q^m*(T:Rat)=((N^m:Nat):Rat) at msum
    have e : ((C:Rat)*q^m)*(T:Rat)=(W:Rat) := by
      rw [Rat.mul_assoc,msum]
      dsimp only [C,W]
      simp only [Rat.natCast_mul,Rat.mul_assoc]
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (c:=(T:Rat)) (by rw [e,close]; exact Rat.le_refl) tpos)
      (Rat.le_of_mul_le_mul_right (c:=(T:Rat)) (by rw [e,close]; exact Rat.le_refl) tpos)
  rw [eq'] at cut
  have small : (u-1)*r≤a-1 := by simpa [u] using Nat.div_mul_le_self (a-1) r
  have large : a≤u*r := by
    have eq := Nat.mod_add_div (a-1) r
    have fit := Nat.mod_lt (a-1) rx
    dsimp [u]; rw [Nat.succ_mul,Nat.mul_comm ((a-1)/r) r]; omega
  have hcut := AtMost.dominate (law.mono (fun s => FarConnection nbr (S s) (a-1)) _ (by
    rintro s ⟨x,y,w,bad⟩
    exact ⟨x,y,w,fun h => bad (ball_mono nbr small h)⟩)) cut
  refine ⟨W,T,tx,hcut,?_⟩
  have cleared : W*M^m ≤ (verts.length*T)*(B^u*N^m) := Nat.le_of_eq (by dsimp [W,T]; ac_rfl)
  have arr := distance_arithmetic mp nm large (fourth_arithmetic mp bx br cleared)
  simpa only [show 4*r=8*t by dsimp only [r]; omega] using arr

private theorem caps_approach (p : Name) {q e : Rat} (hu : Unit q) (cut : AtMost p q) (ep : 0<e) :
    ∃ N M : Nat, 0<M ∧ AtMost p ((N:Rat)/M) ∧ (N:Rat)/M≤q ∧ ∃ J, ∀i, J≤i → (N:Rat)/M≤p.val i+e := by
  have t := split_pos ep
  obtain ⟨J,cauchy⟩ := p.cauchy _ t
  let x := p.val J+e/3
  let b := if q≤x then q else x
  have bx : b≤x := by dsimp only [b]; split <;> grind
  have bq : b≤q := by dsimp only [b]; split <;> grind
  have xpos : 0≤x := by have := (p.unit J).1; dsimp only [x]; grind
  have bp : 0≤b := by dsimp only [b]; split <;> first | exact hu.1 | exact xpos
  obtain ⟨N,A,mass,eq⟩ := weights_of_rat bp (Rat.le_trans bq hu.2)
  refine ⟨N,N+A,mass,?_,eq ▸ bq,J,fun i hi => ?_⟩
  · rw [eq]; by_cases cmp : q≤x
    · simpa only [b,if_pos cmp] using cut
    · rw [show b=x from if_neg cmp]
      intro f fp
      refine ⟨J,fun i hi => ?_⟩
      have ord := (cauchy i J hi (Nat.le_refl _)).1
      dsimp only [x]; grind
  · rw [eq]
    have ord := (cauchy J i (Nat.le_refl _) hi).1
    have three := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
    change b≤p.val J+e/3 at bx
    grind

/-- For a common arbitrary real cap p≤(D+1)⁻⁸ᵗ, the rational caps
appearing in the exact exponent estimate approach p from above to every
positive tolerance. The result includes the case of equality in the
entropy condition and a zero site cap. -/
theorem arbitrary_short_path_limit {Ω V : Type} (law : ProbabilityLaw Ω) (S : Ω → V → Prop)
    (verts : List V) (nbr : V → List V) {D t a : Nat} (hverts : ∀x, x ∈ verts)
    (hD : ∀x, (nbr x).length≤D) (ht : 0<t) (ha : 0<a)
    (ind : IndependentSites law S nbr (2*t)) (p : Name)
    (site : ∀x, NameLE (law.prob (fun s => S s x)) p)
    (gap : AtMost p (1/(((D+1)^(8*t):Nat):Rat))) (e : Rat) (ep : 0<e) :
    ∃ N M W T : Nat, 0<M ∧ 0<T ∧ AtMost p ((N:Rat)/M) ∧ (∃J,∀i,J≤i → (N:Rat)/M≤p.val i+e) ∧
      AtMost (law.prob (fun s => FarConnection nbr (S s) (a-1))) ((W:Rat)/T) ∧
      W^(8*t)*M^a≤(verts.length*T)^(8*t)*N^a := by
  let B := (D+1)^(8*t)
  have bp : 0<B := Nat.pow_pos (by omega)
  have bpos := Rat.natCast_pos.mpr bp
  have unit : Unit (1/(B:Rat)) := by
    have cancel := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt bpos)
    constructor <;> apply Rat.le_of_mul_le_mul_right (c:=(B:Rat)) _ bpos
    · rw [Rat.zero_mul,cancel]; decide
    · rw [Rat.one_mul,cancel]; exact_mod_cast (show 1≤B by omega)
  obtain ⟨N,M,mp,cap,order,close⟩ := caps_approach p unit gap ep
  have scaled := (ratio_mono (Rat.natCast_pos.mpr mp) bpos).mp order
  rw [Rat.one_mul,Rat.mul_comm] at scaled
  have br : B*N≤M := by exact_mod_cast scaled
  obtain ⟨W,T,tp,bnd,exp⟩ := arbitrary_short_path law S verts nbr hverts hD ht ha ind p site N M mp cap br
  exact ⟨N,M,W,T,mp,tp,cap,close,bnd,exp⟩

end Bootstrap.ShortPath
