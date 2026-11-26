import Bootstrap.OneSidedReal
import Bootstrap.FineLocal
import Bootstrap.FineLowerBalance
import Bootstrap.FineUpper

/-! Local filling, the lower bound, and sufficient height at arbitrary
real densities. The one-sided rational cuts express the threshold tests
on the compact real interval, including equality at either endpoint. -/
namespace Bootstrap.RealFine
open OneSidedReal ProductPolynomial Bernoulli Faces FineSchedule FineScale

noncomputable def modelProbability {k n ell : Nat} (p : UnitReal)
    (E : (Node k n ell→Bool)→Prop) : UnitReal :=
  probability p (enumNodes k n ell).length (fun b => E (fun z => b (idx z)))

private theorem model_bound {p : UnitReal} {k n ell K c : Nat} {dir : Bool} (hK : 0<K)
    (compact : Compact p K hK) (hc : 0<c) (E : (Node k n ell→Bool)→Prop)
    (bound : Cut dir K p (fun a b => modelWeight a b E*c≤(a+b)^inputCount k n ell)) :
    AtMost (modelProbability p E) (1/(c:Rat)) := by
  apply event_bound (h:=1) (above:=dir) hK compact hc
  intro a b ha ab range side
  have h := bound a b ha ab range side
  simpa only [Nat.one_mul,enum_length,Nat.mul_comm c,modelWeight] using h

/-- Lemma 4.4 for arbitrary p in [1/K,1/2]. The variance test is closed
on the upper rational side, and the observation time is independent of p. -/
theorem local_filling (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell, S≤s → s=k+ell → s≤K*k →
    ∀ p : UnitReal, Compact p K hK →
    Cut true K p (fun a b => ((a+b)*k-a*(2*k+ell))^2≤a*b*(2*k+ell)*(L s-FineLocal.margin K)) →
    let t := stages (L s)+1
    t≤height s+3 ∧ t≤((L s).log2+1).log2+7 ∧
    (∀ n, 3≤n → ∀ x : Site k n, AtMost
      (modelProbability p (fun bits : Node k n ell→Bool => ¬BaseEstimate.torusProcess bits t (physical ell x)))
        (1/((2^errorExponent s:Nat):Rat))) ∧
    (∀ n, 3≤n → ∀ lo hi x : Site k n, (∀ i, (lo i).val<(hi i).val) → rectangle lo hi x →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) → AtMost
      (modelProbability p (fun bits : Node k n ell→Bool => ¬faceProcess (rectangle lo hi) bits t (physical ell x)))
        (1/((2^errorExponent s:Nat):Rat))) := by
  obtain ⟨S,reg⟩ := FineLocal.local_filling K hK
  refine ⟨S,?_⟩
  intro s k ell hs size dim p compact condition t
  have result (a b : Nat) (ha : 0<a) (ab : a≤b) (range : a+b≤K*a) (side : Side true p (rat a b (by omega))) :=
    reg s k ell a b hs size dim ha ab range (condition a b ha ab range side)
  obtain ⟨q,_,all⟩ := representation p K hK compact true
  obtain ⟨a,b,ha,ab,den,_,side⟩ := all 0
  have ref := result a b ha ab den side
  refine ⟨ref.1,ref.2.1,?_,?_⟩
  · intro n hn x
    apply model_bound (dir:=true) hK compact (Nat.two_pow_pos _)
    exact fun a b ha ab den side => (result a b ha ab den side).2.2.1 n hn x
  · intro n hn lo hi x wide hx pad
    apply model_bound (dir:=true) hK compact (Nat.two_pow_pos _)
    exact fun a b ha ab den side => (result a b ha ab den side).2.2.2 n hn lo hi x wide hx pad

/-- Proposition 4.3 on both graphs. The expectation is the real expectation
of the fraction of newly infected sites under the original seed law. -/
theorem lower (K A : Nat) (hK : 0<K) :
    ∃ D, ∀ d n H, D≤d → (hn : 3≤n) → H≤d → n≤iterTower H (d^A) →
    ∀ p : UnitReal, Compact p K hK →
    let N := 2*d-H; let s := FineLower.shiftScale d
    Cut false K p (fun a b =>
      a*N+FineInversion.root (N*a*b*L d)+5000*(a+b)*s≤(a+b)*(d-H)) →
    ∀ g : GridKind, let adj := g.adj d n; let sites' := sites n d
    AtMost (probability p sites'.length (fillEvent adj)) (1/((2^(s^5/32):Nat):Rat)) ∧
    (∀x, AtMost (probability p sites'.length (newlyInfected adj x)) (((6*s:Nat):Rat)/(d:Rat))) ∧
    AtMost (expectation p (n^d) (Nat.pow_pos (by omega)) sites'.length
      (eventCount (newlyInfected adj) sites') (RealDensity.density_bounded adj)) (((6*s:Nat):Rat)/(d:Rat)) := by
  obtain ⟨D,reg⟩ := FineLowerBalance.compensated_lower K A
  refine ⟨D+1,?_⟩
  intro d n H hd hn Hle side p compact N s test g adj sites'
  have eq : adj=torusAdj ∨ adj=boxAdj := by cases g <;> simp [adj,GridKind.adj]
  have res (a b : Nat) (ha : 0<a) (ab : a≤b) (den : a+b≤K*a) (dir : Side false p (rat a b (by omega))) :=
    reg d n H a b (by omega) hn Hle side ha ab den (test a b ha ab den dir) adj eq
  refine ⟨?_,?_,?_⟩
  · apply event_bound (above:=false) (h:=1) hK compact (Nat.two_pow_pos _)
    exact fun a b ha ab den dir => by simpa only [Nat.one_mul] using (res a b ha ab den dir).1
  · intro x
    apply event_bound (above:=false) hK compact (by omega : 0<d)
    exact fun a b ha ab den dir => by simpa only [Nat.mul_comm d] using (res a b ha ab den dir).2.1 x
  · apply mean_bound (above:=false) hK compact (by omega : 0<d)
    intro a b ha ab den dir
    have hh := (res a b ha ab den dir).2.2
    change d*moment a b sites'.length _≤(6*s)*(n^d)*(a+b)^sites'.length
    rw [Nat.mul_comm d,show (6*s)*(n^d)*(a+b)^sites'.length=n^d*(6*s*(a+b)^sites'.length) by ac_rfl]
    exact hh

noncomputable def failure (p : UnitReal) (g : GridKind) (d n : Nat) : UnitReal :=
  probability p (sites n d).length (fun s => ¬fillEvent (g.adj d n) s)

/-- Proposition 4.5, including the zero-profile linear-side box and the
unrestricted torus side. Rational heights are tested on the upper side. -/
theorem upper (K : Nat) (hK : 0<K) : ∃ Cb Cs D, 0<Cs ∧ ∀ d n, D≤d → 3≤n →
    ∀ p : UnitReal, Compact p K hK →
    (Cut true K p (fun a b => tower (CreditScale.depth a b d Cb+height d+2)≤n) →
      ∀ g, AtMost (failure p g d n) (1/((4^d:Nat):Rat))) ∧
    (Cut true K p (fun a b => CreditScale.depth a b d Cb=0) →
      AtMost (failure p .torus d n) (1/((4^d:Nat):Rat)) ∧
      (Cs*d≤n → AtMost (failure p .box d n) (1/((4^d:Nat):Rat)))) := by
  obtain ⟨Cb,Cs,D,cp,reg⟩ := FineUpper.high_test K hK
  refine ⟨Cb,Cs,D,cp,?_⟩
  intro d n hd hn p compact
  have lift (g : GridKind) (cut : Cut true K p (fun a b => FineUpper.tail g a b d n)) :
      AtMost (failure p g d n) (1/((4^d:Nat):Rat)) := by
    apply event_bound (above:=true) (h:=1) hK compact (Nat.pow_pos (by decide))
    intro a b ha ab den dir
    have h := cut a b ha ab den dir
    simpa only [FineUpper.tail,sites_length,Nat.mul_comm (4^d),Nat.one_mul] using h
  constructor
  · intro test g
    apply lift
    intro a b ha ab den dir
    have cond := (reg d n a b hd hn ha ab den).1 (test a b ha ab den dir)
    cases g
    · exact cond.1
    · exact cond.2
  · intro base
    constructor
    · apply lift
      exact fun a b ha ab den dir => ((reg d n a b hd hn ha ab den).2 (base a b ha ab den dir)).1
    · intro side
      apply lift
      exact fun a b ha ab den dir => ((reg d n a b hd hn ha ab den).2 (base a b ha ab den dir)).2 side

end Bootstrap.RealFine
