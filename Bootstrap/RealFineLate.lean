import Bootstrap.CompactFineLate
import Bootstrap.RealLateDensity
import Bootstrap.OneSidedReal

/-! The local conclusions of Proposition 4.3 for fixed real seed densities. -/
namespace Bootstrap.RealFineLate
open OneSidedReal FineLate LateInfections LateInfections.Real Bernoulli Multiscale
open ProductPolynomial RealCritical

/-- The same lower-side balance test as in the real nonpercolation theorem. -/
def Window (K A : Nat) (p : UnitReal) (n : Nat→Nat) : Prop :=
  ∃ D, ∀ d, D≤d → Cut false K p (fun a b=>Admissible a b A d (n d))

private theorem anchors (K : Nat) (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (strict : Below p (1/2)) :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∃ H N, 0<H ∧ ∀ i, N≤i → ∃ a b, ∃ law : CompactLaw H a b,
      a+b≤K*a ∧ Side false p (rat a b (Nat.lt_of_lt_of_le law.pos (Nat.le_add_right ..))) ∧ q.val i=frac a b := by
  obtain ⟨q,rep,vals⟩:=representation p K hK compact false
  have strict' : Below (Quotient.mk _ q) (1/2) := rep ▸ strict
  obtain ⟨r,hr,upper,N,name⟩:=below_rep strict'
  have h12 : (1/2:Rat)≤1 := by decide +kernel
  obtain ⟨A,B,sum,fr⟩:=weights_of_rat (Rat.le_of_lt hr) (Rat.le_trans (Rat.le_of_lt upper) h12)
  have bd : A<B := by
    have t:=strict_cross (a:=A) (b:=A+B) (c:=1) (d:=2) sum (by decide) (by rw [fr]; exact upper)
    omega
  let H:=max K (A+B)
  refine ⟨q,rep,H,N,Nat.lt_of_lt_of_le hK (Nat.le_max_left ..),?_⟩
  intro i hi
  obtain ⟨a,b,apos,ale,ac,ae,side⟩:=vals i
  have th : (a:Rat)/((a+b:Nat):Rat) ≤ (A:Rat)/((A+B:Nat):Rat) := by
    simpa only [←fr,←ae,frac] using name i hi
  have ap : (0:Rat)<((a+b:Nat):Rat):=by exact_mod_cast (show 0<a+b by omega)
  have sp : (0:Rat)<((A+B:Nat):Rat):=by exact_mod_cast sum
  have high : a*(A+B)≤A*(a+b) := by exact_mod_cast (ratio_mono ap sp).mp th
  have cross : a*B≤b*A := by
    simp only [Nat.mul_add,Nat.mul_comm A a,Nat.mul_comm A b] at high
    omega
  have sub : a<b := by
    by_cases s : b≤a
    · have m:=Nat.mul_le_mul_right A s
      have t:=Nat.mul_lt_mul_of_pos_left bd apos
      omega
    · omega
  have upperLaw : a+b≤H*(b-a) := by
    have e : (a+b)*(B-A)≤(A+B)*(b-a) := by
      have id : a+(b-a)=b:=Nat.add_sub_of_le (Nat.le_of_lt sub)
      have id' : A+(B-A)=B:=Nat.add_sub_of_le (Nat.le_of_lt bd)
      rw [←id,←id'] at cross
      rw [Nat.mul_add,Nat.add_mul] at cross
      rw [←id,←id']
      simp only [Nat.add_sub_cancel_left]
      grind only
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<B-A by omega))
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
  exact ⟨a,b,⟨apos,sub,Nat.le_trans ac (Nat.mul_le_mul_right _ (Nat.le_max_left ..)),upperLaw⟩,ac,side,ae.symm⟩

/-- The sharp post-first-round probability, with the triangle correction at side three,
compared on a Cauchy representative of the actual real product probability. -/
theorem torus_wallis (K A : Nat) (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (strict : Below p (1/2)) (n : Nat→Nat) (hn : ∀ d, 3≤n d) (window : Window K A p n) :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∀ J : Nat, 0<J → ∃ D N, ∀ d, D≤d → ∀ x : Site d (n d), ∀ i, N≤i →
      let r:=q.val i
      let E:=fun s=>AfterOne (seedSet s) x
      let l:=2*d-(if n d=3 then 1 else 0)
      let den:=(1-r)^2*(4*r*(1-r))^l
      let num:=2*r*(1-2*r)*(eventName q _ E).val i
      wallisBelow ((J:Rat)*den) (((J+1:Nat):Rat)*num) ∧
        ¬wallisBelow (((J+1:Nat):Rat)*den) ((J:Rat)*num) := by
  obtain ⟨q,rep,H,N,hH,cover⟩:=anchors K hK p compact strict
  obtain ⟨D₀,reg⟩:=window
  refine ⟨q,rep,?_⟩
  intro J hJ
  obtain ⟨D,bound⟩:=CompactFineLate.torus_wallis A H hH n hn J hJ
  refine ⟨D+D₀,N,?_⟩
  intro d hd x i hi
  obtain ⟨a,b,law,range,side,rat⟩:=cover i hi
  have ready:=reg d (by omega) a b law.pos (Nat.le_of_lt law.subcritical) range side
  let E:=fun s=>AfterOne (seedSet s) x
  let l:=2*d-(if n d=3 then 1 else 0)
  have raw:=bound a b law d (by omega) ready x
  let k:=(sites (n d) d).length
  have eqk : k=(n d)^d:=sites_length .. 
  have bridge (I J : Nat):=probability_cut (a:=a) (b:=b) (k:=k) (l:=l) (K:=I) (J:=J) law.pos law.subcritical E
  dsimp only at bridge raw ⊢
  simp only [←eqk] at raw
  rw [eventName_val,rat]
  dsimp only [frac]
  exact ⟨(bridge J (J+1)).mp raw.1,fun h=>raw.2 ((bridge (J+1) J).mpr h)⟩


/-- A uniform compact site estimate entails both expected-density and site-wise
comparisons at the given real law. -/
private theorem from_site {K A : Nat} (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (strict : Below p (1/2)) (n : Nat→Nat) (hn : ∀ d, 0<n d) (window : Window K A p n)
    (G : (d : Nat)→Site d (n d)→Site d (n d)→Prop)
    (site : ∀ H, 0<H → ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) →
      ∀ x, 2^(d/c)*weight a b _ (lateEvent (G d) x) ≤ weight a b _ (firstEvent (G d) x)) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → let C:=2^(d/c); let adj:=G d
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p (hn d) (firstEvent adj)) (average p (hn d) (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p (hn d) (newlyInfected adj)) (average p (hn d) (firstEvent adj)) := by
  obtain ⟨q,rep,H,N,hH,cover⟩:=anchors K hK p compact strict
  obtain ⟨D₀,reg⟩:=window
  obtain ⟨c,D,cp,run⟩:=site H hH
  refine ⟨c,D+D₀,cp,?_⟩
  intro d hd
  rw [←rep]
  apply real_from_site q (G d) (hn d) N
  intro i hi
  obtain ⟨a,b,law,range,side,rat⟩:=cover i hi
  have ready:=reg d (by omega) a b law.pos (Nat.le_of_lt law.subcritical) range side
  exact ⟨a,b,Nat.lt_of_lt_of_le law.pos (Nat.le_add_right ..),rat,run a b law d (by omega) ready⟩

theorem torus_first_round (K A : Nat) (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (strict : Below p (1/2)) (n : Nat→Nat) (side : ∀ d, 3≤n d) (window : Window K A p n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → let C:=2^(d/c); let adj:=torusAdj (d:=d) (n:=n d)
      let hn : 0<n d:=by have:=side d; omega
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj)) :=
  from_site hK p compact strict n (fun d=>by have:=side d; omega) window (fun _=>torusAdj)
    (fun H hH=>CompactFineLate.torus_site A H hH n side)

theorem box_first_round (K A : Nat) (hK : 0<K) (p : UnitReal) (compact : Compact p K hK)
    (strict : Below p (1/2)) (n : Nat→Nat) (side : ∀ d, 2≤n d) (window : Window K A p n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → let C:=2^(d/c); let adj:=boxAdj (d:=d) (n:=n d)
      let hn : 0<n d:=by have:=side d; omega
      (∀ x, ScaledLE C 1 (probability p _ (lateEvent adj x)) (probability p _ (firstEvent adj x))) ∧
      ScaledLE 1 1 (average p hn (firstEvent adj)) (average p hn (newlyInfected adj)) ∧
      ScaledLE C (C+1) (average p hn (newlyInfected adj)) (average p hn (firstEvent adj)) :=
  from_site hK p compact strict n (fun d=>by have:=side d; omega) window (fun _=>boxAdj)
    (fun H hH=>CompactFineLate.box_site_all A H hH n side)

end Bootstrap.RealFineLate
