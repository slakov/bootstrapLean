import Bootstrap.ProductPolynomial
import Bootstrap.DensityTheorem
import Bootstrap.ProfileDeficit
import Bootstrap.LocalIndependence

/-! The subcritical density theorem for every real infection probability in
the unit interval. Finite product probabilities use their Bernoulli polynomial
on the Cauchy completion of the rational interval. -/
namespace Bootstrap.RealDensity

open Bernoulli ProductPolynomial

private def deleted {d n : Nat} (adj : Site d n → Site d n → Prop) (x : Site d n)
    (s : Bits (sites n d).length) : Prop :=
  closure adj d (fun y => y≠x ∧ seedsOn (sites n d) s y) x

private theorem deleted_inc {d n : Nat} (adj : Site d n → Site d n → Prop) (x : Site d n) :
    Increasing (deleted adj x) := by
  intro s t h
  exact closure_mono (fun y hy => ⟨hy.1,seedsOn_mono h y hy.2⟩) x

private theorem newly_iff {d n : Nat} (adj : Site d n → Site d n → Prop) (x : Site d n)
    (s : Bits (sites n d).length) :
    newlyInfected adj x s ↔ (¬ seedsOn (sites n d) s x) ∧ deleted adj x s := by
  constructor
  · rintro ⟨infected,off⟩
    exact ⟨off,closure_mono (fun y hy => ⟨fun h => off (h ▸ hy),hy⟩) x infected⟩
  · rintro ⟨off,h⟩
    exact ⟨closure_mono (fun _ hy => hy.2) x h,off⟩

private theorem deleted_weight {d n : Nat} (adj : Site d n → Site d n → Prop) (x : Site d n)
    (a b : Nat) (hab : a≤b) (positive : 0<a+b) :
    weight a b _ (deleted adj x) ≤ 2*weight a b _ (newlyInfected adj x) := by
  let k := (sites n d).length
  let E := fun (s : Bits k) => ¬ seedsOn (sites n d) s x
  have se : LocalIndependence.DependsOn E (fun i => i=siteIndex x) := by
    intro s t h
    simp only [E, seedsOn_iff_siteIndex, h _ rfl]
  have sd : LocalIndependence.DependsOn (deleted adj x) (fun i => i≠siteIndex x) := by
    intro s t h
    have seed (y : Site d n) (hy : y≠x) : seedsOn (sites n d) s y ↔ seedsOn (sites n d) t y := by
      rw [seedsOn_iff_siteIndex,seedsOn_iff_siteIndex,h _ ?_]
      intro eqi
      apply hy
      exact (siteIndex_spec y).symm.trans ((congrArg (fun i : Fin k => (sites n d)[i]) eqi).trans (siteIndex_spec x))
    exact ⟨closure_mono (fun y hy => ⟨hy.1,(seed y hy.1).mp hy.2⟩) x,
      closure_mono (fun y hy => ⟨hy.1,(seed y hy.1).mpr hy.2⟩) x⟩
  have joint := LocalIndependence.disjoint_factor (a:=a) (b:=b) se sd (fun _ eq ne => ne eq)
  rw [← weight_congr (newly_iff adj x)] at joint
  have complement := weight_add_compl a b k (fun s => seedsOn (sites n d) s x)
  have small := Multiscale.seed_half x a b hab
  change weight a b k (fun s => seedsOn (sites n d) s x)*2 ≤ (a+b)^k at small
  have off : (a+b)^k≤2*weight a b k E := by dsimp only [E]; omega
  apply Nat.le_of_mul_le_mul_right (c:=(a+b)^k) _ (Nat.pow_pos positive)
  calc
    _ ≤ weight a b k (deleted adj x)*(2*weight a b k E) := Nat.mul_le_mul_left _ off
    _ = 2*(weight a b k E*weight a b k (deleted adj x)) := by ac_rfl
    _ = _ := by rw [← joint]; ac_rfl

/-- A rational separator for the strict limsup inequality on the height/degree
ratio, with the inverse curve evaluated as a rational upper cut on real p. -/
def StrictGap (p : UnitReal) (side : Nat → Nat) : Prop :=
  ∃ u v D : Nat, u<v ∧ Below p (((v-u:Nat):Rat)/((v+(v-u):Nat):Rat)) ∧
    ∀ d, D≤d → v*height (side d)≤u*d

private theorem nat_ratio_lt {a b c e : Nat} (hb : 0<b) (he : 0<e)
    (h : (a:Rat)/(b:Rat)<(c:Rat)/(e:Rat)) : a*e<c*b := by
  have bp : (0:Rat)<b := by exact_mod_cast hb
  have ep : (0:Rat)<e := by exact_mod_cast he
  have hx := (Rat.div_lt_iff bp).mp h
  have hm := Rat.mul_lt_mul_of_pos_right hx ep
  have ec : (c:Rat)/e*e=c := Rat.div_mul_cancel (Rat.ne_of_gt ep)
  have eq : (c:Rat)/e*b*e=c*b := by grind
  rw [eq] at hm
  exact_mod_cast hm

theorem anchor {p : Name} {side : Nat → Nat} (gap : StrictGap (Quotient.mk _ p) side) :
    ∃ a b N : Nat, a<b ∧ 0<a+b ∧ StrictHeightGap a b side ∧
      ∀ i, N≤i → p.val i≤(a:Rat)/((a+b:Nat):Rat) := by
  obtain ⟨u,v,D,hu,hp,hh⟩ := gap
  obtain ⟨q,q₀,q₁,N,hN⟩ := below_rep hp
  have den : 0<v+(v-u) := by omega
  have den' : (0:Rat)<((v+(v-u):Nat):Rat) := by exact_mod_cast den
  have small : ((v-u:Nat):Rat)/((v+(v-u):Nat):Rat)<1 := (Rat.div_lt_iff den').mpr (by
    rw [Rat.one_mul]; exact_mod_cast (show v-u<v+(v-u) by omega))
  obtain ⟨a,b,hab,eq⟩ := weights_of_rat (Rat.le_of_lt q₀) (by grind)
  rw [←eq] at q₁
  have hx := nat_ratio_lt hab den q₁
  have hv : u+(v-u)=v := by omega
  have lhs : a*(v+(v-u))=a*v+(v-u)*a := by grind
  have rhs : (v-u)*(a+b)=(v-u)*a+(v-u)*b := by grind
  rw [lhs,rhs] at hx
  have au : a*v<(v-u)*b := by omega
  have su : a*v+b*u<b*v := by
    have eqv : b*v=b*u+(v-u)*b := by
      calc
        _ = b*(u+(v-u)) := congrArg (b*·) hv.symm
        _ = _ := by grind
    omega
  have ab : a<b := by
    apply Classical.byContradiction
    intro ng
    have hh' := Nat.mul_le_mul_right v (show b≤a by omega)
    omega
  exact ⟨a,b,N,ab,hab,⟨u,v,D,by omega,su,hh⟩,fun i hi => eq ▸ hN i hi⟩

end Bootstrap.RealDensity

namespace Bootstrap.RealDensity
open Bernoulli ProductPolynomial

/-- Clear the denominator in a bound on the probability polynomial. -/
theorem scaled_eval_iff (a b k c j : Nat) (positive : 0<a+b) (E : Bits k → Prop) :
    (c:Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) k E ≤ (j:Rat) ↔
    c*weight a b k E ≤ j*(a+b)^k := by
  let z := (((a+b)^k:Nat):Rat)
  let w := (weight a b k E : Rat)
  let v := eval ((a:Rat)/((a+b:Nat):Rat)) k E
  have zp : 0<z := by dsimp [z]; exact_mod_cast (Nat.pow_pos positive : 0<(a+b)^k)
  have zw : z*v=w := by simpa only [z,w,v,Rat.natCast_pow] using eval_eq_weight a b k positive E
  have eq : z*((c:Rat)*v)=(c:Rat)*w := by grind
  constructor
  · intro h
    have mult := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt zp)
    change z*((c:Rat)*v)≤z*(j:Rat) at mult
    rw [eq,Rat.mul_comm z] at mult
    dsimp only [w,z] at mult
    exact_mod_cast mult
  · intro h
    have mult : (c:Rat)*w≤(j:Rat)*z := by dsimp [w,z]; exact_mod_cast h
    apply Rat.le_of_mul_le_mul_left (c:=z) _ zp
    change z*((c:Rat)*v)≤z*(j:Rat)
    rw [eq,Rat.mul_comm z (j:Rat)]
    exact mult

private theorem div_bound {p : Rat} {c j : Nat} (hc : 0<c) (h : (c:Rat)*p≤(j:Rat)) :
    p≤(j:Rat)/c := by
  have pos : (0:Rat)<c := by exact_mod_cast hc
  apply Rat.le_of_mul_le_mul_right (c:=(c:Rat)) _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm]
  exact h

private theorem uniform_evals (g : GridKind) (a b : Nat) (hab : a<b)
    (side : Nat → Nat) (hs : ∀ d, (match g with | .box => 2 | .torus => 3) ≤ side d)
    (gap : StrictHeightGap a b side) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ ∀ d, D≤d → ∀ q : Rat, Unit q → q≤(a:Rat)/((a+b:Nat):Rat) →
      let k := (sites (side d) d).length
      let adj := g.adj d (side d)
      (((2^(d^3/c₃):Nat):Rat)*eval q k (fillEvent adj) ≤ 1) ∧
      ∀ x, (((2^(d/c₁):Nat):Rat)*eval q k (newlyInfected adj x) ≤ 1) := by
  obtain ⟨u,v,D₀,hv,hsep,hgap⟩ := gap
  have pos : 0<a+b := by omega
  obtain ⟨c₃,c,D,hc₃,hc,hB⟩ := subcritical_bounds g a b 1 (v*(a+b))
    (by omega) (by omega) (by decide) (Nat.mul_pos hv pos)
  refine ⟨c₃,2*c,D+D₀+2*c,hc₃,by omega,?_⟩
  intro d hd q hq hle
  obtain ⟨fill,site⟩ := hB d (side d) (by omega) (hs d) (gap_gives_deficit hsep (hgap d (by omega)))
  let ref := (a:Rat)/((a+b:Nat):Rat)
  have sumpos : (0:Rat)<((a+b:Nat):Rat) := by exact_mod_cast pos
  have refunit : Unit ref := by
    refine ⟨Rat.le_trans hq.1 hle,?_⟩
    apply Rat.le_of_mul_le_mul_right (c:=((a+b:Nat):Rat)) _ sumpos
    rw [Rat.one_mul]
    dsimp only [ref]
    rw [Rat.div_mul_cancel (Rat.ne_of_gt sumpos)]
    exact_mod_cast (Nat.le_add_right a b)
  constructor
  · have A := eval_density_mono hq refunit hle _ (fillEvent_increasing (g.adj d (side d)))
    have h := (scaled_eval_iff a b _ (2^(d^3/c₃)) 1 pos _).2 (by simpa only [Nat.one_mul] using fill)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left A Rat.natCast_nonneg) h
  · intro x
    let adj := g.adj d (side d)
    let k := (sites (side d) d).length
    have A := eval_mono hq (fun s h => ((newly_iff adj x s).mp h).2)
    have B := eval_density_mono hq refunit hle _ (deleted_inc adj x)
    have W := deleted_weight adj x a b (by omega) pos
    have idx : d/(2*c)+1≤d/c := by
      have ratio : 2≤d/c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
      rw [Nat.mul_comm 2 c,←Nat.div_div_eq_div_mul]
      omega
    have power : 2^(d/(2*c))*2≤2^(d/c) := by
      rw [←Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) idx
    have lim : 2^(d/(2*c))*weight a b k (deleted adj x)≤(a+b)^k := by
      calc
        _ ≤ 2^(d/(2*c))*(2*weight a b k (newlyInfected adj x)) := Nat.mul_le_mul_left _ W
        _ ≤ 2^(d/c)*weight a b k (newlyInfected adj x) := by
          rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ power
        _ ≤ _ := site x
    have eval' := (scaled_eval_iff a b _ (2^(d/(2*c))) 1 pos _).2 (by simpa only [Nat.one_mul] using lim)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans A B) Rat.natCast_nonneg) eval'

end Bootstrap.RealDensity

namespace Bootstrap.RealDensity
open ProductPolynomial Bernoulli

theorem count_le {k : Nat} (E : V → Bits k → Prop) (vs : List V) (s : Bits k) :
    eventCount E vs s ≤ vs.length := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [eventCount,List.length_cons]
    split <;> omega

def volume_pos {g : GridKind} {d n : Nat} (hn : (match g with | .box => 2 | .torus => 3)≤n) : 0<n^d := by
  apply Nat.pow_pos
  cases g <;> simp at hn <;> omega

theorem density_bounded {d n : Nat} (adj : Site d n → Site d n → Prop) (s : Bits (sites n d).length) :
    eventCount (newlyInfected adj) (sites n d) s≤n^d := by
  rw [← sites_length]; exact count_le _ _ _

/-- For either graph and an arbitrary real seed probability, exponential
bounds on complete filling, a single new infection, the expected fraction
of new infections, and the probability this fraction is at least 1/j. -/
theorem final_density (g : GridKind) (p : UnitReal) (n : Nat → Nat)
    (hn : ∀d, (match g with | .box => 2 | .torus => 3)≤n d) (gap : StrictGap p n) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ ∀d, D≤d →
      let k := (sites (n d) d).length
      let adj := g.adj d (n d)
      let F := newlyInfected adj
      let num := eventCount F (sites (n d) d)
      AtMost (probability p k (fillEvent adj)) (1/((2^(d^3/c₃):Nat):Rat)) ∧
      (∀x, AtMost (probability p k (F x)) (1/((2^(d/c₁):Nat):Rat))) ∧
      AtMost (expectation p ((n d)^d) (volume_pos (hn d)) k num (density_bounded adj)) (1/((2^(d/c₁):Nat):Rat)) ∧
      ∀j : Nat, AtMost (probability p k (fun s => (n d)^d≤j*num s)) ((j:Rat)/((2^(d/c₁):Nat):Rat)) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    obtain ⟨a,b,N,ab,_,hg,hN⟩ := anchor gap
    obtain ⟨c₃,c₁,D,hc₃,hc₁,uniform⟩ := uniform_evals g a b ab n hn hg
    refine ⟨c₃,c₁,D,hc₃,hc₁,?_⟩
    intro d hd
    let k := (sites (n d) d).length
    let adj := g.adj d (n d)
    let F := newlyInfected adj
    let num := eventCount F (sites (n d) d)
    have hp := volume_pos (hn d) (d:=d)
    have positive : 0<n d := by cases g <;> have h:=hn d <;> simp at h <;> omega
    have per (i : Nat) (hi : N≤i) := uniform d hd (p.val i) (p.unit i) (hN i hi)
    have event_bound (E : Bits k → Prop) (c j : Nat) (hc : 0<c)
        (hb : ∀i, N≤i → (c:Rat)*eval (p.val i) k E ≤ (j:Rat)) :
        AtMost (probability (Quotient.mk _ p) k E) ((j:Rat)/(c:Rat)) := by
      apply atMost_of_eventually (p:=eventName p k E) N
      intro i hi
      rw [eventName_val]
      exact div_bound hc (hb i hi)
    have frac (i j : Nat) (hi : N≤i) :
        (((2^(d/c₁):Nat):Rat)*(meanName p ((n d)^d) hp k num (density_bounded adj)).val i≤1) ∧
        (((2^(d/c₁):Nat):Rat)*eval (p.val i) k (fun s => (n d)^d≤j*num s)≤(j:Rat)) := by
      obtain ⟨A,B,pos,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
      have site (x : Site d (n d)) : 2^(d/c₁)*weight A B k (F x)≤(A+B)^k := by
        have h := (per i hi).2 x
        rw [←eq] at h
        simpa only [Nat.one_mul] using (scaled_eval_iff A B k (2^(d/c₁)) 1 pos (F x)).1 h
      obtain ⟨me,ta⟩ := density_fraction_bounds adj A B j (d/c₁) positive site
      refine ⟨(scaled_mean_iff p i A B pos eq.symm _ hp k _ num (density_bounded adj)).2 me,?_⟩
      rw [←eq]
      exact (scaled_eval_iff A B _ _ _ pos _).2 ta
    refine ⟨event_bound _ _ 1 (Nat.two_pow_pos _) (fun i hi => (per i hi).1),
      fun x => event_bound _ _ 1 (Nat.two_pow_pos _) (fun i hi => (per i hi).2 x),?_,
      fun j => event_bound _ _ j (Nat.two_pow_pos _) (fun i hi => (frac i j hi).2)⟩
    apply atMost_of_eventually (p:=meanName p ((n d)^d) hp k num (density_bounded adj)) N
    exact fun i hi => div_bound (j:=1) (Nat.two_pow_pos _) (frac i 1 hi).1

end Bootstrap.RealDensity

namespace Bootstrap.RealDensity
open ProductPolynomial Bernoulli

/-- Convergence in probability of the additional infected fraction to zero.
The reciprocal tolerances and errors form cofinal tests for all positive
real tolerances and errors. -/
theorem final_density_in_probability (g : GridKind) (p : UnitReal) (n : Nat → Nat)
    (hn : ∀d, (match g with | .box => 2 | .torus => 3)≤n d) (gap : StrictGap p n)
    (j L : Nat) (hL : 0<L) :
    ∃ D, ∀d, D≤d → Below (probability p (sites (n d) d).length
      (fun s => (n d)^d≤j*eventCount (newlyInfected (g.adj d (n d))) (sites (n d) d) s)) (1/(L:Rat)) := by
  obtain ⟨_,c,D,_,hc,h⟩ := final_density g p n hn gap
  refine ⟨max D (j*L*c),?_⟩
  intro d hd
  have tail := (h d (by omega)).2.2.2 j
  let b := 2^(d/c)
  have bp : (0:Rat)<(b:Rat) := by exact_mod_cast Nat.two_pow_pos (d/c)
  have lp : (0:Rat)<(L:Rat) := by exact_mod_cast hL
  have ratio := (Nat.le_div_iff_mul_le hc).2 (show j*L*c≤d by omega)
  have sep : j*L<b := Nat.lt_of_le_of_lt ratio Nat.lt_two_pow_self
  have sep' : (j:Rat)*(L:Rat)<b := by exact_mod_cast sep
  have less : (j:Rat)/b<1/(L:Rat) := (Rat.div_lt_iff bp).2 (by
    have hh := (Rat.lt_div_iff lp).2 sep'
    have eq : (1/(L:Rat))*(b:Rat) = (b:Rat)/L := by
      have rb := Rat.div_mul_cancel (a:=(b:Rat)) (Rat.ne_of_gt lp)
      have rl := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt lp)
      have mult : (1/(L:Rat))*(b:Rat)*(L:Rat)=((b:Rat)/L)*(L:Rat) := by grind
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [mult]; exact Rat.le_refl) lp)
        (Rat.le_of_mul_le_mul_right (by rw [mult]; exact Rat.le_refl) lp)
    rwa [eq])
  refine ⟨1/(L:Rat)-(j:Rat)/b,by grind,?_⟩
  have eq : 1/(L:Rat)-(1/(L:Rat)-(j:Rat)/b)=(j:Rat)/b := by grind
  rwa [eq]

end Bootstrap.RealDensity
