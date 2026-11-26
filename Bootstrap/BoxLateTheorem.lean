import Bootstrap.BoxLateProbability
import Bootstrap.LateDensity

/-! Proposition 2.5, including boundary cells of the ordinary box. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale Witness

noncomputable def boxLateWeight {d n : Nat} (a b : Nat) (x : Site d n) :=
  weight a b _ (fun s=>BoxAfterOne (seedSet s) x)

theorem box_late_from_component (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d)
    (component : ∀ Z, ∃ M D, 2≤M ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b := by
  let s:=a+b
  let P:=4*a*b
  let Q:=s^2
  let Z:=2*(s+1)
  have hb:=Nat.lt_trans ha p
  have sg : P<Q := by
    obtain ⟨v,eq⟩:=Nat.exists_eq_add_of_le (show a+1≤b by omega)
    dsimp [P,Q,s]; rw [eq]; grind only
  obtain ⟨M,S,_,rare⟩:=component Z
  obtain ⟨c,cp,boost⟩:=poly_boost P Q 2 sg (by decide)
  let C:=4*s*s^M*b^M
  obtain ⟨D,budget⟩:=boost C (M+1)
  refine ⟨c,S+D+1,cp,?_⟩
  intro d hd x
  let W:=(a+b)^(sites (n d) d).length
  let F:=firstRoundWeight boxAdj d x a b
  let B:=weight a b _ (fun u=>Exceeds (seedSet u) x M)
  let E:=fun (y : Site d (n d)) (u : Inputs d (n d))=>boxTest x (d-M) u ∧ boxTest y (d-M) u
  let U:=weight a b _ (fun u=>∃ y∈boxList x,E y u)
  let scale:=2^(d/c)
  have exc : (2*scale)*B≤F := by
    have rareB : 2^(Z*d)*B≤W := rare d (by omega) x
    have low:=box_first_round_floor (by have:=side d; omega) a b x
    have Wlow : W≤s^(d+1)*F :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hb (Nat.pow_pos ha))) low
    have sc : (2*scale)*s^(d+1)≤2^(Z*d) := by
      have cap:=Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=s))) (d+1)
      apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
      dsimp only [scale,Z]
      rw [Nat.mul_comm 2 (2^(d/c)),←Nat.pow_succ,←Nat.pow_mul,←Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h₁:=Nat.div_le_self d c
      have h₂ : s*(d+1)≤s*(2*d) := Nat.mul_le_mul_left _ (by omega)
      grind only
    apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (show 0<s by dsimp [s]; omega) (n:=d+1))).mp
    calc
      _ = ((2*scale)*s^(d+1))*B := by ac_rfl
      _ ≤ 2^(Z*d)*B := Nat.mul_le_mul_right _ sc
      _ ≤ W := rareB
      _ ≤ s^(d+1)*F := Wlow
  have uni:=ShortPath.weighted_union E (boxList x) (Q^d) ((s*(a+b*d)^M*F)*(P^d*b^M))
    (fun y hy=>box_pair_exponential (side d) a b ha (Nat.le_of_lt p) (mem_gridNeighbours.mp hy))
  change U*Q^d≤(boxList x).length*((s*(a+b*d)^M*F)*(P^d*b^M)) at uni
  have poly:=budget d (d/c) (by omega) (Nat.mul_div_le _ _)
  have scaleUnion : (2*scale)*U≤F := by
    have h : (a+b*d)^M ≤ s^M*(d+1)^M := by
      rw [←Nat.mul_pow]
      apply Nat.pow_le_pow_left
      dsimp only [s]
      grind only
    have cost : (2*scale)*(boxList x).length*s*(a+b*d)^M*b^M*P^d≤Q^d := by
      apply Nat.le_trans _ poly
      change _ ≤ C*(d+1)^(M+1)*scale*P^d
      have size : (boxList x).length≤2*(d+1) := Nat.le_trans (box_degree_upper x) (by omega)
      calc
        _ = ((boxList x).length*(a+b*d)^M)*(2*scale*s*b^M*P^d) := by ac_rfl
        _ ≤ ((2*(d+1))*(s^M*(d+1)^M))*(2*scale*s*b^M*P^d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul size h)
        _ = _ := by dsimp only [C]; rw [Nat.pow_succ]; change _ = (2*2*s*s^M*b^M)*_*_*_; ac_rfl
    have qpos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (by dsimp only [s]; omega))
    apply (Nat.mul_le_mul_right_iff qpos).mp
    calc
      _ = (2*scale)*(U*Q^d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ uni
      _ = ((2*scale)*(boxList x).length*s*(a+b*d)^M*b^M*P^d)*F := by ac_rfl
      _ ≤ Q^d*F := Nat.mul_le_mul_right _ cost
      _ = _ := Nat.mul_comm _ _
  have inclusion : boxLateWeight a b x ≤ B+U := by
    apply Nat.le_trans _ (weight_union_le ..)
    apply weight_mono
    intro u late
    by_cases big : Exceeds (seedSet u) x M
    · exact Or.inl big
    · obtain ⟨xs,cap,all⟩:=Classical.byContradiction (fun h=>big h)
      obtain ⟨y,xy,hit₁,hit₂⟩:=box_late_pair late xs cap all
      exact Or.inr ⟨y,mem_gridNeighbours.mpr xy,hit₁,hit₂⟩
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  change 2*(scale*boxLateWeight a b x) ≤ 2*F
  calc
    _ = (2*scale)*boxLateWeight a b x := by ac_rfl
    _ ≤ (2*scale)*(B+U) := Nat.mul_le_mul_left _ inclusion
    _ = _ := Nat.mul_add _ _ _
    _ ≤ F+F := Nat.add_le_add exc scaleUnion
    _ = _ := (Nat.two_mul _).symm

private theorem box_late_sides_three (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b :=
  box_late_from_component a b ha p n side (fun Z=>component_arbitrary_exponential a b Z ha p n side gap)

/-- Proposition 2.5's boundary estimate under every strict-height-gap
side sequence, including the binary box, at every rational `0<p<1/2`. -/
theorem box_late_exponential (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 2≤n d) (gap : StrictHeightGap a b n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b := by
  let m (d : Nat):=max 3 (n d)
  have sg : StrictHeightGap a b m := by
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
  obtain ⟨c,D,cp,main⟩:=box_late_sides_three a b ha p m (fun d=>Nat.le_max_left ..) sg
  refine ⟨c,D,cp,?_⟩
  intro d hd x
  by_cases hn : 3≤n d
  · have eq : m d=n d:=Nat.max_eq_right hn
    have z:=main d hd
    rw [eq] at z
    exact z x
  · have eq : n d=2 := by have:=side d; omega
    have zero : boxLateWeight a b x=0 := by
      unfold boxLateWeight
      rw [←weight_empty a b (sites (n d) d).length]
      apply weight_congr
      intro s
      revert x s
      rw [eq]
      exact fun y v=>⟨binary_no_late (seedSet v) y,False.elim⟩
    simp [zero]

private theorem box_new_split {d n : Nat} (a b : Nat) (x : Site d n) :
    weight a b _ (newlyInfected boxAdj x)=firstRoundWeight boxAdj d x a b+boxLateWeight a b x := by
  classical
  simp only [firstRoundWeight,boxLateWeight,weight_eq_moment,←moment_add]
  apply congrArg (moment a b _)
  funext s
  let A:=seedSet s
  have f : round boxAdj d A 1 x → closure boxAdj d A x := fun h=>⟨1,h⟩
  have i : A x → round boxAdj d A 1 x := fun h=>Or.inl h
  simp only [newlyInfected,BoxAfterOne]
  by_cases hc : closure boxAdj d A x <;> by_cases hr : round boxAdj d A 1 x <;>
    by_cases h : A x <;> simp_all [A,seedSet]

/-- The box expectation statement, using the sum of the exact
degree-dependent first-round probabilities, including all boundary sites. -/
theorem box_expected_from_site (a b : Nat) (n : Nat→Nat)
    (siteEst : ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let vs:=sites (n d) d
      let F:=(vs.map (fun x=>firstRoundWeight boxAdj d x a b)).sum
      let Z:=moment a b vs.length (eventCount (newlyInfected boxAdj) vs)
      F≤Z ∧ 2^(d/c)*Z≤(2^(d/c)+1)*F := by
  obtain ⟨c,D,cp,localBd⟩:=siteEst
  refine ⟨c,D,cp,?_⟩
  intro d hd
  let q:=2^(d/c)
  let W:=weight a b (sites (n d) d).length
  let E:=newlyInfected (boxAdj (d:=d) (n:=n d))
  let F (x : Site d (n d)):=firstRoundWeight boxAdj d x a b
  have site (x : Site d (n d)) : F x≤W (E x) ∧ q*W (E x)≤(q+1)*F x := by
    have bound:=localBd d hd x
    change q*boxLateWeight a b x≤F x at bound
    have h : W (E x)=F x+boxLateWeight a b x:=box_new_split a b x
    rw [h,Nat.mul_add,Nat.add_mul,Nat.one_mul]; omega
  have sum (xs : List (Site d (n d))) :
      (xs.map F).sum≤(xs.map (fun x=>W (E x))).sum ∧
      q*(xs.map (fun x=>W (E x))).sum≤(q+1)*(xs.map F).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      have h:=site x
      omega
  dsimp only
  rw [expected_count]
  exact sum _

theorem box_expected_first_round (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 2≤n d) (gap : StrictHeightGap a b n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let vs:=sites (n d) d
      let F:=(vs.map (fun x=>firstRoundWeight boxAdj d x a b)).sum
      let Z:=moment a b vs.length (eventCount (newlyInfected boxAdj) vs)
      F≤Z ∧ 2^(d/c)*Z≤(2^(d/c)+1)*F :=
  box_expected_from_site a b n (box_late_exponential a b ha p n side gap)

end Bootstrap.LateInfections
