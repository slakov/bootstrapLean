import Bootstrap.LateTheorem

/-! First-round domination of the expected new-infection density on the torus. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale Wallis Backward

private theorem central_mass_lower (d : Nat) (hd : 0<d) : 4^d≤2*d*central d := by
  have h:=upper_anti (n:=1) (m:=d) (by decide) (by omega)
  change 16^d*4≤16*(d*(central d)^2) at h
  have hh : 16^d≤4*(d*(central d)^2) := by omega
  by_cases ok : 4^d≤2*d*central d
  · exact ok
  · have lt:=Nat.pow_lt_pow_left (Nat.lt_of_not_ge ok) (by decide : 2≠0)
    have hsq : (2*d*central d)^2 =4*d*(d*(central d)^2) := by grind only
    have pwr : (4^d)^2=16^d := by rw [←Nat.pow_mul,Nat.mul_comm d 2,Nat.pow_mul]
    rw [hsq,pwr] at lt
    have g:=Nat.le_mul_of_pos_left (4*(d*(central d)^2)) hd
    have eq : d*(4*(d*(central d)^2))=4*d*(d*(central d)^2) := by ac_rfl
    have next : 4*(d*(central d)^2)≤4*d*(d*(central d)^2) := by
      rw [←eq]; exact g
    omega

theorem first_scale_with_centre {d n : Nat} (a b : Nat) (hd : 0<d) (hn : 3≤n) (x : Site d n) :
    b*((a+b)^(sites n d).length*(4*a*b)^d) ≤
      (2*d*(a+b))*firstRoundWeight torusAdj d x a b*((a+b)^2)^d := by
  let L:= (sites n d).length
  have len : 2*d+1≤L := by
    have nodup : (x::neighbours x).Nodup := List.nodup_cons.mpr
      ⟨fun h=>torusAdj_irrefl x ((mem_neighbours hn x x).mp h),neighbours_nodup hn x⟩
    have s:=Concentration.transfer_count x (P:=fun _=>True) (Q:=fun _=>True)
      (ys:=sites n d) nodup (fun z _ _=>⟨mem_sites z,trivial⟩)
    simpa only [Concentration.count_true,List.length_cons,neighbours_length] using s
  have tail : pointMass a b (2*d) d ≤ binomialTailWeight a b (2*d) d :=
    weight_mono (fun _ h=>Nat.le_of_eq h.symm)
  rw [pointMass_formula,show 2*d-d=d by omega] at tail
  change central d*a^d*b^d≤_ at tail
  have mono:=Nat.mul_le_mul_right (a^d*b^d) (central_mass_lower d hd)
  have test : (4*a*b)^d≤2*d*binomialTailWeight a b (2*d) d := by
    rw [Nat.mul_pow,Nat.mul_pow]
    calc
      _ = 4^d*(a^d*b^d) := by ac_rfl
      _ ≤ _ := mono
      _ = 2*d*(central d*a^d*b^d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ tail
  have power : (a+b)^L=(a+b)*((a+b)^(n^d-(2*d+1))*((a+b)^2)^d) := by
    change 2*d+1≤(sites n d).length at len
    rw [sites_length] at len
    dsimp only [L]
    rw [sites_length,←Nat.pow_mul,←Nat.pow_add,show n^d-(2*d+1)+2*d=n^d-1 by omega,
      Nat.mul_comm,←Nat.pow_succ,show (n^d-1).succ=n^d by omega]
  rw [torus_firstRoundWeight _ _ _ _ hn]
  change b*((a+b)^L*_)≤_
  calc
    _ ≤ b*((a+b)^L*(2*d*binomialTailWeight a b (2*d) d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ test)
    _ = _ := by rw [power]; ac_rfl

private theorem first_scale {d n : Nat} (a b : Nat) (hb : 0<b) (hd : 0<d) (hn : 3≤n) (x : Site d n) :
    (a+b)^(sites n d).length*(4*a*b)^d ≤
      (2*d*(a+b))*firstRoundWeight torusAdj d x a b*((a+b)^2)^d := by
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ hb) (first_scale_with_centre a b hd hn x)

private theorem pair_scale_ceiling (a b : Nat) (ha : 0<a) (p : a<b) :
    ∃ D, ∀ d, D≤d → ∀ n, 3≤n →
      (2*d*edgeTerm a b n d)*((a+b)^2)^(2*d) ≤ (b^2*((a+b)^2))*((a+b)^(sites n d).length)*(4*a*b)^(2*d) := by
  obtain ⟨S,wallis⟩:=canonical_pair_wallis a b 1 ha p
  refine ⟨S+2,?_⟩
  intro d hd n hn
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  let tau:Nat:=if n=3 then 1 else 0
  let E:=2*d*edgeTerm a b n d
  let W:=(a+b)^(n^d)
  let P:=4*a*b
  let Q:=(a+b)^2
  have h:=(wallis t (by dsimp [t]; omega) n hn).2
  simp only [dim] at h
  have notSmall : ¬(b^2*W*P^(2*d-tau)*1 < (2*a*(b-a)*E*(a+b)^(2*(2*d-tau)))*2) :=
    fun sm=>h ⟨0,sm⟩
  rw [Nat.pow_mul,Nat.mul_one] at notSmall
  have base : E*Q^(2*d-tau) ≤ b^2*W*P^(2*d-tau) := by
    have pos : 0<2*a*(b-a) := Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)
    have small:=Nat.le_mul_of_pos_left (E*Q^(2*d-tau)) pos
    rw [←Nat.mul_assoc] at small
    change _ ≤ _ at small
    exact Nat.le_trans small (by dsimp only [Q] at *; omega)
  have tau1 : tau≤1 := by dsimp [tau]; split <;> omega
  have tauSmall : tau≤2*d := by omega
  have Qp : 0<Q:=Nat.pow_pos (by omega)
  have Pp : 0<P:=Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)
  have qcap : Q^tau≤Q := by simpa using Nat.pow_le_pow_right Qp tau1
  rw [sites_length]
  change E*Q^(2*d)≤b^2*Q*W*P^(2*d)
  calc
    _ = (E*Q^(2*d-tau))*Q^tau := by rw [Nat.mul_assoc E,←Nat.pow_add,Nat.sub_add_cancel tauSmall]
    _ ≤ (b^2*W*P^(2*d-tau))*Q := Nat.mul_le_mul base qcap
    _ ≤ (b^2*W*P^(2*d))*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right Pp (Nat.sub_le _ _)))
    _ = _ := by ac_rfl

/-- A single exponential rate bounds each site's late probability relative
to its exact first-round probability, along any strict-height-gap sequence. -/
theorem first_round_from_pairs (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (equiv : ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      lateWeight a b x≤2*E ∧ E≤2*lateWeight a b x) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x ≤ firstRoundWeight torusAdj d x a b := by
  let P:=4*a*b
  let Q:=(a+b)^2
  let F:=2*b^2*Q
  have orate : P<Q := by
    obtain ⟨v,ev⟩:=Nat.exists_eq_add_of_le (show a+1≤b by omega)
    dsimp [P,Q]; rw [ev]; grind only
  obtain ⟨c,cp,poly⟩:=poly_boost P Q 2 orate (by decide)
  obtain ⟨D,budget⟩:=poly (2*(a+b)*F) 1
  obtain ⟨S,close⟩:=equiv
  obtain ⟨B,ceil⟩:=pair_scale_ceiling a b ha p
  refine ⟨c,D+S+B+1,cp,?_⟩
  intro d hd x
  let U:=lateWeight a b x
  let N:=firstRoundWeight torusAdj d x a b
  let E:=2*d*edgeTerm a b (n d) d
  let W:=(a+b)^(sites (n d) d).length
  have ub:= (close d (by omega) x).1
  change U≤2*E at ub
  have top:=ceil d (by omega) (n d) (side d)
  change E*Q^(2*d)≤b^2*Q*W*P^(2*d) at top
  have low:=first_scale a b (Nat.lt_trans ha p) (by omega) (side d) x
  change W*P^d≤(2*d*(a+b))*N*Q^d at low
  have small:=budget d (d/c) (by omega) (Nat.mul_div_le _ _)
  rw [Nat.pow_one] at small
  let scale:=2^(d/c)
  have used : scale*F*(2*d*(a+b))*P^d≤Q^d := by
    apply Nat.le_trans _ small
    calc
      _ = d*(2*(a+b)*F*scale*P^d) := by ac_rfl
      _ ≤ (d+1)*(2*(a+b)*F*scale*P^d) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp only [scale]; ac_rfl
  have fin : U*(Q^d*Q^d)≤F*(W*P^d)*P^d := by
    rw [←Nat.pow_add,show d+d=2*d by omega]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ub)
    rw [Nat.mul_assoc 2]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 top)
    dsimp only [F]
    rw [show 2*d=d+d by omega,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  have pos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (by omega))
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos pos pos)).mp
  change (scale*U)*(Q^d*Q^d)≤N*(Q^d*Q^d)
  calc
    _ = scale*(U*(Q^d*Q^d)) := by ac_rfl
    _ ≤ scale*(F*(W*P^d)*P^d) := Nat.mul_le_mul_left _ fin
    _ ≤ scale*(F*((2*d*(a+b))*N*Q^d)*P^d) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))
    _ = (scale*F*(2*d*(a+b))*P^d)*(N*Q^d) := by ac_rfl
    _ ≤ Q^d*(N*Q^d) := Nat.mul_le_mul_right _ used
    _ = _ := by ac_rfl

theorem first_round_dominates_torus (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x ≤ firstRoundWeight torusAdj d x a b :=
  first_round_from_pairs a b ha p n side (by simpa using late_equivalent_to_pairs a b ha p n side gap 1)

theorem new_weight_split {d n : Nat} (a b : Nat) (x : Site d n) :
    weight a b _ (newlyInfected torusAdj x)=firstRoundWeight torusAdj d x a b+lateWeight a b x := by
  classical
  simp only [firstRoundWeight,lateWeight,weight_eq_moment,←moment_add]
  apply congrArg (moment a b _)
  funext s
  let A:=seedSet s
  have f : round torusAdj d A 1 x → closure torusAdj d A x := fun h=>⟨1,h⟩
  have i : A x → round torusAdj d A 1 x := fun h=>Or.inl h
  simp only [newlyInfected,AfterOne]
  by_cases hc : closure torusAdj d A x <;> by_cases hr : round torusAdj d A 1 x <;>
    by_cases h : A x <;> simp_all [A,seedSet]

/-- The second torus assertion of Proposition 2.5. The exact expected
number of first-round additions is `n^d F`. The expected total increment
lies between this and `(1+2^(-⌊d/c⌋))*n^d F`. Common Bernoulli
normalization is retained on both sides. -/
theorem torus_expected_from_site (a b : Nat)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (siteEst : ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x ≤ firstRoundWeight torusAdj d x a b) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let k:=(sites (n d) d).length
      let F:=b*binomialTailWeight a b (2*d) d*(a+b)^((n d)^d-(2*d+1))
      let Z:=moment a b k (eventCount (newlyInfected torusAdj) (sites (n d) d))
      (n d)^d*F≤Z ∧ 2^(d/c)*Z ≤ (2^(d/c)+1)*((n d)^d*F) := by
  obtain ⟨c,D,cp,bound⟩:=siteEst
  refine ⟨c,D,cp,?_⟩
  intro d hd
  let F:=b*binomialTailWeight a b (2*d) d*(a+b)^((n d)^d-(2*d+1))
  let q:=2^(d/c)
  let E:=newlyInfected (torusAdj (d:=d) (n:=n d))
  let k:=(sites (n d) d).length
  have vertex (x : Site d (n d)) : F≤weight a b k (E x) ∧ q*weight a b k (E x)≤(q+1)*F := by
    have v:=bound d hd x
    rw [torus_firstRoundWeight d (n d) a b (side d)] at v
    change q*lateWeight a b x≤F at v
    change _≤weight a b _ (newlyInfected torusAdj x) ∧ _*weight a b _ (newlyInfected torusAdj x)≤_
    rw [new_weight_split,torus_firstRoundWeight d (n d) a b (side d)]
    change F≤F+lateWeight a b x ∧ q*(F+lateWeight a b x)≤(q+1)*F
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]; omega
  have gen (xs : List (Site d (n d))) :
      xs.length*F≤moment a b k (eventCount E xs) ∧
      q*moment a b k (eventCount E xs)≤(q+1)*(xs.length*F) := by
    rw [expected_count]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.mul_add]
      have h:=vertex x
      simp only [Nat.add_mul,Nat.one_mul] at ih h ⊢
      omega
  have answer:=gen (sites (n d) d)
  rw [sites_length] at answer
  exact answer

theorem torus_expected_first_round (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let k:=(sites (n d) d).length
      let F:=b*binomialTailWeight a b (2*d) d*(a+b)^((n d)^d-(2*d+1))
      let Z:=moment a b k (eventCount (newlyInfected torusAdj) (sites (n d) d))
      (n d)^d*F≤Z ∧ 2^(d/c)*Z ≤ (2^(d/c)+1)*((n d)^d*F) :=
  torus_expected_from_site a b n side (first_round_dominates_torus a b ha p n side gap)

end Bootstrap.LateInfections
