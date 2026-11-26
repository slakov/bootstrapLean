import Bootstrap.LateError

/-! The finite many-centre estimate in Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward LocalIndependence ShortPath

private def Shared {d n : Nat} (xs : List (Site d n)) (x z : Site d n) : Prop :=
  ∃ y, y∈xs ∧ y≠x ∧ torusAdj y z

private theorem shared_cap {d n : Nat} (hn : 3≤n) (x : Site d n) (xs : List (Site d n))
    (hnd : xs.Nodup) (hx : x∈xs) :
    countOn (Shared xs x) (neighbours x) ≤ 2*(xs.length-1) := by
  classical
  have gen (ys : List (Site d n)) (ne : ∀ y∈ys, y≠x) :
      countOn (fun z=>∃ y∈ys,torusAdj y z) (neighbours x)≤2*ys.length := by
    induction ys with
    | nil =>
      rw [countOn_congr (J:=fun _=>False) _ (fun _ _=>by simp)]
      have zero:=Concentration.transfer_count x (P:=fun _=>False) (Q:=fun _=>True)
        (ys:=[]) (neighbours_nodup hn x) (fun _ _ f=>f.elim)
      exact zero
    | cons y ys ih =>
      have each:=common_count_le_two hn (Ne.symm (ne y (by simp)))
      have rest:=ih (fun v hv=>ne v (List.mem_cons_of_mem y hv))
      have u:=countOn_cover (P:=fun z=>∃ v∈y::ys,torusAdj v z)
        (Q:=torusAdj y) (R:=fun z=>∃ v∈ys,torusAdj v z)
        (fun z ⟨v,hv,ed⟩=>(List.mem_cons.mp hv).elim (fun e=>Or.inl (e ▸ ed)) (fun hm=>Or.inr ⟨v,hm,ed⟩))
        (neighbours x)
      simp only [List.length_cons,Nat.mul_succ]
      omega
  have g:=gen (xs.erase x) (fun y hy=>(hnd.mem_erase_iff.mp hy).1)
  rw [List.length_erase_of_mem hx] at g
  apply Nat.le_trans _ g
  apply countOn_mono
  rintro z ⟨y,hm,ne,ed⟩
  exact ⟨y,hnd.mem_erase_iff.mpr ⟨ne,hm⟩,ed⟩

private def Trimmed {d n : Nat} (xs : List (Site d n)) (r : Nat)
    (s : Bits (sites n d).length) (x : Site d n) : Prop :=
  r ≤ countOn (fun z=>seedsOn (sites n d) s z ∧ ¬Shared xs x z) (neighbours x)

private theorem trim_inclusion {d n G : Nat} (hn : 3≤n) (xs : List (Site d n)) (hnd : xs.Nodup)
    (s : Bits (sites n d).length) (x : Site d n) (hx : x∈xs)
    (active : d-G≤countOn (seedsOn (sites n d) s) (neighbours x)) :
    Trimmed xs (d-(G+2*(xs.length-1))) s x := by
  classical
  have a:=shared_cap hn x xs hnd hx
  have c:=countOn_cover (P:=seedsOn (sites n d) s)
    (Q:=fun z=>seedsOn (sites n d) s z ∧ ¬Shared xs x z) (R:=Shared xs x)
    (fun z hit=>by by_cases sh : Shared xs x z; exact Or.inr sh; exact Or.inl ⟨hit,sh⟩) (neighbours x)
  unfold Trimmed
  omega

private def Input {d n : Nat} (xs : List (Site d n)) (x : Site d n) (j : Fin (sites n d).length) :=
  torusAdj x (sites n d)[j] ∧ ¬Shared xs x (sites n d)[j]

private theorem trim_depends {d n : Nat} (hn : 3≤n) (xs : List (Site d n)) (r : Nat) (x : Site d n) :
    DependsOn (fun s=>Trimmed xs r s x) (Input xs x) := by
  intro s t h
  apply iff_of_eq
  apply congrArg (fun c=>r≤c)
  apply countOn_congr
  intro z hz
  by_cases shared : Shared xs x z
  · simp [shared]
  · have hd:=h (siteIndex z) (by
          simp only [Input,siteIndex_spec]
          exact ⟨(mem_neighbours hn x z).mp hz,shared⟩)
    simp [shared,seedsOn_iff_siteIndex,hd]

theorem full_marginal {d n : Nat} (hn : 3≤n) (a b r : Nat) (x : Site d n) :
    weight a b (sites n d).length (fun s=>r≤countOn (seedsOn (sites n d) s) (neighbours x)) =
      binomialTailWeight a b (2*d) r * (a+b)^((sites n d).length-2*d) := by
  let vs := neighbours x
  let j (i : Fin vs.length) := siteIndex vs[i]
  let E (s : Bits vs.length) := r≤ones vs.length s
  have eq : weight a b (sites n d).length (fun s=>r≤countOn (seedsOn (sites n d) s) vs)=
      weight a b (sites n d).length (fun s=>E (fun i=>s (j i))) := by
    apply weight_congr
    intro s
    have h:=ones_on_list (fun z=>s (siteIndex z)) vs
    rw [countOn_congr (J:=seedsOn (sites n d) s) vs (fun z _=>(seedsOn_iff_siteIndex z s).symm)] at h
    exact (congrArg (fun c=>r≤c) h.symm).to_iff
  rw [eq,weight_projection a b _ _ j (sample_indices_injective vs (neighbours_nodup hn x))]
  change binomialTailWeight a b vs.length r * _ = _
  simp [vs,neighbours_length]

/-- After deleting at most two shared neighbours per other centre, the
remaining tests use disjoint iid coordinates. -/
theorem specified_centres_weight {d n : Nat} (hn : 3≤n) (a b G : Nat) (hab : 0<a+b)
    (xs : List (Site d n)) (hnd : xs.Nodup) :
    let W := (a+b)^(sites n d).length
    let r := d-(G+2*(xs.length-1))
    let M := (a+b)^(2*d)
    let N := binomialTailWeight a b (2*d) r
    weight a b (sites n d).length (fun s=>∀ x∈xs, d-G≤countOn (seedsOn (sites n d) s) (neighbours x)) *
      M^xs.length ≤ W*N^xs.length := by
  let r := d-(G+2*(xs.length-1))
  let k := (sites n d).length
  have deg (x : Site d n) : 2*d≤k := by
    have h:=Concentration.transfer_count x (P:=fun _=>True) (Q:=fun _=>True)
      (ys:=sites n d) (neighbours_nodup hn x) (fun z _ _=>⟨mem_sites z,trivial⟩)
    simpa [Concentration.count_true,neighbours_length,k] using h
  have marg (x : Site d n) : weight a b k (fun s=>Trimmed xs r s x)*(a+b)^(2*d) ≤
      (a+b)^k * binomialTailWeight a b (2*d) r := by
    have h:=weight_mono (a:=a) (b:=b) (E:=fun s=>Trimmed xs r s x)
      (F:=fun s=>r≤countOn (seedsOn (sites n d) s) (neighbours x))
      (fun _ ht=>Nat.le_trans ht (countOn_mono (fun _ hz=>hz.1) _))
    rw [full_marginal hn a b r x] at h
    apply Nat.le_trans (Nat.mul_le_mul_right _ h)
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel (deg x),Nat.mul_comm]
    exact Nat.le_refl _
  have sep (ys : List (Site d n)) (all : ∀ x∈ys, x∈xs) (nd : ys.Nodup) :
      ys.Pairwise (fun x y=>DisjointBits (Input xs x) (Input xs y)) := by
    induction ys with
    | nil => exact .nil
    | cons x ys ih =>
      obtain ⟨miss,tail⟩:=List.nodup_cons.mp nd
      refine List.pairwise_cons.mpr ⟨?_,ih (fun z hz=>all z (List.mem_cons_of_mem _ hz)) tail⟩
      intro y hy j hx hh
      exact hx.2 ⟨y,all y (List.mem_cons_of_mem _ hy),fun e=>miss (e ▸ hy),hh.1⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono (F:=AllMarked (Trimmed xs r) xs)
    (fun s ht x hx=>trim_inclusion hn xs hnd s x hx (ht x hx))))
  exact joint_weight_le (fun x=>trim_depends hn xs r x) (Nat.pow_pos hab) marg xs (sep xs (fun _ h=>h) hnd)

/-- Equation (many-centres) with exact rational binomial tails, uniform in
the side length. For `m=M+1`, the power of the ball size contributes only
a polynomial in `d` when the radius and `M` are fixed. -/
theorem many_centres_weight {d n : Nat} (hn : 3≤n) (a b G R m : Nat) (hab : 0<a+b)
    (x : Site d n) :
    let W := (a+b)^(sites n d).length
    let r := d-(G+2*(m-1))
    let den := (a+b)^(2*d)
    let N := binomialTailWeight a b (2*d) r
    weight a b (sites n d).length (fun s=>m≤(nearCentres x (seedsOn (sites n d) s) G R).length) *
      den^m ≤ W*((2*d+1)^R*N)^m := by
  classical
  let k := (sites n d).length
  let window := Multiscale.endpoints x R
  let A := seedsOn (sites n d)
  let N := binomialTailWeight a b (2*d) (d-(G+2*(m-1)))
  let den := (a+b)^(2*d)
  let cert (xs : List (Site d n)) (s : Bits k) :=
    xs.length=m ∧ xs.Nodup ∧ ∀ z∈xs, d-G≤countOn (A s) (neighbours z)
  have inc (s : Bits k) (h : m≤(nearCentres x (A s) G R).length) :
      ∃ xs∈tuples window m, cert xs s := by
    let vs:=nearCentres x (A s) G R
    let xs:=vs.take m
    have size : xs.length=m := by rw [show xs=vs.take m from rfl,List.length_take]; exact Nat.min_eq_left h
    have nd : xs.Nodup := List.Nodup.sublist (List.take_sublist m vs)
      (List.Nodup.sublist List.filter_sublist (sites_nodup n d))
    have all (z) (hz : z∈xs) : distance x z≤R ∧ d-G≤countOn (A s) (neighbours z) := by
      have hzv : z∈vs := (List.take_sublist m vs).subset hz
      have e:= (List.mem_filter.mp hzv).2
      exact of_decide_eq_true e
    exact ⟨xs,size ▸ mem_tuples window xs (fun z hz=>Multiscale.ball_subset hn (all z hz).1),
      size,nd,fun z hz=>(all z hz).2⟩
  have cap (xs : List (Site d n)) (_ : xs∈tuples window m) :
      weight a b k (cert xs) * den^m ≤ (a+b)^k*N^m := by
    by_cases h : xs.length=m ∧ xs.Nodup
    · have hh:=specified_centres_weight hn a b G hab xs h.2
      dsimp only at hh
      rw [h.1] at hh
      exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono (fun _ he=>he.2.2))) hh
    · have emp : weight a b k (cert xs)=0 := by
        rw [←weight_empty a b k]
        exact weight_congr (fun _=>⟨fun he=>h ⟨he.1,he.2.1⟩,False.elim⟩)
      simp [emp]
  have bound:=Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono inc))
    (weighted_union cert (tuples window m) (den^m) ((a+b)^k*N^m) cap)
  apply Nat.le_trans bound
  apply Nat.le_trans (Nat.mul_le_mul_right _ (tuples_size window m))
  rw [show window.length=(2*d+1)^R from Multiscale.endpoints_length x R, Nat.mul_pow]
  exact Nat.le_of_eq (by dsimp only [N,k]; ac_rfl)

/-- The explicit exponential Markov form of (many-centres), with all
denominators cleared. -/
theorem many_centres_exponential {d n : Nat} (hn : 3≤n) (a b G R m : Nat) (hab : 0<a+b)
    (hp : a≤b) (x : Site d n) :
    let r := d-(G+2*(m-1))
    weight a b (sites n d).length (fun s=>m≤(nearCentres x (seedsOn (sites n d) s) G R).length) *
      ((a+b)^(2*d))^m ≤ (a+b)^(sites n d).length *
      ((2*d+1)^R * (2^(2*d) * (a^r * b^(2*d-r))))^m := by
  apply Nat.le_trans (many_centres_weight hn a b G R m hab x)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul_left _ (binomial_tail_le a b _ _ hp)

end Bootstrap.LateInfections
