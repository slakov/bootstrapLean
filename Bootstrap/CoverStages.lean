import Bootstrap.CoverProbability
import Bootstrap.Multiscale
import Bootstrap.ScaleGrowth

/-! Materialize the cyclic intervals used by the multiscale stopping
argument from the periodic lifts produced by the merge. -/
namespace Bootstrap.Cover.Periodic

open Bootstrap.Cover Bootstrap.Multiscale Bootstrap.Bernoulli Bootstrap.LocalIndependence

def arcRect {n d : Nat} (hn : 0 < n) (D : Rect d) : Rectangles.Rectangle d n :=
  fun i => ⟨proj hn D.lo i,proj hn D.hi i⟩

private theorem end_mod {n lo hi : Nat} (hn : 0 < n) (hlo : lo ≤ hi)
    (short : hi-lo < n) :
    hi%n = if lo%n + (hi-lo) < n then lo%n + (hi-lo) else lo%n + (hi-lo) - n := by
  have h₁ : hi%n = (lo%n + (hi-lo))%n := by rw [Nat.mod_add_mod,Nat.add_sub_of_le hlo]
  rw [h₁]
  have h₂ := Nat.mod_lt lo hn
  split
  · apply Nat.mod_eq_of_lt; assumption
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem contains_axis {n lo hi : Nat} (hn : 0 < n) (hlo : lo ≤ hi) (sh : hi-lo < n)
    (x : Fin n) :
    (Rectangles.Arc.mk (⟨lo%n,Nat.mod_lt _ hn⟩ : Fin n) ⟨hi%n,Nat.mod_lt _ hn⟩).Contains x ↔
      ∃ p, lo ≤ p ∧ p ≤ hi ∧ p%n = x.val := by
  have hl := Nat.mod_lt lo hn
  have hx := x.isLt
  let u := if lo%n ≤ x.val then x.val-lo%n else n+x.val-lo%n
  have ur : u < n := by dsimp [u]; split <;> omega
  have ux : (lo+u)%n = x.val := by
    rw [← Nat.mod_add_mod]
    dsimp [u]
    split
    · rw [Nat.add_sub_of_le (by assumption),Nat.mod_eq_of_lt hx]
    · rw [Nat.add_sub_of_le (by omega),Nat.add_comm n x.val,Nat.add_mod_right,Nat.mod_eq_of_lt hx]
  have equiv : (Rectangles.Arc.mk (⟨lo%n,Nat.mod_lt _ hn⟩ : Fin n) ⟨hi%n,Nat.mod_lt _ hn⟩).Contains x
      ↔ u ≤ hi-lo := by
    simp only [Rectangles.Arc.Contains,end_mod hn hlo sh]
    dsimp [u]
    split <;> split <;> split <;> omega
  rw [equiv]
  constructor
  · intro h
    exact ⟨lo+u,by omega,by omega,ux⟩
  · intro ⟨p,hp,ph,pe⟩
    have hpm := end_mod hn hp (by omega : p-lo < n)
    dsimp only [u]
    split <;> split at hpm <;> omega

theorem contains_arcRect {d n L : Nat} (hnL : 8*L < n) {D : Rect d}
    (ordered : ∀ j, D.lo j ≤ D.hi j) (short : Short L D) (x : Site d n) :
    Rectangles.Inside (arcRect (by omega : 0 < n) D) x ↔ Contains (by omega) D x := by
  have hn : 0 < n := by omega
  have haxis (i : Fin d) := contains_axis hn (ordered i)
    (by have := short i; omega : D.hi i-D.lo i < n) (x i)
  constructor
  · intro h
    have coord i := (haxis i).mp (h i)
    let p i := Classical.choose (coord i)
    refine ⟨p,fun i => ?_,?_⟩
    · have hit := Classical.choose_spec (coord i)
      exact ⟨hit.1,hit.2.1⟩
    · funext i
      exact Fin.ext (Classical.choose_spec (coord i)).2.2
  · rintro ⟨p,hp,rfl⟩ i
    exact (haxis i).mpr ⟨p i,(hp i).1,(hp i).2,rfl⟩

theorem proper_arcRect {d n L : Nat} (hnL : 8*L < n) (hL : 1 < L) {D : Rect d}
    (ordered : ∀ j, D.lo j ≤ D.hi j) (short : Short L D) :
    Rectangles.Proper (arcRect (by omega : 0 < n) D) := by
  intro i
  have hn : 0 < n := by omega
  have hwidth := short i
  have horder := ordered i
  have hbase := Nat.mod_lt (D.lo i) hn
  simp only [arcRect,Rectangles.Arc.Proper,proj,end_mod hn horder (by omega)]
  split <;> split <;> omega

private theorem tree_ordered {d t : Nat} {D : Rect d} {P : Point d → Prop}
    (tree : Merged t P D) (i : Fin d) : D.lo i ≤ D.hi i := by
  induction tree with
  | single _ _ => exact Nat.le_refl _
  | merge _ _ _ ih _ => exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans ih (Nat.le_max_left ..))

noncomputable def marksList {d n : Nat} (Q : Site d n → Prop) : List (Site d n) := by
  classical
  exact (sites n d).filter (fun x => decide (Q x))

@[simp] theorem mem_marksList {d n : Nat} {x : Site d n} {Q : Site d n → Prop} :
    x ∈ marksList Q ↔ Q x := by classical simp [marksList,mem_sites]

private noncomputable def kept {d n : Nat} (hn : 0 < n) (t L : Nat) (hL : 1 < L)
    (marks : List (Site d n)) := Classical.choose (torus_merge_cover hn t L hL marks)

private noncomputable def dropped {d n : Nat} (hn : 0 < n) (t L : Nat) (hL : 1 < L)
    (marks : List (Site d n)) := Classical.choose (Classical.choose_spec (torus_merge_cover hn t L hL marks))

private theorem chosen_cover {d n : Nat} (hn : 0 < n) (t L : Nat) (hL : 1 < L)
    (marks : List (Site d n)) :
    TorusCover hn t L marks (kept hn t L hL marks) (dropped hn t L hL marks) :=
  Classical.choose_spec (Classical.choose_spec (torus_merge_cover hn t L hL marks))

/-- One scale of the actual stopping construction, in the interval
representation used by the deterministic multiscale theorem. -/
noncomputable def actualStep {d n : Nat} (t R L : Nat) (hnL : 8*L < n) (hL : 1 < L)
    (ht : 2*t ≤ L) (Q : Site d n → Prop) : OneScale d n t Q := by
  let hn : 0 < n := by omega
  let marks := marksList Q
  let K := kept hn t L hL marks
  have cover := chosen_cover hn t L hL marks
  have good D (h : D ∈ K) := cover.retained D h
  have equiv D (h : D ∈ K) := contains_arcRect hnL (tree_ordered (good D h).1) (good D h).2
  exact {
    retained := K.map (arcRect hn)
    next := Rare t R L marks
    cover := by
      intro x hx
      rcases cover.covered _ (mem_marksList.mpr hx) with ⟨D,hd,hit⟩ | ⟨D,hd,hit⟩
      · exact Or.inl ⟨_,List.mem_map_of_mem hd,(equiv D hd x).mpr hit⟩
      · exact Or.inr (discarded_is_rare hnL ht (by omega) marks cover D hd x hit)
    proper := by
      rintro A ha
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ha
      exact proper_arcRect hnL hL (tree_ordered (good D hd).1) (good D hd).2
    separated := by
      rintro x A B ha hb ⟨p,hp,hin⟩ ⟨q,hq,hinq⟩
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ha
      obtain ⟨F,hf,rfl⟩ := List.mem_map.mp hb
      have deq := unique_retained_in_window cover hd hf ((equiv _ hd _).mp hin) ((equiv _ hf _).mp hinq) hp hq
      exact congrArg (arcRect hn) deq
  }


private theorem hit_actualStep {n d t R L : Nat} (hnL : 8*L < n) (hL : 1 < L)
    (ht : 2*t ≤ L) (Q : Site d n → Prop) (x : Site d n) :
    WindowHit t x (actualStep t R L hnL hL ht Q).retained →
      Hits (by omega : 0 < n) t x (kept (by omega) t L hL (marksList Q)) := by
  rintro ⟨A,ha,y,near,hy⟩
  let hn : 0 < n := by omega
  change A ∈ (kept hn t L hL (marksList Q)).map (arcRect hn) at ha
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp ha
  have good := (chosen_cover hn t L hL (marksList Q)).retained D hd
  exact ⟨D,hd,y,near,(contains_arcRect hnL (tree_ordered good.1) good.2 _).mp hy⟩

/-- Exact dyadic bounds and dependence radius for the layer used in
`stagesFromSteps`, including its actual cyclic-arc window event. -/
theorem actualStep_bounds {d n t R k a b K s : Nat} (hd : 16 ≤ d) (hK : d*d ≤ K)
    (hnL : 8*dyadicSide K d < n) (hL : 1 < dyadicSide K d) (htL : 2*t ≤ dyadicSide K d)
    (hs : 0 < s) (hsL : s*s ≤ dyadicSide K d) (ht : t ≤ s) (hR : R ≤ s)
    (loc : Fin k → Site d n) (Q : Bits k → Site d n → Prop)
    (locality : ∀ y, DependsOn (fun u => Q u y) (fun i => Window R y (loc i)))
    (hT : 0 < (a+b)^k) (hsite : ∀ y, weight a b k (fun u => Q u y)*2^K ≤ (a+b)^k) :
    let L := dyadicSide K d
    let step u := actualStep t R L hnL hL htL (Q u)
    (∀ x, DependsOn (fun u => (step u).next x) (fun i => Window (3*L+R) x (loc i))) ∧
    (∀ x, weight a b k (fun u => (step u).next x)*2^s ≤ (a+b)^k) ∧
    (∀ x, weight a b k (fun u => WindowHit t x (step u).retained)*2^(K/2) ≤ (a+b)^k) := by
  let L := dyadicSide K d
  let marks u := marksList (Q u)
  have local' : ∀ y, DependsOn (fun u => y ∈ marks u) (fun i => Window R y (loc i)) := by
    simpa only [marks,mem_marksList] using locality
  have site' : ∀ y, weight a b k (fun u => y ∈ marks u)*2^K ≤ (a+b)^k*1 := by
    simpa only [marks,mem_marksList,Nat.mul_one] using hsite
  refine ⟨rare_is_local loc marks local',?_,?_⟩
  · intro x
    let m := witnessCount L (4*R+2*t+1)
    let v := (6*L+1)^d
    have cap : weight a b k (fun u => Rare t R L (marks u) x)*(2^K)^m ≤ (a+b)^k*v^m := by
      simpa only [Nat.mul_one,L,m,v] using rare_weight_le loc marks local' hT site' x
    apply clear_factor cap _ (Nat.pow_pos (Nat.pow_pos (by omega)))
    have hdK := Nat.le_trans (Nat.mul_le_mul_right d hd) hK
    have he := packing_exponent (K := K) (by omega) hs hsL ht hR
    calc
      _ ≤ v^m*2^((K/2)*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
      _ = (v*2^(K/2))^m := by rw [Nat.mul_pow,Nat.pow_mul]
      _ ≤ (2^K)^m := Nat.pow_le_pow_left (volume_budget hd hK) _
  · intro x
    let hn : 0 < n := by omega
    let keep u := kept hn t L hL (marks u)
    let discard u := dropped hn t L hL (marks u)
    let v := (2*L+2*t+1)^d
    have cap' : weight a b k (fun u => Hits hn t x (keep u))*2^K ≤ (a+b)^k*v := by
      simpa only [Nat.mul_one,Nat.mul_comm,v,L] using
        hit_weight_le hnL marks keep discard (fun u => chosen_cover hn t L hL (marks u)) site' x
    have inc := weight_mono (a := a) (b := b) (fun u => hit_actualStep (R := R) hnL hL htL (Q u) x)
    apply Nat.le_trans (Nat.mul_le_mul_right _ inc)
    apply clear_factor cap' _ (Nat.pow_pos (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (by dsimp only [L]; omega : 2*L+2*t+1 ≤ 6*L+1) d)) (volume_budget hd hK)

/-- Scalar hypotheses on the succession of scales, including the stopping
inequality. The stochastic estimates are derived below from the seed law. -/
structure ScaleSchedule (d n t J : Nat) where
  K : Nat → Nat
  R : Nat → Nat
  firstRadius : R 0 = t
  base_le : ∀ i, i ≤ J → K 0 ≤ K i
  large : ∀ i, i < J → d*d ≤ K i
  active : ∀ i, i < J → 8*dyadicSide (K i) d < n
  width : ∀ i, i < J → 1 < dyadicSide (K i) d
  time : ∀ i, i < J → 2*t ≤ dyadicSide (K i) d
  next_pos : ∀ i, i < J → 0 < K (i+1)
  next_sq : ∀ i, i < J → K (i+1)*K (i+1) ≤ dyadicSide (K i) d
  next_time : ∀ i, i < J → t ≤ K (i+1)
  next_radius : ∀ i, i < J → R i ≤ K (i+1)
  radius_eq : ∀ i, i < J → R (i+1) = 3*dyadicSide (K i) d+R i
  terminal : n^d * 2^(K 0/2) ≤ 2^(K J)

private noncomputable def scheduledStep {d n J t : Nat} (S : ScaleSchedule d n t J)
    (i : Nat) (Q : Site d n → Prop) : OneScale d n t Q :=
  if h : i < J then actualStep t (S.R i) (dyadicSide (S.K i) d) (S.active i h)
      (S.width i h) (S.time i h) Q
  else ⟨[],Q,fun _ => Or.inr,by simp,by simp⟩

private def onScale {d n t J : Nat} (S : ScaleSchedule d n t J)
    (Q : Site d n → Prop) (i : Nat) : Site d n → Prop := iterateMarks Q (scheduledStep S) i

private theorem schedule_estimates {d n t J k a b : Nat} (S : ScaleSchedule d n t J)
    (hd : 16 ≤ d) (loc : Fin k → Site d n) (Q : Bits k → Site d n → Prop)
    (locality : ∀ y, DependsOn (fun u => Q u y) (fun i => Window t y (loc i)))
    (hT : 0 < (a+b)^k) (start : ∀ y, weight a b k (fun u => Q u y)*2^(S.K 0) ≤ (a+b)^k)
    (i : Nat) (hi : i ≤ J) :
    (∀ y, DependsOn (fun u => onScale S (Q u) i y) (fun j => Window (S.R i) y (loc j))) ∧
    (∀ y, weight a b k (fun u => onScale S (Q u) i y)*2^(S.K i) ≤ (a+b)^k) := by
  induction i with
  | zero => simpa only [onScale,iterateMarks,S.firstRadius] using And.intro locality start
  | succ i ih =>
    have hl : i < J := by omega
    have prev := ih (by omega)
    have st := actualStep_bounds hd (S.large i hl) (S.active i hl) (S.width i hl)
      (S.time i hl) (S.next_pos i hl) (S.next_sq i hl) (S.next_time i hl)
      (S.next_radius i hl) loc (fun u => onScale S (Q u) i) prev.1 hT prev.2
    simpa only [onScale,iterateMarks,scheduledStep,dif_pos hl,S.radius_eq i hl] using
      And.intro st.1 st.2.1


noncomputable def scheduledStages {d n h J : Nat} (S : ScaleSchedule d n (h+1) J) (g : Nat) :
    RandomStages d n h g J := stagesFromSteps h g J (fun _ => scheduledStep S)

/-- Testing every deterministic profile produces the initial dyadic cost.
The trace budget is explicit and has no dependence on the side length. -/
theorem initial_mark_cost {d n h g J K a b : Nat} (hn : 3 ≤ n)
    (trace : ((2^(3^(h+1)))^d+1)^J ≤ 2^K)
    (profile : ∀ x (p : Profile d n J), ProfileProper p →
      weight a b _ (fun s => Witness.marks Backward.neighbours
        (fun z => seedSet s z ∨ ProfileInside p z) d h g h x)*2^(2*K) ≤
          (a+b)^(sites n d).length) (x : Site d n) :
    weight a b _ (possibleLate x h g J)*2^K ≤ (a+b)^(sites n d).length := by
  let T := (a+b)^(sites n d).length
  let B := T/2^(2*K)
  have hp := possibleLate_weight a b hn x h g J B (fun p h =>
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (profile x p h))
  calc
    _ ≤ (((2^(3^(h+1)))^d+1)^J*B)*2^K := Nat.mul_le_mul_right _ hp
    _ ≤ (2^K*B)*2^K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ trace)
    _ = 2^(2*K)*B := by rw [Nat.pow_mul,show (2^2)^K = 2^K*2^K by
                              rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul,Nat.pow_two]]; ac_rfl
    _ ≤ T := Nat.mul_div_le _ _

/-- Every retained-scale window and the terminal nonempty-mark event have
probability at most `2^(-K₀/2)`, for the actual seed-dependent stages. -/
theorem scheduled_stage_errors {d n h g J a b : Nat} (S : ScaleSchedule d n (h+1) J)
    (hd : 16 ≤ d) (hn : 3 ≤ n) (hT : 0 < (a+b)^(sites n d).length)
    (start : ∀ x : Site d n, weight a b _ (possibleLate x h g J)*2^(S.K 0) ≤ (a+b)^(sites n d).length) :
    let P := scheduledStages S g
    let E := (a+b)^(sites n d).length / 2^(S.K 0/2)
    weight a b _ (fun s => (P s).Terminal) ≤ E ∧
    ∀ x i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ E := by
  let q (s : Inputs d n) (x : Site d n) := possibleLate x h g J s
  let loc (i : Fin (sites n d).length) := (sites n d)[i]
  let P := scheduledStages S g
  let T := (a+b)^(sites n d).length
  have prev i hi := schedule_estimates S hd loc q (fun y => possibleLate_local hn y h g J)
    hT start i hi
  constructor
  · have last (x : Site d n) : weight a b _ (fun s => (P s).marksAt J x)*2^(S.K J) ≤ T :=
      (prev J (Nat.le_refl _)).2 x
    have term := ShortPath.weighted_union (fun x (s : Inputs d n) => (P s).marksAt J x)
      (sites n d) (2^(S.K J)) T (fun x _ => last x)
    have inc := weight_mono (a := a) (b := b) (E := fun s => (P s).Terminal)
      (F := fun s => ∃ x ∈ sites n d, (P s).marksAt J x)
      (fun _ ⟨x,hx⟩ => ⟨x,mem_sites x,hx⟩)
    have hw := Nat.le_trans (Nat.mul_le_mul_right _ inc) term
    rw [show (sites n d).length*T=T*(n^d) by rw [sites_length,Nat.mul_comm]] at hw
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      (clear_factor hw S.terminal (Nat.pow_pos (by omega)))
  · intro x i
    have hl := i.isLt
    have cur := prev i.val (by omega)
    have st := actualStep_bounds hd (S.large i hl) (S.active i hl) (S.width i hl)
      (S.time i hl) (S.next_pos i hl) (S.next_sq i hl) (S.next_time i hl)
      (S.next_radius i hl) loc (fun u => onScale S (q u) i) cur.1 hT cur.2
    have cost : weight a b _ (fun u => WindowHit (h+1) x ((P u).layer i))*2^(S.K i/2) ≤ T := by
      simpa only [P,scheduledStages,stagesFromSteps,scheduledStep,dif_pos hl,q,onScale] using st.2.2 x
    have base := S.base_le i (by omega)
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega :
      S.K 0/2 ≤ S.K i/2))) cost

/-- Proposition 2.4 in finite dyadic form. From local tests for deterministic
rectangle profiles, the theorem derives the global filling estimate and the
site-wise new-infection estimate for the actual Bernoulli torus. -/
theorem nonpercolation_from_local_test {d n h g J a b : Nat}
    (S : ScaleSchedule d n (h+1) J) (hd : 16 ≤ d) (hn : 3 ≤ n) (hh : 0 < h)
    (hT : 0 < (a+b)^(sites n d).length)
    (trace : ((2^(3^(h+1)))^d+1)^J ≤ 2^(S.K 0))
    (profile : ∀ x (p : Profile d n J), ProfileProper p →
      weight a b _ (fun s => Witness.marks Backward.neighbours
        (fun z => seedSet s z ∨ ProfileInside p z) d h g h x)*2^(2*S.K 0) ≤
          (a+b)^(sites n d).length)
    (empty : ∀ x : Site d n, weight a b _ (fun s => Witness.barrier Backward.neighbours
      (seedSet s) d h g h x)*4 ≤ (a+b)^(sites n d).length*3)
    (m : Nat) (space : m*(2*d+1)^(2*h) ≤ n^d) :
    let T := (a+b)^(sites n d).length
    let E := T / 2^(S.K 0/2)
    fillWeight (torusAdj (d := d) (n := n)) a b*4^m ≤ T*3^m+(E+m*(J*E))*4^m ∧
    ∀ x : Site d n, weight a b _ (newlyInfected torusAdj x) ≤
      weight a b _ (fun s => Witness.barrier Backward.neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)
        + E + J*E := by
  have err := scheduled_stage_errors S hd hn hT (initial_mark_cost hn trace profile)
  exact ⟨fill_weight_packed a b hn hh (scheduledStages S g) m _ _ space hT err.1 err.2 empty,
    fun x => new_infection_weight a b hn hh (scheduledStages S g) x _ _ err.1 (err.2 x)⟩


theorem trace_budget {d h J K C : Nat} (hC : 0 < C)
    (hd : (3^(h+1)+1)*C ≤ d) (hJ : J ≤ d) (hK : d^3/C ≤ K) :
    ((2^(3^(h+1)))^d+1)^J ≤ 2^K := by
  let c := 3^(h+1)
  have hdpos : 1 ≤ d := by
    have positive : 0 < (3^(h+1)+1)*C := Nat.mul_pos (Nat.succ_pos _) hC
    omega
  have hb : (2^c)^d+1 ≤ 2^(c*d+1) := by
    rw [← Nat.pow_mul,Nat.pow_succ,Nat.mul_two]
    have hp := Nat.two_pow_pos (c*d)
    omega
  have he : (c*d+1)*J ≤ K := by
    apply Nat.le_trans _ hK
    apply (Nat.le_div_iff_mul_le hC).mpr
    have h₁ : c*d+1 ≤ (c+1)*d := by rw [Nat.add_mul,Nat.one_mul]; omega
    calc
      _ ≤ (((c+1)*d)*d)*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ hJ)
      _ = ((c+1)*C)*(d*d) := by ac_rfl
      _ ≤ d*(d*d) := Nat.mul_le_mul_right _ hd
      _ = d^3 := by simp [Nat.pow_succ,Nat.mul_assoc]
  calc
    _ ≤ (2^(c*d+1))^J := Nat.pow_le_pow_left hb J
    _ = 2^((c*d+1)*J) := (Nat.pow_mul ..).symm
    _ ≤ 2^K := Nat.pow_le_pow_right (by decide) he

/-- A controlled schedule supplies actual rectangle layers through the first
terminal index before the prescribed tower height. -/
theorem schedule_of_controlled {A h d n H K : Nat}
    (readyAt : ScaleGrowth.Controlled A (h+1) d K) (hside : n≤iterTower H (d^A)) :
    ∃ J, J≤H ∧ ∃ S : ScaleSchedule d n (h+1) J, S.K 0=K ∧ 16≤d := by
  obtain ⟨ready,stops⟩ := readyAt
  obtain ⟨J,hJ,_,active,last⟩ := stops H n hside
  let sch : ScaleSchedule d n (h+1) J := {
    K := ScaleGrowth.rarity d K
    R := ScaleGrowth.radius d K (h+1)
    firstRadius := rfl
    base_le := fun i _ => (ready i).initial_le
    large := fun i _ => (ready i).rarity_large
    active := active
    width := fun i _ => by have := (ready i).side_large; omega
    time := fun i _ => (ready i).side_large
    next_pos := fun i _ => (ready i).next_positive
    next_sq := fun i _ => (ready i).next_square
    next_time := fun i _ => (ready i).window_le
    next_radius := fun i _ => (ready i).radius_le
    radius_eq := fun _ _ => rfl
    terminal := by
      have he := (ready J).initial_le
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega :
        K/2 ≤ ScaleGrowth.rarity d K J/2))) last
  }
  exact ⟨J,hJ,sch,rfl,(ready 0).dimension⟩

/-- The actual scale schedule selected from a cubic rarity exponent and a
tower bound on the side. The fixed-point starting scale is exactly `K`. -/
theorem tower_schedule (C A h : Nat) (hC : 0<C) :
    ∃ D, ∀ d, D≤d → ∀ n H K, n≤iterTower H (d^A) → d^3/C≤K →
      ∃ J, J≤H ∧ ∃ S : ScaleSchedule d n (h+1) J, S.K 0=K ∧ 16≤d := by
  obtain ⟨D,hD⟩ := ScaleGrowth.eventually_ready C A (h+1) hC
  refine ⟨D,?_⟩
  intro d hd n H K hside hK
  exact schedule_of_controlled (hD d hd K hK) hside

/-- At cubic initial rarity and side at most the prescribed tower, the scalar
hypotheses on the schedule and the union bound over rectangle traces follow
for all sufficiently large dimensions. The only seed-law inputs are the
local witness and the empty-background bound. -/
theorem tower_nonpercolation_from_local_test (C A h : Nat) (hC : 0 < C) (hh : 0 < h) :
    ∃ D, ∀ d, D ≤ d → ∀ n H K g a b, 3 ≤ n → H ≤ d → n ≤ iterTower H (d^A) →
      d^3/C ≤ K → 0 < (a+b)^(sites n d).length →
      (∀ j, j ≤ H → ∀ (x : Site d n) (p : Profile d n j), ProfileProper p →
        weight a b _ (fun u => Witness.marks Backward.neighbours
          (fun z => seedSet u z ∨ ProfileInside p z) d h g h x)*2^(2*K) ≤
            (a+b)^(sites n d).length) →
      (∀ x : Site d n, weight a b _ (fun u => Witness.barrier Backward.neighbours
        (seedSet u) d h g h x)*4 ≤ (a+b)^(sites n d).length*3) →
      ∀ m, m*(2*d+1)^(2*h) ≤ n^d →
      let T := (a+b)^(sites n d).length
      let E := T / 2^(K/2)
      fillWeight (torusAdj (d := d) (n := n)) a b*4^m ≤ T*3^m+(E+m*(H*E))*4^m ∧
      ∀ x : Site d n, weight a b _ (newlyInfected torusAdj x) ≤
        weight a b _ (fun u => Witness.barrier Backward.neighbours (seedSet u) d h g h x ∧ ¬seedSet u x)
          + E + H*E := by
  obtain ⟨D,hD⟩ := tower_schedule C A h hC
  refine ⟨D+(3^(h+1)+1)*C,?_⟩
  intro d hd n H K g a b hn hH hside hK hT profile empty m space
  obtain ⟨J,hJ,sch,hstart,h16⟩:=hD d (by omega) n H K hside hK
  have got := nonpercolation_from_local_test sch h16 hn hh hT
    (by rw [hstart]; exact trace_budget hC (by omega) (by omega) hK) (by rw [hstart]; exact profile J hJ) empty m space
  dsimp only at got
  rw [hstart] at got
  let T := (a+b)^(sites n d).length
  let E := T/2^(K/2)
  have err : J*E ≤ H*E := Nat.mul_le_mul_right _ hJ
  refine ⟨Nat.le_trans got.1 ?_,fun x => Nat.le_trans (got.2 x) ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ err) _)) _
  · exact Nat.add_le_add_left err _

end Bootstrap.Cover.Periodic
