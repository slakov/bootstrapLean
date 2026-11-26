import Bootstrap.FaceTranslation
import Bootstrap.LocalIndependence

/-! Crossing a failed rectangle and projecting a surviving component onto
the block lattice in the proof of the block-tail estimate of Section 3. -/
namespace Bootstrap.BlockGrowth

open Bootstrap.Faces Bootstrap.Growth Bootstrap.ShortPath
open Bootstrap.Backward (boxNeighbours mem_boxNeighbours)

abbrev Reached {k n ell : Nat} (F : Site k n → Prop) (s : Node k n ell → Bool) (x : Site k n) :=
  ∃ t, faceProcess F s t (physical ell x)

private theorem round_later {k n ell : Nat} {F : Site k n → Prop} {s : Node k n ell → Bool}
    {x : Node k n ell} {t t' : Nat} (hle : t ≤ t') (h : faceProcess F s t x) :
    faceProcess F s t' x := by
  induction t' generalizing t with
  | zero =>
    have eq : t = 0 := by omega
    simpa only [eq] using h
  | succ u ih =>
    by_cases eq : t = u+1
    · simpa only [eq] using h
    · exact Or.inl (ih (by omega) h)

private theorem le_list_max {i : Nat} {xs : List Nat} (h : i ∈ xs) : i ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- The physical final state obeys the ordinary internal threshold rule
on the active set, even in the presence of frozen exterior and private seeds. -/
theorem reached_closed {k n ell : Nat} {F : Site k n → Prop} {s : Node k n ell → Bool}
    (x : Site k n) (active : F x) (supp : HasSupport boxAdj (Reached F s) k x) : Reached F s x := by
  obtain ⟨f,inj,hit⟩ := supp
  let times := fun i => Classical.choose (hit i).2
  let t := (List.ofFn times).foldr max 0
  refine ⟨t+1,Or.inr ⟨⟨rfl,active⟩,fun i => physical ell (f i),?_,?_⟩⟩
  · exact fun i j eq => inj i j (congrArg Prod.snd eq)
  · intro i
    refine ⟨⟨rfl,Or.inl ⟨rfl,(hit i).1⟩⟩,?_⟩
    exact round_later (t := times i) (le_list_max (List.mem_ofFn.mpr ⟨i,rfl⟩))
      (Classical.choose_spec (hit i).2)

theorem faceRound_active_mono {k n ell : Nat} {F G : Site k n → Prop}
    (sub : ∀ x, F x → G x) (s : Node k n ell → Bool) (t : Nat) (z : Node k n ell)
    (hit : faceProcess F s t z) : faceProcess G s t z := by
  induction t generalizing z with
  | zero => exact hit
  | succ t ih =>
    rcases hit with old | ⟨⟨channel,inside⟩,f,inj,next⟩
    · exact Or.inl (ih _ old)
    · exact Or.inr ⟨⟨channel,sub _ inside⟩,f,inj,fun i => ⟨(next i).1,ih _ (next i).2⟩⟩

private theorem score_bound {k b : Nat} (v : Fin k → Nat) (h : ∀ i, v i ≤ b) :
    Box.total k v ≤ k*b := by
  induction k with
  | zero => simp [Box.total]
  | succ k ih =>
    have a := ih (fun j => v j.castSucc) (fun j => h j.castSucc)
    have z := h (Fin.last k)
    simp only [Box.total,Nat.succ_mul]
    omega

private theorem walk_start {V : Type} {nbr : V → List V} {S : V → Prop} {x y : V}
    (w : Walk nbr S x y) : S x := by cases w <;> assumption

private theorem walk_append {V : Type} {nbr : V → List V} {S : V → Prop} {x y z : V}
    (w : Walk nbr S x y) (tail : Walk nbr S y z) : Walk nbr S x z := by
  induction w with
  | stop => exact tail
  | step marked edge _ ih => exact .step marked edge (ih tail)

private theorem walk_reverse {k n : Nat} {S : Site k n → Prop} {x y : Site k n}
    (w : Walk boxNeighbours S x y) : Walk boxNeighbours S y x := by
  induction w with
  | stop h => exact .stop h
  | step h e tail ih =>
    exact walk_append ih (.step (walk_start tail)
      ((mem_boxNeighbours ..).mpr (boxAdj_symm ((mem_boxNeighbours ..).mp e))) (.stop h))

/-- Failure of the actual M(k,ℓ) process on a rectangle leaves a connected
path of permanently healthy sites touching a lower and upper face of the
same coordinate. The endpoints of the active set may lie inside padding. -/
theorem failed_rectangle_crosses {k n ell : Nat} (lo hi : Site k n)
    (s : Node k n ell → Bool) (fail : ¬ succeeds (rectangle lo hi) s) :
    ∃ j : Fin k, ∃ x y, x j = lo j ∧ y j = hi j ∧
      Walk boxNeighbours (fun z => rectangle lo hi z ∧ ¬ Reached (rectangle lo hi) s z) x y := by
  classical
  let F := rectangle lo hi
  let H := fun x => F x ∧ ¬ Reached F s x
  have start : ∃ x, H x := by
    apply Classical.byContradiction
    intro none
    apply fail
    intro x hx
    exact Classical.byContradiction (fun h => none ⟨x,hx,h⟩)
  obtain ⟨z,hz⟩ := start
  let C := fun x => Walk boxNeighbours H x z
  have hxC : ∃ x, C x := ⟨z,.stop hz⟩
  have crossing : ∃ j, (∃ x, C x ∧ x j = lo j) ∧ (∃ y, C y ∧ y j = hi j) := by
    apply Classical.byContradiction
    intro miss
    let low (j : Fin k) : Prop := ∃ y, C y ∧ y j = lo j
    let score (x : Site k n) (j : Fin k) := if low j then (x j).val else n-(x j).val
    obtain ⟨x,hx,best⟩ := Box.exists_max_on (fun x => Box.total k (score x))
      hxC (k*n) (fun v _ => score_bound _ (by
        intro j
        have := (v j).isLt
        dsimp [score]
        split <;> omega))
    have contained : rectangle lo hi x := (walk_start hx).1
    have below (i : Fin k) (h : low i) : (x i).val < (hi i).val := by
      have ne : x i ≠ hi i := fun eq => miss ⟨i,h,x,hx,eq⟩
      have neq : (x i).val ≠ (hi i).val := fun eq => ne (Fin.ext eq)
      have inside := contained i
      omega
    have above (i : Fin k) (h : ¬low i) : (lo i).val < (x i).val := by
      have ne : x i ≠ lo i := fun eq => h ⟨x,hx,eq⟩
      have neq : (x i).val ≠ (lo i).val := fun eq => ne (Fin.ext eq)
      have inside := contained i
      omega
    let next (i : Fin k) : Fin n := if h : low i then
      ⟨(x i).val+1,by have := below i h; have := (hi i).isLt; omega⟩
      else ⟨(x i).val-1,by have := (x i).isLt; omega⟩
    let move (i j : Fin k) := if j=i then next i else x j
    have step (i : Fin k) : (x i).val+1 = (next i).val ∨ (next i).val+1 = (x i).val := by
      by_cases h : low i
      · exact Or.inl (by simp [next,h])
      · have := above i h
        exact Or.inr (by simp [next,h]; omega)
    have edge (i : Fin k) : boxAdj x (move i) := by
      exact ⟨i,fun j hj => by simp [move,hj],by simpa [move] using step i⟩
    have inside (i : Fin k) : F (move i) := by
      intro j
      by_cases eq : j=i
      · subst j
        have old := contained i
        by_cases dir : low i
        · have := below i dir
          simp [move,next,dir]; omega
        · have := above i dir
          simp [move,next,dir]; omega
      · simpa [move,eq] using contained j
    have up (i : Fin k) : score x i < score (move i) i := by
      by_cases dir : low i
      · simp [score,next,move,dir]
      · have := above i dir
        have := (x i).isLt
        simp [score,next,move,dir]; omega
    have higher (i : Fin k) : Box.total k (score x) < Box.total k (score (move i)) := by
      apply Box.total_lt _ _ _ i (up i)
      intro j
      by_cases eq : j=i
      · subst j
        exact Nat.le_of_lt (up i)
      · simp [score,move,eq]
    have infected (i : Fin k) : Reached F s (move i) := by
      apply Classical.byContradiction
      intro no
      have reach : C (move i) := .step ⟨inside i,no⟩ ((mem_boxNeighbours ..).mpr (boxAdj_symm (edge i))) hx
      exact Nat.not_le_of_lt (higher i) (best _ reach)
    have inject (i j : Fin k) (eq : move i = move j) : i = j := by
      apply Classical.byContradiction
      intro ne
      have sub : next i = x i := by simpa [move,ne] using congrFun eq i
      have hv := congrArg Fin.val sub
      have hs := step i
      omega
    exact (walk_start hx).2 (reached_closed x contained ⟨move,inject,fun i => ⟨edge i,infected i⟩⟩)
  obtain ⟨j,⟨x,hx,low⟩,⟨y,hy,high⟩⟩ := crossing
  exact ⟨j,x,y,low,high,walk_append hx (walk_reverse hy)⟩

/-- Split a side of length `a` into `⌊a/m⌋` consecutive intervals. The
last interval receives the remainder; every width is between `m` and
`2m−1`. Sites in the surrounding padding are assigned the nearest end
index in each coordinate. -/
structure Grid (k n m b : Nat) where
  lo : Site k n
  hi : Site k n
  positive : 0 < m
  minWidth : ∀ i, m ≤ (hi i).val+1-(lo i).val
  indexBound : ∀ i, ((hi i).val+1-(lo i).val)/m ≤ b

def Grid.width {k n m b : Nat} (p : Grid k n m b) (i : Fin k) := (p.hi i).val+1-(p.lo i).val

def Grid.count {k n m b : Nat} (p : Grid k n m b) (i : Fin k) := p.width i/m

theorem Grid.count_pos {k n m b : Nat} (p : Grid k n m b) (i : Fin k) : 0 < p.count i :=
  (Nat.le_div_iff_mul_le p.positive).mpr (by simpa using p.minWidth i)

def Grid.owner {k n m b : Nat} (p : Grid k n m b) (x : Site k n) : Site k b := fun i =>
  ⟨min (((x i).val-(p.lo i).val)/m) (p.count i-1),by
    have hi : p.count i ≤ b := p.indexBound i
    have pos := p.count_pos i
    omega⟩

def Grid.block {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (x : Site k n) : Prop :=
  rectangle p.lo p.hi x ∧ p.owner x = v

private theorem quotient_move {s t a m : Nat} (hm : 0 < m) (unit : t ≤ s+1) :
    (t-a)/m ≤ (s-a)/m+1 := by
  have raw := Nat.lt_mul_div_succ (s-a) hm
  rw [Nat.mul_comm m _] at raw
  have extra : (s-a)/m+1+1 = ((s-a)/m+1).succ := rfl
  have cap : (t-a) < ((s-a)/m+1+1)*m := by
    rw [extra,Nat.succ_mul]
    omega
  have := (Nat.div_lt_iff_lt_mul hm).mpr cap
  omega

theorem Grid.owner_step {k n m b : Nat} (p : Grid k n m b) (x y : Site k n)
    (unit : boxAdj x y) : p.owner x = p.owner y ∨ boxAdj (p.owner x) (p.owner y) := by
  obtain ⟨i,out,ad⟩ := unit
  have same (j : Fin k) (hj : j ≠ i) : p.owner x j = p.owner y j := by
    apply Fin.ext
    simp only [Grid.owner,out j hj]
  by_cases eq : p.owner x i = p.owner y i
  · exact Or.inl (funext fun j => by by_cases h : j=i; exact h ▸ eq; exact same j h)
  · right
    refine ⟨i,same,?_⟩
    have ne : (p.owner x i).val ≠ (p.owner y i).val := fun e => eq (Fin.ext e)
    have forward := quotient_move (a := (p.lo i).val) p.positive (by omega : (y i).val ≤ (x i).val+1)
    have reverse := quotient_move (a := (p.lo i).val) p.positive (by omega : (x i).val ≤ (y i).val+1)
    simp only [Grid.owner] at ne ⊢
    omega

private theorem Grid.last_index {k n m b : Nat} (p : Grid k n m b) (i : Fin k) :
    p.count i - 1 ≤ ((p.hi i).val-(p.lo i).val)/m := by
  apply (Nat.le_div_iff_mul_le p.positive).mpr
  have hm := p.positive
  have hc := p.count_pos i
  have hq : p.count i * m ≤ p.width i := Nat.div_mul_le_self _ _
  have eq : p.count i-1+1 = p.count i := by omega
  have step := congrArg (fun q => q*m) eq
  change (p.count i-1+1)*m = p.count i*m at step
  rw [Nat.succ_mul] at step
  dsimp only [Grid.width] at hq
  omega

private theorem coord_in_ball {k b r : Nat} (i : Fin k) (x y : Site k b)
    (hy : y ∈ ball boxNeighbours r x) : (y i).val ≤ (x i).val+r := by
  induction r generalizing x with
  | zero =>
    have eq : y=x := by simpa [ball] using hy
    simp [eq]
  | succ r ih =>
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hy
    have tail := ih z hy
    rcases List.mem_cons.mp hz with rfl | step
    · omega
    · obtain ⟨j,same,unit⟩ := (mem_boxNeighbours ..).mp step
      by_cases eq : i=j
      · subst i
        omega
      · have v := congrArg Fin.val (same i eq)
        omega

private theorem fails_at_owner {k n m b ell : Nat} (p : Grid k n m b) (s : Node k n ell → Bool)
    {x : Site k n} (active : rectangle p.lo p.hi x) (healthy : ¬Reached (rectangle p.lo p.hi) s x) :
    ¬succeeds (p.block (p.owner x)) s := by
  intro pass
  obtain ⟨t,ht⟩ := pass x ⟨active,rfl⟩
  exact healthy ⟨t,faceRound_active_mono (fun _ hz => hz.1) s t _ ht⟩

/-- The path in the actual failed rectangle projects to a connected path
of blocks that failed their own face-model test on the original bits. -/
theorem Grid.failure_projects {k n m b ell : Nat} (p : Grid k n m b)
    (s : Node k n ell → Bool) (fail : ¬succeeds (rectangle p.lo p.hi) s) :
    ∃ i : Fin k, ∃ x y : Site k b, (x i).val = 0 ∧ (y i).val+1 = p.count i ∧
      Walk boxNeighbours (fun v => ¬succeeds (p.block v) s) x y := by
  obtain ⟨i,x,y,hx,hy,path⟩ := failed_rectangle_crosses p.lo p.hi s fail
  refine ⟨i,p.owner x,p.owner y,?_,?_,?_⟩
  · simp [Grid.owner,hx]
  · have hi := p.count_pos i
    simp only [Grid.owner,hy,Nat.min_eq_right (p.last_index i)]
    omega
  · clear hx hy fail
    induction path with
    | stop hx => exact .stop (fails_at_owner p s hx.1 hx.2)
    | @step x y z hx e _ tail =>
      rcases p.owner_step x y ((mem_boxNeighbours ..).mp e) with equal | adjacent
      · exact equal ▸ tail
      · exact .step (fails_at_owner p s hx.1 hx.2) ((mem_boxNeighbours ..).mpr adjacent) tail

/-- When all side subdivisions have at least `r+2` blocks, failure
forces the block event bounded by the short path test with radius `r`. -/
theorem Grid.failure_far {k n m b ell : Nat} (p : Grid k n m b) (r : Nat)
    (wide : ∀ i, r+2 ≤ p.count i) (s : Node k n ell → Bool)
    (fail : ¬succeeds (rectangle p.lo p.hi) s) :
    FarConnection boxNeighbours (fun v => ¬succeeds (p.block v) s) r := by
  obtain ⟨i,x,y,left,right,path⟩ := p.failure_projects s fail
  refine ⟨x,y,path,?_⟩
  intro near
  have h := coord_in_ball i x y near
  have w := wide i
  omega

/-- All states of a block test depend only on that block and its one-site
physical neighbourhood, including the private channels. -/
theorem succeeds_local {k n ell : Nat} (F : Site k n → Prop) (s t : Node k n ell → Bool)
    (agree : ∀ z, (F z.2 ∨ ∃ x, F x ∧ boxAdj x z.2) → s z = t z) :
    succeeds F s ↔ succeeds F t := by
  let near := fun z : Node k n ell => F z.2 ∨ ∃ x, F x ∧ boxAdj x z.2
  have child (z w : Node k n ell) (hz : updates F z) (e : edge z w) : near w := by
    rcases e.2 with ⟨_,adj⟩ | ⟨_,pos⟩
    · exact Or.inr ⟨z.2,hz.2,adj⟩
    · exact Or.inl (pos ▸ hz.2)
  have transfer (s t : Node k n ell → Bool) (same : ∀ z, near z → s z = t z)
      (u : Nat) (z : Node k n ell) (hz : near z) (infection : faceProcess F s u z) :
      faceProcess F t u z := by
    induction u generalizing z with
    | zero => exact (same _ hz).symm.trans infection
    | succ u ih =>
      rcases infection with old | ⟨active,f,inj,neighbors⟩
      · exact Or.inl (ih _ hz old)
      · exact Or.inr ⟨active,f,inj,fun i =>
          ⟨(neighbors i).1,ih _ (child z _ active (neighbors i).1) (neighbors i).2⟩⟩
  constructor
  · intro pass x hx
    obtain ⟨u,hu⟩ := pass x hx
    exact ⟨u,transfer s t agree u _ (Or.inl hx) hu⟩
  · intro pass x hx
    obtain ⟨u,hu⟩ := pass x hx
    exact ⟨u,transfer t s (fun z hz => (agree z hz).symm) u _ (Or.inl hx) hu⟩

/-- The actual box has degree at most `2k`, including padded index sites. -/
theorem box_degree {k n : Nat} (x : Site k n) : (boxNeighbours x).length ≤ 2*k := by
  induction k with
  | zero => simp [boxNeighbours]
  | succ k ih =>
    have rest := ih (fun i => x i.succ)
    have axis : (Backward.intervalSteps (x 0)).length ≤ 2 := by
      unfold Backward.intervalSteps
      split <;> split <;> simp
    change (((Backward.intervalSteps (x 0)).map _ ) ++ (boxNeighbours (fun i => x i.succ)).map _).length ≤ _
    simp only [List.length_append,List.length_map]
    omega

open Bootstrap.Bernoulli

/-- Inputs for the independent Bernoulli variables of the padded rectangle. -/
noncomputable abbrev modelBits {k n ell : Nat} (s : Bits (enumNodes k n ell).length) :
    Node k n ell → Bool := fun z => s (idx z)

theorem Grid.block_local {k n m b ell : Nat} (p : Grid k n m b) (v : Site k b) :
    LocalIndependence.DependsOn
      (fun s : Bits (enumNodes k n ell).length => ¬ succeeds (p.block v) (modelBits s))
      (fun i => p.owner ((enumNodes k n ell)[i]).2 ∈ ball boxNeighbours 1 v) := by
  intro s t equal
  apply not_congr
  apply succeeds_local
  intro z hz
  apply equal (idx z)
  rw [idx_spec]
  rcases hz with active | ⟨x,inside,unit⟩
  · rw [active.2]; exact self_mem_ball _ _ _
  · rcases p.owner_step x z.2 unit with same | adj
    · rw [←same,inside.2]; exact self_mem_ball _ _ _
    · rw [←inside.2]
      exact edge_mem_ball _ _ (by decide) ((mem_boxNeighbours ..).mpr adj)

/-- The quantitative block-tail comparison for one actual padded target.
The only probability input is the one-block failure estimate. The input
balls for index vertices at distance greater than two are proved disjoint
under the original iid law. -/
theorem Grid.path_bound {k n m b ell : Nat} (p : Grid k n m b) (a c num den distance : Nat)
    (distPos : 0 < distance) (span : ∀ i, distance+1 ≤ p.count i) (mass : 0 < a+c)
    (denPos : 0 < den) (branch : ((2*k+1)^2)^4*num ≤ den)
    (single : ∀ v, modelWeight a c (fun s : Node k n ell → Bool => ¬ succeeds (p.block v) s)*den ≤
      (a+c)^(inputCount k n ell)*num) :
    (modelWeight a c (fun s : Node k n ell → Bool => ¬ succeeds (rectangle p.lo p.hi) s))^8 *
      den^distance ≤ (b^k*(a+c)^(inputCount k n ell))^8*num^distance := by
  let S := fun s : Bits (enumNodes k n ell).length => fun v => ¬ succeeds (p.block v) (modelBits s)
  let loc := fun i : Fin (enumNodes k n ell).length => p.owner ((enumNodes k n ell)[i]).2
  have raw := LocalIndependence.graph_local_short_path (t := 1) (a := a) (b := c)
    (sites b k) boxNeighbours mem_sites box_degree
    (fun x y e => (mem_boxNeighbours ..).mpr (boxAdj_symm ((mem_boxNeighbours ..).mp e)))
    (by decide) distPos (Nat.pow_pos mass) denPos branch loc S p.block_local
    (fun v => by simpa only [modelWeight,←enum_length] using single v)
  have inc : modelWeight a c (fun s : Node k n ell → Bool => ¬succeeds (rectangle p.lo p.hi) s) ≤
      weight a c _ (fun s => FarConnection boxNeighbours (S s) (distance-1)) :=
    weight_mono fun s fail => p.failure_far _ (fun i => by have := span i; omega) (modelBits s) fail
  have base := Nat.le_trans (Nat.mul_le_mul_right (den^distance) (Nat.pow_le_pow_left inc 8)) raw
  simpa only [sites_length,enum_length] using base

def Grid.valid {k n m b : Nat} (p : Grid k n m b) (v : Site k b) : Prop :=
  ∀ i, (v i).val < p.count i

private def Grid.leftN {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (i : Fin k) :=
  (p.lo i).val + (v i).val*m

private def Grid.rightN {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (i : Fin k) :=
  if (v i).val+1 = p.count i then (p.hi i).val else (p.lo i).val+((v i).val+1)*m-1

theorem Grid.sides {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (hv : p.valid v) (i : Fin k) :
    (p.lo i).val ≤ p.leftN v i ∧ p.rightN v i ≤ (p.hi i).val ∧
      m ≤ p.rightN v i+1-p.leftN v i ∧ p.rightN v i+1-p.leftN v i ≤ 2*m := by
  have hm := p.positive
  have wpos := p.minWidth i
  have valid := hv i
  have lower : p.count i*m ≤ p.width i := Nat.div_mul_le_self _ _
  have upper : p.width i < (p.count i+1)*m := by
    simpa only [Grid.count,Nat.mul_comm m _] using Nat.lt_mul_div_succ (p.width i) hm
  rw [Nat.succ_mul] at upper
  have enough := Nat.mul_le_mul_right m (show (v i).val+1 ≤ p.count i by omega)
  rw [Nat.succ_mul] at enough
  dsimp only [Grid.width] at lower upper
  unfold Grid.leftN Grid.rightN
  split
  · rename_i last
    have eq := congrArg (fun z => z*m) last
    change ((v i).val+1)*m = p.count i*m at eq
    rw [Nat.succ_mul] at eq
    omega
  · rw [Nat.succ_mul]
    omega

def Grid.lower {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (hv : p.valid v) : Site k n :=
  fun i => ⟨p.leftN v i,by
    have H := p.sides v hv i
    have := (p.hi i).isLt
    have := p.positive
    omega⟩

def Grid.upper {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (hv : p.valid v) : Site k n :=
  fun i => ⟨p.rightN v i,Nat.lt_of_le_of_lt (p.sides v hv i).2.1 (p.hi i).isLt⟩

theorem Grid.is_rectangle {k n m b : Nat} (p : Grid k n m b) (v : Site k b) (hv : p.valid v) :
    p.block v = rectangle (p.lower v hv) (p.upper v hv) := by
  funext x
  apply propext
  have axis (i : Fin k) (inside : (p.lo i).val ≤ (x i).val ∧ (x i).val ≤ (p.hi i).val) :
      p.owner x i = v i ↔ p.leftN v i ≤ (x i).val ∧ (x i).val ≤ p.rightN v i := by
    have hlow := Nat.le_div_iff_mul_le (k := m) (x := (v i).val)
      (y := (x i).val-(p.lo i).val) p.positive
    have hhigh := Nat.div_lt_iff_lt_mul (k := m) (y := (v i).val+1)
      (x := (x i).val-(p.lo i).val) p.positive
    rw [Nat.succ_mul] at hhigh
    have hvi := hv i
    have hm := p.positive
    have prod : ((v i).val+1)*m = (v i).val*m+m := Nat.succ_mul _ _
    rw [←Fin.val_inj]
    simp only [Grid.owner, Grid.leftN, Grid.rightN]
    split <;> omega
  constructor
  · rintro ⟨inside,eq⟩ i
    exact (axis i (inside i)).mp (congrFun eq i)
  · intro inside
    have parent : rectangle p.lo p.hi x := fun i => by
      have H := p.sides v hv i
      have h := inside i
      change p.leftN v i ≤ (x i).val ∧ (x i).val ≤ p.rightN v i at h
      omega
    exact ⟨parent,funext fun i => (axis i (parent i)).mpr (inside i)⟩

/-- Every block has its original seed law and failure probability bounded
by the rectangular maximum at side `m`, including the longer last block.
Unused index vertices correspond to empty successful tests. -/
theorem Grid.block_max {k n m b ell : Nat} (p : Grid k n m b) (a c T : Nat)
    (pos : ∀ i, 1 ≤ (p.lo i).val) (pad : ∀ i, (p.hi i).val+1 < n)
    (Tbig : inputCount k n ell ≤ T) (Tcanon : (ell+1)*(2*m+2)^k ≤ T) (v : Site k b) :
    modelWeight a c (fun s : Node k n ell → Bool => ¬succeeds (p.block v) s) *
      (a+c)^(T-inputCount k n ell) ≤ maxFailure a c k ell m T := by
  classical
  by_cases hv : p.valid v
  · rw [p.is_rectangle v hv]
    apply subrectangle_bound a c m T p.positive _ _ _ _ _ _ Tbig Tcanon
    · exact fun i => Nat.le_trans (pos i) (p.sides v hv i).1
    · intro i
      have := (p.sides v hv i).2.1
      have := pad i
      change p.rightN v i+1 < n
      omega
    · exact fun i => (p.sides v hv i).2.2.1
    · exact fun i => (p.sides v hv i).2.2.2
  · have empty (x : Site k n) (hx : p.block v x) : False := by
      apply hv
      intro i
      have eq := congrArg Fin.val (congrFun hx.2 i)
      have hi := p.count_pos i
      dsimp only [Grid.owner] at eq
      omega
    have none (s : Node k n ell → Bool) : ¬succeeds (p.block v) s ↔ False :=
      ⟨fun bad => bad (fun x hx => False.elim (empty x hx)),False.elim⟩
    simp [modelWeight,none]

private theorem power_above (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_two]; omega

private theorem twice_le_power (n : Nat) : 2*n+1 ≤ 2^(n+1) := by
  have h := power_above n
  rw [Nat.pow_succ,Nat.mul_two]
  omega

private theorem branch_small {k D : Nat} (hk : k ≤ D) : ((2*k+1)^2)^4*1 ≤ 2^(100*D) := by
  have h := Nat.pow_le_pow_left (power_above (2*k)) 8
  simp only [Nat.mul_one,←Nat.pow_mul,show 2*4=8 by decide]
  exact Nat.le_trans h (by rw [←Nat.pow_mul]; apply Nat.pow_le_pow_right (by decide); omega)

private theorem unpad {w den q T z : Nat} (hq : 0 < q) (hz : z ≤ T)
    (padded : w*q^(T-z)*den ≤ q^T) : w*den ≤ q^z := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := T-z) hq)
  have hr : q^z*q^(T-z) = q^T := by rw [←Nat.pow_add,Nat.add_sub_of_le hz]
  rw [hr]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using padded

private theorem Grid.union_bound {k n m b ell : Nat} (p : Grid k n m b) (a c den : Nat)
    (single : ∀ v, modelWeight a c (fun s : Node k n ell → Bool => ¬ succeeds (p.block v) s)*den ≤
      (a+c)^(inputCount k n ell)) :
    modelWeight a c (fun s : Node k n ell → Bool => ¬ succeeds (rectangle p.lo p.hi) s)*den ≤
      b^k*(a+c)^(inputCount k n ell) := by
  let S := fun v => fun s : Bits (enumNodes k n ell).length => ¬succeeds (p.block v) (modelBits s)
  have h := weighted_union S (sites b k) den ((a+c)^inputCount k n ell) (fun v _ => single v)
  have inc : modelWeight a c (fun s : Node k n ell → Bool => ¬succeeds (rectangle p.lo p.hi) s) ≤
      weight a c _ (fun s => ∃ v, v ∈ sites b k ∧ S v s) := by
    apply weight_mono
    intro bits fail
    obtain ⟨_,x,_,_,_,path⟩ := p.failure_projects (modelBits bits) fail
    exact ⟨x,mem_sites x,walk_start (S := fun v => ¬succeeds (p.block v) (modelBits bits)) path⟩
  simpa only [sites_length] using Nat.le_trans (Nat.mul_le_mul_right den inc) h

/-- Arithmetic behind the two regimes of the block-tail test. Here a
block fails with probability at most `2^(-100D)`, there are at most
`(2q+1)^k` blocks, and their spanning distance is at least `q-1`. -/
private theorem compress_tail {D k q b W mass : Nat} (hk : k ≤ D) (hq : 1 ≤ q)
    (cap : b ≤ 2*q+1)
    (small : W*2^(100*D) ≤ b^k*mass)
    (large : 3 ≤ q → W^8*(2^(100*D))^(q-1) ≤ (b^k*mass)^8) :
    W*2^(8*D*(q+1)) ≤ mass := by
  have side : b^k ≤ 2^(D*(q+1)) := by
    calc
      _ ≤ (2^(q+1))^k := Nat.pow_le_pow_left (Nat.le_trans cap (twice_le_power q)) _
      _ = 2^((q+1)*k) := (Nat.pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_comm D (q+1)]
        exact Nat.mul_le_mul_left _ hk)
  let target := 8*D*(q+1)
  change W*2^target ≤ mass
  by_cases hq3 : 7 ≤ q
  · have H := large (by omega)
    have sides := Nat.pow_le_pow_left (Nat.mul_le_mul_right mass side) 8
    have H' := Nat.le_trans H sides
    have room : target*8 + (D*(q+1))*8 ≤ (100*D)*(q-1) := by
      calc
        _ = D*((8*8+8)*(q+1)) := by
          dsimp only [target]
          rw [Nat.add_mul (8*8) 8 (q+1), Nat.mul_add D ((8*8)*(q+1)) (8*(q+1))]
          ac_rfl
        _ ≤ D*(100*(q-1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ac_rfl
    apply (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := (D*(q+1))*8) (by decide : 0<2))
    calc
      _ = W^8 * 2^(target*8 + (D*(q+1))*8) := by
        rw [Nat.mul_pow, Nat.pow_add 2 (target*8), Nat.pow_mul 2 target]
        ac_rfl
      _ ≤ W^8 * (2^(100*D))^(q-1) := by
        rw [←Nat.pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
      _ ≤ _ := by
        simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm] using H'
  · have hq2 : q+1 ≤ 7 := by omega
    have bound := Nat.mul_le_mul_left D hq2
    have room : target+D*(q+1) ≤ 100*D := by
      dsimp [target]
      rw [Nat.mul_assoc]
      omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := D*(q+1)) (by decide : 0<2))
    calc
      _ = W*2^(target+D*(q+1)) := by rw [Nat.pow_add 2 target (D*(q+1))]; ac_rfl
      _ ≤ W*2^(100*D) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) room)
      _ ≤ b^k*mass := small
      _ ≤ _ := by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right mass side

/-- A genuine dyadic block tail on the larger rectangle. The maximum on
the smaller boxes is evaluated on the common denominator `(a+c)^T`.
This gives a slightly stronger `5D(⌊n/m⌋+1)` in place of `5Dn/m`. -/
theorem Grid.tail_of_max_eight {k n m b ell : Nat} (p : Grid k n m b) (a c T D q : Nat)
    (mass : 0 < a+c) (hk : k ≤ D) (hq : 1 ≤ q) (cap : b ≤ 2*q+1)
    (span : ∀ i, q ≤ p.count i) (pos : ∀ i, 1 ≤ (p.lo i).val) (pad : ∀ i, (p.hi i).val+1 < n)
    (Tbig : inputCount k n ell ≤ T) (Tcanon : (ell+1)*(2*m+2)^k ≤ T)
    (base : maxFailure a c k ell m T * 2^(100*D) ≤ (a+c)^T) :
    modelWeight a c (fun s : Node k n ell → Bool => ¬succeeds (rectangle p.lo p.hi) s) *
      2^(8*D*(q+1)) ≤ (a+c)^(inputCount k n ell) := by
  have blocks (v : Site k b) : modelWeight a c
      (fun s : Node k n ell → Bool => ¬succeeds (p.block v) s)*2^(100*D) ≤ (a+c)^(inputCount k n ell) :=
    unpad mass Tbig (Nat.le_trans (Nat.mul_le_mul_right _ (p.block_max a c T pos pad Tbig Tcanon v)) base)
  apply compress_tail hk hq cap (p.union_bound a c _ blocks)
  intro large
  have path := p.path_bound a c 1 (2^(100*D)) (q-1) (by omega) (fun i => by have := span i; omega)
    mass (Nat.pow_pos (by decide)) (branch_small hk) (fun v => by simpa using blocks v)
  simpa only [Nat.one_pow,Nat.mul_one] using path

theorem Grid.tail_of_max {k n m b ell : Nat} (p : Grid k n m b) (a c T D q : Nat)
    (mass : 0 < a+c) (hk : k ≤ D) (hq : 1 ≤ q) (cap : b ≤ 2*q+1)
    (span : ∀ i, q ≤ p.count i) (pos : ∀ i, 1 ≤ (p.lo i).val) (pad : ∀ i, (p.hi i).val+1 < n)
    (Tbig : inputCount k n ell ≤ T) (Tcanon : (ell+1)*(2*m+2)^k ≤ T)
    (base : maxFailure a c k ell m T * 2^(100*D) ≤ (a+c)^T) :
    modelWeight a c (fun s : Node k n ell → Bool => ¬succeeds (rectangle p.lo p.hi) s) *
      2^(5*D*(q+1)) ≤ (a+c)^(inputCount k n ell) := by
  have exponent := Nat.mul_le_mul_right (q+1) (by omega : 5*D≤8*D)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponent))
    (p.tail_of_max_eight a c T D q mass hk hq cap span pos pad Tbig Tcanon base)

theorem quotient_cap {m n : Nat} (hm : 0 < m) : 2*n/m ≤ 2*(n/m)+1 := by
  have smaller := Nat.lt_mul_div_succ n hm
  have twice := Nat.mul_lt_mul_of_pos_left smaller (by decide : 0<2)
  have heq : (2*(n/m)+1+1)*m = 2*(m*(n/m+1)) := by
    rw [Nat.mul_add m, Nat.mul_one,Nat.mul_add 2, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have eq : 2*(n/m)*m = 2*(m*(n/m)) := by ac_rfl
    omega
  have := (Nat.div_lt_iff_lt_mul (x := 2*n) (y := 2*(n/m)+1+1) hm).mpr (heq ▸ twice)
  omega

/-- The block-tail implication in Section 3 for the actual maxima `g`.
Writing `g_N = maxFailure ... N T / (a+c)^T`, a bound `g_m ≤ 2^(-100D)`
implies `g_n ≤ 2^(-8D(⌊n/m⌋+1))` at every `n ≥ m ≥ 1`. -/
theorem maxFailure_block_tail_eight (a c k ell m n D T : Nat) (mass : 0 < a+c)
    (hm : 0 < m) (hmn : m ≤ n) (hk : k ≤ D) (hT : (ell+1)*(2*n+2)^k ≤ T)
    (base : maxFailure a c k ell m T * 2^(100*D) ≤ (a+c)^T) :
    maxFailure a c k ell n T * 2^(8*D*(n/m+1)) ≤ (a+c)^T := by
  apply maxFailure_mul_le
  intro w
  let N := paddedLength w
  have hN : n+2 ≤ N := by dsimp [N,paddedLength]; split <;> omega
  have padded (i : Fin k) : n+(w i).val+1 < N := by
    dsimp [N,paddedLength]
    split
    · rename_i all
      have := all i
      omega
    · have := (w i).isLt
      omega
  let lo : Site k N := fun _ => ⟨1,by omega⟩
  let hi : Site k N := fun i => ⟨n+(w i).val,by have := padded i; omega⟩
  let p : Grid k N m (2*n/m) := {
    lo := lo
    hi := hi
    positive := hm
    minWidth := fun i => by dsimp [lo,hi]; omega
    indexBound := fun i => by
      dsimp [lo,hi]
      apply Nat.div_le_div_right
      have := (w i).isLt
      omega
  }
  have pos (i : Fin k) : 1 ≤ (p.lo i).val := Nat.le_refl _
  have full : rectangle p.lo p.hi = activeWidths w := rfl
  have Tbig := Nat.le_trans (normalizer_fits w ell) hT
  have Tcanon : (ell+1)*(2*m+2)^k ≤ T := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hT
  have law := p.tail_of_max_eight a c T D (n/m) mass hk
    ((Nat.le_div_iff_mul_le hm).mpr (by simpa using hmn)) (quotient_cap hm)
    (fun i => by
      apply Nat.div_le_div_right
      change n ≤ n+(w i).val+1-1
      omega) pos padded Tbig Tcanon base
  rw [full] at law
  unfold rectangleFailure rectWeight
  let W := modelWeight a c (fun s : Node k N ell → Bool => ¬succeeds (activeWidths w) s)
  change W * (a+c)^(T-inputCount k N ell) * 2^(8*D*(n/m+1)) ≤ _
  calc
    _ = (W*2^(8*D*(n/m+1)))*(a+c)^(T-inputCount k N ell) := by ac_rfl
    _ ≤ (a+c)^inputCount k N ell * (a+c)^(T-inputCount k N ell) := Nat.mul_le_mul_right _ law
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le Tbig]

/-- A convenient weaker exponent for callers of the block estimate. -/
theorem maxFailure_block_tail (a c k ell m n D T : Nat) (mass : 0 < a+c)
    (hm : 0 < m) (hmn : m ≤ n) (hk : k ≤ D) (hT : (ell+1)*(2*n+2)^k ≤ T)
    (base : maxFailure a c k ell m T * 2^(100*D) ≤ (a+c)^T) :
    maxFailure a c k ell n T * 2^(5*D*(n/m+1)) ≤ (a+c)^T := by
  have e := Nat.mul_le_mul_right (n/m+1) (by omega : 5*D≤8*D)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e))
    (maxFailure_block_tail_eight a c k ell m n D T mass hm hmn hk hT base)

open Classical in
/-- The ordinary internally seeded model clears every seed outside `F`.
With `ell = 0` there are no private sites. -/
noncomputable def insideBits {k n : Nat} (F : Site k n → Prop)
    (s : Node k n 0 → Bool) (z : Node k n 0) := if F z.2 then s z else false

def internallySpans {k n : Nat} (F : Site k n → Prop) (s : Node k n 0 → Bool) : Prop :=
  succeeds F (insideBits F s)

theorem crop_seed_mono {k n : Nat} {F G : Site k n → Prop} (h : ∀ x, F x → G x)
    (s : Node k n 0 → Bool) (z : Node k n 0) (hz : insideBits F s z = true) :
    insideBits G s z = true := by
  classical
  by_cases inF : F z.2
  · simpa [insideBits,h _ inF] using (show s z = true by simpa [insideBits,inF] using hz)
  · simp [insideBits,inF] at hz

theorem seed_mono_round {k n ell : Nat} (F : Site k n → Prop) (s t : Node k n ell → Bool)
    (h : ∀ z, s z = true → t z = true) (u : Nat) (x : Node k n ell) (hs : faceProcess F s u x) :
    faceProcess F t u x := by
  induction u generalizing x with
  | zero => exact h _ hs
  | succ u ih =>
    rcases hs with old | ⟨active,f,inj,support⟩
    · exact Or.inl (ih _ old)
    · exact Or.inr ⟨active,f,inj,fun i => ⟨(support i).1,ih _ (support i).2⟩⟩

private theorem walk_mono {V : Type} {nbr : V → List V} {S T : V → Prop} {x y : V}
    (sub : ∀ v, S v → T v) (w : Walk nbr S x y) : Walk nbr T x y := by
  induction w with
  | stop h => exact .stop (sub _ h)
  | step h e _ ih => exact .step (sub _ h) e ih

/-- Failed internally seeded rectangles have a crossing of internally
failed blocks. Each block test discards even those seeds in the other
blocks of the same target. -/
theorem Grid.internal_projects {k n m b : Nat} (p : Grid k n m b)
    (s : Node k n 0 → Bool) (fail : ¬internallySpans (rectangle p.lo p.hi) s) :
    ∃ i : Fin k, ∃ x y : Site k b, (x i).val = 0 ∧ (y i).val+1 = p.count i ∧
      Walk boxNeighbours (fun v => ¬internallySpans (p.block v) s) x y := by
  let F := rectangle p.lo p.hi
  obtain ⟨i,x,y,hx,hy,walk⟩ := p.failure_projects (insideBits F s) fail
  refine ⟨i,x,y,hx,hy,walk_mono (fun v hfail hpass => hfail ?_) walk⟩
  intro z hz
  obtain ⟨t,ht⟩ := hpass z hz
  exact ⟨t,seed_mono_round (p.block v) _ _ (crop_seed_mono (fun _ h => h.1) s) t _ ht⟩

theorem Grid.internal_local {k n m b : Nat} (p : Grid k n m b) (v : Site k b) :
    LocalIndependence.DependsOn
      (fun s : Bits (enumNodes k n 0).length => ¬ internallySpans (p.block v) (modelBits s))
      (fun i => p.owner ((enumNodes k n 0)[i]).2 = v) := by
  intro s t he
  apply not_congr
  apply succeeds_local
  intro z _
  by_cases h : p.block v z.2
  · have agree := he (idx z) (by simpa only [idx_spec] using h.2)
    simpa [insideBits,h,modelBits] using agree
  · simp [insideBits,h]

/-- Ordinary analogue of the block-tail implication. Every probability
hypothesis refers to an internally seeded block in its actual position in
the padded graph. Distinct block events have disjoint seed supports. -/
theorem Grid.internal_tail {k n m b : Nat} (p : Grid k n m b) (a c D q : Nat)
    (mass : 0 < a+c) (hk : k ≤ D) (hq : 1 ≤ q) (cap : b ≤ 2*q+1) (span : ∀ i, q ≤ p.count i)
    (small : ∀ v, modelWeight a c (fun s : Node k n 0 → Bool => ¬ internallySpans (p.block v) s) *
      2^(100*D) ≤ (a+c)^inputCount k n 0) :
    modelWeight a c (fun s : Node k n 0 → Bool => ¬ internallySpans (rectangle p.lo p.hi) s) *
      2^(5*D*(q+1)) ≤ (a+c)^inputCount k n 0 := by
  let den := 2^(100*D)
  let S := fun s : Bits (enumNodes k n 0).length => fun v => ¬internallySpans (p.block v) (modelBits s)
  let loc := fun i : Fin (enumNodes k n 0).length => p.owner ((enumNodes k n 0)[i]).2
  have inc : modelWeight a c (fun s : Node k n 0 → Bool => ¬internallySpans (rectangle p.lo p.hi) s) ≤
      weight a c _ (fun s => ∃ v, v ∈ sites b k ∧ S s v) := by
    apply weight_mono
    intro s fail
    obtain ⟨_,x,_,_,_,w⟩ := p.internal_projects (modelBits s) fail
    exact ⟨x,mem_sites x,walk_start (S := S s) w⟩
  have union := weighted_union (fun v s => S s v) (sites b k) den ((a+c)^inputCount k n 0)
    (fun v _ => small v)
  have exponent := Nat.mul_le_mul_right (q+1) (by omega : 5*D≤8*D)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) exponent))
  apply compress_tail hk hq cap
  · simpa only [sites_length] using Nat.le_trans (Nat.mul_le_mul_right den inc) union
  · intro large
    have local' (v : Site k b) : LocalIndependence.DependsOn (fun s => S s v)
        (fun i => loc i ∈ ball boxNeighbours 1 v) := by
      intro s t same
      apply p.internal_local v s t
      intro i eq
      apply same i
      change loc i = v at eq
      rw [eq]
      exact self_mem_ball _ _ _
    have raw := LocalIndependence.graph_local_short_path (a := a) (b := c) (N := 1) (M := den)
      (t := 1) (aDist := q-1) (sites b k) boxNeighbours mem_sites box_degree
      (fun x y e => (mem_boxNeighbours ..).mpr (boxAdj_symm ((mem_boxNeighbours ..).mp e)))
      (by decide) (by omega) (Nat.pow_pos mass) (Nat.pow_pos (by decide)) (branch_small hk) loc S
      local' (fun v => by simpa only [Nat.mul_one, modelWeight,←enum_length] using small v)
    have hfar : modelWeight a c (fun s : Node k n 0 → Bool => ¬internallySpans (rectangle p.lo p.hi) s) ≤
        weight a c _ (fun s => FarConnection boxNeighbours (S s) (q-1-1)) := by
      apply weight_mono
      intro s fail
      obtain ⟨i,x,y,hx,hy,path⟩ := p.internal_projects (modelBits s) fail
      refine ⟨x,y,path,?_⟩
      intro near
      have reach := coord_in_ball i x y near
      have sides := span i
      omega
    simpa only [Nat.one_pow,Nat.mul_one,enum_length,sites_length] using Nat.le_trans
      (Nat.mul_le_mul_right (den^(q-1)) (Nat.pow_le_pow_left hfar 8)) raw

end Bootstrap.BlockGrowth
