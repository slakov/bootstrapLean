import Bootstrap.Backward

/-! The deterministic long-side witness of the one-scale covering lemma.
All rectangles in a merge tree are expressed in one coordinate lift.
A marked site is selected near each of an equally spaced set of target
coordinates. Distinct chosen sites have disjoint radius-`R` windows.
-/
namespace Bootstrap.Cover

abbrev Point (d : Nat) := Fin d → Nat

structure Rect (d : Nat) where
  lo : Point d
  hi : Point d

def Inside {d : Nat} (D : Rect d) (x : Point d) : Prop :=
  ∀ i, D.lo i ≤ x i ∧ x i ≤ D.hi i

def hull {d : Nat} (A B : Rect d) : Rect d :=
  ⟨fun i => min (A.lo i) (B.lo i), fun i => max (A.hi i) (B.hi i)⟩

/-- The coordinate intervals overlap or are at distance at most `s`. -/
def Close {d : Nat} (s : Nat) (A B : Rect d) : Prop :=
  ∀ i, A.lo i ≤ B.hi i + s ∧ B.lo i ≤ A.hi i + s

/-- A binary history of legal merges, beginning with marked singleton sites. -/
inductive Merged {d : Nat} (t : Nat) (marked : Point d → Prop) : Rect d → Prop
  | single (x) (hx : marked x) : Merged t marked ⟨x, x⟩
  | merge {A B} : Merged t marked A → Merged t marked B → Close (2*t) A B →
      Merged t marked (hull A B)

private theorem inside_left {d : Nat} {x : Point d} {A B : Rect d}
    (h : Inside A x) : Inside (hull A B) x := fun i =>
  ⟨Nat.le_trans (Nat.min_le_left ..) (h i).1, Nat.le_trans (h i).2 (Nat.le_max_left ..)⟩

private theorem inside_right {d : Nat} {x : Point d} {A B : Rect d}
    (h : Inside B x) : Inside (hull A B) x := fun i =>
  ⟨Nat.le_trans (Nat.min_le_right ..) (h i).1, Nat.le_trans (h i).2 (Nat.le_max_right ..)⟩

private structure Profile (t a b : Nat) (P : Nat → Prop) : Prop where
  ordered : a ≤ b
  left : P a
  right : P b
  dense : ∀ z, a ≤ z → z ≤ b → ∃ y, P y ∧ y ≤ z+t ∧ z ≤ y+t

private theorem merge_profile {t a b c d : Nat} {P Q U : Nat → Prop}
    (p : Profile t a b P) (q : Profile t c d Q)
    (pq : ∀ y, P y → U y) (qq : ∀ y, Q y → U y)
    (h : a ≤ d+2*t ∧ c ≤ b+2*t) : Profile t (min a c) (max b d) U := by
  have hab := p.ordered
  have hcd := q.ordered
  constructor
  · omega
  · by_cases ha : a ≤ c
    · rw [Nat.min_eq_left ha]; exact pq _ p.left
    · rw [Nat.min_eq_right (by omega)]; exact qq _ q.left
  · by_cases hd : d ≤ b
    · rw [Nat.max_eq_left hd]; exact pq _ p.right
    · rw [Nat.max_eq_right (by omega)]; exact qq _ q.right
  · intro z hz hz'
    by_cases hp : a ≤ z ∧ z ≤ b
    · obtain ⟨y, hy, hy'⟩ := p.dense z hp.1 hp.2
      exact ⟨y, pq _ hy, hy'⟩
    by_cases hq : c ≤ z ∧ z ≤ d
    · obtain ⟨y, hy, hy'⟩ := q.dense z hq.1 hq.2
      exact ⟨y, qq _ hy, hy'⟩
    by_cases hb : b < z
    · have hzc : z < c := by omega
      by_cases hnear : z ≤ b+t
      · exact ⟨b, pq _ p.right, by omega, hnear⟩
      · exact ⟨c, qq _ q.left, by omega, by omega⟩
    · have hza : z < a := by omega
      by_cases hnear : z ≤ d+t
      · exact ⟨d, qq _ q.right, by omega, hnear⟩
      · exact ⟨a, pq _ p.left, by omega, by omega⟩

private theorem projected {d t : Nat} {marked : Point d → Prop} {D : Rect d}
    (h : Merged t marked D) (i : Fin d) :
    Profile t (D.lo i) (D.hi i) (fun y => ∃ x, marked x ∧ Inside D x ∧ x i = y) := by
  induction h with
  | single x hx =>
    have hx' : Inside ⟨x,x⟩ x := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
    constructor
    · exact Nat.le_refl _
    · exact ⟨x, hx, hx', rfl⟩
    · exact ⟨x, hx, hx', rfl⟩
    · intro z hz hz'
      change x i ≤ z at hz
      change z ≤ x i at hz'
      exact ⟨x i, ⟨x, hx, hx', rfl⟩, by omega, by omega⟩
  | merge _ _ hclose ih jh =>
    apply merge_profile ih jh _ _ (hclose i)
    · intro y ⟨x,hx,hin,he⟩; exact ⟨x,hx,inside_left hin,he⟩
    · intro y ⟨x,hx,hin,he⟩; exact ⟨x,hx,inside_right hin,he⟩

/-- Every coordinate on any side of a merged rectangle is at distance
at most `t` from the projection of an original mark inside the rectangle. -/
theorem projected_mark {d t : Nat} {marked : Point d → Prop} {D : Rect d}
    (h : Merged t marked D) (i : Fin d) (z : Nat) (hz : D.lo i ≤ z) (hz' : z ≤ D.hi i) :
    ∃ x, marked x ∧ Inside D x ∧ x i ≤ z+t ∧ z ≤ x i+t := by
  obtain ⟨_, ⟨x, hx, hi, rfl⟩, hb⟩ := (projected h i).dense z hz hz'
  exact ⟨x,hx,hi,hb⟩

/-- For a positive side length `L`, `1+(L-1)/s` is the ceiling of `L/s`. -/
def witnessCount (L s : Nat) := (L-1)/s + 1

/-- The actual sites are selected in increasing order along one projection.
Spacing the target coordinates by `4R+2t+1` yields the witness count
of the one-scale lemma. -/
theorem separated_marks {d t R L : Nat} {marked : Point d → Prop} {D : Rect d}
    (h : Merged t marked D) (i : Fin d) (hL : 0 < L) (hlong : D.lo i + L ≤ D.hi i + 1) :
    ∃ f : Fin (witnessCount L (4*R+2*t+1)) → Point d,
      (∀ j, marked (f j) ∧ Inside D (f j)) ∧
      ∀ j k, j < k → f j i + 2*R < f k i := by
  let s := 4*R+2*t+1
  have hs : 0 < s := by dsimp [s]; omega
  let z (j : Fin (witnessCount L s)) := D.lo i + j.val * s
  have near (j : Fin (witnessCount L s)) :
      ∃ x, marked x ∧ Inside D x ∧ x i ≤ z j+t ∧ z j ≤ x i+t := by
    apply projected_mark h i
    · exact Nat.le_add_right _ _
    · have hj : j.val ≤ (L-1)/s := Nat.le_of_lt_succ j.isLt
      have hb := (Nat.le_div_iff_mul_le hs).mp hj
      dsimp [z]; omega
  let f j := Classical.choose (near j)
  have spec j := Classical.choose_spec (near j)
  refine ⟨f, fun j => ⟨(spec j).1, (spec j).2.1⟩, ?_⟩
  intro j k hjk
  have hstep : (j.val+1)*s ≤ k.val*s := Nat.mul_le_mul_right s hjk
  rw [Nat.succ_mul] at hstep
  have hj : f j i ≤ z j + t := (spec j).2.2.1
  have hk : z k ≤ f k i + t := (spec k).2.2.2
  dsimp only [z] at hj hk
  have he : s = 4*R+2*t+1 := rfl
  omega


/-- Project lifted coordinates modulo the side length after choosing the
residue corresponding to the lower-left corner of the rectangle. -/
def inChart {d n : Nat} (hn : 0 < n) (origin : Site d n) (D : Rect d) (x : Point d) :
    Site d n := fun i => ⟨((origin i).val + (x i - D.lo i)) % n, Nat.mod_lt _ hn⟩

private theorem shift_mod {n : Nat} (o : Fin n) (u : Nat) (hu : u < n) :
    (o.val+u)%n = if o.val+u < n then o.val+u else o.val+u-n := by
  have ho := o.isLt
  split
  · apply Nat.mod_eq_of_lt; assumption
  · rename_i h
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ o.val+u), Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1000000 in
private theorem short_chart_distance {n : Nat} (o : Fin n) {u v : Nat} (huv : u ≤ v)
    (hv : 2*v ≤ n) (hn : 0 < n) :
    Backward.cycleDistance ⟨(o.val+u)%n, Nat.mod_lt _ hn⟩
      ⟨(o.val+v)%n, Nat.mod_lt _ hn⟩ = v-u := by
  have ho := o.isLt
  simp only [Backward.cycleDistance, shift_mod o u (by omega), shift_mod o v (by omega)]
  split <;> split <;> omega

/-- A long side in a short lift supplies the separated family in the
actual toroidal metric. Its sites come from original marked leaves. -/
theorem torus_separated_marks {d n t R L : Nat} (hn : 0 < n) (origin : Site d n)
    {marked : Point d → Prop} {D : Rect d} (tree : Merged t marked D)
    (i : Fin d) (hshort : 2 * (D.hi i - D.lo i) ≤ n)
    (hL : 0 < L) (hlong : D.lo i + L ≤ D.hi i + 1) :
    ∃ f : Fin (witnessCount L (4*R+2*t+1)) → Point d,
      (∀ j, marked (f j) ∧ Inside D (f j)) ∧
      ∀ j k, j < k → 2*R <
        Backward.cycleDistance (inChart hn origin D (f j) i) (inChart hn origin D (f k) i) := by
  obtain ⟨f,hf,hgap⟩ := separated_marks (R := R) tree i hL hlong
  refine ⟨f,hf,?_⟩
  intro j k hjk
  have h₁ := (hf j).2 i
  have h₂ := (hf k).2 i
  have h₃ := hgap j k hjk
  dsimp only [inChart]
  rw [short_chart_distance (origin i) (by omega) (by omega) hn]
  omega

/-- The closed window used in the definition of an `R`-local random set. -/
def Window {d n : Nat} (r : Nat) (x y : Site d n) : Prop :=
  ∀ i, Backward.cycleDistance (x i) (y i) ≤ r

/-- Separated witnesses have disjoint input bits even when the rectangle
crosses a seam of the torus. -/
theorem disjoint_windows_of_separated {d n R : Nat} {x y : Site d n} (i : Fin d)
    (h : 2*R < Backward.cycleDistance (x i) (y i)) :
    ∀ z, Window R x z → ¬Window R y z := by
  intro z hx hy
  have ht := Backward.cycleDistance_triangle (x i) (z i) (y i)
  have h₁ := hx i
  have h₂ := hy i
  rw [Backward.cycleDistance_symm (y i) (z i)] at h₂
  omega

theorem torus_disjoint_mark_windows {d n t R L : Nat} (hn : 0 < n) (origin : Site d n)
    {marked : Point d → Prop} {D : Rect d} (tree : Merged t marked D)
    (i : Fin d) (hshort : 2*(D.hi i-D.lo i) ≤ n) (hL : 0 < L)
    (hlong : D.lo i+L ≤ D.hi i+1) :
    ∃ f : Fin (witnessCount L (4*R+2*t+1)) → Point d,
      (∀ j, marked (f j) ∧ Inside D (f j)) ∧
      ∀ j k, j ≠ k → ∀ z, Window R (inChart hn origin D (f j)) z →
        ¬Window R (inChart hn origin D (f k)) z := by
  obtain ⟨f,hf,hgap⟩ := torus_separated_marks (R := R) hn origin tree i hshort hL hlong
  refine ⟨f,hf,?_⟩
  intro j k hjk z hj hk
  by_cases h : j < k
  · exact disjoint_windows_of_separated i (hgap j k h) z hj hk
  · have hkj : k < j := by
      have : j.val ≠ k.val := fun he => hjk (Fin.ext he)
      change ¬j.val < k.val at h
      change k.val < j.val
      omega
    exact disjoint_windows_of_separated i (hgap k j hkj) z hk hj


/-- The stopping and overshoot bounds use side lengths counted in sites. -/
def Short {d : Nat} (L : Nat) (D : Rect d) : Prop :=
  ∀ i, D.hi i + 1 < D.lo i + L

def Bounded {d : Nat} (L : Nat) (D : Rect d) : Prop :=
  ∀ i, D.hi i + 1 ≤ D.lo i + L

theorem hull_width {d L t : Nat} {A B : Rect d}
    (ha : Short L A) (hb : Short L B) (hgap : Close (2*t) A B) :
    Bounded (2*L+2*t) (hull A B) := by
  intro i
  have h₁ := ha i
  have h₂ := hb i
  have h₃ := hgap i
  simp only [hull]
  omega

def Covered {d : Nat} (rects : List (Rect d)) (x : Point d) : Prop :=
  ∃ D, D ∈ rects ∧ Inside D x

/-- The terminal families from the finite one-scale rectangle merge. -/
structure IsCover {d : Nat} (t L : Nat) (marks : List (Point d))
    (keep discard : List (Rect d)) : Prop where
  covered : ∀ x ∈ marks, Covered keep x ∨ Covered discard x
  retained : ∀ D ∈ keep, Merged t (· ∈ marks) D ∧ Short L D
  separated : ∀ A ∈ keep, ∀ B ∈ keep, A ≠ B → ¬Close (2*t) A B
  discarded : ∀ D ∈ discard,
    Merged t (· ∈ marks) D ∧ ¬Short L D ∧ Bounded (2*L+2*t) D

/- Abstract termination argument for a finite family of rectangles. Each
merge replaces two live elements by one live or discarded element. -/
section FiniteMerge

variable {X A : Type} (contains : A → X → Prop) (close : A → A → Prop)
    (liveOK deadOK : A → Prop)

def InFamily (rects : List A) (x : X) : Prop := ∃ D, D ∈ rects ∧ contains D x

structure Terminal (marks : List X) (keep discard : List A) : Prop where
  covered : ∀ x ∈ marks, InFamily contains keep x ∨ InFamily contains discard x
  retained : ∀ D ∈ keep, liveOK D
  separated : ∀ A ∈ keep, ∀ B ∈ keep, A ≠ B → ¬close A B
  discarded : ∀ D ∈ discard, deadOK D

theorem finish_merge
    (join : ∀ A B, liveOK A → liveOK B → close A B → ∃ C, (liveOK C ∨ deadOK C) ∧
      (∀ x, contains A x → contains C x) ∧ (∀ x, contains B x → contains C x))
    (marks : List X) (live done_ : List A)
    (live_ok : ∀ D ∈ live, liveOK D) (done_ok : ∀ D ∈ done_, deadOK D)
    (cov : ∀ x ∈ marks, InFamily contains live x ∨ InFamily contains done_ x) :
    ∃ keep discard, Terminal contains close liveOK deadOK marks keep discard := by
  classical
  by_cases pair : ∃ A ∈ live, ∃ B ∈ live, A ≠ B ∧ close A B
  · obtain ⟨A, ha, B, hb, hne, hclose⟩ := pair
    let rest := (live.erase A).erase B
    have hba : B ∈ live.erase A := (List.mem_erase_of_ne hne.symm).mpr hb
    have hlen : rest.length + 1 < live.length := by
      dsimp only [rest]
      rw [List.length_erase_of_mem hba, List.length_erase_of_mem ha]
      have hbpos := List.length_pos_of_mem hba
      rw [List.length_erase_of_mem ha] at hbpos
      omega
    have hrest (D) (hd : D ∈ rest) := live_ok D (List.mem_of_mem_erase (List.mem_of_mem_erase hd))
    obtain ⟨C,hc,left,right⟩ := join A B (live_ok _ ha) (live_ok _ hb) hclose
    have transCov (x) (hx : InFamily contains live x) :
        contains C x ∨ InFamily contains rest x := by
      obtain ⟨D, hd, hi⟩ := hx
      by_cases he : D = A
      · subst D; exact Or.inl (left x hi)
      by_cases hf : D = B
      · subst D; exact Or.inl (right x hi)
      · exact Or.inr ⟨D,(List.mem_erase_of_ne hf).mpr ((List.mem_erase_of_ne he).mpr hd),hi⟩
    rcases hc with good | bad
    · refine finish_merge join marks (C::rest) done_ ?_ done_ok ?_
      · intro D hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact good
        · exact hrest _ hd
      · intro x hx
        rcases cov x hx with hot | done
        · apply Or.inl
          rcases transCov x hot with hit | ⟨D,hd,hi⟩
          · exact ⟨C,by simp,hit⟩
          · exact ⟨D,List.mem_cons_of_mem _ hd,hi⟩
        · exact Or.inr done
    · refine finish_merge join marks rest (C::done_) hrest ?_ ?_
      · intro D hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact bad
        · exact done_ok _ hd
      · intro x hx
        rcases cov x hx with hot | ⟨D,hd,hi⟩
        · rcases transCov x hot with hit | kept
          · exact Or.inr ⟨C,by simp,hit⟩
          · exact Or.inl kept
        · exact Or.inr ⟨D,List.mem_cons_of_mem _ hd,hi⟩
  · exact ⟨live,done_,⟨cov,live_ok,fun A ha B hb hn hc => pair ⟨A,ha,B,hb,hn,hc⟩,done_ok⟩⟩
termination_by live.length
decreasing_by all_goals first | exact hlen | exact Nat.lt_trans (Nat.lt_succ_self _) hlen

end FiniteMerge

/-- In a fixed coordinate lift, any finite list of marks can be covered
by separated short rectangles and by merged rectangles with a long side.
A discarded rectangle participates in no further merge. -/
theorem merge_cover {d : Nat} (t L : Nat) (hL : 1 < L) (marks : List (Point d)) :
    ∃ keep discard, IsCover t L marks keep discard := by
  let box (x : Point d) : Rect d := ⟨x,x⟩
  let good D := Merged t (· ∈ marks) D ∧ Short L D
  let bad D := Merged t (· ∈ marks) D ∧ ¬Short L D ∧ Bounded (2*L+2*t) D
  suffices ∃ keep discard, Terminal Inside (Close (2*t)) good bad marks keep discard by
    obtain ⟨keep,discard,h⟩ := this
    exact ⟨keep,discard,⟨h.covered,h.retained,h.separated,h.discarded⟩⟩
  refine finish_merge Inside (Close (2*t)) good bad ?_ marks (marks.map box) [] ?_ ?_ ?_
  ·
    intro A B hg hh hclose
    have tree := Merged.merge hg.1 hh.1 hclose
    refine ⟨hull A B,?_,fun _ h => inside_left h,fun _ h => inside_right h⟩
    by_cases h : Short L (hull A B)
    · exact Or.inl ⟨tree,h⟩
    · exact Or.inr ⟨tree,h,hull_width hg.2 hh.2 hclose⟩
  · intro D hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact ⟨.single x hx,fun i => by change x i + 1 < x i + L; omega⟩
  · simp
  · intro x hx
    exact Or.inl ⟨box x,List.mem_map.mpr ⟨x,hx,rfl⟩,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩


/-- All points of a rectangle of side at most `w+1` are within distance
`w` of one another, also across the cut of the torus chart. -/
theorem chart_window {d n w : Nat} (hn : 0 < n) (o : Site d n) {D : Rect d}
    (width : ∀ i, D.hi i - D.lo i ≤ w) (hshort : 2*w ≤ n)
    {x y : Point d} (hx : Inside D x) (hy : Inside D y) :
    Window w (inChart hn o D x) (inChart hn o D y) := by
  intro i
  have h₁ := hx i
  have h₂ := hy i
  have h₃ := width i
  by_cases h : x i ≤ y i
  · dsimp only [inChart]
    rw [short_chart_distance (o i) (by omega) (by omega) hn]
    omega
  · rw [Backward.cycleDistance_symm]
    dsimp only [inChart]
    rw [short_chart_distance (o i) (by omega) (by omega) hn]
    omega

/-- Every point of a discarded rectangle satisfies the separated-marks
test within its radius-`3L` torus window, as in the one-scale lemma. -/
theorem discard_local_witness {d n t R L : Nat} (hn : 8*L < n) (ht : 2*t ≤ L)
    (hL : 0 < L) (marks : List (Point d)) {keep discard : List (Rect d)}
    (cover : IsCover t L marks keep discard) (D : Rect d) (hd : D ∈ discard)
    (o : Site d n) (x : Point d) (hx : Inside D x) :
    ∃ f : Fin (witnessCount L (4*R+2*t+1)) → Point d,
      (∀ j, f j ∈ marks ∧ Inside D (f j) ∧
        Window (3*L) (inChart (by omega) o D x) (inChart (by omega) o D (f j))) ∧
      ∀ j k, j ≠ k → ∀ z, Window R (inChart (by omega) o D (f j)) z →
        ¬Window R (inChart (by omega) o D (f k)) z := by
  classical
  obtain ⟨tree,large,width⟩ := cover.discarded D hd
  have hlong : ∃ i, D.lo i + L ≤ D.hi i + 1 := by
    apply Classical.byContradiction
    intro h
    apply large
    intro i
    have : ¬ D.lo i + L ≤ D.hi i + 1 := fun hb => h ⟨i,hb⟩
    omega
  obtain ⟨i,hi⟩ := hlong
  have hwidth (j : Fin d) : D.hi j - D.lo j ≤ 3*L := by
    have := width j
    omega
  have hnat : 0 < n := by omega
  obtain ⟨f,hf,sep⟩ := torus_disjoint_mark_windows (R := R) hnat o tree i
    (by have := hwidth i; omega) hL hi
  refine ⟨f,?_,sep⟩
  intro j
  exact ⟨(hf j).1,(hf j).2,chart_window hnat o hwidth (by omega) hx (hf j).2⟩

end Bootstrap.Cover
