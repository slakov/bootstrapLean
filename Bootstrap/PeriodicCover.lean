import Bootstrap.Cover

/-! Coordinate lifts for the rectangle-merging construction on a periodic grid. -/
namespace Bootstrap.Cover.Periodic

open Bootstrap.Cover

def proj {d n : Nat} (hn : 0 < n) (x : Point d) : Site d n :=
  fun i => ⟨x i % n, Nat.mod_lt _ hn⟩

def shift {d : Nat} (n : Nat) (k x : Point d) : Point d := fun i => x i + n * k i

def shiftRect {d : Nat} (n : Nat) (k : Point d) (D : Rect d) : Rect d :=
  ⟨shift n k D.lo, shift n k D.hi⟩

@[simp] theorem proj_shift {d n : Nat} (hn : 0 < n) (k x : Point d) :
    proj hn (shift n k x) = proj hn x := by
  funext i
  apply Fin.ext
  exact Nat.add_mul_mod_self_left _ _ _

private theorem shift_hull {d : Nat} (n : Nat) (k : Point d) (A B : Rect d) :
    shiftRect n k (hull A B) = hull (shiftRect n k A) (shiftRect n k B) := by
  simp only [shiftRect,hull,shift,Nat.add_min_add_right,Nat.add_max_add_right]
  rfl

private theorem shift_close {d s n : Nat} {A B : Rect d} (h : Close s A B) (k : Point d) :
    Close s (shiftRect n k A) (shiftRect n k B) := by
  intro i
  have hi := h i
  simp only [shiftRect,shift]
  omega

private theorem shift_short {d L n : Nat} {D : Rect d} (h : Short L D) (k : Point d) :
    Short L (shiftRect n k D) := by
  intro i
  have hi := h i
  simp only [shiftRect,shift]
  omega

private theorem shift_inside {d n : Nat} {x : Point d} {D : Rect d} (h : Inside D x)
    (k : Point d) : Inside (shiftRect n k D) (shift n k x) := by
  intro i
  have hi := h i
  simp only [shiftRect,shift]
  omega

theorem shift_tree {d n t : Nat} (hn : 0 < n) (marked : Site d n → Prop) (k : Point d)
    {D : Rect d} (tree : Merged t (fun p => marked (proj hn p)) D) :
    Merged t (fun p => marked (proj hn p)) (shiftRect n k D) := by
  induction tree with
  | single x hx => exact .single _ (by simpa only [proj_shift] using hx)
  | merge _ _ near left right =>
    rw [shift_hull]
    exact .merge left right (shift_close near k)

def Contains {d n : Nat} (hn : 0 < n) (D : Rect d) (x : Site d n) : Prop :=
  ∃ p, Inside D p ∧ proj hn p = x

private theorem shift_contains {d n : Nat} {hn : 0 < n} {D : Rect d} {x : Site d n}
    (h : Contains hn D x) (k : Point d) : Contains hn (shiftRect n k D) x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨shift n k p,shift_inside hp k,proj_shift hn k p⟩

/-- After separately translating each coordinate by full periods the lifts
of the two intervals come within `s` of one another. -/
def Mergeable {d : Nat} (n s : Nat) (A B : Rect d) : Prop :=
  ∃ a b : Point d, Close s (shiftRect n a A) (shiftRect n b B)

private theorem align_axis {n s : Nat} (hn : 0 < n) (a b : Nat)
    (h : Backward.cycleDistance ⟨a%n,Nat.mod_lt _ hn⟩ ⟨b%n,Nat.mod_lt _ hn⟩ ≤ s) :
    ∃ u v, a+n*u ≤ b+n*v+s ∧ b+n*v ≤ a+n*u+s := by
  have ha := Nat.mod_add_div a n
  have hb := Nat.mod_add_div b n
  have har := Nat.mod_lt a hn
  have hbr := Nat.mod_lt b hn
  simp only [Backward.cycleDistance] at h
  by_cases h₁ : a%n ≤ b%n
  · by_cases h₂ : b%n ≤ a%n+s
    · exact ⟨b/n,a/n,by omega,by omega⟩
    · refine ⟨b/n+1,a/n,?_,?_⟩ <;> rw [Nat.mul_succ] <;> omega
  · by_cases h₂ : a%n ≤ b%n+s
    · exact ⟨b/n,a/n,by omega,by omega⟩
    · refine ⟨b/n,a/n+1,?_,?_⟩ <;> rw [Nat.mul_succ] <;> omega

/-- Contact in the intrinsic torus metric supplies valid simultaneous lifts. -/
theorem mergeable_of_near {d n s : Nat} {hn : 0 < n} {A B : Rect d} {x y : Site d n}
    (hx : Contains hn A x) (hy : Contains hn B y) (hxy : Window s x y) :
    Mergeable n s A B := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  have axis (i : Fin d) := align_axis hn (p i) (q i) (hxy i)
  let a i := Classical.choose (axis i)
  let b i := Classical.choose (Classical.choose_spec (axis i))
  refine ⟨a,b,?_⟩
  intro i
  have aligned : p i + n*a i ≤ q i + n*b i+s ∧ q i+n*b i ≤ p i+n*a i+s :=
    Classical.choose_spec (Classical.choose_spec (axis i))
  have hi := hp i
  have hj := hq i
  simp only [shiftRect,shift]
  omega


abbrev Good {d n : Nat} (hn : 0 < n) (t L : Nat) (marks : List (Site d n))
    (D : Rect d) := Merged t (fun x => proj hn x ∈ marks) D ∧ Short L D

abbrev Bad {d n : Nat} (hn : 0 < n) (t L : Nat) (marks : List (Site d n))
    (D : Rect d) := Merged t (fun x => proj hn x ∈ marks) D ∧
      ¬Short L D ∧ Bounded (2*L+2*t) D

abbrev TorusCover {d n : Nat} (hn : 0 < n) (t L : Nat) (marks : List (Site d n))
    (keep discard : List (Rect d)) := Terminal (Contains hn) (Mergeable n (2*t))
      (Good hn t L marks) (Bad hn t L marks) marks keep discard

private def pointOf {d n : Nat} (x : Site d n) : Point d := fun i => (x i).val

private theorem proj_pointOf {d n : Nat} (hn : 0 < n) (x : Site d n) :
    proj hn (pointOf x) = x := by
  funext i
  apply Fin.ext
  exact Nat.mod_eq_of_lt (x i).isLt

/-- For any torus seed set, chart changes preserve the original marks.
The algorithm stops with intrinsically separated short rectangles and a
family of discarded rectangles with a long side and controlled overshoot. -/
theorem torus_merge_cover {d n : Nat} (hn : 0 < n) (t L : Nat) (hL : 1 < L)
    (marks : List (Site d n)) : ∃ keep discard, TorusCover hn t L marks keep discard := by
  let initial (x : Site d n) : Rect d := ⟨pointOf x,pointOf x⟩
  refine finish_merge (Contains hn) (Mergeable n (2*t))
    (Good hn t L marks) (Bad hn t L marks) ?_ marks (marks.map initial) [] ?_ ?_ ?_
  · intro A B ha hb ⟨u,v,hgap⟩
    let A' := shiftRect n u A
    let B' := shiftRect n v B
    have hat := shift_tree hn (· ∈ marks) u ha.1
    have hbt := shift_tree hn (· ∈ marks) v hb.1
    have ht := Merged.merge hat hbt hgap
    refine ⟨hull A' B',?_,?_,?_⟩
    · by_cases h : Short L (hull A' B')
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr ⟨ht,h,hull_width (shift_short ha.2 u) (shift_short hb.2 v) hgap⟩
    · intro x hx
      obtain ⟨p,hp,he⟩ := shift_contains hx u
      refine ⟨p,?_,he⟩
      intro i
      exact ⟨Nat.le_trans (Nat.min_le_left ..) (hp i).1,
        Nat.le_trans (hp i).2 (Nat.le_max_left ..)⟩
    · intro x hx
      obtain ⟨p,hp,he⟩ := shift_contains hx v
      refine ⟨p,?_,he⟩
      intro i
      exact ⟨Nat.le_trans (Nat.min_le_right ..) (hp i).1,
        Nat.le_trans (hp i).2 (Nat.le_max_right ..)⟩
  · intro D hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    refine ⟨Merged.single (pointOf x) (by simpa [proj_pointOf] using hx),?_⟩
    intro i
    change (x i).val+1 < (x i).val+L
    omega
  · simp
  · intro x hx
    exact Or.inl ⟨initial x,List.mem_map_of_mem hx,pointOf x,
      fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,proj_pointOf hn x⟩

/-- A radius-`t` torus window meets at most one distinct retained rectangle. -/
theorem unique_retained_in_window {d n t L : Nat} {hn : 0 < n} {marks : List (Site d n)}
    {keep discard : List (Rect d)} (cover : TorusCover hn t L marks keep discard)
    {A B : Rect d} (ha : A ∈ keep) (hb : B ∈ keep) {x y z : Site d n}
    (hx : Contains hn A x) (hy : Contains hn B y) (hzx : Window t z x)
    (hzy : Window t z y) : A = B := by
  apply Classical.byContradiction
  intro hne
  apply cover.separated _ ha _ hb hne
  apply mergeable_of_near hx hy
  intro i
  have h₁ := hzx i
  have h₂ := hzy i
  have h₃ := Backward.cycleDistance_triangle (x i) (z i) (y i)
  rw [Backward.cycleDistance_symm (z i) (x i)] at h₁
  omega

theorem chart_eq_proj {d n : Nat} (hn : 0 < n) {D : Rect d} {x : Point d}
    (hx : Inside D x) : inChart hn (proj hn D.lo) D x = proj hn x := by
  funext i
  apply Fin.ext
  change ((D.lo i % n) + (x i-D.lo i)) % n = x i % n
  rw [Nat.mod_add_mod,Nat.add_sub_of_le (hx i).1]

/-- The local rare event used in the one-scale construction. -/
def Rare {d n : Nat} (t R L : Nat) (marks : List (Site d n)) (x : Site d n) : Prop :=
  ∃ f : Fin (witnessCount L (4*R+2*t+1)) → Site d n,
    (∀ j, f j ∈ marks ∧ Window (3*L) x (f j)) ∧
    ∀ j k, j ≠ k → ∀ z, Window R (f j) z → ¬Window R (f k) z

theorem discarded_is_rare {d n t R L : Nat} {hn : 0 < n} (hnL : 8*L < n)
    (ht : 2*t ≤ L) (hL : 0 < L) (marks : List (Site d n)) {keep discard : List (Rect d)}
    (cover : TorusCover hn t L marks keep discard) (D : Rect d) (hd : D ∈ discard)
    (x : Site d n) (hx : Contains hn D x) : Rare t R L marks x := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨tree,large,width⟩ := cover.discarded D hd
  have hwidth (j : Fin d) : D.hi j-D.lo j ≤ 3*L := by have := width j; omega
  have hlong : ∃ i, D.lo i+L ≤ D.hi i+1 := by
    apply Classical.byContradiction
    intro h
    apply large
    intro i
    have : ¬ D.lo i+L ≤ D.hi i+1 := fun hb => h ⟨i,hb⟩
    omega
  obtain ⟨i,hi⟩ := hlong
  obtain ⟨f,hf,sep⟩ := torus_disjoint_mark_windows (R := R) hn (proj hn D.lo) tree i
    (by have := hwidth i; omega) hL hi
  refine ⟨fun j => proj hn (f j),?_,?_⟩
  · intro j
    refine ⟨(hf j).1,?_⟩
    change Window (3*L) (proj hn p) (proj hn (f j))
    rw [← chart_eq_proj hn hp,← chart_eq_proj hn (hf j).2]
    exact chart_window hn _ hwidth (by omega) hp (hf j).2
  · intro j k hjk
    simpa only [chart_eq_proj hn (hf j).2,chart_eq_proj hn (hf k).2] using sep j k hjk

end Bootstrap.Cover.Periodic
