import Bootstrap.Faces

/-! A face orthogonal to any chosen coordinate. Swapping the normal with
coordinate zero preserves every graph edge, private seed and update time. -/
namespace Bootstrap.Faces

open Bootstrap.Growth

def swapIndex {k : Nat} (axis j : Fin (k+1)) : Fin (k+1) :=
  if j=0 then axis else if j=axis then 0 else j

@[simp] theorem swapIndex_zero {k : Nat} (axis : Fin (k+1)) : swapIndex axis 0 = axis := by
  simp [swapIndex]

@[simp] theorem swapIndex_axis {k : Nat} (axis : Fin (k+1)) : swapIndex axis axis = 0 := by
  by_cases h : axis=0 <;> simp [swapIndex,h]

@[simp] theorem swapIndex_swap {k : Nat} (axis j : Fin (k+1)) :
    swapIndex axis (swapIndex axis j) = j := by
  by_cases hz : j=0
  · subst j; simp
  by_cases ha : j=axis
  · subst j; simp
  simp [swapIndex,hz,ha]

theorem swapIndex_inj {k : Nat} (axis : Fin (k+1)) {i j : Fin (k+1)}
    (h : swapIndex axis i = swapIndex axis j) : i=j := by
  simpa only [swapIndex_swap] using congrArg (swapIndex axis) h

def rotate {k n : Nat} (axis : Fin (k+1)) (x : Site (k+1) n) : Site (k+1) n :=
  fun i => x (swapIndex axis i)

@[simp] theorem rotate_rotate {k n : Nat} (axis : Fin (k+1)) (x : Site (k+1) n) :
    rotate axis (rotate axis x) = x := by funext j; simp [rotate]

theorem rotate_inj {k n : Nat} (axis : Fin (k+1)) {x y : Site (k+1) n}
    (h : rotate axis x = rotate axis y) : x=y := by
  simpa only [rotate_rotate] using congrArg (rotate axis) h

/-- Coordinate `j` within a face corresponds to this ambient axis. -/
def axisFree {k : Nat} (axis : Fin (k+1)) (j : Fin k) : Fin (k+1) := swapIndex axis j.succ

theorem axisFree_ne {k : Nat} (axis : Fin (k+1)) (j : Fin k) : axisFree axis j ≠ axis := by
  intro eq
  have h : j.succ = 0 := swapIndex_inj axis (eq.trans (swapIndex_zero axis).symm)
  exact Fin.succ_ne_zero j h

def axisSlice {k n : Nat} (axis : Fin (k+1)) (front : Fin n) (x : Site k n) : Site (k+1) n :=
  rotate axis (slice front x)

def axisDrop {k n : Nat} (axis : Fin (k+1)) (x : Site (k+1) n) : Site k n :=
  fun j => x (axisFree axis j)

@[simp] theorem axisSlice_at {k n : Nat} (i : Fin (k+1)) (c : Fin n) (x : Site k n) :
    axisSlice i c x i = c := by simp [axisSlice,rotate,slice]

@[simp] theorem axisSlice_free {k n : Nat} (i : Fin (k+1)) (c : Fin n) (x : Site k n) (j : Fin k) :
    axisSlice i c x (axisFree i j) = x j := by simp [axisSlice,rotate,axisFree,slice]

@[simp] theorem axisDrop_axisSlice {k n : Nat} (i : Fin (k+1)) (c : Fin n) (x : Site k n) :
    axisDrop i (axisSlice i c x) = x := by funext j; simp [axisDrop]

theorem axisSlice_restore {k n : Nat} (i : Fin (k+1)) (x : Site (k+1) n) :
    axisSlice i (x i) (axisDrop i x) = x := by
  apply rotate_inj i
  change rotate i (rotate i (slice (x i) (axisDrop i x))) = rotate i x
  rw [rotate_rotate]
  funext j
  exact Fin.cases (by simp [rotate,slice]) (fun l => rfl) j

private theorem rotate_box_edge {k n : Nat} (i : Fin (k+1)) {x y : Site (k+1) n}
    (he : boxAdj x y) : boxAdj (rotate i x) (rotate i y) := by
  obtain ⟨j,rest,step⟩ := he
  refine ⟨swapIndex i j,?_,by simpa [rotate] using step⟩
  intro l hne
  apply rest
  intro eq
  exact hne (by simpa only [swapIndex_swap] using congrArg (swapIndex i) eq)

def rotateNode {k n ell : Nat} (i : Fin (k+1)) (z : Node (k+1) n ell) : Node (k+1) n ell :=
  (z.1,rotate i z.2)

@[simp] theorem rotateNode_twice {k n ell : Nat} (i : Fin (k+1)) (z : Node (k+1) n ell) :
    rotateNode i (rotateNode i z) = z := by cases z; simp [rotateNode]

private theorem node_inj {k n ell : Nat} (i : Fin (k+1)) {z w : Node (k+1) n ell}
    (e : rotateNode i z = rotateNode i w) : z=w := by
  simpa only [rotateNode_twice] using congrArg (rotateNode i) e

private theorem rotate_edge {k n ell : Nat} (i : Fin (k+1)) {z w : Node (k+1) n ell}
    (e : edge z w) : edge (rotateNode i z) (rotateNode i w) := by
  refine ⟨e.1,?_⟩
  rcases e.2 with ⟨channel,adj⟩ | ⟨aux,eq⟩
  · exact Or.inl ⟨channel,rotate_box_edge i adj⟩
  · exact Or.inr ⟨aux,congrArg (rotate i) eq⟩

theorem rotate_process {k n ell : Nat} (i : Fin (k+1)) (G : Site (k+1) n → Prop)
    (s : Node (k+1) n ell → Bool) (t : Nat) (z : Node (k+1) n ell) :
    faceProcess (fun x => G (rotate i x)) (fun w => s (rotateNode i w)) t z ↔
      faceProcess G s t (rotateNode i z) := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro (old | ⟨active,f,inj,hits⟩)
      · exact Or.inl ((ih z).mp old)
      · exact Or.inr ⟨active,fun j => rotateNode i (f j),fun j l e => inj j l (node_inj i e),
          fun j => ⟨rotate_edge i (hits j).1,(ih _).mp (hits j).2⟩⟩
    · rintro (old | ⟨active,f,inj,hits⟩)
      · exact Or.inl ((ih z).mpr old)
      · refine Or.inr ⟨active,fun j => rotateNode i (f j),fun j l e => inj j l (node_inj i e),?_⟩
        intro j
        exact ⟨by simpa only [rotateNode_twice] using rotate_edge i (hits j).1,
          (ih _).mpr (by simpa only [rotateNode_twice] using (hits j).2)⟩

/-- Pull a smaller face test back to the actual inputs of the target. The
fresh private channel reads the outer site in the chosen normal direction. -/
def axisPlaneMap {k n ell : Nat} (i : Fin (k+1)) (front outer : Fin n)
    (z : Node k n (ell+1)) : Node (k+1) n ell :=
  rotateNode i (planeMap front outer z)

theorem axis_plane_law {k n ell : Nat} (a b : Nat) (i : Fin (k+1)) (front outer : Fin n)
    (different : outer ≠ front) (E : (Node k n (ell+1) → Bool) → Prop) :
    modelWeight a b (fun s => E (fun z => s (axisPlaneMap i front outer z))) =
      modelWeight a b E * (a+b)^(inputCount (k+1) n ell - inputCount k n (ell+1)) := by
  let P := fun bits : Node (k+1) n ell → Bool => E (fun z => bits (planeMap front outer z))
  have h := model_projection a b (rotateNode (n := n) (ell := ell) i)
    (fun _ _ eq => node_inj i eq) P
  simp only [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at h
  exact h.trans (plane_law a b front outer different E)

/-- One-face growth in any coordinate, keeping the outward bit and every
lateral boundary seed in its original physical position. -/
theorem downward_axis_face {k n ell : Nat} (i : Fin (k+1)) (front back outer : Fin n)
    (fb : front.val+1 = back.val ∨ back.val+1 = front.val)
    (fo : front.val+1 = outer.val ∨ outer.val+1 = front.val) (bo : back ≠ outer)
    (F : Site k n → Prop) (G : Site (k+1) n → Prop)
    (inside : ∀ x, F x → G (axisSlice i front x)) (bits : Node (k+1) n ell → Bool)
    (inward : ∀ x, F x → ∃ t, faceProcess G bits t (physical ell (axisSlice i back x)))
    (pass : succeeds F (fun z => bits (axisPlaneMap i front outer z))) :
    ∀ x, F x → ∃ t, faceProcess G bits t (physical ell (axisSlice i front x)) := by
  let G' := fun v => G (rotate i v)
  let s' := fun z => bits (rotateNode i z)
  have back' (x : Site k n) (hx : F x) : ∃ t, faceProcess G' s' t (physical ell (slice back x)) := by
    obtain ⟨t,ht⟩ := inward x hx
    exact ⟨t,(rotate_process i G bits t _).mpr ht⟩
  intro x hx
  obtain ⟨t,ht⟩ := downward_face front back outer fb fo bo F G' inside s' back' pass x hx
  exact ⟨t,(rotate_process i G bits t _).mp ht⟩

end Bootstrap.Faces
