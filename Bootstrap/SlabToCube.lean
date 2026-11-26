import Bootstrap.InternalFace
import Bootstrap.Slabs

/-! Finish a padded cube from any successful full-width slab in it. The
remaining tests run in the two orientations perpendicular to the slab. -/
namespace Bootstrap.SlabToCube

open Faces Bernoulli BlockGrowth CubeCover

def cube (m : Nat) {k : Nat} : Site k (m+2) → Prop :=
  activeWidths (fun _ : Fin k => (0 : Fin (m+1)))

def level {m : Nat} (j : Fin m) : Fin (m+2) := ⟨j.val+1,by have := j.isLt; omega⟩

def outer {m : Nat} (j : Fin m) (up : Bool) : Fin (m+2) :=
  if up then ⟨j.val+2,by have := j.isLt; omega⟩ else ⟨j.val,by have := j.isLt; omega⟩

def test {k m ell : Nat} (i : Fin (k+1)) (j : Fin m) (up : Bool)
    (bits : Node (k+1) (m+2) ell → Bool) : Prop :=
  succeeds (cube m) (fun z => bits (axisPlaneMap i (level j) (outer j up) z))

theorem level_inside {k m : Nat} (i : Fin (k+1)) (j : Fin m) (x : Site k (m+2)) (hx : cube m x) :
    cube m (axisSlice i (level j) x) := by
  intro l
  rcases InternalFace.axis_cases i l with rfl | ⟨u,rfl⟩
  · change 1 ≤ (axisSlice l (level j) x l).val ∧ (axisSlice l (level j) x l).val ≤ m+0
    rw [axisSlice_at]
    dsimp [level]
    have := j.isLt
    omega
  · simpa only [axisSlice_free] using hx u

private theorem step_plane {k m ell : Nat} (i : Fin (k+1)) (j v : Fin m) (up : Bool)
    (side : (up=true ∧ v.val+1=j.val) ∨ (up=false ∧ j.val+1=v.val))
    (bits : Node (k+1) (m+2) ell → Bool)
    (prev : ∀ x, cube m x → Reached (cube m) bits (axisSlice i (level v) x))
    (pass : test i j up bits) :
    ∀ x, cube m x → Reached (cube m) bits (axisSlice i (level j) x) := by
  apply downward_axis_face i (level j) (level v) (outer j up) ?_ ?_ ?_
    (cube m) (cube m) (level_inside i j) bits prev pass
  · dsimp [level]
    omega
  · cases up <;> simp [level,outer]
  · intro e
    have he := congrArg Fin.val e
    rcases side with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [outer,level] at he <;> omega

/-- A single reached layer is enough if every full-width test passes.
The layer and the test directions are all measured in the same sample. -/
theorem grows {k m ell : Nat} (i : Fin (k+1)) (bits : Node (k+1) (m+2) ell → Bool)
    (anchor : Fin m) (start : ∀ x, cube m x → Reached (cube m) bits (axisSlice i (level anchor) x))
    (pass : ∀ j up, test i j up bits) : succeeds (cube m) bits := by
  let L (j : Fin m) := ∀ x, cube m x → Reached (cube m) bits (axisSlice i (level j) x)
  have spread (d : Nat) (j : Fin m) (dist : j.val-anchor.val+(anchor.val-j.val)=d) : L j := by
    induction d using Nat.strongRecOn generalizing j with
    | ind d ih =>
      by_cases eq : j=anchor
      · exact eq ▸ start
      have ne : j.val ≠ anchor.val := fun e => eq (Fin.ext e)
      by_cases below : j.val < anchor.val
      · let v : Fin m := ⟨j.val+1,by have := anchor.isLt; omega⟩
        apply step_plane i j v false (Or.inr ⟨rfl,rfl⟩) bits _ (pass j false)
        exact ih _ (by dsimp [v]; omega) v rfl
      · let v : Fin m := ⟨j.val-1,by have := j.isLt; omega⟩
        apply step_plane i j v true (Or.inl ⟨rfl,by dsimp [v]; omega⟩) bits _ (pass j true)
        exact ih _ (by dsimp [v]; omega) v rfl
  intro y hy
  have hyi : 1 ≤ (y i).val ∧ (y i).val ≤ m := hy i
  let j : Fin m := ⟨(y i).val-1,by omega⟩
  have lev : level j = y i := Fin.ext (by dsimp [level,j]; omega)
  have hdrop : cube m (axisDrop i y) := fun u => hy (axisFree i u)
  have reached := spread _ j rfl (axisDrop i y) hdrop
  rwa [lev,axisSlice_restore] at reached

private theorem cubeFailure_eq (a b k ell m T : Nat) :
    cubeFailure a b k ell m T =
      modelWeight a b (fun s : Node k (m+2) ell → Bool => ¬succeeds (cube m) s) *
      (a+b)^(T-inputCount k (m+2) ell) := by
  simp only [cubeFailure,rectangleFailure,paddedLength,Fin.val_zero,implies_true,if_true]
  rfl

private theorem plane_inputs_le (k ell m : Nat) :
    inputCount k (m+2) (ell+1) ≤ inputCount (k+1) (m+2) ell := by
  have h : ell+2 ≤ (ell+1)*(m+2) := by
    have hp := Nat.mul_le_mul_left (ell+1) (by omega : 2 ≤ m+2)
    omega
  calc
    _ ≤ ((ell+1)*(m+2))*(m+2)^k := Nat.mul_le_mul_right _ h
    _ = _ := by simp only [inputCount,Nat.pow_succ]; ac_rfl

/-- Each oriented layer has exactly the cube failure law in dimension one
less, with one more private bit. -/
theorem test_cost (a b k ell m T : Nat) (i : Fin (k+1)) (j : Fin m) (up : Bool)
    (fit : inputCount (k+1) (m+2) ell ≤ T) :
    modelWeight a b (fun s : Node (k+1) (m+2) ell → Bool => ¬test i j up s) *
      (a+b)^(T-inputCount (k+1) (m+2) ell) = cubeFailure a b k (ell+1) m T := by
  have diff : outer j up ≠ level j := by
    intro e
    have he := congrArg Fin.val e
    cases up <;> simp [outer,level] at he
  have law := axis_plane_law (ell := ell) a b i (level j) (outer j up) diff
    (fun s => ¬succeeds (cube m) s)
  unfold test
  rw [law,cubeFailure_eq,Nat.mul_assoc,←Nat.pow_add]
  have h := plane_inputs_le k ell m
  congr 2
  omega

/-- Any family of slabs whose members each contain one full-width layer
may supply the initial success. All slabs and full-width tests use the
original sample. The additive error is at most twice the side length
times the lower-dimensional rectangular failure maximum. -/
theorem from_slabs {V : Type} (a b k ell m T : Nat) (i : Fin (k+1))
    (fit : inputCount (k+1) (m+2) ell ≤ T)
    (S : V → Site (k+1) (m+2) → Prop)
    (subset : ∀ v x, S v x → cube m x)
    (plane : ∀ v, ∃ j : Fin m, ∀ x, cube m x → S v (axisSlice i (level j) x)) :
    cubeFailure a b (k+1) ell m T ≤
      modelWeight a b (fun s : Node (k+1) (m+2) ell → Bool => ∀ v, ¬succeeds (S v) s) *
      (a+b)^(T-inputCount (k+1) (m+2) ell) + 2*m*maxFailure a b k (ell+1) m T := by
  classical
  let ls := ((List.finRange m).map (fun j => (j,false))) ++ ((List.finRange m).map (fun j => (j,true)))
  let bad (p : Fin m × Bool) (s : Node (k+1) (m+2) ell → Bool) := ¬test i p.1 p.2 s
  let allBad (s : Node (k+1) (m+2) ell → Bool) := ∀ v, ¬succeeds (S v) s
  let someBad (s : Node (k+1) (m+2) ell → Bool) := ∃ p, p ∈ ls ∧ bad p s
  let H := (a+b)^(T-inputCount (k+1) (m+2) ell)
  have per (p : Fin m × Bool) : modelWeight a b (bad p)*H ≤ maxFailure a b k (ell+1) m T :=
    Nat.le_trans (Nat.le_of_eq (test_cost a b k ell m T i p.1 p.2 fit))
      (individual_le_max a b k (ell+1) m T _)
  have inc : modelWeight a b (fun s : Node (k+1) (m+2) ell → Bool => ¬succeeds (cube m) s)
      ≤ modelWeight a b allBad + modelWeight a b someBad := by
    apply Nat.le_trans _ (weight_union_le _ _ _ _ _)
    apply modelWeight_mono (H := fun s => allBad s ∨ someBad s)
    intro s fail
    by_cases all : allBad s
    · exact Or.inl all
    apply Or.inr
    apply Classical.byContradiction
    intro good
    obtain ⟨v,sv⟩ := Classical.not_forall.mp all
    obtain ⟨j,whole⟩ := plane v
    apply fail (grows i s j ?_ ?_)
    · intro x hx
      obtain ⟨t,ht⟩ := Classical.not_not.mp sv _ (whole _ hx)
      exact ⟨t,faceRound_active_mono (subset v) s t _ ht⟩
    · intro u dir
      apply Classical.byContradiction
      intro e
      apply good
      refine ⟨(u,dir),?_,e⟩
      cases dir <;> simp [ls] <;> exact List.mem_ofFn.mpr ⟨u,rfl⟩
  have sum := model_union a b H (maxFailure a b k (ell+1) m T) ls bad (fun p _ => per p)
  have len : ls.length = 2*m := by simp [ls]; omega
  rw [len] at sum
  rw [cubeFailure_eq]
  apply Nat.le_trans (Nat.mul_le_mul_right H inc)
  rw [Nat.add_mul]
  exact Nat.add_le_add_left sum _

/-- Separated width-`h` slabs give the fixed-dimensional outer induction step.
The first term is the product of their failure caps, and the second is
the count of full-width face tests times the corresponding maximum. -/
theorem amplified (a b k ell m h T U V : Nat) (axis : Fin (k+1))
    (pos : 0<a+b) (hh : 0<h) (hm : h≤m) (fit : inputCount (k+1) (m+2) ell ≤ T)
    (single : modelWeight a b (fun bits : Node (k+1) (m+2) ell → Bool =>
      ¬succeeds (Slabs.slab axis m h 0) bits) * V ≤ (a+b)^inputCount (k+1) (m+2) ell * U) :
    cubeFailure a b (k+1) ell m T * V^(m/(h+2)) ≤
      (a+b)^T * U^(m/(h+2)) + 2*m*maxFailure a b k (ell+1) m T * V^(m/(h+2)) := by
  let C := m/(h+2)
  let N := inputCount (k+1) (m+2) ell
  let S (r : Fin C) := Slabs.slab axis m h r.val
  have room (r : Fin C) : r.val*(h+2)+h+2 ≤ m := by
    have hr := Nat.mul_le_mul_right (h+2) r.isLt
    have hq := Nat.div_mul_le_self m (h+2)
    rw [Nat.succ_mul] at hr
    dsimp only [C] at hr
    omega
  have sub (r : Fin C) (x : Site (k+1) (m+2)) (hx : S r x) : cube m x := by
    intro l
    have he := hx l
    have hb := room r
    change 1 ≤ (x l).val ∧ (x l).val ≤ m
    by_cases eq : l=axis
    · subst l; simp only [if_true] at he; omega
    · simp only [eq,if_false] at he; omega
  have plane (r : Fin C) : ∃ j : Fin m, ∀ x, cube m x → S r (axisSlice axis (level j) x) := by
    have room' := room r
    let j : Fin m := ⟨r.val*(h+2),by omega⟩
    refine ⟨j,?_⟩
    intro x hx l
    rcases InternalFace.axis_cases axis l with e | ⟨u,rfl⟩
    · subst l
      change (if axis=axis then _ else _) < _ ∧ _ ≤ _ + (if axis=axis then _ else _)
      simp [level,j]; omega
    · have hu : 1 ≤ (x u).val ∧ (x u).val ≤ m := hx u
      change (if axisFree axis u=axis then _ else _) < _ ∧ _ ≤ _ + (if axisFree axis u=axis then _ else _)
      simp [axisFree_ne]; omega
  have reduction := from_slabs a b k ell m T axis fit S sub plane
  let W := modelWeight a b (fun s : Node (k+1) (m+2) ell → Bool => ∀ r : Fin C, ¬succeeds (S r) s)
  have joint : W*V^C ≤ (a+b)^N * U^C := Slabs.all_slab_failures axis a b U V pos hm single
  apply Nat.le_trans (Nat.mul_le_mul_right (V^C) reduction)
  rw [Nat.add_mul]
  apply Nat.add_le_add_right
  calc
    _ = W*V^C * (a+b)^(T-N) := by change W*_ * _ = _; ac_rfl
    _ ≤ ((a+b)^N * U^C) * (a+b)^(T-N) := Nat.mul_le_mul_right _ joint
    _ = ((a+b)^N * (a+b)^(T-N))*U^C := by ac_rfl
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le fit]

end Bootstrap.SlabToCube
