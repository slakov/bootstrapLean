import Bootstrap.AxisFace
import Bootstrap.ScheduledFaces

/-! Growth from a single, arbitrarily placed full cube. Each face test reads
its outward and lateral seeds directly from the original sample. -/
namespace Bootstrap.BoxSchedule

open Faces

structure Plan (d N m : Nat) where
  I : Fin d → Segment
  positive : 0 < m
  paddedLo : ∀ i, 0 < (I i).lo
  paddedHi : ∀ i, (I i).hi+1 < N
  fits : ∀ i, (I i).anchor+m ≤ (I i).hi+1

def Plan.target {d N m : Nat} (P : Plan d N m) (x : Site d N) : Prop :=
  ∀ i, (P.I i).lo ≤ (x i).val ∧ (x i).val ≤ (P.I i).hi

def Plan.nucleus {d N m : Nat} (P : Plan d N m) (x : Site d N) : Prop :=
  ∀ i, (P.I i).anchor ≤ (x i).val ∧ (x i).val < (P.I i).anchor+m

def visit (s : Nat) (axis i : Fin d) := if i.val < axis.val then s+1 else s

private theorem pos_visit {s : Nat} (hs : 0<s) (i j : Fin d) : 0<visit s i j := by
  unfold visit; split <;> omega

def Plan.lower {k N m s : Nat} (P : Plan (k+1) N m) (hs : 0<s) (i : Fin (k+1)) : Site k N :=
  fun j => (P.I (axisFree i j)).lowIndex (pos_visit hs i (axisFree i j)) (P.paddedHi _)

def Plan.upper {k N m s : Nat} (P : Plan (k+1) N m) (hs : 0<s) (i : Fin (k+1)) : Site k N :=
  fun j => (P.I (axisFree i j)).highIndex (pos_visit hs i (axisFree i j)) (P.paddedHi _)

def Plan.test {k N m ell s : Nat} (P : Plan (k+1) N m) (hs : 0<s) (i : Fin (k+1))
    (live : s < (P.I i).size) (bits : Node (k+1) N ell → Bool) :=
  succeeds (rectangle (P.lower hs i) (P.upper hs i))
    (fun z => bits (axisPlaneMap i ((P.I i).frontIndex hs live (P.paddedHi i))
      ((P.I i).outerIndex hs live (P.paddedLo i) (P.paddedHi i)) z))

theorem free_onto {k : Nat} {i j : Fin (k+1)} (h : j ≠ i) :
    ∃ l : Fin k, axisFree i l = j := by
  have eq : swapIndex i j ≠ 0 := fun hz => h (swapIndex_inj i (hz.trans (swapIndex_axis i).symm))
  have pos : 0 < (swapIndex i j).val := by
    by_cases he : (swapIndex i j).val = 0
    · exact (eq (Fin.ext he)).elim
    · omega
  let l : Fin k := ⟨(swapIndex i j).val-1,by have := (swapIndex i j).isLt; omega⟩
  have hl : l.succ = swapIndex i j := Fin.ext (by change (swapIndex i j).val-1+1 = _; omega)
  exact ⟨l,by simp [axisFree,hl]⟩

theorem Plan.patch_iff {k N m s : Nat} (P : Plan (k+1) N m) (hs : 0<s)
    (i : Fin (k+1)) (y : Site (k+1) N) :
    face P.I s i (fun l => (y l).val) ↔ (y i).val = (P.I i).front s ∧
      rectangle (P.lower hs i) (P.upper hs i) (axisDrop i y) := by
  constructor
  · rintro ⟨h,all⟩
    refine ⟨h,fun l => ?_⟩
    exact ((P.I _).index_window (pos_visit hs i _) (P.paddedHi _) _).2 (all _ (axisFree_ne i l))
  · rintro ⟨h,all⟩
    refine ⟨h,fun j hj => ?_⟩
    obtain ⟨l,rfl⟩ := free_onto hj
    exact ((P.I _).index_window (pos_visit hs i _) (P.paddedHi _) _).1 (all l)

theorem Plan.face_inside {k N m s : Nat} (P : Plan (k+1) N m) (hs : 0<s)
    (i : Fin (k+1)) (live : s<(P.I i).size) (x : Site (k+1) N)
    (h : face P.I s i (fun j => (x j).val)) : P.target x := by
  intro j
  by_cases e : j=i
  · subst j
    have e : (x i).val = (P.I i).front s := h.1
    rw [e]
    exact ⟨((P.I i).front_bounds hs live).1,((P.I i).front_bounds hs live).2.1⟩
  · have he := h.2 j e
    have hh := (P.I j).current_bounds (pos_visit hs i j)
    change (P.I j).inside (visit s i j) (x j).val at he
    unfold Segment.inside at he; omega

theorem Plan.grows_reached {k N m ell : Nat} (P : Plan (k+1) N m) (bits : Node (k+1) N ell → Bool)
    (full : ∀ x, P.nucleus x → ∃ t, faceProcess P.target bits t (physical ell x))
    (last : Nat) (endTime : ∀ i, (P.I i).size ≤ last) (hml : m ≤ last)
    (pass : ∀ s, (hs : m≤s) → ∀ i, (live : s<(P.I i).size) →
      P.test (Nat.lt_of_lt_of_le P.positive hs) i live bits) :
    succeeds P.target bits := by
  let ready := fun x => ∃ t, faceProcess P.target bits t (physical ell x)
  apply schedule_fills_grid P.I P.positive P.paddedHi P.fits ready
    full _ last endTime hml
  intro s hms i live inward
  have hs := Nat.lt_of_lt_of_le P.positive hms
  let I := P.I i
  let front := I.frontIndex hs live (P.paddedHi i)
  let back := I.backIndex hs live (P.paddedHi i)
  let outer := I.outerIndex hs live (P.paddedLo i) (P.paddedHi i)
  let F := rectangle (P.lower hs i) (P.upper hs i)
  have patch (x : Site k N) (hx : F x) : face P.I s i (fun l => (axisSlice i front x l).val) :=
    (P.patch_iff hs i _).2 ⟨by simp [front,Segment.frontIndex,I], by simpa using hx⟩
  have fill := downward_axis_face i front back outer (I.neighbours hs)
    (I.outer_geometry (P.paddedLo i) hs live).2.1
    (fun e => (I.outer_geometry (P.paddedLo i) hs live).2.2 (congrArg Fin.val e))
    F P.target (fun x hx => P.face_inside hs i live _ (patch x hx)) bits (by
      intro x hx
      have h := inward _ (patch x hx)
      have eq : (fun j => if j = i then back else axisSlice i front x j) = axisSlice i back x := by
        funext j
        by_cases he : j=i
        · subst j; simp
        · obtain ⟨l,hl⟩ := free_onto he
          rw [←hl]; simp [axisFree_ne]
      exact eq ▸ h) (pass s hms i live)
  intro x hx
  obtain ⟨he,fx⟩ := (P.patch_iff hs i _).1 hx
  have hh := fill _ fx
  have same : front = x i := Fin.ext he.symm
  rw [same,axisSlice_restore] at hh
  exact hh

theorem Plan.grows {k N m ell : Nat} (P : Plan (k+1) N m) (bits : Node (k+1) N ell → Bool)
    (full : ∀ x, P.nucleus x → bits (physical ell x) = true)
    (last : Nat) (endTime : ∀ i, (P.I i).size ≤ last) (hml : m ≤ last)
    (pass : ∀ s, (hs : m≤s) → ∀ i, (live : s<(P.I i).size) →
      P.test (Nat.lt_of_lt_of_le P.positive hs) i live bits) :
    succeeds P.target bits :=
  P.grows_reached bits (fun x hx => ⟨0,full x hx⟩) last endTime hml pass

end Bootstrap.BoxSchedule
