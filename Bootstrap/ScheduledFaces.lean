import Bootstrap.BoxSchedule
import Bootstrap.FaceTranslation

/-! Coordinates of the directional tests in the growth from a specified
nucleus. Endpoints are inclusive and the ambient grid has one layer of
padding on both sides of every target interval. -/
namespace Bootstrap.BoxSchedule

def Segment.outer (I : Segment) (s : Nat) :=
  if I.anchor+s ≤ I.hi then I.anchor+s+1 else I.hi-s-1

theorem Segment.current_bounds (I : Segment) {s : Nat} (h : 0<s) :
    I.lo ≤ I.start s ∧ 0 < I.width s ∧ I.start s + I.width s ≤ I.hi+1 := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.start Segment.width Segment.size
  omega

theorem Segment.front_bounds (I : Segment) {s : Nat} (h : 0<s) (live : s<I.size) :
    I.lo ≤ I.front s ∧ I.front s ≤ I.hi ∧ I.lo ≤ I.back s ∧ I.back s ≤ I.hi := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.front Segment.back Segment.size at *
  split <;> omega

theorem Segment.outer_geometry (I : Segment) {s : Nat}
    (hlo : 0<I.lo) (hs : 0<s) (live : s<I.size) :
    I.outer s ≤ I.hi+1 ∧ (I.front s + 1 = I.outer s ∨ I.outer s + 1 = I.front s) ∧
      I.back s ≠ I.outer s := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.front Segment.back Segment.outer Segment.size at *
  split <;> omega

theorem Segment.outer_outside_nucleus (I : Segment) {s m : Nat} (hs : m ≤ s)
    (hlo : 0<I.lo) :
    ¬ (I.anchor ≤ I.outer s ∧ I.outer s < I.anchor+m) := by
  have h₁ := I.lower_anchor
  unfold Segment.outer at *
  split <;> omega

def Segment.frontIndex (I : Segment) {N s : Nat} (hs : 0<s)
    (live : s<I.size) (pad : I.hi+1 < N) : Fin N :=
  ⟨I.front s, by have := I.front_bounds hs live; omega⟩

def Segment.backIndex (I : Segment) {N s : Nat} (hs : 0<s)
    (live : s<I.size) (pad : I.hi+1 < N) : Fin N :=
  ⟨I.back s, by have := I.front_bounds hs live; omega⟩

def Segment.outerIndex (I : Segment) {N s : Nat} (hs : 0<s) (live : s<I.size)
    (hlo : 0<I.lo) (pad : I.hi+1 < N) : Fin N :=
  ⟨I.outer s, by have := I.outer_geometry hlo hs live; omega⟩

def Segment.lowIndex (I : Segment) {N s : Nat} (hs : 0<s) (pad : I.hi+1<N) : Fin N :=
  ⟨I.start s, by have := I.current_bounds hs; omega⟩

def Segment.highIndex (I : Segment) {N s : Nat} (hs : 0<s) (pad : I.hi+1<N) : Fin N :=
  ⟨I.start s+I.width s-1, by have := I.current_bounds hs; omega⟩

theorem Segment.index_window (I : Segment) {N s : Nat} (hs : 0<s) (pad : I.hi+1<N)
    (x : Fin N) : ((I.lowIndex hs pad).val ≤ x.val ∧ x.val ≤ (I.highIndex hs pad).val) ↔
      I.inside s x.val := by
  have := I.current_bounds hs
  change (I.start s ≤ x.val ∧ x.val ≤ I.start s + I.width s - 1) ↔ I.start s ≤ x.val ∧ x.val < I.start s + I.width s
  omega

/-- Before crossing the smallest target side, transverse sides are either
s or s+1. Afterwards each is between the smallest side and twice that side. -/
theorem Segment.cycle_width (I : Segment) {L s u : Nat} (hs : 0<s) (hL : 0<L)
    (low : L ≤ I.size) (high : I.size ≤ 2*L) (lo : s ≤ u) (hi : u ≤ s+1) :
    min s L ≤ I.width u ∧ I.width u ≤ 2 * min s L := by
  unfold Segment.width; omega

/-- Finite-grid specialization of the schedule. Inward supports and face
tests are actual sites. The coordinate constraints imply representability
at each invocation of the abstract schedule. -/
theorem schedule_fills_grid {d m N : Nat} (I : Fin d → Segment) (hm : 0<m)
    (pad : ∀ i, (I i).hi+1 < N)
    (fits : ∀ i, (I i).anchor+m ≤ (I i).hi+1)
    (ready : Site d N → Prop)
    (nucleus : ∀ x : Site d N,
      (∀ i, (I i).anchor ≤ (x i).val ∧ (x i).val < (I i).anchor+m) → ready x)
    (tests : ∀ s, (hms : m ≤ s) → ∀ j : Fin d, (live : s < (I j).size) →
      (∀ x : Site d N, face I s j (fun i => (x i).val) →
        ready (fun i => if i=j then (I j).backIndex (by omega) live (pad j) else x i)) →
      ∀ x : Site d N, face I s j (fun i => (x i).val) → ready x)
    (last : Nat) (endTime : ∀ i, (I i).size ≤ last) (hml : m ≤ last) :
    ∀ x : Site d N, (∀ i, (I i).lo ≤ (x i).val ∧ (x i).val ≤ (I i).hi) → ready x := by
  let R (y : Fin d → Nat) := ∀ z : Site d N, (∀ i, (z i).val = y i) → ready z
  have ini : ∀ x, (∀ i, (I i).anchor ≤ x i ∧ x i < (I i).anchor+m) → R x := by
    intro x hx z hz
    apply nucleus z
    intro i
    rw [hz]; exact hx i
  have run := schedule_fills I hm fits R ini (by
    intro s hms j live prev x hx z hz
    have same : (fun i => (z i).val) = x := funext hz
    apply tests s hms j live
    · intro y hy
      apply prev _ hy
      intro i
      by_cases he : i=j <;> simp [replaceAxis,he, Segment.backIndex]
    · simpa only [same] using hx) last endTime hml
  intro x hx
  exact run (fun i => (x i).val) hx x (fun _ => rfl)

end Bootstrap.BoxSchedule
