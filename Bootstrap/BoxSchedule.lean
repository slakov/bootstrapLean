import Bootstrap.Faces

/-! The cyclic order of face additions in Proposition 3.3. Coordinates are
ordinary lattice coordinates. The starting cube may be anywhere inside the
target rectangle. -/
namespace Bootstrap.BoxSchedule

structure Segment where
  lo : Nat
  hi : Nat
  anchor : Nat
  lower_anchor : lo ≤ anchor
  anchor_upper : anchor ≤ hi

def Segment.size (I : Segment) := I.hi+1-I.lo
def Segment.width (I : Segment) (s : Nat) := min s I.size
def Segment.start (I : Segment) (s : Nat) := min I.anchor (I.hi+1-I.width s)
def Segment.inside (I : Segment) (s x : Nat) := I.start s ≤ x ∧ x < I.start s + I.width s
def Segment.growsRight (I : Segment) (s : Nat) := I.anchor+s ≤ I.hi
def Segment.front (I : Segment) (s : Nat) :=
  if I.anchor+s ≤ I.hi then I.anchor+s else I.hi-s
def Segment.back (I : Segment) (s : Nat) :=
  if I.anchor+s ≤ I.hi then I.anchor+s-1 else I.hi-s+1

theorem Segment.at_start (I : Segment) {s : Nat} (fit : I.anchor+s ≤ I.hi+1) (x : Nat) :
    I.inside s x ↔ I.anchor ≤ x ∧ x < I.anchor+s := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.inside Segment.start Segment.width Segment.size
  omega

theorem Segment.at_end (I : Segment) {s : Nat} (fit : I.size ≤ s) (x : Nat) :
    I.inside s x ↔ I.lo ≤ x ∧ x ≤ I.hi := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.inside Segment.start Segment.width
  unfold Segment.size at *
  omega

theorem Segment.succ_cases (I : Segment) {s x : Nat} (h : I.inside (s+1) x) :
    I.inside s x ∨ s < I.size ∧ x = I.front s := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.inside Segment.start Segment.width Segment.size Segment.front at *
  split <;> omega

theorem Segment.back_inside (I : Segment) {s : Nat} (hs : 0<s) (hg : s<I.size) :
    I.inside s (I.back s) := by
  have h₁ := I.lower_anchor
  have h₂ := I.anchor_upper
  unfold Segment.inside Segment.start Segment.width Segment.size Segment.back at *
  split <;> omega

theorem Segment.neighbours (I : Segment) {s : Nat} (hs : 0<s) :
    I.front s + 1 = I.back s ∨ I.back s + 1 = I.front s := by
  unfold Segment.front Segment.back
  split <;> omega

theorem Segment.front_outside_nucleus (I : Segment) {m s : Nat} (hms : m ≤ s)
    (hs : s < I.size) :
    ¬ (I.anchor ≤ I.front s ∧ I.front s < I.anchor+m) := by
  have h := I.lower_anchor
  unfold Segment.front Segment.size at *
  split <;> omega

/-- Axes below `j` have already been visited in the current cycle. -/
def phase {d : Nat} (I : Fin d → Segment) (s j : Nat) (x : Fin d → Nat) : Prop :=
  ∀ i, (I i).inside (if i.val < j then s+1 else s) (x i)

def replaceAxis (x : Fin d → Nat) (i : Fin d) (v : Nat) : Fin d → Nat :=
  fun j => if j = i then v else x j

/-- All the other coordinates of the face being added are in the current
rectangle. This is the exact rectangular face used by the test. -/
def face {d : Nat} (I : Fin d → Segment) (s : Nat) (j : Fin d) (x : Fin d → Nat) : Prop :=
  x j = (I j).front s ∧ ∀ i, i ≠ j →
    (I i).inside (if i.val < j.val then s+1 else s) (x i)

private theorem advance_axis {d s : Nat} {I : Fin d → Segment} (hs : 0<s)
    (j : Fin d) {ready : (Fin d → Nat) → Prop}
    (previous : ∀ x, phase I s j.val x → ready x)
    (test : s < (I j).size → (∀ x, face I s j x →
      ready (replaceAxis x j ((I j).back s))) → ∀ x, face I s j x → ready x) :
    ∀ x, phase I s (j.val+1) x → ready x := by
  intro x hx
  have same (i : Fin d) (hne : i ≠ j) :
      (if i.val < j.val+1 then s+1 else s) = (if i.val < j.val then s+1 else s) := by
    have hn : i.val ≠ j.val := fun h => hne (Fin.ext h)
    split <;> split <;> omega
  have hj : (I j).inside (s+1) (x j) := by simpa using hx j
  rcases (I j).succ_cases hj with keep | ⟨hg, he⟩
  · apply previous
    intro i
    by_cases h : i = j
    · subst i; simpa using keep
    · simpa only [← same i h] using hx i
  · apply test hg
    · intro y hy
      apply previous
      intro i
      by_cases h : i = j
      · subst i
        simpa [replaceAxis] using (I j).back_inside hs hg
      · simpa [replaceAxis,h] using hy.2 i h
    · exact ⟨he, fun i h => by simpa only [← same i h] using hx i⟩

/-- If the nucleus is occupied and all face tests succeed, the rectangle
fills. The face tests may share input seeds. -/
theorem schedule_fills {d m : Nat} (I : Fin d → Segment) (hm : 0<m)
    (fits : ∀ i, (I i).anchor+m ≤ (I i).hi+1)
    (ready : (Fin d → Nat) → Prop)
    (nucleus : ∀ x, (∀ i, (I i).anchor ≤ x i ∧ x i < (I i).anchor+m) → ready x)
    (tests : ∀ s, m ≤ s → ∀ j : Fin d, s < (I j).size →
      (∀ x, face I s j x → ready (replaceAxis x j ((I j).back s))) →
        ∀ x, face I s j x → ready x)
    (last : Nat) (endTime : ∀ i, (I i).size ≤ last) (hml : m ≤ last) :
    ∀ x, (∀ i, (I i).lo ≤ x i ∧ x i ≤ (I i).hi) → ready x := by
  have run (t : Nat) : ∀ x, phase I (m+t) 0 x → ready x := by
    induction t with
    | zero =>
      intro x hx
      apply nucleus
      intro i
      apply ((I i).at_start (fits i) _).1
      simpa using hx i
    | succ t ih =>
      have sub (k : Nat) (hk : k ≤ d) : ∀ x, phase I (m+t) k x → ready x := by
        induction k with
        | zero => exact ih
        | succ k ihk =>
          let j : Fin d := ⟨k, by omega⟩
          exact advance_axis (by omega) j (ihk (by omega)) (tests (m+t) (by omega) j)
      intro x hx
      apply sub d (by omega)
      intro i
      have h := hx i
      simpa [i.isLt, Nat.add_assoc] using h
  intro x hx
  apply run (last-m)
  intro i
  simpa [Nat.add_sub_of_le hml] using ((I i).at_end (endTime i) _).2 (hx i)

end Bootstrap.BoxSchedule
