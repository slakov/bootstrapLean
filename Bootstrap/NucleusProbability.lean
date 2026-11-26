import Bootstrap.NucleusGrowth
import Bootstrap.BlockGrowth

/-! Single-face laws and independence of the complete scheduled growth test
from all bits in its starting cube. -/
namespace Bootstrap.BoxSchedule

open Faces Bernoulli

def Plan.allTests {k N m ell : Nat} (P : Plan (k+1) N m) (bits : Node (k+1) N ell → Bool) : Prop :=
  ∀ s, (hs : m≤s) → ∀ i, (live : s<(P.I i).size) →
    P.test (Nat.lt_of_lt_of_le P.positive hs) i live bits

private theorem plane_coord {k N ell : Nat} (i : Fin (k+1)) (front outer : Fin N)
    (z : Node k N (ell+1)) :
    (axisPlaneMap i front outer z).2 i = front ∨ (axisPlaneMap i front outer z).2 i = outer := by
  obtain ⟨c,x⟩ := z
  refine Fin.cases ?_ (fun j => ?_) c
  · right; exact axisSlice_at i outer x
  · left; exact axisSlice_at i front x

theorem Plan.allTests_local {k N m ell : Nat} (P : Plan (k+1) N m)
    (u v : Node (k+1) N ell → Bool) (agree : ∀ z, ¬P.nucleus z.2 → u z = v z) :
    P.allTests u ↔ P.allTests v := by
  have eq (s : Nat) (hms : m≤s) (i : Fin (k+1)) (live : s<(P.I i).size) :
      P.test (Nat.lt_of_lt_of_le P.positive hms) i live u =
        P.test (Nat.lt_of_lt_of_le P.positive hms) i live v := by
    let I := P.I i
    have hs := Nat.lt_of_lt_of_le P.positive hms
    let f := I.frontIndex hs live (P.paddedHi i)
    let o := I.outerIndex hs live (P.paddedLo i) (P.paddedHi i)
    have maps : (fun z => u (axisPlaneMap i f o z)) = (fun z => v (axisPlaneMap i f o z)) := by
      funext z
      apply agree
      intro hin
      have bad := hin i
      rcases plane_coord i f o z with h|h
      · rw [h] at bad
        exact I.front_outside_nucleus hms live bad
      · rw [h] at bad
        exact I.outer_outside_nucleus hms (P.paddedLo i) bad
    exact congrArg (succeeds (rectangle (P.lower hs i) (P.upper hs i))) maps
  constructor
  · intro h s hs i live
    rw [←eq s hs i live]; exact h s hs i live
  · intro h s hs i live
    rw [eq s hs i live]; exact h s hs i live

/-- An individual scheduled face is bounded by the actual maximum at
r=min(s,L). Both the target and the lower-dimensional probabilities are
written on the denominator (a+b)^T. -/
theorem Plan.test_le_max {k N m ell : Nat} (P : Plan (k+1) N m)
    (a b L s T : Nat) (hs : 0<s) (hL : 0<L)
    (bounds : ∀ i, L ≤ (P.I i).size ∧ (P.I i).size ≤ 2*L)
    (i : Fin (k+1)) (live : s<(P.I i).size)
    (counts : inputCount k N (ell+1) ≤ inputCount (k+1) N ell)
    (big : inputCount (k+1) N ell ≤ T) (canon : (ell+2)*(2*(min s L)+2)^k ≤ T) :
    modelWeight a b (fun bits : Node (k+1) N ell → Bool => ¬P.test hs i live bits) *
      (a+b)^(T-inputCount (k+1) N ell) ≤ maxFailure a b k (ell+1) (min s L) T := by
  let f := (P.I i).frontIndex hs live (P.paddedHi i)
  let o := (P.I i).outerIndex hs live (P.paddedLo i) (P.paddedHi i)
  have diff : o ≠ f := by
    intro he
    have ev : (P.I i).outer s = (P.I i).front s := congrArg Fin.val he
    have := ((P.I i).outer_geometry (P.paddedLo i) hs live).2.1
    omega
  let E := fun bits : Node k N (ell+1) → Bool => ¬succeeds (rectangle (P.lower hs i) (P.upper hs i)) bits
  have law := axis_plane_law a b i f o diff E
  rw [show modelWeight a b (fun bits : Node (k+1) N ell → Bool => ¬P.test hs i live bits) =
    modelWeight a b E * (a+b)^(inputCount (k+1) N ell-inputCount k N (ell+1)) from law,
    Nat.mul_assoc,←Nat.pow_add,show inputCount (k+1) N ell-inputCount k N (ell+1)+
      (T-inputCount (k+1) N ell) = T-inputCount k N (ell+1) by omega]
  have posj (j : Fin k) : 0<visit s i (axisFree i j) := by unfold visit; split <;> omega
  have side (j : Fin k) : (P.upper hs i j).val+1-(P.lower hs i j).val =
      (P.I (axisFree i j)).width (visit s i (axisFree i j)) := by
    have h := (P.I (axisFree i j)).current_bounds (posj j)
    dsimp only [Plan.upper,Plan.lower,Segment.highIndex,Segment.lowIndex]
    omega
  apply subrectangle_bound a b _ T (by omega) _ _
  · intro j; exact Nat.le_trans (P.paddedLo _) ((P.I (axisFree i j)).current_bounds (posj j)).1
  · intro j
    have h := ((P.I (axisFree i j)).current_bounds (posj j)).2
    have pad := P.paddedHi (axisFree i j)
    dsimp only [Plan.upper,Segment.highIndex]
    omega
  · intro j; rw [side]
    exact ((P.I (axisFree i j)).cycle_width hs hL (bounds _).1 (bounds _).2
      (by unfold visit; split <;> omega) (by unfold visit; split <;> omega)).1
  · intro j; rw [side]
    exact ((P.I (axisFree i j)).cycle_width hs hL (bounds _).1 (bounds _).2
      (by unfold visit; split <;> omega) (by unfold visit; split <;> omega)).2
  · omega
  · exact canon

end Bootstrap.BoxSchedule
