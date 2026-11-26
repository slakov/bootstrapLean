import Bootstrap.InternalFace
import Bootstrap.InternalTail
import Bootstrap.GrowthFailure
import Bootstrap.CandidateCubes

/-! Success of the cyclic growth schedule when all exterior seeds are cleared. -/
namespace Bootstrap.BoxSchedule
open Faces BlockGrowth InternalTail Bernoulli

def Plan.internalTest {k N m s : Nat} (P : Plan (k+1) N m) (hs : 0<s) (i : Fin (k+1))
    (live : s < (P.I i).size) (bits : Node (k+1) N 0 → Bool) :=
  internallySpans (rectangle (P.lower hs i) (P.upper hs i))
    (fun z => bits (InternalFace.layerNode i ((P.I i).frontIndex hs live (P.paddedHi i)) z))

def Plan.internalTests {k N m : Nat} (P : Plan (k+1) N m) (bits : Node (k+1) N 0 → Bool) :=
  ∀ s, (h : m≤s) → ∀ i, (live : s<(P.I i).size) → P.internalTest
    (Nat.lt_of_lt_of_le P.positive h) i live bits

theorem Plan.internal_grows {k N m : Nat} (P : Plan (k+1) N m) (bits : Node (k+1) N 0 → Bool)
    (full : ∀ x, P.nucleus x → ∃ t, faceProcess P.target (insideBits P.target bits) t (physical 0 x))
    (last : Nat) (endTime : ∀ i, (P.I i).size ≤ last) (hml : m ≤ last)
    (pass : ∀ s, (hs : m≤s) → ∀ i, (live : s<(P.I i).size) →
      P.internalTest (Nat.lt_of_lt_of_le P.positive hs) i live bits) :
    internallySpans P.target bits := by
  let ready := fun x => ∃ t, faceProcess P.target (insideBits P.target bits) t (physical 0 x)
  apply schedule_fills_grid P.I P.positive P.paddedHi P.fits ready
    full _ last endTime hml
  intro s hms i live inward
  have hs := Nat.lt_of_lt_of_le P.positive hms
  let I := P.I i
  let front := I.frontIndex hs live (P.paddedHi i)
  let back := I.backIndex hs live (P.paddedHi i)
  let F := rectangle (P.lower hs i) (P.upper hs i)
  have patch (x : Site k N) (hx : F x) : face P.I s i (fun l => (axisSlice i front x l).val) :=
    (P.patch_iff hs i _).2 ⟨by simp [front,Segment.frontIndex,I], by simpa using hx⟩
  have fill := InternalFace.layer i front back (I.neighbours hs)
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


theorem Plan.internal_off {k N m : Nat} (P : Plan (k+1) N m) :
    CandidateCubes.OffCube P P.internalTests := by
  intro s t agree
  have eq (u : Nat) (hm : m≤u) (i : Fin (k+1)) (live : u<(P.I i).size) :
      P.internalTest (Nat.lt_of_lt_of_le P.positive hm) i live s =
      P.internalTest (Nat.lt_of_lt_of_le P.positive hm) i live t := by
    let hs := Nat.lt_of_lt_of_le P.positive hm
    let f := (P.I i).frontIndex hs live (P.paddedHi i)
    have he : (fun z => s (InternalFace.layerNode i f z)) = (fun z => t (InternalFace.layerNode i f z)) := by
      funext z
      apply agree
      intro hn
      have no := hn i
      change (P.I i).anchor ≤ (axisSlice i f z.2 i).val ∧ (axisSlice i f z.2 i).val < (P.I i).anchor+m at no
      rw [axisSlice_at] at no
      exact (P.I i).front_outside_nucleus hm live no
    exact congrArg (internallySpans (rectangle (P.lower hs i) (P.upper hs i))) he
  constructor
  · intro h u hu i hi
    rw [←eq u hu i hi]; exact h u hu i hi
  · intro h u hu i hi
    rw [eq u hu i hi]; exact h u hu i hi


/-- Whole-schedule probability from exponential failure in one lower dimension. -/
theorem Plan.internal_failure {k N m : Nat} (P : Plan (k+1) N m)
    (a b R L : Nat) (hR : 0<R) (Rm : R≤m) (RL : R≤L)
    (bounds : ∀ i, L ≤ (P.I i).size ∧ (P.I i).size ≤ 2*L)
    (lower : ∀ r, R≤r → RareAt a b k r (2^(r/R))) :
    modelWeight a b (fun bits : Node (k+1) N 0 → Bool => ¬P.internalTests bits) *
      2^(m/(2*R)) ≤ (a+b)^(N^(k+1)) * (2*(2*R)*(k+1)) := by
  have count : (enumNodes (k+1) N 0).length = N^(k+1) := by simp [enum_length,inputCount]
  have Npos : 0<N := by have := P.paddedHi 0; omega
  have monot : N^k ≤ N^(k+1) := Nat.pow_le_pow_right Npos (by omega)
  rw [show (a+b)^(N^(k+1))*(2*(2*R)*(k+1)) =
    2*((2*R)*((k+1)*(a+b)^((enumNodes (k+1) N 0).length))) by rw [count]; ac_rfl]
  unfold modelWeight Plan.internalTests
  apply schedule_union (2*R) m (2*L) (by omega)
    (fun s i => s<(P.I i).size) (fun s i hl => Nat.lt_of_lt_of_le hl (bounds i).2)
  intro s hms i live
  have hs := Nat.lt_of_lt_of_le P.positive hms
  let r := min s L
  let f := (P.I i).frontIndex hs live (P.paddedHi i)
  let E := fun t : Node k N 0 → Bool => ¬internallySpans (rectangle (P.lower hs i) (P.upper hs i)) t
  have growth : R≤r := by dsimp [r]; omega
  have hj (j : Fin k) : 0<visit s i (axisFree i j) := by unfold visit; split <;> omega
  have widths (j : Fin k) : (P.upper hs i j).val+1-(P.lower hs i j).val =
      (P.I (axisFree i j)).width (visit s i (axisFree i j)) := by
    have := (P.I (axisFree i j)).current_bounds (hj j)
    dsimp only [Plan.upper,Plan.lower,Segment.highIndex,Segment.lowIndex]
    omega
  have range (j : Fin k) : r ≤ (P.upper hs i j).val+1-(P.lower hs i j).val ∧
      (P.upper hs i j).val+1-(P.lower hs i j).val ≤ 2*r := by
    rw [widths]; exact (P.I _).cycle_width hs (by omega) (bounds _).1 (bounds _).2
      (by unfold visit; split <;> omega) (by unfold visit; split <;> omega)
  have one := lower r growth (P.lower hs i) (P.upper hs i) (fun j => (range j).1) (fun j => (range j).2)
  have order : s/(2*R) ≤ r/R := by
    apply (Nat.le_div_iff_mul_le hR).2
    have h := Nat.div_mul_le_self s (2*R)
    rw [show s/(2*R)*(2*R)=2*(s/(2*R)*R) by ac_rfl] at h
    have := Nat.lt_of_lt_of_le live (bounds i).2
    dsimp [r]; omega
  have unpad : modelWeight a b E*2^(s/(2*R)) ≤ (a+b)^(N^k) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) order)) one
  change modelWeight a b (fun bits : Node (k+1) N 0 → Bool => E (fun z => bits (InternalFace.layerNode i f z))) *
    2^(s/(2*R)) ≤ (a+b)^((enumNodes (k+1) N 0).length)
  rw [InternalFace.layer_law,count]
  simp only [inputCount,Nat.zero_add,Nat.one_mul]
  calc
    _ = (modelWeight a b E*2^(s/(2*R)))*(a+b)^(N^(k+1)-N^k) := by ac_rfl
    _ ≤ (a+b)^(N^k)*(a+b)^(N^(k+1)-N^k) := Nat.mul_le_mul_right _ unpad
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le monot]

end Bootstrap.BoxSchedule
