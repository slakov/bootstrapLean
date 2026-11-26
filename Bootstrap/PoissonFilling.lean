import Bootstrap.LinearUpper
import Bootstrap.ConditionalLines

/-! Comparison between filling and the zero count of all empty corner edges.
The ambient dimension is `d+1`, as in the enumeration of those edges. -/
namespace Bootstrap.PoissonFilling

open Faces Bernoulli Box CellProbability CornerEdges LinearUpper FixedFaces

private theorem count_zero {V : Type} (P : V → Prop) (xs : List V) :
    Witness.countOn P xs=0 ↔ ∀ v, v∈xs → ¬P v := by
  induction xs with
  | nil => simp [Witness.countOn]
  | cons x xs ih =>
    by_cases h : P x
    · simp [Witness.countOn,h]
    · simp [Witness.countOn,h,ih]

theorem no_empty_iff {d n : Nat} (hn : 2≤n) (bits : Input d n) :
    emptyCount hn bits=0 ↔ ∀ e, ¬empty hn e bits := by
  rw [emptyCount,count_zero]
  exact ⟨fun all e => all e (mem_lines e),fun all e _ => all e⟩

theorem filling_implies_zero {d n : Nat} (hn : 2≤n) (bits : Input d n) (full : fillEvent boxAdj bits) :
    emptyCount hn bits=0 := by
  apply (no_empty_iff hn bits).2
  intro e emp
  obtain ⟨v,seed⟩ := filling_hits_edge hn e (seedsOn _ bits) full
  have yes := (seedsOn_iff_siteIndex _ bits).mp seed
  rw [emp v] at yes
  contradiction

private theorem one_face_failed {j n : Nat} (hn : 4≤n) (one : j=1)
    (bits : Node j n 0 → Bool) (failed : ¬succeeds inner bits) (v : Fin n) :
    bits (physical 0 (fun _ => v)) = false := by
  subst j
  have same : @inner 1 n = FixedFaces.interior (n-2) := by
    funext x
    apply propext
    rw [inner_iff_rectangle hn]
    constructor
    · exact fun he => he 0
    · intro he i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      exact he
  rw [same] at failed
  apply (line_failure_iff (m:=n-2) (by omega) (by omega : n-2+1<n) bits).mp failed
  by_cases low : v.val=0
  · exact Or.inr ⟨rfl,Or.inl low⟩
  by_cases high : v.val=n-2+1
  · exact Or.inr ⟨rfl,Or.inr high⟩
  apply Or.inl
  change 1≤v.val ∧ v.val≤n-2
  have := v.isLt
  omega

/-- Whenever a one-dimensional cell test fails, its entire padded line,
including both corner endpoints, is counted in the empty-line statistic. -/
theorem zero_passes_lines {d n : Nat} (hn : 4≤n) (bits : Input d n)
    (zero : emptyCount (by omega) bits=0) : PassBelow 2 bits := by
  intro sh hp hj fail
  have one : dimension sh=1 := by omega
  have test := (cell_failure_iff hn sh bits).mp fail
  have zeroBits := one_face_failed hn one _ test
  obtain ⟨i,c,hc,coords⟩ := one_axis_embedding hn sh one
  apply (no_empty_iff (by omega) bits).mp zero (through c i)
  intro v
  have hz := zeroBits v
  change bits (siteIndex (embed hn sh (fun _ => v))) = false at hz
  rwa [point_through_corner _ c hc i v,←coords]

/-- At rational aspect ratio at least `s/t`, a fixed reference density
satisfying the dimension-two rate gap controls the discrepancy. The actual
rational seed density can vary with both the side and the dimension. -/
theorem fills_iff_no_empty_up_to_error (a b C s t : Nat) (ha : 0<a) (hb : 0<b)
    (hs : 0<s) (ht : 0<t) (gap : 2^t*(b^2)^s < ((a+b)^2)^s) :
    ∃ D, ∀ d n u v, D≤d+1 → 4≤n → s*(d+1)≤t*n → 0<u+v → v≤u →
      (u+v)*a≤(a+b)*u → ∀ hn : 2≤n,
      fillWeight (boxAdj (d:=d+1) (n:=n)) u v ≤
        weight u v (sites n (d+1)).length (fun bits => emptyCount hn bits=0) ∧
      (weight u v (sites n (d+1)).length (fun bits => emptyCount hn bits=0) -
        fillWeight (boxAdj (d:=d+1) (n:=n)) u v)*C ≤ (u+v)^(n^(d+1)) := by
  obtain ⟨D,rest⟩ := residual_small a b 2 C s t ha hb (by decide) hs ht gap
  refine ⟨D,?_⟩
  intro d n u v hd hn side den half order hn'
  refine ⟨weight_mono (fun bits => filling_implies_zero hn' bits),?_⟩
  let L := (sites n (d+1)).length
  let F : Bits L → Prop := fillEvent boxAdj
  let R (bits : Bits L) := PassBelow 2 bits ∧ ¬F bits
  let Z (bits : Bits L) := emptyCount hn' bits=0
  have incl : weight u v L Z ≤ weight u v L F + weight u v L R := by
    apply Nat.le_trans _ (weight_union_le _ _ _ F R)
    apply weight_mono
    intro bits z
    by_cases pass : F bits
    · exact Or.inl pass
    · exact Or.inr ⟨zero_passes_lines hn bits z,pass⟩
  have cap := rest (d+1) n u v hd side den half order
  change (weight u v L Z - weight u v L F)*C ≤ _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : weight u v L Z - weight u v L F ≤ weight u v L R)) cap

end Bootstrap.PoissonFilling
