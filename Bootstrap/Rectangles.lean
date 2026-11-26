import Bootstrap.Box
import Bootstrap.Backward

/-! Proper torus rectangles in the lower bound. Each coordinate interval
omits at least two consecutive residues. This gives at most one entering
neighbour per rectangle at any site outside it. -/

namespace Bootstrap.Rectangles

/-- Inclusive endpoints in cyclic order. When the left endpoint exceeds the
right endpoint the interval wraps from `n-1` to `0`. -/
structure Arc (n : Nat) where
  lo : Fin n
  hi : Fin n

def Arc.Contains {n : Nat} (a : Arc n) (x : Fin n) : Prop :=
  if a.lo.val ≤ a.hi.val then a.lo.val ≤ x.val ∧ x.val ≤ a.hi.val
  else a.lo.val ≤ x.val ∨ x.val ≤ a.hi.val

/-- At least two residues lie outside the interval. -/
def Arc.Proper {n : Nat} (a : Arc n) : Prop :=
  if a.lo.val ≤ a.hi.val then a.hi.val + 3 ≤ n + a.lo.val
  else a.hi.val + 3 ≤ a.lo.val

private def CycleAdjacent {n : Nat} (x y : Fin n) : Prop :=
  x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
  (x.val = 0 ∧ y.val + 1 = n) ∨ (y.val = 0 ∧ x.val + 1 = n)

set_option maxHeartbeats 1000000 in
private theorem arc_unique_entry {n : Nat} {a : Arc n} {x y z : Fin n}
    (hp : a.Proper) (hx : ¬ a.Contains x) (hy : a.Contains y) (hz : a.Contains z)
    (hxy : CycleAdjacent x y) (hxz : CycleAdjacent x z) : y = z := by
  apply Fin.ext
  have hlo := a.lo.isLt
  have hhi := a.hi.isLt
  have hxb := x.isLt
  have hyb := y.isLt
  have hzb := z.isLt
  by_cases h : a.lo.val ≤ a.hi.val <;>
    simp only [Arc.Proper, Arc.Contains, h, if_true, if_false] at hp hx hy hz <;>
    rcases hxy with hxy | hxy | hxy | hxy <;>
    rcases hxz with hxz | hxz | hxz | hxz <;> omega

private theorem torus_step {d n : Nat} {x y : Site d n} (h : torusAdj x y) :
    ∃ i, (∀ j, j ≠ i → x j = y j) ∧ CycleAdjacent (x i) (y i) := by
  rcases h with ⟨i, hi, h | h⟩ | ⟨i, hi, _, h⟩
  · exact ⟨i, hi, Or.inl h⟩
  · exact ⟨i, hi, Or.inr (Or.inl h)⟩
  · exact ⟨i, hi, Or.inr (Or.inr h)⟩

abbrev Rectangle (d n : Nat) := Fin d → Arc n

def Inside {d n : Nat} (R : Rectangle d n) (x : Site d n) : Prop :=
  ∀ j, (R j).Contains (x j)

def Proper {d n : Nat} (R : Rectangle d n) : Prop := ∀ j, (R j).Proper

/-- An outside site of a proper rectangle has at most one neighbour inside. -/
theorem unique_entry {d n : Nat} {R : Rectangle d n} {x y z : Site d n}
    (hR : Proper R) (hx : ¬ Inside R x) (hy : Inside R y) (hz : Inside R z)
    (hxy : torusAdj x y) (hxz : torusAdj x z) : y = z := by
  obtain ⟨i, hi, hm⟩ := torus_step hxy
  obtain ⟨j, hj, hn⟩ := torus_step hxz
  have hout : ¬ (R i).Contains (x i) := by
    intro hx'
    apply hx
    intro k
    by_cases hk : k = i
    · subst k
      exact hx'
    · rw [hi k hk]
      exact hy k
  have hji : j = i := by
    apply Classical.byContradiction
    intro hne
    apply hout
    rw [hj i (Ne.symm hne)]
    exact hz i
  subst j
  funext k
  by_cases hk : k = i
  · subst k
    exact arc_unique_entry (hR i) hout (hy i) (hz i) hm hn
  · exact (hi k hk).symm.trans (hj k hk)

/-- The deterministic forced-neighbour budget in Section 2 immediately
before the deficit formula. The rectangles can overlap. -/
theorem union_support_bound {d n H : Nat} (R : Fin H → Rectangle d n)
    (proper : ∀ i, Proper (R i)) {x : Site d n} (outside : ∀ i, ¬ Inside (R i) x) :
    ¬ HasSupport torusAdj (fun y => ∃ i, Inside (R i) y) (H+1) x := by
  intro hs
  obtain ⟨f, hf, h⟩ := hs
  let chosen (j : Fin (H+1)) := Classical.choose (h j).2
  have member (j : Fin (H+1)) : Inside (R (chosen j)) (f j) :=
    Classical.choose_spec (h j).2
  apply Box.no_injection_succ H chosen
  intro j k heq
  apply hf
  have hk : Inside (R (chosen j)) (f k) := by rw [heq]; exact member k
  exact unique_entry (proper _) (outside _) (member j) hk (h j).1 (h k).1

theorem supported_by_union_le {d n H r : Nat} (R : Fin H → Rectangle d n)
    (proper : ∀ i, Proper (R i)) {x : Site d n} (outside : ∀ i, ¬ Inside (R i) x)
    (hs : HasSupport torusAdj (fun y => ∃ i, Inside (R i) y) r x) : r ≤ H := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨f, hi, hf⟩ := hs
  let inc (j : Fin (H+1)) : Fin r := ⟨j.val, by have := j.isLt; omega⟩
  apply union_support_bound R proper outside
  refine ⟨fun j => f (inc j), ?_, fun j => hf (inc j)⟩
  intro j k hjk
  exact Fin.ext (congrArg (fun z : Fin r => z.val) (hi (inc j) (inc k) hjk))

/-- The number of forced torus neighbours of an exterior vertex is at most
the number of proper rectangles used to make the forced set. -/
theorem forced_count_le {d n H : Nat} (hn : 3 ≤ n) (R : Fin H → Rectangle d n)
    (proper : ∀ i, Proper (R i)) {x : Site d n} (outside : ∀ i, ¬ Inside (R i) x) :
    Witness.countOn (fun y => ∃ i, Inside (R i) y) (Backward.neighbours x) ≤ H := by
  apply supported_by_union_le R proper outside
  exact (Backward.torus_support_iff_count hn _ x).mpr (Nat.le_refl _)

end Bootstrap.Rectangles
