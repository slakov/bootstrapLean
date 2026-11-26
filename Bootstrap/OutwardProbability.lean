import Bootstrap.SharpRead
import Bootstrap.FirstRound

/-! The probabilistic outward-witness recursion for canonical torus seeds. -/
namespace Bootstrap.OutwardProbability

open Bernoulli Witness Backward

noncomputable def outwardWeight {d n : Nat} (a b h g i : Nat) (F : Site d n → Prop)
    (root x : Site d n) : Nat :=
  weight a b (sites n d).length (fun s => outward neighbours
    (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d h g (2*h) i x)

open Classical in
private noncomputable def childMask {d n : Nat} (i : Nat) (root x : Site d n) :
    Fin (neighbours x).length → Bits (sites n d).length :=
  fun c j => decide (distance root (neighbours x)[c] = distance root x+1 ∧
    reads neighbours (distance root) i (neighbours x)[c] (sites n d)[j])

open Classical in
private noncomputable def childTests {d n : Nat} (h g i : Nat) (F : Site d n → Prop)
    (root x : Site d n) : Fin (neighbours x).length → Bits (sites n d).length → Bool :=
  fun c s => decide (distance root (neighbours x)[c] = distance root x+1 ∧
    outward neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) (distance root) d h g (2*h) i (neighbours x)[c])

private theorem child_dep {d n : Nat} (h g i : Nat) (F : Site d n → Prop)
    (root x : Site d n) (c : Fin (neighbours x).length) :
    UsesOnly (childMask i root x c) (childTests h g i F root x c) := by
  classical
  intro s t agree
  let y := (neighbours x)[c]
  by_cases hc : distance root y=distance root x+1
  · have he := outward_depends_on_reads (N:=neighbours) (level:=distance root)
      (I:=fun z=>seedsOn (sites n d) s z ∨ F z) (J:=fun z=>seedsOn (sites n d) t z ∨ F z)
      (d:=d) (h:=h) (g:=g) (b:=2*h) i y (by
        intro z hz
        have hx := agree (siteIndex z) (by
          apply decide_eq_true
          refine ⟨hc, ?_⟩
          exact (siteIndex_spec z).symm ▸ hz)
        simp only [seedsOn_iff_siteIndex,hx])
    simp only [childTests, show (neighbours x)[c]=y by rfl, hc, he]
  · simp [childTests, show (neighbours x)[c]=y by rfl, hc]

private theorem child_read {d n : Nat} (hn : 3≤n) (i : Nat) (root x : Site d n)
    (j : Fin (sites n d).length) : ones (neighbours x).length (fun c=>childMask i root x c j) ≤ 2*(i+2) := by
  classical
  let P := fun y=>distance root y=distance root x+1 ∧ reads neighbours (distance root) i y (sites n d)[j]
  have he := ones_on_list (fun y=>decide (P y)) (neighbours x)
  change ones _ (fun c=>decide (P (neighbours x)[c])) ≤ _
  rw [he]
  simpa only [decide_eq_true_eq,P] using torus_read_multiplicity hn root x (sites n d)[j] i

private theorem succeeds_iff {d n : Nat} (h g i : Nat) (F : Site d n → Prop)
    (root x : Site d n) (s : Bits (sites n d).length) :
    g-2*h≤successes (childTests h g i F root x) s ↔
    outward neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) (distance root) d h g (2*h) (i+1) x := by
  classical
  let Q := fun y=>distance root y=distance root x+1 ∧
    outward neighbours (fun z=>seedsOn (sites n d) s z ∨ F z) (distance root) d h g (2*h) i y
  have he := ones_on_list (fun y=>decide (Q y)) (neighbours x)
  change g-2*h≤ones _ (fun c=>decide (Q (neighbours x)[c])) ↔ g-2*h≤countOn Q (neighbours x)
  rw [he]
  simp only [decide_eq_true_eq]

/-- Each induction step of Lemma 2.1. If every outward child test has
probability at most `B/W`, the parent probability is bounded by
`(16·2d·B/(uW))^(u/(2(i+2)))`, with `u=g-2h` and `W=(a+b)^(n^d)`. -/
theorem outward_step_bound {d n : Nat} (hn : 3≤n) (a b h g i B : Nat)
    (hab : 0<a+b) (hu : 2*h<g) (F : Site d n → Prop) (root x : Site d n)
    (children : ∀ y, y ∈ neighbours x → distance root y=distance root x+1 →
      outwardWeight a b h g i F root y ≤ B) :
    (outwardWeight a b h g (i+1) F root x)^(2*(i+2)) * ((g-2*h)*(a+b)^(n^d))^(g-2*h) ≤
      ((a+b)^(n^d))^(2*(i+2))*(16*((2*d)*B))^(g-2*h) := by
  classical
  have hm (c : Fin (neighbours x).length) :
      weight a b (sites n d).length (fun s=>childTests h g i F root x c s=true) ≤ B := by
    let y := (neighbours x)[c]
    by_cases hy : distance root y=distance root x+1
    · exact Nat.le_trans (weight_mono (fun s h' => (of_decide_eq_true h').2))
        (children y (List.getElem_mem _) hy)
    · have he : (fun s=>childTests h g i F root x c s=true) = (fun _=>False) := by
        funext s
        simp [childTests, show (neighbours x)[c]=y by rfl, hy]
      rw [he,weight_empty]
      exact Nat.zero_le _
  have htail := read_k_upper_uniform a b (sites n d).length (neighbours x).length (2*(i+2))
    (g-2*h) B hab (by omega) (by omega) (childMask i root x) (childTests h g i F root x)
    (child_dep h g i F root x) (child_read hn i root x) hm
  have he : weight a b (sites n d).length (fun s=>g-2*h≤successes (childTests h g i F root x) s) =
      outwardWeight a b h g (i+1) F root x := weight_congr (succeeds_iff h g i F root x)
  rw [he,sites_length,neighbours_length] at htail
  exact htail

/-- Sharp Euler form of the outward step. The factor multiplying 2d is
(1+1/(2d))^(2d), which is smaller than Euler's number. -/
theorem outward_step_euler {d n : Nat} (hn : 3≤n) (a b h g i B : Nat)
    (hab : 0<a+b) (hu : 2*h<g) (F : Site d n → Prop) (root x : Site d n)
    (children : ∀ y, y ∈ neighbours x → distance root y=distance root x+1 →
      outwardWeight a b h g i F root y ≤ B) :
    (outwardWeight a b h g (i+1) F root x)^(2*(i+2)) * ((g-2*h)*(a+b)^(n^d)*(2*d)^(2*d))^(g-2*h) ≤
      ((a+b)^(n^d))^(2*(i+2))*(((2*d)*B)*(2*d+1)^(2*d))^(g-2*h) := by
  classical
  have hm (c : Fin (neighbours x).length) :
      weight a b (sites n d).length (fun s=>childTests h g i F root x c s=true) ≤ B := by
    let y := (neighbours x)[c]
    by_cases hy : distance root y=distance root x+1
    · exact Nat.le_trans (weight_mono (fun s h' => (of_decide_eq_true h').2))
        (children y (List.getElem_mem _) hy)
    · have he : (fun s=>childTests h g i F root x c s=true) = (fun _=>False) := by
        funext s
        simp [childTests, show (neighbours x)[c]=y by rfl, hy]
      rw [he,weight_empty]
      exact Nat.zero_le _
  have htail := read_k_upper_euler a b (sites n d).length (neighbours x).length (2*(i+2))
    (g-2*h) B hab (by omega) (by omega) (childMask i root x) (childTests h g i F root x)
    (child_dep h g i F root x) (child_read hn i root x) hm
  have he : weight a b (sites n d).length (fun s=>g-2*h≤successes (childTests h g i F root x) s) =
      outwardWeight a b h g (i+1) F root x := weight_congr (succeeds_iff h g i F root x)
  dsimp only at htail
  rw [he,sites_length,neighbours_length] at htail
  exact htail

private theorem removed_count {V : Type} {xs ys : List V} (sub : ys.Sublist xs) (P : V → Prop) :
    countOn P xs+ys.length ≤ countOn P ys+xs.length := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a h ih => by_cases ha : P a <;> simp [countOn,ha] <;> omega
  | cons₂ a h ih => by_cases ha : P a <;> simp [countOn,ha] <;> omega

private theorem unforced_count {V : Type} (xs : List V) (F : V → Prop) [∀ x, Decidable (F x)] :
    (xs.filter (fun y=>decide (¬ F y))).length + countOn F xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : F x <;> simp [countOn,hx] at * <;> omega

/-- Initial leaf bound from Lemma 2.1, including the independent healthy
root factor. Only `2d-H` selected unforced neighbours need to be sampled. -/
theorem outward_leaf_bound {d n : Nat} (hn : 3≤n) (a b h g H : Nat) (hH : H≤2*d)
    (F : Site d n → Prop) (forced : ∀ z, ¬F z → countOn F (neighbours z) ≤ H)
    (root x : Site d n) :
    outwardWeight a b h g 0 F root x ≤
      b * binomialTailWeight a b (2*d-H) (d-h*g-2*h-H) *
        (a+b)^(n^d-(2*d-H+1)) := by
  classical
  by_cases fx : F x
  · have empty : (fun s=>outward neighbours (fun y=>seedsOn (sites n d) s y ∨ F y)
          (distance root) d h g (2*h) 0 x) = (fun _=>False) := by
      funext s
      simp [outward,fx]
    unfold outwardWeight
    rw [empty,weight_empty]
    exact Nat.zero_le _
  let all := neighbours x
  let live := all.filter (fun y=>decide (¬ F y))
  let m := 2*d-H
  let chosen := live.take m
  have allLen : all.length=2*d := neighbours_length x
  have lengths := unforced_count all F
  change live.length+countOn F all = all.length at lengths
  have nforced := forced x fx
  have enough : m≤live.length := by dsimp only [m]; change countOn F all ≤ H at nforced; omega
  have nChosen : chosen.length=m := by simp [chosen, Nat.min_eq_left enough]
  have inLive : chosen.Sublist live := List.take_sublist _ _
  have sub : chosen.Sublist all := inLive.trans List.filter_sublist
  have nodup := sub.nodup (neighbours_nodup hn x)
  have self : x ∉ chosen := fun hh=>torusAdj_irrefl x ((mem_neighbours hn x x).mp (sub.subset hh))
  let adj := fun (_ y : Site d n)=>y ∈ chosen
  let r := d-h*g-2*h-H
  have lower : outwardWeight a b h g 0 F root x ≤ firstRoundWeight adj r x a b := by
    apply weight_mono
    intro s hs
    let A := seedsOn (sites n d) s
    let P := fun y=>distance root y=distance root x+1 ∧ (A y ∨ F y)
    change ¬ (A x ∨ F x) ∧ d-h*g-2*h ≤ countOn P all at hs
    have hrel : countOn P chosen ≤ countOn A chosen := countOn_mono_mem chosen (fun y hy hp => by
      have keep := List.mem_filter.mp (inLive.subset hy)
      exact hp.2.resolve_right (of_decide_eq_true keep.2))
    have rcount : r ≤ countOn A chosen := by
      have htrim := removed_count sub P
      dsimp only [r]
      change chosen.length=2*d-H at nChosen
      omega
    have support := (hasSupport_iff_countOn (x:=x) (N:=fun _=>chosen) nodup).2 rcount
    exact ⟨Or.inr support,fun hx=>hs.1 (Or.inl hx)⟩
  have exactWeight := firstRoundWeight_eq adj r x chosen (fun _=>Iff.rfl) nodup self a b
  rw [exactWeight,nChosen,sites_length] at lower
  exact lower

/-- The canonical weighted outward-witness lemma, in integer form. An
envelope `B i` is an upper bound on the numerator of a depth-`i` event.
The leaf and iteration estimates provide a finite arithmetic certificate
for the probability bound at every depth up to `h`. -/
theorem witness_probability {d n : Nat} (hn : 3≤n) (a b h g H : Nat)
    (hab : 0<a+b) (hu : 2*h<g) (hH : H≤2*d)
    (F : Site d n → Prop) (forced : ∀ z, ¬F z → countOn F (neighbours z) ≤ H)
    (B : Nat → Nat)
    (leaf : b*binomialTailWeight a b (2*d-H) (d-h*g-2*h-H)*(a+b)^(n^d-(2*d-H+1)) ≤ B 0)
    (recurrence : ∀ i, i<h → (a+b)^(n^d) ≤ B (i+1) ∨
      ((a+b)^(n^d))^(2*(i+2))*(16*((2*d)*B i))^(g-2*h) ≤
        (B (i+1))^(2*(i+2))*((g-2*h)*(a+b)^(n^d))^(g-2*h)) :
    ∀ i, i≤h → ∀ x : Site d n, weight a b (sites n d).length
        (fun s => marks neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) d h g i x) ≤ B i := by
  have hbound (i : Nat) (hi : i≤h) (root x : Site d n) : outwardWeight a b h g i F root x ≤ B i := by
    induction i generalizing x with
    | zero => exact Nat.le_trans (outward_leaf_bound hn a b h g H hH F forced root x) leaf
    | succ i ih =>
      rcases recurrence i (by omega) with cap | step
      · apply Nat.le_trans _ cap
        unfold outwardWeight
        simpa only [sites_length] using weight_le_total a b (sites n d).length _
      · have p := outward_step_bound hn a b h g i (B i) hab hu F root x (fun y _ _=>ih (by omega) y)
        have pp := Nat.le_trans p step
        have pos : 0<((g-2*h)*(a+b)^(n^d))^(g-2*h) := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos hab))
        exact (Nat.pow_le_pow_iff_left (by omega : 2*(i+2) ≠ 0)).mp
          ((Nat.mul_le_mul_right_iff pos).mp pp)
  intro i hi x
  exact Nat.le_trans (weight_mono (fun _ hmark=>torus_outward hn x _ i hi hmark)) (hbound i hi x x)

/-- Lemma 2.1 with the sharp finite Euler factor, for every depth and
every deterministic forced set. The integer envelopes are in units of
the true total product weight. -/
theorem witness_probability_euler {d n : Nat} (hn : 3≤n) (a b h g H : Nat)
    (hab : 0<a+b) (hu : 2*h<g) (hH : H≤2*d)
    (F : Site d n → Prop) (forced : ∀ z, ¬F z → countOn F (neighbours z) ≤ H)
    (B : Nat → Nat)
    (leaf : b*binomialTailWeight a b (2*d-H) (d-h*g-2*h-H)*(a+b)^(n^d-(2*d-H+1)) ≤ B 0)
    (recurrence : ∀ i, i<h → (a+b)^(n^d) ≤ B (i+1) ∨
      ((a+b)^(n^d))^(2*(i+2))*(((2*d)*B i)*(2*d+1)^(2*d))^(g-2*h) ≤
        (B (i+1))^(2*(i+2))*((g-2*h)*(a+b)^(n^d)*(2*d)^(2*d))^(g-2*h)) :
    ∀ i, i≤h → ∀ x : Site d n, weight a b (sites n d).length
        (fun s => marks neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) d h g i x) ≤ B i := by
  have hbound (i : Nat) (hi : i≤h) (root x : Site d n) : outwardWeight a b h g i F root x ≤ B i := by
    induction i generalizing x with
    | zero => exact Nat.le_trans (outward_leaf_bound hn a b h g H hH F forced root x) leaf
    | succ i ih =>
      rcases recurrence i (by omega) with cap | step
      · apply Nat.le_trans _ cap
        unfold outwardWeight
        simpa only [sites_length] using weight_le_total a b (sites n d).length _
      · have p := outward_step_euler hn a b h g i (B i) hab hu F root x (fun y _ _=>ih (by omega) y)
        have pp := Nat.le_trans p step
        have pos : 0<((g-2*h)*(a+b)^(n^d)*(2*d)^(2*d))^(g-2*h) := by
          have bp : 0<(2*d)^(2*d) := by
            by_cases z : 2*d=0
            · rw [z]; decide
            · exact Nat.pow_pos (by omega)
          exact Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos hab)) bp)
        exact (Nat.pow_le_pow_iff_left (by omega : 2*(i+2) ≠ 0)).mp
          ((Nat.mul_le_mul_right_iff pos).mp pp)
  intro i hi x
  exact Nat.le_trans (weight_mono (fun _ hmark=>torus_outward hn x _ i hi hmark)) (hbound i hi x x)

end Bootstrap.OutwardProbability
