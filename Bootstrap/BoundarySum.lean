import Bootstrap.CellProbability

/-! The grouped boundary-cell union bound of Lemma 3.1, with Pascal's
binomial coefficient and no independence between cells. -/

namespace Bootstrap.Faces

open Bernoulli Box

abbrev Shape (d : Nat) := Fin d → AxisPart

private def extend {d : Nat} (a : AxisPart) (s : Shape d) : Shape (d+1) := Fin.cases a s

private def shapes : (d : Nat) → List (Shape d)
  | 0 => [fun i => Fin.elim0 i]
  | d+1 => (shapes d).map (extend .lower) ++ (shapes d).map (extend .upper) ++
      (shapes d).map (extend .interior)

private theorem all_shapes {d : Nat} (s : Shape d) : s ∈ shapes d := by
  induction d with
  | zero =>
    have h : s = (fun i : Fin 0 => (Fin.elim0 i : AxisPart)) := by funext i; exact Fin.elim0 i
    simp [shapes,h]
  | succ d ih =>
    let t (i : Fin d) := s i.succ
    have h : extend (s 0) t = s := by funext i; exact Fin.cases rfl (fun _ => rfl) i
    have hm := List.mem_map.mpr ⟨t,ih t,h⟩
    cases he : s 0 <;> simp only [shapes,List.mem_append] <;> rw [he] at hm
    · exact Or.inl (Or.inl hm)
    · exact Or.inr hm
    · exact Or.inl (Or.inr hm)

@[simp] private theorem dim_extend {d : Nat} (a : AxisPart) (s : Shape d) :
    dimension (extend a s) = dimension s + (if a = .interior then 1 else 0) := by
  simp only [dimension,← List.countP_eq_length_filter,List.finRange_succ,List.countP_cons,
    List.countP_map, Function.comp_def]
  simp [extend]

/-- Binomial coefficients given by Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | d+1, j+1 => choose d (j+1) + choose d j

theorem choose_large (d j : Nat) (h : d < j) : choose d j = 0 := by
  induction d generalizing j with
  | zero => cases j <;> simp_all [choose]
  | succ d ih => cases j with
    | zero => omega
    | succ j => simp only [choose, ih (j+1) (by omega), ih j (by omega), Nat.zero_add]

private def cellCount (d j : Nat) := (shapes d).countP fun s => decide (dimension s = j)

theorem shape_count (d j : Nat) : cellCount d j = choose d j * 2^(d-j) := by
  induction d generalizing j with
  | zero => cases j <;> simp [cellCount,shapes,choose,dimension,List.finRange]
  | succ d ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [cellCount,shapes,List.countP_append,List.countP_map,Function.comp_def,
        dim_extend,reduceCtorEq,if_false,if_true,Nat.add_zero,Nat.add_one_ne_zero,
        decide_false,List.countP_false,Nat.sub_zero] at h ⊢
      rw [h, Nat.pow_succ]
      cases d <;> simp [choose, Nat.mul_two]
    | succ j =>
      have hj := ih j
      have hk := ih (j+1)
      simp only [cellCount] at hj hk
      simp only [cellCount,shapes,List.countP_append,List.countP_map,Function.comp_def,
        dim_extend,reduceCtorEq,if_false,if_true,Nat.add_zero,Nat.add_right_cancel_iff,
        Nat.add_sub_add_right,choose]
      rw [hj,hk,Nat.add_mul]
      by_cases hp : j < d
      · have he : d-j = (d-(j+1))+1 := by omega
        simp only [he,Nat.pow_succ,← Nat.mul_assoc]
        omega
      · simp only [choose_large d (j+1) (by omega),Nat.zero_mul,Nat.zero_add]

private theorem weight_union_list {V : Type} (xs : List V) (a b k u : Nat)
    (E : V → Bits k → Prop) (h : ∀ v, v ∈ xs → weight a b k (E v) ≤ u) :
    weight a b k (fun s => ∃ v, v ∈ xs ∧ E v s) ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    have hw := weight_union_le a b k (E x) (fun s => ∃ v, v ∈ xs ∧ E v s)
    have himp := weight_mono (a := a) (b := b) (k := k)
      (E := fun s => ∃ v, v ∈ x::xs ∧ E v s) (F := fun s => E x s ∨ ∃ v, v ∈ xs ∧ E v s) (by
        rintro s ⟨v,hv,he⟩
        rcases List.mem_cons.mp hv with e | hm
        · exact Or.inl (e ▸ he)
        · exact Or.inr ⟨v,hm,he⟩)
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- Sum of a function on `1, …, d`. -/
def positiveSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => positiveSum f j + f (j+1)

private theorem weight_union_sizes (a b k d : Nat) (E : Nat → Bits k → Prop) (U : Nat → Nat)
    (bounds : ∀ j, 0 < j → j ≤ d → weight a b k (E j) ≤ U j) :
    weight a b k (fun s => ∃ j, 0 < j ∧ j ≤ d ∧ E j s) ≤ positiveSum U d := by
  induction d with
  | zero =>
    have h : (fun s : Bits k => ∃ j, 0 < j ∧ j ≤ 0 ∧ E j s) = fun _ => False := by
      funext s; apply propext; constructor
      · rintro ⟨j,hj,he,_⟩; omega
      · exact False.elim
    rw [h,weight_empty]; exact Nat.le_refl _
  | succ d ih =>
    let old (s : Bits k) := ∃ j, 0 < j ∧ j ≤ d ∧ E j s
    have h₁ : weight a b k old ≤ positiveSum U d := ih (fun j hj he => bounds j hj (by omega))
    have h₂ := bounds (d+1) (by omega) (by omega)
    have hw := weight_union_le a b k old (E (d+1))
    have hm := weight_mono (a := a) (b := b)
      (E := fun s => ∃ j, 0 < j ∧ j ≤ d+1 ∧ E j s) (F := fun s => old s ∨ E (d+1) s) (by
        rintro s ⟨j,hj,he,hE⟩
        by_cases h : j = d+1
        · exact Or.inr (h ▸ hE)
        · exact Or.inl ⟨j,hj,by omega,hE⟩)
    change _ ≤ positiveSum U d + U (d+1)
    omega

/-- Lemma 3.1 in a common denominator. `U j` bounds the failure weight of
any dimension-`j` cell in the canonical seed space. The coefficient counts
the choices of free axes and endpoints on fixed axes. -/
theorem boundary_sum_with (d n a b : Nat) (hn : 4 ≤ n) (U : Nat → Nat)
    (E : Bits (sites n d).length → Prop)
    (perCell : ∀ s : Shape d, 0 < dimension s →
      weight a b (sites n d).length (fun bits => E bits ∧ cellFailure s bits) ≤ U (dimension s)) :
    weight a b (sites n d).length (fun s => E s ∧ ¬fillEvent boxAdj s) ≤
      positiveSum (fun j => choose d j * 2^(d-j) * U j) d := by
  classical
  let L (j : Nat) := (shapes d).filter fun s => decide (dimension s = j)
  let bad (j : Nat) (s : Bits (sites n d).length) := ∃ sh, sh ∈ L j ∧ E s ∧ cellFailure sh s
  have bounds (j : Nat) (hj : 0 < j) (_he : j ≤ d) :
      weight a b _ (bad j) ≤ choose d j * 2^(d-j)*U j := by
    have uw := weight_union_list (L j) a b (sites n d).length (U j) (fun sh bits => E bits ∧ cellFailure sh bits) (by
      intro sh hs
      have hs' : dimension sh = j := of_decide_eq_true (List.mem_filter.mp hs).2
      simpa only [hs'] using perCell sh (by omega))
    have hl : (L j).length = choose d j * 2^(d-j) := by
      dsimp only [L]
      rw [← List.countP_eq_length_filter]
      exact shape_count d j
    simpa only [bad,hl] using uw
  apply Nat.le_trans _ (weight_union_sizes a b _ d bad _ bounds)
  apply weight_mono
  rintro s ⟨inE,hf⟩
  apply Classical.byContradiction
  intro hnone
  apply hf
  apply fills_of_positive_cell_tests hn
  intro sh hfree
  apply Classical.byContradiction
  intro hfail
  have hpos : 0 < dimension sh := by
    obtain ⟨i,hi⟩ := hfree
    have hi' : i ∈ (List.finRange d).filter (fun z => decide (sh z = .interior)) := by
      simp [hi, List.finRange, List.mem_ofFn]
    exact List.length_pos_of_mem hi'
  have hdim : dimension sh ≤ d := by
    simpa only [dimension,List.length_finRange] using
      List.length_filter_le (fun i => decide (sh i = .interior)) (List.finRange d)
  exact hnone ⟨dimension sh,hpos,hdim,sh,List.mem_filter.mpr ⟨all_shapes sh,by simp⟩,inE,hfail⟩

theorem boundary_sum (d n a b : Nat) (hn : 4 ≤ n) (U : Nat → Nat)
    (perCell : ∀ s : Shape d, 0 < dimension s →
      weight a b (sites n d).length (cellFailure s) ≤ U (dimension s)) :
    weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s) ≤
      positiveSum (fun j => choose d j * 2^(d-j) * U j) d := by
  simpa only [true_and] using boundary_sum_with d n a b hn U (fun _ => True)
    (fun sh h => by simpa only [true_and] using perCell sh h)

/-- The boundary-face inequality for the canonical box seed measure,
with the actual failure probability of each lower-dimensional model in
the sum. All terms use the ordinary box denominator `(a+b)^(n^d)`.
The tested cubes have side `n-2`; this gives Lemma 3.1 by majorizing each
cube failure probability by the supremum over the allowed rectangles. -/
theorem boundary_model_sum (d n a b : Nat) (hn : 4 ≤ n) :
    weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s) ≤
      positiveSum (fun j => choose d j * 2^(d-j) *
        (modelWeight a b (fun bits : Node j n 0 → Bool => ¬ succeeds CellProbability.inner bits) *
          (a+b)^(n^d-inputCount j n 0))) d := by
  apply boundary_sum d n a b hn
  intro sh _
  exact Nat.le_of_eq (CellProbability.cell_failure_law hn sh a b)

end Bootstrap.Faces
