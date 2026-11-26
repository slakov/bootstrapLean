import Bootstrap.Box

/-! The deterministic boundary-cell reduction of Lemma 3.1. The local test
uses seeds on the cell and its exterior neighbours in the free directions.
Different tests may use the same seed. -/

namespace Bootstrap.Box

inductive AxisPart where
  | lower
  | interior
  | upper
  deriving DecidableEq

def axisPart {n : Nat} (a : Fin n) : AxisPart :=
  if a.val = 0 then .lower else if a.val+1 = n then .upper else .interior

def InCell {d n : Nat} (shape : Fin d → AxisPart) (x : Site d n) : Prop :=
  ∀ i, axisPart (x i) = shape i

def FreeAxis {d : Nat} (shape : Fin d → AxisPart) := {i : Fin d // shape i = .interior}

/-- Support of size equal to the dimension of this cell, all along free
directions. The infectable sites and the static exterior seeds are specified
by the predicate `B`. -/
def CellSupport {d n : Nat} (shape : Fin d → AxisPart) (B : Site d n → Prop)
    (x : Site d n) : Prop :=
  ∃ f : FreeAxis shape → Site d n, (∀ i j, f i = f j → i = j) ∧
    ∀ i, B (f i) ∧ ∃ j, shape j = .interior ∧
      (∀ k, k ≠ j → x k = f i k) ∧
      ((x j).val+1 = (f i j).val ∨ (f i j).val+1 = (x j).val)

def cellRound {d n : Nat} (shape : Fin d → AxisPart) (A : Site d n → Prop) :
    Nat → Site d n → Prop
  | 0, x => InCell shape x ∧ A x
  | t+1, x => cellRound shape A t x ∨ (InCell shape x ∧
      CellSupport shape (fun y => A y ∨ cellRound shape A t y) x)

private def inward {n : Nat} (hn : 4 ≤ n) (a : Fin n) : Fin n :=
  if a.val = 0 then ⟨1, by omega⟩ else ⟨n-2, by omega⟩

private theorem inward_interior {n : Nat} (hn : 4 ≤ n) (a : Fin n) :
    axisPart (inward hn a) = .interior := by
  have h₁ : n-2 ≠ 0 := by omega
  have h₂ : n-2+1 ≠ n := by omega
  have h₃ : 1+1 ≠ n := by omega
  by_cases ha : a.val = 0 <;> simp [inward, axisPart, ha, h₁, h₂, h₃]

private theorem inward_step {n : Nat} (hn : 4 ≤ n) (a : Fin n)
    (ha : axisPart a ≠ .interior) :
    a.val+1 = (inward hn a).val ∨ (inward hn a).val+1 = a.val := by
  by_cases h : a.val = 0
  · exact Or.inl (by simp [inward,h])
  · have he : a.val+1 = n := by
      apply Classical.byContradiction
      intro h'
      exact ha (by simp [axisPart,h,h'])
    exact Or.inr (by simp [inward,h] <;> omega)

private def inwardAt {d n : Nat} (hn : 4 ≤ n) (x : Site d n) (i j : Fin d) : Fin n :=
  if j = i then inward hn (x i) else x j

private theorem inward_adj {d n : Nat} (hn : 4 ≤ n) (x : Site d n) (i : Fin d)
    (hi : axisPart (x i) ≠ .interior) : boxAdj x (inwardAt hn x i) :=
  ⟨i, fun j hj => by simp [inwardAt,hj], by simpa [inwardAt] using inward_step hn (x i) hi⟩

private theorem inward_diff {d n : Nat} (hn : 4 ≤ n) (x : Site d n) (i : Fin d)
    (hi : axisPart (x i) ≠ .interior) : inwardAt hn x i i ≠ x i := by
  intro he
  have h' : inward hn (x i) = x i := by simpa [inwardAt] using he
  have hp := inward_interior hn (x i)
  rw [h'] at hp
  exact hi hp

private theorem cell_support_lift {d n : Nat} (hn : 4 ≤ n) {shape : Fin d → AxisPart}
    {x : Site d n} (hx : InCell shape x) {B : Site d n → Prop}
    (forced : ∀ i, shape i ≠ .interior → B (inwardAt hn x i))
    (hs : CellSupport shape B x) : HasSupport boxAdj B d x := by
  classical
  obtain ⟨f,hf,hsites⟩ := hs
  let support (i : Fin d) := if h : shape i = .interior then f ⟨i,h⟩ else inwardAt hn x i
  have fixedCoord (a : FreeAxis shape) (i : Fin d) (hi : shape i ≠ .interior) :
      f a i = x i := by
    obtain ⟨j,hj,hsame,_⟩ := (hsites a).2
    exact (hsame i (by intro e; subst j; exact hi hj)).symm
  have difference (i : Fin d) (hi : shape i ≠ .interior) :=
    inward_diff hn x i (fun e => hi ((hx i).symm.trans e))
  refine ⟨support, ?_, ?_⟩
  · intro i j he
    by_cases hi : shape i = .interior <;> by_cases hj : shape j = .interior
    · exact congrArg Subtype.val (hf ⟨i,hi⟩ ⟨j,hj⟩ (by simpa [support,hi,hj] using he))
    · have hv : f ⟨i,hi⟩ j = inwardAt hn x j j := by
        simpa [support,hi,hj] using congrFun he j
      exact (difference j hj (hv.symm.trans (fixedCoord _ j hj))).elim
    · have hv : inwardAt hn x i i = f ⟨j,hj⟩ i := by
        simpa [support,hi,hj] using congrFun he i
      exact (difference i hi (hv.trans (fixedCoord _ i hi))).elim
    · apply Classical.byContradiction
      intro hij
      have hv : inwardAt hn x i i = inwardAt hn x j i := by
        simpa [support,hi,hj] using congrFun he i
      exact difference i hi (hv.trans (by simp [inwardAt,hij]))
  · intro i
    by_cases hi : shape i = .interior
    · obtain ⟨j,_,hsame,hmove⟩ := (hsites ⟨i,hi⟩).2
      simpa [support,hi] using
        (show boxAdj x (f ⟨i,hi⟩) ∧ B (f ⟨i,hi⟩) from
          ⟨⟨j,hsame,hmove⟩, (hsites ⟨i,hi⟩).1⟩)
    · simpa [support,hi] using And.intro
        (inward_adj hn x i (fun e => hi ((hx i).symm.trans e))) (forced i hi)

private theorem cell_round_lift {d n : Nat} (hn : 4 ≤ n) (shape : Fin d → AxisPart)
    (A : Site d n → Prop)
    (forced : ∀ y, InCell shape y → ∀ i, shape i ≠ .interior →
      closure boxAdj d A (inwardAt hn y i)) (t : Nat) :
    ∀ x, cellRound shape A t x → closure boxAdj d A x := by
  induction t with
  | zero => exact fun x h => closure_contains_seed x h.2
  | succ t ih =>
    intro x hx
    rcases hx with hold | ⟨hcell,f,hinj,hgood⟩
    · exact ih x hold
    · apply closure_closed boxAdj d A x
      apply cell_support_lift hn hcell (forced x hcell)
      refine ⟨f,hinj,fun i => ⟨?_, (hgood i).2⟩⟩
      rcases (hgood i).1 with hseed | hround
      · exact closure_contains_seed _ hseed
      · exact ih _ hround

private def codim {d n : Nat} (x : Site d n) :=
  total d (fun i => if axisPart (x i) = .interior then 0 else 1)

private theorem fewer_fixed_axes {d n : Nat} (hn : 4 ≤ n) (x : Site d n)
    (i : Fin d) (hi : axisPart (x i) ≠ .interior) :
    codim (inwardAt hn x i) < codim x := by
  unfold codim
  refine total_lt _ _ ?_ i ?_
  · intro j
    by_cases hj : j = i
    · subst j
      simp [inwardAt,inward_interior,hi]
    · simp [inwardAt,hj]
  · simp [inwardAt,inward_interior,hi]

/-- If each boundary cell passes the local free-direction test, the entire
ordinary box fills. This is the event inclusion in Lemma 3.1. -/
theorem fills_of_cell_tests {d n : Nat} (hn : 4 ≤ n) (A : Site d n → Prop)
    (tests : ∀ shape x, InCell shape x → ∃ t, cellRound shape A t x) :
    Fills boxAdj d A := by
  have all (k : Nat) : ∀ x : Site d n, codim x = k → closure boxAdj d A x := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hk
      let shape (j : Fin d) := axisPart (x j)
      obtain ⟨t,ht⟩ := tests shape x (fun _ => rfl)
      refine cell_round_lift hn shape A ?_ t x ht
      intro y hy i hi
      have heq : codim y = codim x := by
        unfold codim
        apply congrArg (total d)
        funext j
        exact congrArg (fun part => if part = AxisPart.interior then 0 else 1) (hy j)
      have hless := fewer_fixed_axes hn y i (fun e => hi ((hy i).symm.trans e))
      exact ih _ (by omega) _ rfl
  exact fun x => all _ x rfl

/-- As in the sum of Lemma 3.1, cells of dimension zero require no test.
Their local threshold is zero, so their first round succeeds. -/
theorem fills_of_positive_cell_tests {d n : Nat} (hn : 4 ≤ n) (A : Site d n → Prop)
    (tests : ∀ shape, (∃ i : Fin d, shape i = AxisPart.interior) →
      ∀ x, InCell shape x → ∃ t, cellRound shape A t x) : Fills boxAdj d A := by
  apply fills_of_cell_tests hn A
  intro shape x hx
  by_cases h : ∃ i : Fin d, shape i = AxisPart.interior
  · exact tests shape h x hx
  · have impossible (i : FreeAxis shape) : False := h ⟨i.val, i.property⟩
    exact ⟨1, Or.inr ⟨hx, fun i => (impossible i).elim,
      fun i _ _ => (impossible i).elim, fun i => (impossible i).elim⟩⟩

end Bootstrap.Box
