import Bootstrap.Dynamics

/-!
# Healthy sets in the ordinary box

Coordinates are zero-based. In a box of dimension `d + 1` we use the
last coordinate as the free axis of a corner edge-line.
-/

namespace Bootstrap.Box

/-- A corner specifies an endpoint in each of its coordinates. -/
def IsCorner {d n : Nat} (corner : Site d n) : Prop :=
  ∀ j, (corner j).val = 0 ∨ (corner j).val + 1 = n

/-- Let the last coordinate vary and hold the first `d` coordinates fixed. -/
def OnLine {d n : Nat} (corner : Site d n) (x : Site (d+1) n) : Prop :=
  ∀ j : Fin d, x j.castSucc = corner j

theorem no_injection_succ (d : Nat) :
    ∀ f : Fin (d+1) → Fin d, (∀ i j, f i = f j → i = j) → False := by
  induction d with
  | zero => intro f; exact Fin.elim0 (f 0)
  | succ d ih =>
    intro f hf
    let last : Fin (d+2) := Fin.last (d+1)
    have distinct (i : Fin (d+1)) : (f i.castSucc).val ≠ (f last).val := by
      intro h
      have hi := congrArg Fin.val (hf i.castSucc last (Fin.ext h))
      change i.val = d + 1 at hi
      have hb := i.isLt
      omega
    let squash (a : Nat) := if a = d then (f last).val else a
    have shrink (i : Fin (d+1)) : squash (f i.castSucc).val < d := by
      have hn := (f i.castSucc).isLt
      have hl := (f last).isLt
      have hd := distinct i
      dsimp [squash]
      split <;> omega
    let g (i : Fin (d+1)) : Fin d := ⟨_, shrink i⟩
    apply ih g
    intro i j hij
    have he := congrArg Fin.val hij
    change squash (f i.castSucc).val = squash (f j.castSucc).val at he
    have hdi := distinct i
    have hdj := distinct j
    have he' : (f i.castSucc).val = (f j.castSucc).val := by
      by_cases hi : (f i.castSucc).val = d <;>
        by_cases hj : (f j.castSucc).val = d <;>
        simp [squash, hi, hj] at he <;> omega
    have hij' := congrArg Fin.val (hf i.castSucc j.castSucc (Fin.ext he'))
    exact Fin.ext hij'

private def Along {d n : Nat} (x y : Site d n) (i : Fin d) : Prop :=
  (∀ j, j ≠ i → x j = y j) ∧
    ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)

/-- A neighbour outside the line must move in one of its fixed coordinates. -/
private theorem off_line_axis {d n : Nat} {c : Site d n}
    {x y : Site (d+1) n} (hx : OnLine c x) (hy : ¬ OnLine c y)
    (hxy : boxAdj x y) : ∃ i : Fin d, Along x y i.castSucc := by
  obtain ⟨a, hother, hmove⟩ := hxy
  by_cases ha : a.val < d
  · exact ⟨⟨a.val, ha⟩, hother, hmove⟩
  · exfalso
    apply hy
    intro j
    have hdiff : j.castSucc ≠ a := by
      intro e
      have hv := congrArg Fin.val e
      change j.val = a.val at hv
      have hb := j.isLt
      omega
    exact (hother j.castSucc hdiff).symm.trans (hx j)

/-- In a fixed coordinate the corner has at most one inward neighbour. -/
private theorem unique_off_line_step {d n : Nat} {c : Site d n}
    {x y z : Site (d+1) n} (hc : IsCorner c) (hx : OnLine c x)
    {i : Fin d} (hy : Along x y i.castSucc) (hz : Along x z i.castSucc) :
    y = z := by
  funext j
  by_cases hj : j = i.castSucc
  · subst j
    apply Fin.ext
    have hcorner := hc i
    have heq := congrArg Fin.val (hx i)
    have hy' := hy.2
    have hz' := hz.2
    have hyb := (y i.castSucc).isLt
    have hzb := (z i.castSucc).isLt
    omega
  · exact (hy.1 j hj).symm.trans (hz.1 j hj)

/-- The complement of any corner edge-line is closed at threshold `d+1`. -/
theorem off_line_closed {d n : Nat} {c : Site d n} (hc : IsCorner c) :
    Closed boxAdj (d+1) (fun x => ¬ OnLine c x) := by
  classical
  intro x hs hx
  obtain ⟨f, hinj, hf⟩ := hs
  have axis (i : Fin (d+1)) := off_line_axis hx (hf i).2 (hf i).1
  let a (i : Fin (d+1)) := Classical.choose (axis i)
  have ha (i : Fin (d+1)) : Along x (f i) (a i).castSucc :=
    Classical.choose_spec (axis i)
  apply no_injection_succ d a
  intro i j hij
  apply hinj
  apply unique_off_line_step hc hx (ha i)
  simpa only [hij] using ha j

/-- Section 3, equation (empty-lines). An initially empty corner line stays
empty in every round and therefore in the final configuration. -/
theorem empty_line_stays_healthy {d n : Nat} {c : Site d n} (hc : IsCorner c)
    {A : Site (d+1) n → Prop} (hempty : ∀ x, OnLine c x → ¬ A x) :
    ∀ x, OnLine c x → ¬ closure boxAdj (d+1) A x := by
  intro x hx hinfected
  exact closure_least (fun y hy hline => hempty y hline hy)
    (off_line_closed hc) x hinfected hx

/-- A filling configuration meets each corner edge-line in a seed. -/
theorem filling_hits_corner_lines {d n : Nat} (hn : 0 < n) {c : Site d n}
    (hc : IsCorner c) {A : Site (d+1) n → Prop} (hfill : Fills boxAdj (d+1) A) :
    ∃ x, OnLine c x ∧ A x := by
  classical
  apply Classical.byContradiction
  intro hnone
  let x (i : Fin (d+1)) : Fin n :=
    if h : i.val < d then c ⟨i.val,h⟩ else ⟨0,hn⟩
  have hx : OnLine c x := by
    intro j
    change (if h : j.val < d then c ⟨j.val,h⟩ else ⟨0,hn⟩) = c j
    rw [dif_pos j.isLt]
  exact empty_line_stays_healthy hc
    (fun y hy ha => hnone ⟨y,hy,ha⟩) x hx (hfill x)

/-- Different parallel corner lines are disjoint. -/
theorem parallel_lines_disjoint {d n : Nat} {c c' : Site d n} (hne : c ≠ c')
    {x : Site (d+1) n} (hx : OnLine c x) (hx' : OnLine c' x) : False := by
  apply hne
  funext j
  exact (hx j).symm.trans (hx' j)

def total : (d : Nat) → (Fin d → Nat) → Nat
  | 0, _ => 0
  | d+1, v => total d (fun i => v i.castSucc) + v (Fin.last d)

private theorem total_le {d b : Nat} (v : Fin d → Nat) (h : ∀ j, v j ≤ b) :
    total d v ≤ d*b := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    have hp := ih (fun i => v i.castSucc) (fun i => h i.castSucc)
    have hl := h (Fin.last d)
    simp only [total, Nat.succ_mul]
    omega

private theorem total_mono {d : Nat} (u v : Fin d → Nat) (h : ∀ j, u j ≤ v j) :
    total d u ≤ total d v := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.add_le_add (ih _ _ (fun i => h i.castSucc)) (h _)

theorem total_lt {d : Nat} (u v : Fin d → Nat) (h : ∀ j, u j ≤ v j)
    (j : Fin d) (hj : u j < v j) : total d u < total d v := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    have hm := total_mono (fun i : Fin d => u i.castSucc)
      (fun i : Fin d => v i.castSucc) (fun i => h i.castSucc)
    have hl := h (Fin.last d)
    by_cases ha : j.val < d
    · let i : Fin d := ⟨j.val, ha⟩
      have he : i.castSucc = j := Fin.ext rfl
      have hlt := ih (fun a => u a.castSucc) (fun a => v a.castSucc)
        (fun a => h a.castSucc) i (by simpa [he] using hj)
      change total d _ + _ < total d _ + _
      omega
    · have hb := j.isLt
      have he : j = Fin.last d := Fin.ext (by change j.val = d; omega)
      subst j
      change total d _ + _ < total d _ + _
      omega

theorem exists_max_on {V : Type} {C : V → Prop} (score : V → Nat)
    (hne : ∃ x, C x) (b : Nat) (hbound : ∀ x, C x → score x ≤ b) :
    ∃ x, C x ∧ ∀ y, C y → score y ≤ score x := by
  induction b with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy => Nat.le_trans (hbound y hy) (Nat.zero_le _)⟩
  | succ b ih =>
    by_cases h : ∃ x, C x ∧ score x = b+1
    · obtain ⟨x, hx, he⟩ := h
      exact ⟨x, hx, fun y hy => by rw [he]; exact hbound y hy⟩
    · apply ih
      intro y hy
      have hle := hbound y hy
      have hne' : score y ≠ b+1 := fun e => h ⟨y, hy, e⟩
      omega

/-- Every nonempty final healthy component in an ordinary box meets both
opposite faces in some coordinate (Section 3, before the short path test).
The hypothesis `hboundary` expresses the component property used by the
argument and also permits unions of components. -/
theorem healthy_crosses_box {d n : Nat} {A C : Site d n → Prop}
    (hnonempty : ∃ x, C x) (hhealthy : ∀ x, C x → ¬ closure boxAdj d A x)
    (hboundary : ∀ x y, C x → boxAdj x y → ¬ C y → closure boxAdj d A y) :
    ∃ j : Fin d, (∃ x, C x ∧ (x j).val = 0) ∧
                  (∃ y, C y ∧ (y j).val + 1 = n) := by
  classical
  apply Classical.byContradiction
  intro hmiss
  let low (j : Fin d) : Prop := ∃ y, C y ∧ (y j).val = 0
  let weight (z : Site d n) (j : Fin d) :=
    if low j then (z j).val else n - (z j).val
  obtain ⟨x, hx, hmax⟩ := exists_max_on (fun z => total d (weight z))
    hnonempty (d*n) (by
      intro z _
      apply total_le
      intro j
      have hj := (z j).isLt
      dsimp [weight]
      split <;> omega)
  have below (i : Fin d) (h : low i) : (x i).val + 1 < n := by
    have hne : (x i).val + 1 ≠ n := fun e => hmiss ⟨i, h, x, hx, e⟩
    have hi := (x i).isLt
    omega
  have above (i : Fin d) (h : ¬ low i) : 0 < (x i).val := by
    have hne : (x i).val ≠ 0 := fun e => h ⟨x, hx, e⟩
    omega
  let nextCoord (i : Fin d) : Fin n :=
    if h : low i then ⟨(x i).val+1, below i h⟩
    else ⟨(x i).val-1, by have hi := (x i).isLt; omega⟩
  let move (i : Fin d) (j : Fin d) : Fin n := if j = i then nextCoord i else x j
  have move_axis (i : Fin d) :
      ((x i).val + 1 = (nextCoord i).val ∨ (nextCoord i).val + 1 = (x i).val) := by
    by_cases h : low i
    · exact Or.inl (by simp [nextCoord, h])
    · have hi := above i h
      exact Or.inr (by simp [nextCoord, h] <;> omega)
  have adjacent (i : Fin d) : boxAdj x (move i) := by
    refine ⟨i, fun j hj => ?_, ?_⟩
    · simp [move, hj]
    · simpa [move] using move_axis i
  have strict (i : Fin d) : weight x i < weight (move i) i := by
    by_cases h : low i
    · simp [weight, nextCoord, move, h]
    · have hi := above i h
      have hb := (x i).isLt
      simp [weight, nextCoord, move, h] <;> omega
  have larger (i : Fin d) : total d (weight x) < total d (weight (move i)) := by
    refine total_lt _ _ ?_ i (strict i)
    intro j
    by_cases hj : j = i
    · subst j
      exact Nat.le_of_lt (strict i)
    · simp [weight, move, hj]
  have outside (i : Fin d) : ¬ C (move i) := by
    intro hy
    have hle := hmax (move i) hy
    exact Nat.not_le_of_lt (larger i) hle
  have injective (i j : Fin d) (he : move i = move j) : i = j := by
    apply Classical.byContradiction
    intro hij
    have heq : nextCoord i = x i := by simpa [move, hij] using congrFun he i
    have same := congrArg Fin.val heq
    have hs := move_axis i
    omega
  exact hhealthy x hx (closure_closed boxAdj d A x
    ⟨move, injective, fun i => ⟨adjacent i, hboundary x (move i) hx (adjacent i) (outside i)⟩⟩)

/-- Every nonempty final healthy component on the torus projects onto
a full cycle in some coordinate (Section 3, after the short path test).
The statement also holds for any union of healthy components. -/
theorem healthy_projects_onto_cycle {d n : Nat} (hn : 2 ≤ n) {A C : Site d n → Prop}
    (hnonempty : ∃ x, C x) (hhealthy : ∀ x, C x → ¬ closure torusAdj d A x)
    (hboundary : ∀ x y, C x → torusAdj x y → ¬ C y → closure torusAdj d A y) :
    ∃ j : Fin d, ∀ a : Fin n, ∃ x, C x ∧ x j = a := by
  classical
  apply Classical.byContradiction
  intro hmiss
  have missed (j : Fin d) : ∃ a : Fin n, ∀ x, C x → x j ≠ a := by
    apply Classical.byContradiction
    intro h
    apply hmiss
    refine ⟨j, fun a => ?_⟩
    apply Classical.byContradiction
    intro h'
    exact h ⟨a, fun x hx he => h' ⟨x,hx,he⟩⟩
  let cut (j : Fin d) := Classical.choose (missed j)
  have avoids (j : Fin d) := Classical.choose_spec (missed j)
  let weight (z : Site d n) (j : Fin d) :=
    if (z j).val < (cut j).val then (z j).val + n else (z j).val
  obtain ⟨x, hx, hmax⟩ := exists_max_on (fun z => total d (weight z))
    hnonempty (d*(n+n)) (by
      intro z _
      apply total_le
      intro j
      have hj := (z j).isLt
      dsimp [weight]
      split <;> omega)
  let nextCoord (i : Fin d) : Fin n :=
    if h : (x i).val+1 < n then ⟨(x i).val+1,h⟩ else ⟨0,by omega⟩
  let move (i : Fin d) (j : Fin d) : Fin n := if j = i then nextCoord i else x j
  have moves (i : Fin d) : nextCoord i ≠ x i := by
    intro he
    have hv := congrArg Fin.val he
    have hi := (x i).isLt
    by_cases h : (x i).val+1 < n <;> simp [nextCoord,h] at hv <;> omega
  have adjacent (i : Fin d) : torusAdj x (move i) := by
    by_cases h : (x i).val+1 < n
    · exact Or.inl ⟨i, fun j hj => by simp [move,hj],
        Or.inl (by simp [move,nextCoord,h])⟩
    · refine Or.inr ⟨i, fun j hj => by simp [move,hj], ?_, Or.inr ⟨?_, ?_⟩⟩
      · simpa [move] using (fun e => moves i (Eq.symm e) : x i ≠ nextCoord i)
      · simp [move,nextCoord,h]
      · have hi := (x i).isLt
        omega
  have outside (i : Fin d) : ¬ C (move i) := by
    intro hy
    have hcut : (nextCoord i).val ≠ (cut i).val := by
      intro he
      apply avoids i (move i) hy
      simpa [move,cut] using (Fin.ext he : nextCoord i = cut i)
    have strict : weight x i < weight (move i) i := by
      have hi := (x i).isLt
      have hc := (cut i).isLt
      by_cases h : (x i).val+1 < n <;>
        by_cases hxlow : (x i).val < (cut i).val <;>
        by_cases hylow : (nextCoord i).val < (cut i).val <;>
        simp [weight,move,hxlow,hylow] <;>
        simp [nextCoord,h] at hylow hcut ⊢ <;> omega
    have hlt : total d (weight x) < total d (weight (move i)) := by
      refine total_lt _ _ ?_ i strict
      intro j
      by_cases hj : j = i
      · subst j
        exact Nat.le_of_lt strict
      · simp [weight,move,hj]
    exact Nat.not_le_of_lt hlt (hmax _ hy)
  have injective (i j : Fin d) (he : move i = move j) : i = j := by
    apply Classical.byContradiction
    intro hij
    have he' := congrFun he i
    apply moves i
    simpa [move,hij] using he'
  exact hhealthy x hx (closure_closed torusAdj d A x
    ⟨move, injective, fun i => ⟨adjacent i, hboundary x (move i) hx (adjacent i) (outside i)⟩⟩)

/-- Vertices reachable from `x` along a path of finally healthy sites. -/
inductive HealthyReach {V : Type} (adj : V → V → Prop) (r : Nat) (A : V → Prop)
    (x : V) : V → Prop where
  | start : (¬ closure adj r A x) → HealthyReach adj r A x x
  | extend {y z} : HealthyReach adj r A x y → adj y z → (¬ closure adj r A z) →
      HealthyReach adj r A x z

private theorem reach_healthy {V : Type} {adj : V → V → Prop} {r : Nat} {A : V → Prop}
    {x y : V} (hy : HealthyReach adj r A x y) : ¬ closure adj r A y := by
  cases hy with
  | start h => exact h
  | extend _ _ h => exact h

private theorem reach_boundary {V : Type} {adj : V → V → Prop} {r : Nat} {A : V → Prop}
    {x y z : V} (hy : HealthyReach adj r A x y) (hedge : adj y z)
    (hz : ¬ HealthyReach adj r A x z) : closure adj r A z :=
  Classical.byContradiction (fun h => hz (.extend hy hedge h))

theorem healthy_component_meets_opposite_faces {d n : Nat} {A : Site d n → Prop}
    {x : Site d n} (hx : ¬ closure boxAdj d A x) :
    ∃ i : Fin d, (∃ y, HealthyReach boxAdj d A x y ∧ (y i).val = 0) ∧
                  (∃ z, HealthyReach boxAdj d A x z ∧ (z i).val + 1 = n) :=
  healthy_crosses_box ⟨x, .start hx⟩ (fun _ => reach_healthy)
    (fun _ _ => reach_boundary)

theorem healthy_component_projects_onto_cycle {d n : Nat} (hn : 2 ≤ n)
    {A : Site d n → Prop} {x : Site d n} (hx : ¬ closure torusAdj d A x) :
    ∃ i : Fin d, ∀ a : Fin n, ∃ y, HealthyReach torusAdj d A x y ∧ y i = a :=
  healthy_projects_onto_cycle hn ⟨x, .start hx⟩ (fun _ => reach_healthy)
    (fun _ _ => reach_boundary)

end Bootstrap.Box
