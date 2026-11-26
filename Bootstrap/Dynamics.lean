import Std

/-! Deterministic bootstrap dynamics on a graph. A support witness enumerates
`r` distinct infected neighbours, so vertices are counted once even when the
same neighbour can be reached in two ways. -/

namespace Bootstrap

universe u v

variable {V : Type u} {W : Type v}

/-- At least `r` distinct neighbours of `x` belong to `A`. -/
def HasSupport (adj : V → V → Prop) (A : V → Prop) (r : Nat) (x : V) : Prop :=
  ∃ f : Fin r → V, (∀ i j, f i = f j → i = j) ∧ ∀ i, adj x (f i) ∧ A (f i)

def step (adj : V → V → Prop) (r : Nat) (A : V → Prop) (x : V) : Prop :=
  A x ∨ HasSupport adj A r x

def round (adj : V → V → Prop) (r : Nat) (A : V → Prop) : Nat → V → Prop
  | 0 => A
  | t + 1 => step adj r (round adj r A t)

def closure (adj : V → V → Prop) (r : Nat) (A : V → Prop) (x : V) : Prop :=
  ∃ t, round adj r A t x

def Closed (adj : V → V → Prop) (r : Nat) (C : V → Prop) : Prop :=
  ∀ x, HasSupport adj C r x → C x

def Fills (adj : V → V → Prop) (r : Nat) (A : V → Prop) : Prop :=
  ∀ x, closure adj r A x

variable {adj : V → V → Prop} {adj' : W → W → Prop} {r : Nat} {A C : V → Prop}

theorem round_mono_time {s t : Nat} (hst : s ≤ t) {x : V}
    (hx : round adj r A s x) : round adj r A t x := by
  induction t generalizing s with
  | zero =>
    have hs : s = 0 := by omega
    simpa [hs] using hx
  | succ t ih =>
    by_cases hs : s = t + 1
    · simpa [hs] using hx
    · exact Or.inl (ih (s := s) (by omega) hx)

/-- Reachability by a walk of length at most the radius. -/
def Within (adj : V → V → Prop) : Nat → V → V → Prop
  | 0, x, y => x = y
  | t + 1, x, y => Within adj t x y ∨ ∃ z, adj x z ∧ Within adj t z y

/-- Seed inclusion on the radius-`t` ball suffices to compare the round-`t`
status of its centre. This is the locality input in the path argument. -/
theorem round_local_mono (t : Nat) (x : V)
    (h : ∀ y, Within adj t x y → A y → C y)
    (hx : round adj r A t x) : round adj r C t x := by
  induction t generalizing x with
  | zero => exact h x rfl hx
  | succ t ih =>
    rcases hx with old | ⟨f, hinj, hn⟩
    · exact Or.inl (ih x (fun y hy => h y (Or.inl hy)) old)
    · refine Or.inr ⟨f, hinj, fun i => ⟨(hn i).1, ?_⟩⟩
      exact ih (f i) (fun y hy => h y (Or.inr ⟨f i, (hn i).1, hy⟩)) (hn i).2

theorem round_local (t : Nat) (x : V) (h : ∀ y, Within adj t x y → (A y ↔ C y)) :
    round adj r A t x ↔ round adj r C t x :=
  ⟨round_local_mono t x (fun y hy => (h y hy).mp),
    round_local_mono t x (fun y hy => (h y hy).mpr)⟩

/-- A seed-preserving injective graph map takes infections to infections at the
same round. This includes adding seeds and adding edges. -/
theorem round_map {B : W → Prop} (f : V → W) (hinj : ∀ x y, f x = f y → x = y)
    (hedge : ∀ x y, adj x y → adj' (f x) (f y))
    (hseed : ∀ x, A x → B (f x)) (t : Nat) :
    ∀ x, round adj r A t x → round adj' r B t (f x) := by
  induction t with
  | zero => exact hseed
  | succ t ih =>
    intro x hx
    rcases hx with old | ⟨g, hg, hn⟩
    · exact Or.inl (ih x old)
    · exact Or.inr ⟨fun i => f (g i), fun i j h => hg i j (hinj _ _ h),
        fun i => ⟨hedge _ _ (hn i).1, ih _ (hn i).2⟩⟩

theorem closure_map {B : W → Prop} (f : V → W) (hinj : ∀ x y, f x = f y → x = y)
    (hedge : ∀ x y, adj x y → adj' (f x) (f y))
    (hseed : ∀ x, A x → B (f x)) (x : V) (hx : closure adj r A x) :
    closure adj' r B (f x) := by
  obtain ⟨t, ht⟩ := hx
  exact ⟨t, round_map f hinj hedge hseed t x ht⟩

/-- Lowering the threshold and enlarging the seed set can only accelerate infection. -/
theorem round_mono_threshold {s : Nat} (hsr : s ≤ r) (hAC : ∀ x, A x → C x) (t : Nat) :
    ∀ x, round adj r A t x → round adj s C t x := by
  induction t with
  | zero => exact hAC
  | succ t ih =>
    intro x hx
    rcases hx with old | ⟨f, hf, hn⟩
    · exact Or.inl (ih x old)
    · let inc (i : Fin s) : Fin r := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hsr⟩
      refine Or.inr ⟨fun i => f (inc i), ?_, fun i => ⟨(hn (inc i)).1, ih _ (hn (inc i)).2⟩⟩
      intro i j he
      exact Fin.ext (congrArg (fun z : Fin r => z.val) (hf (inc i) (inc j) he))

theorem closure_mono_threshold {s : Nat} (hsr : s ≤ r) (hAC : ∀ x, A x → C x)
    (x : V) (hx : closure adj r A x) : closure adj s C x := by
  obtain ⟨t, h⟩ := hx
  exact ⟨t, round_mono_threshold hsr hAC t x h⟩

theorem closure_mono (h : ∀ x, A x → C x) (x : V) (hx : closure adj r A x) :
    closure adj r C x :=
  closure_map (adj := adj) (adj' := adj) (fun y => y) (fun _ _ he => he)
    (fun _ _ he => he) h x hx

theorem closure_contains_seed (x : V) (hx : A x) : closure adj r A x := ⟨0, hx⟩

theorem closure_least (hAC : ∀ x, A x → C x) (hC : Closed adj r C) :
    ∀ x, closure adj r A x → C x := by
  intro x hx
  obtain ⟨t, ht⟩ := hx
  induction t generalizing x with
  | zero => exact hAC _ ht
  | succ t ih =>
    rcases ht with old | ⟨f, hi, hn⟩
    · exact ih x old
    · exact hC x ⟨f, hi, fun i => ⟨(hn i).1, ih _ (hn i).2⟩⟩

/-- All sites of a finite list that are ever infected have been infected by a
common round. There is no assumption on the size of the ambient graph. -/
theorem common_round (adj : V → V → Prop) (r : Nat) (A : V → Prop) (vs : List V) :
    ∃ t, ∀ x, x ∈ vs → closure adj r A x → round adj r A t x := by
  induction vs with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases hy : closure adj r A y
    · obtain ⟨s, hs⟩ := hy
      refine ⟨s + t, ?_⟩
      intro x hmem hx
      rcases List.mem_cons.mp hmem with h | h
      · subst x
        exact round_mono_time (s := s) (by omega) hs
      · exact round_mono_time (s := t) (by omega) (ht x h hx)
    · refine ⟨t, ?_⟩
      intro x hmem hx
      rcases List.mem_cons.mp hmem with h | h
      · subst x
        exact (hy hx).elim
      · exact ht x h hx

theorem closure_closed (adj : V → V → Prop) (r : Nat) (A : V → Prop) :
    Closed adj r (closure adj r A) := by
  intro x hx
  obtain ⟨f, hi, hn⟩ := hx
  obtain ⟨t, ht⟩ := common_round adj r A (List.ofFn f)
  refine ⟨t + 1, Or.inr ⟨f, hi, fun i => ⟨(hn i).1, ht (f i) ?_ (hn i).2⟩⟩⟩
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem closure_idempotent (x : V) : closure adj r (closure adj r A) x ↔ closure adj r A x :=
  ⟨closure_least (fun _ h => h) (closure_closed adj r A) x, closure_contains_seed x⟩

/-- On an enumerated finite graph a single round equals the final state and
all subsequent rounds keep that state. -/
theorem stabilizes (adj : V → V → Prop) (r : Nat) (A : V → Prop)
    (vertices : List V) (allVertices : ∀ x, x ∈ vertices) :
    ∃ t, ∀ s, t ≤ s → ∀ x, round adj r A s x ↔ closure adj r A x := by
  obtain ⟨t, ht⟩ := common_round adj r A vertices
  exact ⟨t, fun s hs x => ⟨fun h => ⟨s, h⟩,
    fun h => round_mono_time hs (ht x (allVertices x) h)⟩⟩

/-- Coordinates use `0, …, n-1` on both the ordinary box and the torus. -/
abbrev Site (d n : Nat) := Fin d → Fin n

/-- Enumerate the grid by choosing one coordinate and recursing on the rest. -/
def sites (n : Nat) : (d : Nat) → List (Site d n)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 => (List.ofFn (fun i : Fin n => i)).flatMap fun a =>
      (sites n d).map (fun x => Fin.cases a x)

theorem mem_sites {n d : Nat} (x : Site d n) : x ∈ sites n d := by
  induction d with
  | zero =>
    have hx : x = (fun i : Fin 0 => (Fin.elim0 i : Fin n)) := by
      funext i
      exact Fin.elim0 i
    simp [sites, hx]
  | succ d ih =>
    rw [sites]
    apply List.mem_flatMap.mpr
    refine ⟨x 0, List.mem_ofFn.mpr ⟨x 0, rfl⟩, List.mem_map.mpr ?_⟩
    refine ⟨fun i => x i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases (motive := fun j =>
      Fin.cases (x 0) (fun k => x k.succ) j = x j) ?_ ?_ i
    · rfl
    · intro j
      rfl

private theorem ofFn_nodup_of_injective {α : Type u} {k : Nat} (f : Fin k → α)
    (hf : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
      exact Fin.succ_ne_zero j (hf _ _ hj)
    · exact ih (fun j => f j.succ) (fun i j h => Fin.succ_inj.mp (hf _ _ h))

theorem sites_nodup (n d : Nat) : (sites n d).Nodup := by
  induction d with
  | zero => simp [sites]
  | succ d ih =>
    rw [sites]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp ?_ ih
      intro x y hne h
      apply hne
      funext j
      exact congrFun h j.succ
    · have hidx := ofFn_nodup_of_injective (fun i : Fin n => i) (fun _ _ h => h)
      refine List.Pairwise.imp ?_ hidx
      intro a b hne x hx y hy heq
      obtain ⟨x', _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y', _, rfl⟩ := List.mem_map.mp hy
      exact hne (congrFun heq 0)

theorem sites_length (n d : Nat) : (sites n d).length = n ^ d := by
  induction d with
  | zero => simp [sites]
  | succ d ih =>
    simp only [sites, List.length_flatMap, List.length_map, ih, List.map_const',
      List.length_ofFn, List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

theorem grid_stabilizes {d n : Nat} (adj : Site d n → Site d n → Prop)
    (A : Site d n → Prop) :
    ∃ t, ∀ s, t ≤ s → ∀ x, round adj d A s x ↔ closure adj d A x :=
  stabilizes adj d A (sites n d) mem_sites

def boxAdj {d n : Nat} (x y : Site d n) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧
    ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)

/-- Close each coordinate path by joining `0` to `n-1`; the explicit `x ≠ y`
condition on the wrap excludes a loop when the side length equals one. -/
def torusAdj {d n : Nat} (x y : Site d n) : Prop :=
  boxAdj x y ∨ ∃ i, (∀ j, j ≠ i → x j = y j) ∧ x i ≠ y i ∧
    (((x i).val = 0 ∧ (y i).val + 1 = n) ∨ ((y i).val = 0 ∧ (x i).val + 1 = n))

theorem boxAdj_irrefl {d n : Nat} (x : Site d n) : ¬ boxAdj x x := by
  rintro ⟨i, _, h⟩
  omega

theorem boxAdj_symm {d n : Nat} {x y : Site d n} (h : boxAdj x y) : boxAdj y x := by
  obtain ⟨i, hi, hd⟩ := h
  exact ⟨i, fun j hj => (hi j hj).symm, hd.symm⟩

theorem torusAdj_irrefl {d n : Nat} (x : Site d n) : ¬ torusAdj x x := by
  intro h
  rcases h with h | ⟨_, _, hne, _⟩
  · exact boxAdj_irrefl x h
  · exact hne rfl

theorem torusAdj_symm {d n : Nat} {x y : Site d n} (h : torusAdj x y) : torusAdj y x := by
  rcases h with h | ⟨i, hi, hne, hd⟩
  · exact Or.inl (boxAdj_symm h)
  · exact Or.inr ⟨i, fun j hj => (hi j hj).symm, Ne.symm hne, hd.symm⟩

/-- Embed the box of side `n` into the same coordinate grid of side `m ≥ n`. -/
def embedSide {d n m : Nat} (h : n ≤ m) (x : Site d n) : Site d m :=
  fun i => ⟨(x i).val, Nat.lt_of_lt_of_le (x i).isLt h⟩

theorem embedSide_injective {d n m : Nat} {h : n ≤ m} {x y : Site d n}
    (heq : embedSide h x = embedSide h y) : x = y := by
  funext i
  apply Fin.ext
  exact congrArg (fun z : Fin m => z.val) (congrFun heq i)

theorem embedSide_boxAdj {d n m : Nat} (hle : n ≤ m) {x y : Site d n} (h : boxAdj x y) :
    boxAdj (embedSide hle x) (embedSide hle y) := by
  obtain ⟨i, hi, hd⟩ := h
  refine ⟨i, ?_, hd⟩
  intro j hj
  apply Fin.ext
  exact congrArg (fun z : Fin n => z.val) (hi j hj)

/-- The coupling used in the box part of Theorem 1.3. This applies to `n = 2`
by taking `m = 3`. -/
theorem new_box_infection_embeds {d n m : Nat} (hle : n ≤ m)
    {A : Site d n → Prop} {B : Site d m → Prop}
    (hagrees : ∀ x, B (embedSide hle x) ↔ A x) (x : Site d n)
    (hx : closure boxAdj d A x ∧ ¬ A x) :
    closure torusAdj d B (embedSide hle x) ∧ ¬ B (embedSide hle x) := by
  refine ⟨closure_map (adj := boxAdj) (adj' := torusAdj) (embedSide hle)
    (fun _ _ he => embedSide_injective he)
    (fun _ _ he => Or.inl (embedSide_boxAdj hle he)) (fun y hy => (hagrees y).2 hy)
    x hx.1, fun h => hx.2 ((hagrees x).1 h)⟩

theorem box_to_torus {d n : Nat} {A B : Site d n → Prop} (hAB : ∀ x, A x → B x)
    (x : Site d n) (hx : closure boxAdj d A x) : closure torusAdj d B x :=
  closure_map (adj := boxAdj) (adj' := torusAdj) (fun y => y) (fun _ _ he => he)
    (fun _ _ he => Or.inl he) hAB x hx

theorem box_fills_torus {d n : Nat} {A : Site d n → Prop} (h : Fills boxAdj d A) :
    Fills torusAdj d A := fun x => box_to_torus (fun _ hA => hA) x (h x)

end Bootstrap
