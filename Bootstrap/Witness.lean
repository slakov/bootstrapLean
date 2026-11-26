import Bootstrap.Dynamics

/-!
# Forced sets and outward witnesses

For a list of the distinct neighbours of each vertex, `marks` and `barrier`
are the sets from equation (marks) in Section 2. The stopping criterion traps
every round, including when the forced set depends on the configuration.
The pruning theorem is the deterministic implication in the outward-witness
lemma. Its geometric input is the bound on neighbours off the next sphere.
-/

namespace Bootstrap.Witness

universe u

variable {V : Type u}

noncomputable def countOn (P : V → Prop) : List V → Nat
  | [] => 0
  | y :: ys => by
    classical
    exact (if P y then 1 else 0) + countOn P ys

theorem countOn_mono {P Q : V → Prop} (incl : ∀ y, P y → Q y) (xs : List V) :
    countOn P xs ≤ countOn Q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    have hy := incl y
    by_cases hp : P y <;> by_cases hq : Q y <;>
      simp_all [countOn] <;> omega

theorem countOn_cover {P Q R : V → Prop} (incl : ∀ y, P y → Q y ∨ R y)
    (xs : List V) : countOn P xs ≤ countOn Q xs + countOn R xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    have hy := incl y
    by_cases hp : P y <;> by_cases hq : Q y <;> by_cases hr : R y <;>
      simp_all [countOn] <;> omega

private theorem countOn_without_lt {P : V → Prop} {a : V} (ha : P a)
    (xs : List V) (hm : a ∈ xs) :
    countOn (fun y => P y ∧ y ≠ a) xs < countOn P xs := by
  induction xs with
  | nil => simp at hm
  | cons z zs ih =>
    by_cases hz : z = a
    · subst z
      have hle := countOn_mono (P := fun y => P y ∧ y ≠ a) (Q := P)
        (fun _ h => h.1) zs
      have ht : countOn (fun y => P y ∧ y ≠ a) zs < 1 + countOn P zs := by omega
      simpa [countOn, ha] using ht
    · have hm' : a ∈ zs := (List.mem_cons.mp hm).resolve_left (Ne.symm hz)
      have hlt := ih hm'
      by_cases hp : P z <;> simp [countOn, hp, hz] <;> omega

/-- Any collection of distinct supporting neighbours is counted by the list. -/
theorem support_le_countOn {n : Nat} {N : V → List V} {P : V → Prop} {x : V}
    (hs : Bootstrap.HasSupport (fun a b => b ∈ N a) P n x) :
    n ≤ countOn P (N x) := by
  induction n generalizing P with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨f, hinj, hf⟩ := hs
    let Q := fun y => P y ∧ y ≠ f 0
    have hs' : Bootstrap.HasSupport (fun a b => b ∈ N a) Q n x := by
      refine ⟨fun i => f i.succ, ?_, ?_⟩
      · intro i j heq
        apply Fin.ext
        have he := congrArg Fin.val (hinj i.succ j.succ heq)
        change i.val + 1 = j.val + 1 at he
        omega
      · intro i
        refine ⟨(hf i.succ).1, (hf i.succ).2, ?_⟩
        intro heq
        have he := congrArg Fin.val (hinj i.succ 0 heq)
        change i.val + 1 = 0 at he
        omega
    have hsmall := ih (P := Q) hs'
    have hstrict := countOn_without_lt (P := P) (a := f 0) (hf 0).2 (N x) (hf 0).1
    change countOn Q (N x) < countOn P (N x) at hstrict
    omega

private noncomputable def selected (P : V → Prop) (xs : List V) : List V := by
  classical
  exact xs.filter (fun y => decide (P y))

private theorem selected_length (P : V → Prop) (xs : List V) :
    (selected P xs).length = countOn P xs := by
  classical
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : P y <;> simp_all [selected, countOn] <;> omega

/-- On a duplicate-free neighbourhood, counting and enumerating distinct
supporting vertices define the same threshold. -/
theorem hasSupport_iff_countOn {n : Nat} {N : V → List V} {P : V → Prop} {x : V}
    (hd : (N x).Nodup) :
    Bootstrap.HasSupport (fun a b => b ∈ N a) P n x ↔ n ≤ countOn P (N x) := by
  classical
  refine ⟨support_le_countOn, ?_⟩
  intro hn
  let ys := selected P (N x)
  have hlen : n ≤ ys.length := by simpa only [ys, selected_length] using hn
  have hu : ys.Nodup := by
    change ((N x).filter (fun y => decide (P y))).Nodup
    exact List.Nodup.sublist List.filter_sublist hd
  have hi : ∀ i : Fin n, i.val < ys.length := fun i => Nat.lt_of_lt_of_le i.isLt hlen
  let f := fun i : Fin n => ys[i.val]'(hi i)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    apply List.getElem?_inj (hi i) hu
    rw [List.getElem?_eq_getElem (hi i), List.getElem?_eq_getElem (hi j)]
    exact congrArg some hij
  · intro i
    have hm : f i ∈ ys := List.getElem_mem (hi i)
    simpa only [ys, selected, List.mem_filter, decide_eq_true_eq] using hm

/-- The sets E_i, with I standing for the union of seeds and the forced set. -/
def marks (N : V → List V) (I : V → Prop) (d h g : Nat) : Nat → V → Prop
  | 0, x => ¬ I x ∧ d - h * g ≤ countOn I (N x)
  | i + 1, x => g < countOn (marks N I d h g i) (N x)

/-- Partial union I ∪ E₀ ∪ ... ∪ E_(k-1). -/
def barrier (N : V → List V) (I : V → Prop) (d h g : Nat) : Nat → V → Prop
  | 0, x => I x
  | k + 1, x => barrier N I d h g k x ∨ marks N I d h g k x

theorem barrier_iff {N : V → List V} {I : V → Prop} {d h g k : Nat} {x : V} :
    barrier N I d h g k x ↔ I x ∨ ∃ i, i < k ∧ marks N I d h g i x := by
  induction k with
  | zero => simp [barrier]
  | succ k ih =>
    constructor
    · intro hx
      rcases hx with hx | hx
      · rcases ih.mp hx with hx | ⟨i, hi, hm⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, by omega, hm⟩
      · exact Or.inr ⟨k, by omega, hx⟩
    · rintro (hx | ⟨i, hi, hm⟩)
      · exact Or.inl (ih.mpr (Or.inl hx))
      · by_cases hik : i = k
        · subst i
          exact Or.inr hm
        · exact Or.inl (ih.mpr (Or.inr ⟨i, by omega, hm⟩))

private theorem countOn_barrier {N : V → List V} {I : V → Prop}
    {d h g : Nat} (k : Nat) (xs : List V)
    (low : ∀ i, i < k → countOn (marks N I d h g i) xs ≤ g) :
    countOn (barrier N I d h g k) xs ≤ countOn I xs + k * g := by
  induction k with
  | zero => simp [barrier]
  | succ k ih =>
    have hunion := countOn_cover (P := barrier N I d h g (k + 1))
      (Q := barrier N I d h g k) (R := marks N I d h g k) (fun _ hy => hy) xs
    have hprior := ih (fun i hi => low i (by omega))
    have hlast := low k (by omega)
    rw [Nat.succ_mul]
    omega

/-- The stopping criterion immediately following equation (marks). -/
theorem barrier_closed {N : V → List V} {I : V → Prop} {d h g : Nat}
    (hh : 0 < h)
    (stop : ∀ x, marks N I d h g h x → barrier N I d h g h x) :
    Bootstrap.Closed (fun a b => b ∈ N a) d (barrier N I d h g h) := by
  classical
  intro x hs
  apply Classical.byContradiction
  intro hout
  have hI : ¬ I x := fun hi => hout (barrier_iff.mpr (Or.inl hi))
  have hexcl : ∀ i, i < h → ¬ marks N I d h g i x := fun i hi hm =>
    hout (barrier_iff.mpr (Or.inr ⟨i, hi, hm⟩))
  have hzero := hexcl 0 hh
  have hseed : countOn I (N x) < d - h * g := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hzero ⟨hI, hle⟩
  have hlow : ∀ i, i < h → countOn (marks N I d h g i) (N x) ≤ g := by
    intro i hi
    apply Nat.le_of_not_gt
    intro hgt
    have hnext : marks N I d h g (i + 1) x := hgt
    by_cases he : i + 1 = h
    · rw [he] at hnext
      exact hout (stop x hnext)
    · exact hexcl (i + 1) (by omega) hnext
  have hu := countOn_barrier h (N x) hlow
  have hl := support_le_countOn hs
  omega

theorem closure_in_barrier {N : V → List V} {A I : V → Prop} {d h g : Nat}
    (base : ∀ x, A x → I x) (hh : 0 < h)
    (stop : ∀ x, marks N I d h g h x → barrier N I d h g h x) :
    ∀ x, Bootstrap.closure (fun a b => b ∈ N a) d A x → barrier N I d h g h x :=
  Bootstrap.closure_least (fun x hx => barrier_iff.mpr (Or.inl (base x hx)))
    (barrier_closed hh stop)

/-- A leaf looks one sphere further out for its initially infected or forced
neighbours. At every internal node only outward, recursively marked children
are counted. The parameter b bounds the number discarded at a node. -/
def outward (N : V → List V) (I : V → Prop) (level : V → Nat)
    (d h g b : Nat) : Nat → V → Prop
  | 0, x => ¬ I x ∧ d - h * g - b ≤
      countOn (fun y => level y = level x + 1 ∧ I y) (N x)
  | i + 1, x => g - b ≤ countOn (fun y =>
      level y = level x + 1 ∧ outward N I level d h g b i y) (N x)

/-- With level equal to distance from the root and b = 2h, this is the
deterministic pruning implication in the proof of the outward-witness lemma. -/
theorem marks_imply_outward {N : V → List V} {I : V → Prop} {level : V → Nat}
    {d h g b : Nat}
    (backward : ∀ x, level x ≤ h →
      countOn (fun y => level y ≠ level x + 1) (N x) ≤ b) (i : Nat) :
    ∀ x, level x + i ≤ h → marks N I d h g i x → outward N I level d h g b i x := by
  classical
  induction i with
  | zero =>
    intro x hlevel hx
    obtain ⟨hxI, hxcount⟩ := hx
    have hu := countOn_cover (P := I) (Q := fun y => level y ≠ level x + 1)
      (R := fun y => level y = level x + 1 ∧ I y) (fun y hy => by
        by_cases he : level y = level x + 1
        · exact Or.inr ⟨he, hy⟩
        · exact Or.inl he) (N x)
    have hb := backward x (by omega)
    exact ⟨hxI, by omega⟩
  | succ i ih =>
    intro x hlevel hx
    change g < countOn (marks N I d h g i) (N x) at hx
    change g - b ≤ countOn _ (N x)
    have hu := countOn_cover (P := marks N I d h g i)
      (Q := fun y => level y ≠ level x + 1)
      (R := fun y => level y = level x + 1 ∧ outward N I level d h g b i y)
      (fun y hy => by
        by_cases he : level y = level x + 1
        · exact Or.inr ⟨he, ih y (by omega) hy⟩
        · exact Or.inl he) (N x)
    have hb := backward x (by omega)
    omega


/-- Agreement of two configurations throughout the closed graph ball of
radius `k`, expressed by following neighbour lists. -/
def agreesThrough (N : V → List V) (I J : V → Prop) : Nat → V → Prop
  | 0, x => I x ↔ J x
  | k + 1, x => (I x ↔ J x) ∧ ∀ y, y ∈ N x → agreesThrough N I J k y

theorem countOn_congr {I J : V → Prop} (xs : List V)
    (h : ∀ y, y ∈ xs → (I y ↔ J y)) : countOn I xs = countOn J xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    have htail := ih (fun z hz => h z (by simp [hz]))
    by_cases hi : I y
    · have hj := hy.mp hi
      simp [countOn, hi, hj, htail]
    · have hj : ¬ J y := fun hJ => hi (hy.mpr hJ)
      simp [countOn, hi, hj, htail]

theorem agreesThrough_prev {N : V → List V} {I J : V → Prop} (k : Nat) :
    ∀ x, agreesThrough N I J (k + 1) x → agreesThrough N I J k x := by
  induction k with
  | zero => exact fun _ hx => hx.1
  | succ k ih => exact fun _ hx => ⟨hx.1, fun y hy => ih y (hx.2 y hy)⟩

/-- The event E_i(x) only uses initial and forced membership out to radius i+1. -/
theorem marks_local {N : V → List V} {I J : V → Prop} {d h g : Nat} (i : Nat) :
    ∀ x, agreesThrough N I J (i + 1) x →
      (marks N I d h g i x ↔ marks N J d h g i x) := by
  induction i with
  | zero =>
    intro x hx
    have hc := countOn_congr (I := I) (J := J) (N x) (fun y hy => hx.2 y hy)
    have hp : I x ↔ J x := hx.1
    simp only [marks, hc, hp]
  | succ i ih =>
    intro x hx
    have hc := countOn_congr (I := marks N I d h g i) (J := marks N J d h g i)
      (N x) (fun y hy => ih y (hx.2 y hy))
    simp only [marks, hc]

theorem barrier_local {N : V → List V} {I J : V → Prop} {d h g : Nat} (k : Nat) :
    ∀ x, agreesThrough N I J k x →
      (barrier N I d h g k x ↔ barrier N J d h g k x) := by
  induction k with
  | zero => exact fun _ hx => hx
  | succ k ih =>
    intro x hx
    exact or_congr (ih x (agreesThrough_prev k x hx)) (marks_local k x hx)

/-- The trace argument in the local test for nonpercolation: each vertex may
use a different representative configuration, with agreement needed only in
its own radius-(h+1) ball. -/
theorem closure_in_barrier_of_local_tests
    {N : V → List V} {A I : V → Prop} {profiles : V → V → Prop} {d h g : Nat}
    (base : ∀ x, A x → I x) (hh : 0 < h)
    (agree : ∀ x, agreesThrough N I (profiles x) (h + 1) x)
    (cover : ∀ x, marks N (profiles x) d h g h x → I x) :
    ∀ x, Bootstrap.closure (fun a b => b ∈ N a) d A x → barrier N I d h g h x :=
  closure_in_barrier base hh (fun x he =>
    barrier_iff.mpr (Or.inl (cover x ((marks_local h x (agree x)).mp he))))

/-- Neighbours of a grid vertex for either adjacency relation of the paper. -/
noncomputable def gridNeighbours {d n : Nat}
    (adj : Bootstrap.Site d n → Bootstrap.Site d n → Prop) (x : Bootstrap.Site d n) :
    List (Bootstrap.Site d n) := by
  classical
  exact (Bootstrap.sites n d).filter fun y => decide (adj x y)

theorem mem_gridNeighbours {d n : Nat}
    {adj : Bootstrap.Site d n → Bootstrap.Site d n → Prop} {x y : Bootstrap.Site d n} :
    y ∈ gridNeighbours adj x ↔ adj x y := by
  classical
  simp [gridNeighbours, Bootstrap.mem_sites]

theorem grid_closure_in_barrier {d n h g : Nat}
    {adj : Bootstrap.Site d n → Bootstrap.Site d n → Prop}
    {A I : Bootstrap.Site d n → Prop} (base : ∀ x, A x → I x) (hh : 0 < h)
    (stop : ∀ x, marks (gridNeighbours adj) I d h g h x →
      barrier (gridNeighbours adj) I d h g h x) (x : Bootstrap.Site d n)
    (hx : Bootstrap.closure adj d A x) : barrier (gridNeighbours adj) I d h g h x :=
  closure_in_barrier base hh stop x
    (Bootstrap.closure_map (fun y => y) (fun _ _ he => he)
      (fun _ _ he => mem_gridNeighbours.mpr he) (fun _ he => he) x hx)


/-- The initial bits read by an outward test. A leaf reads itself and its
outward neighbours. A higher node reads only through outward children. -/
def reads (N : V → List V) (level : V → Nat) : Nat → V → V → Prop
  | 0, x, z => z = x ∨ (z ∈ N x ∧ level z = level x + 1)
  | i + 1, x, z => ∃ y, y ∈ N x ∧ level y = level x + 1 ∧ reads N level i y z

theorem outward_depends_on_reads {N : V → List V} {level : V → Nat}
    {I J : V → Prop} {d h g b : Nat} (i : Nat) :
    ∀ x, (∀ z, reads N level i x z → (I z ↔ J z)) →
      (outward N I level d h g b i x ↔ outward N J level d h g b i x) := by
  induction i with
  | zero =>
    intro x he
    have hx := he x (Or.inl rfl)
    have hc := countOn_congr
      (I := fun y => level y = level x + 1 ∧ I y)
      (J := fun y => level y = level x + 1 ∧ J y) (N x) (fun y hy => by
        by_cases hl : level y = level x + 1
        · have hp := he y (Or.inr ⟨hy, hl⟩)
          simp only [hp]
        · simp [hl])
    simp only [outward, hc, hx]
  | succ i ih =>
    intro x he
    have hc := countOn_congr
      (I := fun y => level y = level x + 1 ∧ outward N I level d h g b i y)
      (J := fun y => level y = level x + 1 ∧ outward N J level d h g b i y)
      (N x) (fun y hy => by
        by_cases hl : level y = level x + 1
        · have hp := ih y (fun z hz => he z ⟨y, hy, hl, hz⟩)
          simp only [hp]
        · simp [hl])
    simp only [outward, hc]

/-- Every bit read by a depth-i outward test is reached by a geodesic
of length at most i+1. Here `lower` and `stepBound` are the two elementary
distance inequalities used in the path argument. -/
theorem reads_geodesic {N : V → List V} {level : V → Nat} {δ : V → V → Nat}
    (diag : ∀ x, δ x x = 0) (lower : ∀ x z, level z ≤ level x + δ x z)
    (stepBound : ∀ x y z, y ∈ N x → δ x z ≤ δ y z + 1) (i : Nat) :
    ∀ x z, reads N level i x z → level z = level x + δ x z ∧ δ x z ≤ i + 1 := by
  induction i with
  | zero =>
    intro x z hr
    rcases hr with he | ⟨hz, hl⟩
    · subst z
      simp [diag]
    · have hstep := stepBound x z z hz
      have hdiag := diag z
      have hlow := lower x z
      constructor <;> omega
  | succ i ih =>
    intro x z hr
    obtain ⟨y, hy, hl, hr'⟩ := hr
    obtain ⟨he, hd⟩ := ih y z hr'
    have hstep := stepBound x y z hy
    have hlow := lower x z
    constructor <;> omega

theorem countOn_mono_mem {P Q : V → Prop} (xs : List V)
    (incl : ∀ y, y ∈ xs → P y → Q y) : countOn P xs ≤ countOn Q xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    have hy := incl y (by simp)
    have htail := ih (fun z hz => incl z (by simp [hz]))
    by_cases hp : P y <;> by_cases hq : Q y <;> simp_all [countOn] <;> omega

private theorem countOn_false (xs : List V) : countOn (fun _ => False) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [countOn, ih]

/-- Each bit enters at most 2(i+2) child tests at a parent of height i+1.
The geometric hypothesis `backward` counts neighbours toward a specified
target. Combined with `outward_depends_on_reads`, this is the read bound
needed in the concentration step of the outward-witness lemma. -/
theorem read_multiplicity {N : V → List V} {level : V → Nat} {δ : V → V → Nat}
    (diag : ∀ x, δ x x = 0) (lower : ∀ x z, level z ≤ level x + δ x z)
    (stepBound : ∀ x y z, y ∈ N x → δ x z ≤ δ y z + 1)
    (backward : ∀ x z, countOn (fun y => δ y z < δ x z) (N x) ≤ 2 * δ x z)
    (i : Nat) (x z : V) :
    countOn (fun y => level y = level x + 1 ∧ reads N level i y z) (N x) ≤
      2 * (i + 2) := by
  let P := fun y => level y = level x + 1 ∧ reads N level i y z
  change countOn P (N x) ≤ _
  have reaches : ∀ y, y ∈ N x → P y → δ y z < δ x z ∧ δ x z ≤ i + 2 := by
    intro y hy hp
    obtain ⟨hl, hr⟩ := hp
    obtain ⟨he, hd⟩ := reads_geodesic diag lower stepBound i y z hr
    have hstep := stepBound x y z hy
    have hlow := lower x z
    constructor <;> omega
  by_cases hd : δ x z ≤ i + 2
  · have hm := countOn_mono_mem (P := P) (Q := fun y => δ y z < δ x z)
      (N x) (fun y hy hp => (reaches y hy hp).1)
    have hb := backward x z
    omega
  · have hm := countOn_mono_mem (P := P) (Q := fun _ => False)
      (N x) (fun y hy hp => hd (reaches y hy hp).2)
    rw [countOn_false] at hm
    omega

end Bootstrap.Witness
