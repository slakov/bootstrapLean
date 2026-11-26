import Bootstrap.Dynamics
import Bootstrap.LinesProbability

/-! Deterministic face lifting and the candidate-cube estimate in the proof
of Proposition 3.3. Independent Bernoulli coordinates are grouped into
disjoint cubes of the same volume, with any additional coordinates retained. -/

namespace Bootstrap.Growth

/-- Frozen exterior and private vertices may supply seeds but do not update. -/
def faceRound {V : Type} (adj : V → V → Prop) (active seeds : V → Prop) (r : Nat) :
    Nat → V → Prop
  | 0 => seeds
  | t + 1 => fun x => faceRound adj active seeds r t x ∨
      (active x ∧ HasSupport adj (faceRound adj active seeds r t) r x)

private theorem prepend_injective {V : Type} {r : Nat} (a : V) (f : Fin r → V)
    (ha : ∀ i, a ≠ f i) (hf : ∀ i j, f i = f j → i = j) :
    ∀ i j : Fin (r+1), Fin.cases (motive := fun _ => V) a f i = Fin.cases (motive := fun _ => V) a f j → i = j := by
  intro i
  refine Fin.cases ?_ (fun u => ?_) i
  · intro j
    refine Fin.cases (fun _ => rfl) (fun v h => ?_) j
    exact False.elim (ha v h)
  · intro j
    refine Fin.cases (fun h => ?_) (fun v h => ?_) j
    · exact False.elim (ha u h.symm)
    · exact congrArg Fin.succ (hf u v h)

/-- Lift every round of a face test across a single inward neighbour.
The injective map may also send private or in-plane exterior seeds to their
sites in the target. Only images of updating vertices need an inward neighbour. -/
theorem faceRound_lift {V W : Type} {r : Nat}
    {adj : V → V → Prop} {adj' : W → W → Prop}
    {active seeds : V → Prop} {ready : W → Prop}
    (map : V → W) (hinj : ∀ x y, map x = map y → x = y)
    (edge : ∀ x y, adj x y → adj' (map x) (map y))
    (seed : ∀ x, seeds x → ready (map x))
    (closed : ∀ x, active x → HasSupport adj' ready (r+1) (map x) → ready (map x))
    (inward : ∀ x, active x → ∃ w, adj' (map x) w ∧ ready w ∧ ∀ y, adj x y → w ≠ map y)
    (t : Nat) : ∀ x, faceRound adj active seeds r t x → ready (map x) := by
  induction t with
  | zero => exact seed
  | succ t ih =>
    intro x hx
    rcases hx with old | ⟨hx, neighbors, distinct, infected⟩
    · exact ih x old
    · obtain ⟨w, hw, hr, hdiff⟩ := inward x hx
      apply closed x hx
      let f := fun i => map (neighbors i)
      refine ⟨Fin.cases w f, prepend_injective w f ?_ ?_, ?_⟩
      · exact fun i => hdiff _ (infected i).1
      · exact fun i j h => distinct i j (hinj _ _ h)
      · intro i
        exact Fin.cases ⟨hw, hr⟩
          (fun j => ⟨edge _ _ (infected j).1, ih _ (infected j).2⟩) i

/-- Insert a site into the coordinate slice of an ordinary box. -/
def slice {k n : Nat} (c : Fin n) (x : Site k n) : Site (k+1) n := Fin.cases c x

private theorem slice_injective {k n : Nat} (c : Fin n) :
    ∀ x y : Site k n, slice c x = slice c y → x = y := by
  intro x y he
  funext i
  exact congrFun he i.succ

private theorem slice_edge {k n : Nat} (c : Fin n) (x y : Site k n)
    (he : boxAdj x y) : boxAdj (slice c x) (slice c y) := by
  obtain ⟨i, same, step⟩ := he
  refine ⟨i.succ, ?_, step⟩
  intro j
  refine Fin.cases (fun _ => rfl) (fun l hne => ?_) j
  exact same l (fun h => hne (congrArg Fin.succ h))

private theorem round_is_active {V : Type} {adj : V → V → Prop} {seeds : V → Prop} {r : Nat}
    (t : Nat) (x : V) (h : round adj r seeds t x) :
    faceRound adj (fun _ => True) seeds r t x := by
  induction t generalizing x with
  | zero => exact h
  | succ t ih =>
    rcases h with old | ⟨f, distinct, infected⟩
    · exact Or.inl (ih x old)
    · exact Or.inr ⟨trivial, f, distinct, fun i => ⟨(infected i).1, ih _ (infected i).2⟩⟩

/-- On `[n]^(k+1)`, an already filled adjacent slice lets every infection
from the ordinary `k`-neighbour process in the next slice take place. -/
theorem box_slice_growth {k n : Nat} (front back : Fin n)
    (adjacent : front.val + 1 = back.val ∨ back.val + 1 = front.val)
    (initial : Site (k+1) n → Prop) (seeds : Site k n → Prop)
    (base : ∀ x, closure boxAdj (k+1) initial (slice back x))
    (seed : ∀ x, seeds x → initial (slice front x))
    (x : Site k n) (hx : closure boxAdj k seeds x) :
    closure boxAdj (k+1) initial (slice front x) := by
  obtain ⟨t, ht⟩ := hx
  apply faceRound_lift (r := k) (adj := boxAdj) (adj' := boxAdj)
    (active := fun _ => True) (seeds := seeds) (ready := closure boxAdj (k+1) initial)
    (slice front) (slice_injective front) (slice_edge front)
    (fun y hy => closure_contains_seed _ (seed y hy))
    (fun y _ => closure_closed boxAdj (k+1) initial (slice front y)) ?_ t x
    (round_is_active t x ht)
  intro y _
  refine ⟨slice back y, ⟨0, ?_, adjacent⟩, base y, ?_⟩
  · intro j
    exact Fin.cases (fun h => False.elim (h rfl)) (fun _ _ => rfl) j
  · intro z _ h
    have heq : back = front := congrFun h 0
    have hv := congrArg (fun v : Fin n => v.val) heq
    omega

/-- A fixed schedule of face tests fills all its faces when each test may
use any sites filled during the preceding steps. -/
theorem scheduled_faces {V : Type} (faces : Nat → V → Prop) (ready : V → Prop)
    (lift : ∀ t, (∀ i, i < t → ∀ x, faces i x → ready x) → ∀ x, faces t x → ready x) :
    ∀ t x, faces t x → ready x := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih => exact lift t ih

/-! Tracking the number of face steps in Proposition 3.3 and Lemma 3.5. -/

/-- The mean deficit is at most the signed allowance
`(plus - minus)/(a+b)`, for seed density `a/(a+b)`. -/
def atBaseDeficit (a b plus minus k ell : Nat) : Prop :=
  k * (a+b) + minus ≤ (k+k+ell) * a + plus

/-- After `j` face steps, the scaled deficit has decreased by exactly
`j*b`. Each step preserves `k+ell` and saves healthy probability `b/(a+b)`. -/
theorem deficit_after_steps (a b plus minus k ell j : Nat) :
    atBaseDeficit a b plus minus k (ell+j) ↔
      atBaseDeficit a b (plus+j*b) minus (k+j) ell := by
  simp only [atBaseDeficit, Nat.add_mul, Nat.mul_add]
  omega

/-- Stop at the first base pair encountered along `(k,ℓ) ↦ (k−1,ℓ+1)`. -/
def stepsToBase (base : Nat → Nat → Prop) [DecidableRel base] : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, ell => if base (k+1) ell then 0 else stepsToBase base k (ell+1) + 1

theorem stepsToBase_le (base : Nat → Nat → Prop) [DecidableRel base] (k ell : Nat) :
    stepsToBase base k ell ≤ k := by
  induction k generalizing ell with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    by_cases h : base (k+1) ell
    · simp [stepsToBase, h]
    · simp only [stepsToBase, if_neg h]
      exact Nat.succ_le_succ (ih (ell+1))

theorem stepsToBase_hit (base : Nat → Nat → Prop) [DecidableRel base]
    (base_zero : ∀ ell, base 0 ell) (k ell : Nat) :
    base (k - stepsToBase base k ell) (ell + stepsToBase base k ell) := by
  induction k generalizing ell with
  | zero => simpa [stepsToBase] using base_zero ell
  | succ k ih =>
    by_cases h : base (k+1) ell
    · simp [stepsToBase, h]
    · simp only [stepsToBase, if_neg h]
      have old := ih (ell+1)
      have hk : (k+1) - (stepsToBase base k (ell+1) + 1) =
          k - stepsToBase base k (ell+1) := by omega
      have hell : ell + (stepsToBase base k (ell+1) + 1) =
          (ell+1) + stepsToBase base k (ell+1) := by omega
      rw [hk, hell]
      exact old

/-- A base hit at the proposed step bounds the first hit even if the set
of designated base pairs is arbitrary. -/
theorem stepsToBase_min (base : Nat → Nat → Prop) [DecidableRel base] (k ell j : Nat)
    (hj : j ≤ k) (hit : base (k-j) (ell+j)) : stepsToBase base k ell ≤ j := by
  induction k generalizing ell j with
  | zero => simp [stepsToBase]
  | succ k ih =>
    by_cases h : base (k+1) ell
    · simp [stepsToBase, h]
    · simp only [stepsToBase, if_neg h]
      cases j with
      | zero => simp at hit; exact False.elim (h hit)
      | succ j =>
        have hk : (k+1) - (j+1) = k-j := by omega
        have hell : ell + (j+1) = (ell+1)+j := by omega
        rw [hk, hell] at hit
        exact Nat.succ_le_succ (ih (ell+1) j (by omega) hit)

/-- The positive-part ceiling bound in Lemma 3.5, in inequality form:
any integer `j` whose saved deficit `j*b` covers the initial excess suffices. -/
theorem steps_le_of_deficit (base : Nat → Nat → Prop) [DecidableRel base]
    (a b plus minus k ell j : Nat) (hj : j ≤ k)
    (criterion : ∀ u v, atBaseDeficit a b plus minus u v → base u v)
    (enough : atBaseDeficit a b (plus+j*b) minus k ell) : stepsToBase base k ell ≤ j := by
  apply stepsToBase_min base k ell j hj
  apply criterion
  apply (deficit_after_steps a b plus minus (k-j) ell j).mpr
  have h : k-j+j = k := by omega
  simpa only [h] using enough

open Bootstrap.Bernoulli

/-- Extra coordinates after a candidate cube. -/
def rest {r : Nat} : (n : Nat) → Bits (r+n) → Bits r
  | 0, x => x
  | n+1, x => rest n (lineTail x)

/-- In this calculation `true` represents a healthy site. -/
def hasHealthy {r : Nat} : (n : Nat) → Bits (r+n) → Prop
  | 0, _ => False
  | n+1, x => x 0 = true ∨ hasHealthy n (lineTail x)

private theorem seededBlock_iff {r : Nat} (E : Bits r → Prop) (n : Nat) (seen : Bool)
    (x : Bits (r+n)) :
    seededBlock E n seen x ↔ (seen = true ∨ hasHealthy n x) ∧ E (rest n x) := by
  induction n generalizing seen with
  | zero => simp [seededBlock, hasHealthy, rest]
  | succ n ih =>
    rw [seededBlock, ih]
    cases seen <;> cases hb : x 0 <;> simp [hb, hasHealthy, rest]

def cubeFull (extra size : Nat) :
    (m i : Nat) → Bits (lineLayout extra size m) → Prop
  | 0, _, _ => False
  | m+1, 0, x => ¬ hasHealthy (r := lineLayout extra size m) size x
  | m+1, i+1, x => cubeFull extra size m i (rest size x)

theorem no_cube_iff (extra size m : Nat) (x : Bits (lineLayout extra size m)) :
    allLinesSeeded extra size m x ↔ ∀ i, i < m → ¬ cubeFull extra size m i x := by
  classical
  induction m with
  | zero => simp [allLinesSeeded]
  | succ m ih =>
    change seededBlock (allLinesSeeded extra size m) size false x ↔ _
    rw [seededBlock_iff, ih]
    constructor
    · rintro ⟨head, tail⟩ i hi
      cases i with
      | zero =>
        exact fun h => head.elim (fun he => by cases he) (fun healthy => h healthy)
      | succ i => exact tail i (by omega)
    · intro hn
      refine ⟨Or.inr ?_, fun i hi => hn (i+1) (by omega)⟩
      by_cases h : hasHealthy (r := lineLayout extra size m) size x
      · exact h
      · exact False.elim (hn 0 (by omega) h)

private theorem full_prefix_weight (a b right : Nat) (E : Bits right → Prop) (size : Nat) :
    weight a b (right+size) (fun x => ¬ hasHealthy size x ∧ E (rest size x)) =
      b^size * weight a b right E := by
  induction size with
  | zero => simp [hasHealthy, rest]
  | succ size ih =>
    change b * weight a b (right+size) (fun x =>
        ¬ ((prepend false x) 0 = true ∨ hasHealthy size (lineTail (prepend false x))) ∧
          E (rest size (lineTail (prepend false x)))) +
      a * weight a b (right+size) (fun x =>
        ¬ ((prepend true x) 0 = true ∨ hasHealthy size (lineTail (prepend true x))) ∧
          E (rest size (lineTail (prepend true x)))) = _
    simp [ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

/-- Remove a block of `size` bits preceded by `left` bits and followed by
`right` bits. All remaining bits may enter the exterior growth test. -/
def eraseCube (right size : Nat) :
    (left : Nat) → Bits (right+size+left) → Bits (right+left)
  | 0, x => rest size x
  | left+1, x => prepend (x 0) (eraseCube right size left (lineTail x))

def middleFull (right size : Nat) : (left : Nat) → Bits (right+size+left) → Prop
  | 0, x => ¬ hasHealthy size x
  | left+1, x => middleFull right size left (lineTail x)

/-- A full cube and any event determined off that cube have the exact
product probability, even when the exterior test reads every other bit. -/
theorem full_cube_and_exterior_weight (a b right size left : Nat)
    (E : Bits (right+left) → Prop) :
    weight a b (right+size+left) (fun x =>
      middleFull right size left x ∧ E (eraseCube right size left x)) =
      b^size * weight a b (right+left) E := by
  induction left with
  | zero => exact full_prefix_weight a b right E size
  | succ left ih =>
    change b * weight a b (right+size+left) (fun x =>
        middleFull right size left x ∧ E (prepend false (eraseCube right size left x))) +
      a * weight a b (right+size+left) (fun x =>
        middleFull right size left x ∧ E (prepend true (eraseCube right size left x))) =
      b^size * (b * weight a b (right+left) (fun x => E (prepend false x)) +
        a * weight a b (right+left) (fun x => E (prepend true x)))
    rw [ih (fun x => E (prepend false x)), ih (fun x => E (prepend true x)), Nat.mul_add]
    ac_rfl

/-- For a family of `m` growth failures with individual weight bounded by
`u`, their union has weight at most `m*u`. The tests may overlap. -/
theorem weight_some_lt (a b k : Nat) (E : Nat → Bits k → Prop) (m u : Nat)
    (bound : ∀ i, i < m → weight a b k (E i) ≤ u) :
    weight a b k (fun x => ∃ i, i < m ∧ E i x) ≤ m*u := by
  induction m with
  | zero => simp
  | succ m ih =>
    let F := fun x => ∃ i, i < m ∧ E i x
    have h₀ : weight a b k F ≤ m*u :=
      ih (fun i hi => bound i (by omega))
    have h₁ := bound m (by omega)
    have hu := weight_union_le a b k F (E m)
    have hinc : weight a b k (fun x => ∃ i, i < m+1 ∧ E i x) ≤
        weight a b k (fun x => F x ∨ E m x) := by
      apply weight_mono
      rintro x ⟨i, hi, hx⟩
      by_cases him : i < m
      · exact Or.inl ⟨i, him, hx⟩
      · have heq : i = m := by omega
        exact Or.inr (heq ▸ hx)
    rw [Nat.succ_mul]
    omega

/-- If a full cube with a successful test fills the target, its failure
probability is at most the exact no-nucleus probability plus the sum of
the `m` individual joint failure bounds. Here `a` is the healthy weight,
`b` is the seed weight and the total weight is `(a+b)^(extra+size*m)`. -/
theorem candidate_failure_bound (a b extra size m u : Nat)
    (fills : Bits (lineLayout extra size m) → Prop)
    (growth : Nat → Bits (lineLayout extra size m) → Prop)
    (succeeds : ∀ i, i < m → ∀ x, cubeFull extra size m i x → growth i x → fills x)
    (joint : ∀ i, i < m → weight a b _ (fun x => cubeFull extra size m i x ∧ ¬ growth i x) ≤ u) :
    weight a b _ (fun x => ¬ fills x) ≤
      ((a+b)^size - b^size)^m * (a+b)^extra + m*u := by
  classical
  let E := fun i x => cubeFull extra size m i x ∧ ¬ growth i x
  let N := allLinesSeeded extra size m
  let F := fun x => ∃ i, i < m ∧ E i x
  have h : weight a b _ (fun x => ¬ fills x) ≤ weight a b _ (fun x => N x ∨ F x) := by
    apply weight_mono
    intro x hf
    by_cases hn : ∃ i, i < m ∧ cubeFull extra size m i x
    · obtain ⟨i, hi, hfull⟩ := hn
      exact Or.inr ⟨i, hi, hfull, fun hg => hf (succeeds i hi x hfull hg)⟩
    · exact Or.inl ((no_cube_iff extra size m x).mpr (fun i hi hfull => hn ⟨i, hi, hfull⟩))
  have hu := weight_union_le a b _ N F
  have hN : weight a b _ N = _ := weight_allLinesSeeded a b extra size m
  have hF : weight a b _ F ≤ m*u := weight_some_lt a b _ E m u joint
  omega

end Bootstrap.Growth
