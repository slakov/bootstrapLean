import Bootstrap.Bernoulli
import Bootstrap.Dynamics

/-! The finite product law on the labelled sites of the graphs in the paper. -/
namespace Bootstrap

open Bernoulli

/-- The bit with index `i` is the seed at the corresponding enumerated vertex. -/
def seedsOn (xs : List V) (s : Bits xs.length) (v : V) : Prop :=
  ∃ i : Fin xs.length, xs[i] = v ∧ s i = true

theorem seedsOn_mono {xs : List V} {s t : Bits xs.length} (h : Included s t) :
    ∀ v, seedsOn xs s v → seedsOn xs t v := by
  rintro v ⟨i, hi, hs⟩
  exact ⟨i, hi, h i hs⟩

def fillEvent {d n : Nat} (adj : Site d n → Site d n → Prop)
    (s : Bits (sites n d).length) : Prop :=
  Fills adj d (seedsOn (sites n d) s)

theorem fillEvent_increasing {d n : Nat} (adj : Site d n → Site d n → Prop) :
    Increasing (fillEvent adj) := by
  intro s t h hf x
  exact closure_mono (seedsOn_mono h) x (hf x)

/-- At density `a/(a+b)`, divide this numerator by `(a+b)^(n^d)`. -/
noncomputable def fillWeight {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b : Nat) : Nat :=
  weight a b (sites n d).length (fillEvent adj)

/-- The rational cut defined by probability of filling at least one half. -/
def AtLeastHalf {d n : Nat} (adj : Site d n → Site d n → Prop) (a b : Nat) : Prop :=
  0 < a+b ∧ (a+b)^(sites n d).length ≤ 2 * fillWeight adj a b

theorem box_weight_le_torus (d n a b : Nat) :
    fillWeight (boxAdj (d := d) (n := n)) a b ≤ fillWeight (torusAdj (d := d) (n := n)) a b :=
  weight_mono fun _ hf => box_fills_torus hf

theorem box_half_implies_torus {d n a b : Nat}
    (h : AtLeastHalf (boxAdj (d := d) (n := n)) a b) : AtLeastHalf (torusAdj (d := d) (n := n)) a b :=
  ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_left 2 (box_weight_le_torus d n a b))⟩

theorem fillWeight_mono_density {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b c : Nat) : fillWeight adj a (b+c) ≤ fillWeight adj (a+c) b :=
  weight_mono_density _ _ _ _ (fillEvent adj) (fillEvent_increasing adj)

theorem atLeastHalf_mono_density {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b c : Nat) (h : AtLeastHalf adj a (b+c)) : AtLeastHalf adj (a+c) b := by
  have heq : a + (b+c) = (a+c)+b := by omega
  refine ⟨by rw [← heq]; exact h.1, ?_⟩
  rw [← heq]
  exact Nat.le_trans h.2 (Nat.mul_le_mul_left 2 (fillWeight_mono_density adj a b c))

end Bootstrap
