import Bootstrap.Backward
import Bootstrap.Binomial
import Bootstrap.CanonicalLines

/-! Exact first-round infection probabilities under the canonical iid seed
law. Projecting to the centre and its distinct neighbours removes all
irrelevant coordinates, also at boundaries of the ordinary box. -/

namespace Bootstrap

open Bernoulli Witness

/-- Unnormalized binomial upper tail with `m` trials and threshold `r`. -/
noncomputable def binomialTailWeight (a b m r : Nat) : Nat :=
  weight a b m (fun s => r ≤ ones m s)

theorem ones_on_list {V : Type} (p : V → Bool) (xs : List V) :
    ones xs.length (fun i => p xs[i]) = countOn (fun y => p y = true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [ones, countOn, h] <;> exact ih

theorem sample_indices_injective {d n : Nat} (xs : List (Site d n)) (hd : xs.Nodup)
    (i j : Fin xs.length) (h : siteIndex xs[i] = siteIndex xs[j]) : i = j := by
  have same : xs[i] = xs[j] := (siteIndex_spec xs[i]).symm.trans
    ((congrArg (fun k : Fin (sites n d).length => (sites n d)[k]) h).trans (siteIndex_spec xs[j]))
  apply Fin.ext
  apply List.getElem?_inj i.isLt hd
  rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
  exact congrArg some same

/-- Total weight of configurations where `x` is newly infected in round one. -/
noncomputable def firstRoundWeight {d n : Nat} (adj : Site d n → Site d n → Prop)
    (r : Nat) (x : Site d n) (a b : Nat) : Nat :=
  weight a b (sites n d).length (fun s =>
    round adj r (seedsOn (sites n d) s) 1 x ∧ ¬ seedsOn (sites n d) s x)

/-- The local formula `(1-p) Pr[Bin(deg x,p) ≥ r]`, with the common product
measure denominator cleared. It applies to any loop-free neighbourhood list. -/
theorem firstRoundWeight_eq {d n : Nat} (adj : Site d n → Site d n → Prop)
    (r : Nat) (x : Site d n) (N : List (Site d n)) (hN : ∀ y, y ∈ N ↔ adj x y)
    (huniq : N.Nodup) (hx : x ∉ N) (a b : Nat) :
    firstRoundWeight adj r x a b =
      b * binomialTailWeight a b N.length r * (a+b)^((sites n d).length-(N.length+1)) := by
  let f (i : Fin (N.length+1)) := siteIndex ((x::N)[i])
  let localEvent (s : Bits (N.length+1)) := s 0 = false ∧ r ≤ ones N.length (fun j => s j.succ)
  have inj : ∀ i j, f i = f j → i = j :=
    sample_indices_injective (x::N) (List.nodup_cons.mpr ⟨hx,huniq⟩)
  have support (A : Site d n → Prop) : HasSupport adj A r x ↔ r ≤ countOn A N := by
    have hh := hasSupport_iff_countOn (x := x) (n := r) (P := A) (N := fun _ => N) huniq
    simpa only [HasSupport, hN] using hh
  have events (s : Bits (sites n d).length) :
      (round adj r (seedsOn (sites n d) s) 1 x ∧ ¬ seedsOn (sites n d) s x) ↔
        localEvent (fun i => s (f i)) := by
    have hcount : ones N.length (fun i => s (f i.succ)) = countOn (seedsOn (sites n d) s) N := by
      rw [show (fun i => s (f i.succ)) = (fun i : Fin N.length => s (siteIndex N[i])) by rfl]
      refine (ones_on_list (fun y => s (siteIndex y)) N).trans ?_
      exact countOn_congr N (fun y _ => (seedsOn_iff_siteIndex y s).symm)
    change ((seedsOn _ s x ∨ HasSupport adj (seedsOn _ s) r x) ∧ ¬ seedsOn _ s x) ↔
      s (siteIndex x) = false ∧ r ≤ ones N.length (fun i => s (f i.succ))
    rw [hcount, support, seedsOn_iff_siteIndex]
    cases s (siteIndex x) <;> simp
  have localWeight : weight a b (N.length+1) localEvent = b * binomialTailWeight a b N.length r := by
    change b * weight a b N.length (fun s => localEvent (prepend false s)) +
      a * weight a b N.length (fun s => localEvent (prepend true s)) = _
    simp [localEvent, binomialTailWeight]
  change weight a b _ _ = _
  rw [weight_congr events, weight_projection a b _ _ f inj localEvent, localWeight]

/-- On the torus of side at least three the number of trials is `2d`. -/
theorem torus_firstRoundWeight (d n a b : Nat) (hn : 3 ≤ n) (x : Site d n) :
    firstRoundWeight torusAdj d x a b =
      b * binomialTailWeight a b (2*d) d * (a+b)^(n^d-(2*d+1)) := by
  have hx : x ∉ Backward.neighbours x := fun h =>
    torusAdj_irrefl x ((Backward.mem_neighbours hn x x).mp h)
  simpa only [Backward.neighbours_length,sites_length] using
    firstRoundWeight_eq torusAdj d x _ (Backward.mem_neighbours hn x)
      (Backward.neighbours_nodup hn x) hx a b

/-- The degree-specific first-round formula, including boundary and corner
sites of the ordinary box. -/
theorem box_firstRoundWeight (d n a b : Nat) (x : Site d n) :
    firstRoundWeight boxAdj d x a b =
      b * binomialTailWeight a b (gridNeighbours boxAdj x).length d *
        (a+b)^(n^d-((gridNeighbours boxAdj x).length+1)) := by
  classical
  have hu : (gridNeighbours boxAdj x).Nodup := List.Nodup.sublist List.filter_sublist (sites_nodup n d)
  have hx : x ∉ gridNeighbours boxAdj x := fun h => boxAdj_irrefl x (mem_gridNeighbours.mp h)
  simpa only [sites_length] using
    firstRoundWeight_eq boxAdj d x _ (fun _ => mem_gridNeighbours) hu hx a b

end Bootstrap
