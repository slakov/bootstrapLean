import Bootstrap.Multiscale
import Bootstrap.CanonicalLines

/-! Geometry and probability bridges for the profile test in the multiscale cover. -/
namespace Bootstrap.Multiscale

open Bootstrap.Witness Bootstrap.Backward Bootstrap.Rectangles Bootstrap.Bernoulli

/-- At an exterior site each occupied profile slot contributes at most one neighbour. -/
theorem profile_support {d n J : Nat} (hn : 3 ≤ n) (p : Profile d n J) (hp : ProfileProper p)
    (z : Site d n) (hz : ¬ ProfileInside p z) :
    countOn (ProfileInside p) (neighbours z) ≤ J := by
  apply Nat.le_of_not_gt
  intro high
  have hs := (torus_support_iff_count (k := J+1) hn (ProfileInside p) z).mpr high
  obtain ⟨f, inj, hf⟩ := hs
  let slot := fun i : Fin (J+1) => Classical.choose (hf i).2
  have rect (i : Fin (J+1)) : ∃ R, p (slot i) = some R ∧ Inside R (f i) := Classical.choose_spec (hf i).2
  apply Box.no_injection_succ J slot
  intro i j he
  obtain ⟨R, hRi, hfi⟩ := rect i
  obtain ⟨S, hSj, hfj⟩ := rect j
  have hRj : p (slot j) = some R := he ▸ hRi
  have hRS : R = S := Option.some.inj (hRj.symm.trans hSj)
  subst S
  exact inj _ _ (unique_entry (hp _ _ hRi) (fun h => hz ⟨_,R,hRi,h⟩) hfi hfj (hf i).1 (hf j).1)

theorem seed_half {d n : Nat} (x : Site d n) (a b : Nat) (hab : a ≤ b) :
    weight a b _ (fun s => seedSet s x)*2 ≤ (a+b)^(sites n d).length := by
  let k := (sites n d).length
  have hi : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (siteIndex x).isLt
  let I := fun (s : Bits 1) => s 0 = true
  have one : weight a b 1 I = a := by simp [I, weight]
  have projection := weight_projection a b 1 k (fun _ => siteIndex x)
    (fun i j _ => Subsingleton.elim i j) I
  have eq : weight a b k (fun s => seedSet s x) = a*(a+b)^(k-1) := by
    rw [one] at projection
    exact (weight_congr (fun s => seedsOn_iff_siteIndex x s)).trans projection
  change weight a b k (fun s => seedSet s x)*2 ≤ (a+b)^k
  rw [eq]
  calc
    _ = (a+b)^(k-1)*(2*a) := by ac_rfl
    _ ≤ (a+b)^(k-1)*(a+b) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [← Nat.pow_succ, show (k-1).succ=k by omega]

/-- At p ≤ 1/2 the late empty-background mass budget of 1/4 supplies the
3/4 single-site condition in the stopping proposition. -/
theorem barrier_three_quarters {d n h g : Nat} (x : Site d n) (a b : Nat) (hab : a ≤ b)
    (late : weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)*4 ≤
      (a+b)^(sites n d).length) :
    weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x)*4 ≤
      (a+b)^(sites n d).length*3 := by
  let seed := fun (s : Inputs d n) => seedSet s x
  let B := fun (s : Inputs d n) => barrier neighbours (seedSet s) d h g h x
  have cover : ∀ s, B s → seed s ∨ B s ∧ ¬seed s := by
    intro s hs; by_cases h : seed s
    · exact Or.inl h
    · exact Or.inr ⟨hs,h⟩
  have hu := Nat.le_trans (weight_mono (a := a) (b := b) cover)
    (weight_union_le a b _ seed (fun s => B s ∧ ¬seed s))
  have hseed := seed_half x a b hab
  change weight a b _ seed * 2 ≤ _ at hseed
  change weight a b _ (fun s => B s ∧ ¬seed s)*4 ≤ _ at late
  change weight a b _ B * 4 ≤ _
  omega

end Bootstrap.Multiscale
