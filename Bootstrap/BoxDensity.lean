import Bootstrap.Absorb
import Bootstrap.Density
import Bootstrap.CanonicalLines

/-! Probability couplings in the box part of Theorem 1.3. -/
namespace Bootstrap

open Bernoulli

private theorem getIndex_inj {n d : Nat} {i j : Fin (sites n d).length}
    (h : (sites n d)[i] = (sites n d)[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.mp (sites_nodup n d)
  by_cases h₁ : i.val < j.val
  · exact ((hp _ _ i.isLt j.isLt h₁) h).elim
  by_cases h₂ : j.val < i.val
  · exact ((hp _ _ j.isLt i.isLt h₂) h.symm).elim
  exact Fin.ext (by omega)

/-- The law of the embedded seeds is exactly the law on the smaller box;
the larger torus dominates all subsequent updates. -/
theorem newlyInfected_box_le_larger_torus {d n m : Nat} (h : n ≤ m)
    (a b : Nat) (x : Site d n) :
    weight a b (sites n d).length (newlyInfected boxAdj x) * (a+b)^(m^d-n^d) ≤
      weight a b (sites m d).length (newlyInfected torusAdj (embedSide h x)) := by
  let π (i : Fin (sites n d).length) := siteIndex (embedSide h ((sites n d)[i]))
  have inj (i j) (hh : π i = π j) : i = j := by
    apply getIndex_inj
    apply embedSide_injective (h := h)
    have hE := congrArg (fun t : Fin (sites m d).length => (sites m d)[t]) hh
    simpa only [π, siteIndex_spec] using hE
  have hp' := weight_projection a b _ _ π inj (newlyInfected boxAdj x)
  have hpow : (a+b)^(m^d-n^d) = (a+b)^((sites m d).length-(sites n d).length) := by
    rw [sites_length, sites_length]
  rw [hpow, ← hp']
  apply weight_mono
  intro s hs
  apply new_box_infection_embeds h _ _ hs
  intro y
  rw [seedsOn_iff_siteIndex, seedsOn_iff_siteIndex]
  change s (siteIndex (embedSide h y)) = true ↔ s (siteIndex (embedSide h ((sites n d)[siteIndex y]))) = true
  rw [siteIndex_spec]

theorem newlyInfected_box_bound {d n m : Nat} (h : n ≤ m) (a b F : Nat)
    (hab : 0 < a+b) (x : Site d n)
    (torus : F * weight a b (sites m d).length (newlyInfected torusAdj (embedSide h x)) ≤ (a+b)^(m^d)) :
    F * weight a b (sites n d).length (newlyInfected boxAdj x) ≤ (a+b)^(n^d) := by
  have hle := newlyInfected_box_le_larger_torus h a b x
  have hmul := Nat.le_trans (Nat.mul_le_mul_left F hle) torus
  rw [← Nat.mul_assoc] at hmul
  have hsize := Nat.pow_le_pow_left h d
  have he : (a+b)^(m^d) = (a+b)^(n^d)*(a+b)^(m^d-n^d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hsize]
  rw [he] at hmul
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hab)

theorem eventual_poly_le_two_pow (K k : Nat) :
    ∃ D, ∀ n, D ≤ n → K*(n+1)^k ≤ 2^n := by
  obtain ⟨S,hS⟩ := Absorb.linear_le_two_pow 1 (k+1) (by omega)
  refine ⟨max S K, ?_⟩
  intro n hn
  have hbase : n+1 ≤ 2^(n/(k+1)) := by simpa using hS n (by omega)
  have hK : K ≤ 2^(n/(k+1)) := by omega
  calc
    _ ≤ 2^(n/(k+1))*(2^(n/(k+1)))^k := Nat.mul_le_mul hK (Nat.pow_le_pow_left hbase _)
    _ = 2^((k+1)*(n/(k+1))) := by rw [Nat.mul_comm (k+1), Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

/-- On the ordinary two-site-side box, the disjoint empty-line obstruction
already gives the cubic failure estimate used in Theorem 1.3. -/
theorem binary_box_filling_small (a b : Nat) (hb : 0 < b) :
    ∃ D, ∀ d, D ≤ d →
      2^((d+1)^3) * fillWeight (boxAdj (d := d+1) (n := 2)) a b ≤ (a+b)^(2^(d+1)) := by
  let T := (a+b)^2
  let u := T-b^2
  have hl : u < T := by
    have h₁ : 0 < b^2 := Nat.pow_pos hb
    have h₂ : b^2 ≤ T := Nat.pow_le_pow_left (show b ≤ a+b by omega) _
    dsimp [u]; omega
  obtain ⟨C,hC,hboost⟩ := amplify_blocks u T 2 hl (by decide)
  obtain ⟨D,hD⟩ := eventual_poly_le_two_pow C 3
  refine ⟨D, ?_⟩
  intro d hd
  have hline := box_fillWeight_empty_lines a b d 2 (by decide)
  have hvol : 2^(d+1) = 2*(2^d) := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hvol, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hline
  have hdiv : (d+1)^3 ≤ (2^d)/C := (Nat.le_div_iff_mul_le hC).mpr
    (by simpa only [Nat.mul_comm C] using hD d hd)
  calc
    _ ≤ 2^(2^d/C)*u^(2^d) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hdiv) hline
    _ ≤ T^(2^d) := hboost _
    _ = _ := by dsimp [T]; rw [← Nat.pow_mul, hvol]

end Bootstrap
