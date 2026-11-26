import Bootstrap.LinearUpper
import Bootstrap.UniformUpper

/-! Ordinary boxes above density one half. The fixed-dimensional sharp
rate and the high-dimensional two-round estimate apply simultaneously to
all sides at or above the given linear slope. -/
namespace Bootstrap.Upper

open Bernoulli

private theorem above_positive (a b : Nat) (hb : 0<b) (high : b<a) :
    ∃ D, ∀ d n, D≤d → d≤n → AtLeastHalf (boxAdj (d:=d) (n:=n)) a b := by
  have gap : 2^1*b^1<(a+b)^1 := by simp only [Nat.pow_one]; omega
  obtain ⟨D,small⟩  := LinearUpper.linear_failure a b 2 1 1 (by omega) hb (by decide) (by decide) (by omega) gap
  refine ⟨D,?_⟩
  intro d n hd hn
  have bound := small d n hd (by simpa using hn)
  have split := weight_add_compl a b (sites n d).length (fillEvent boxAdj)
  rw [←sites_length n d] at bound
  refine ⟨by omega,?_⟩
  unfold fillWeight
  omega

/-- Every fixed rational density strictly above one half exceeds the
median filling cut on every ordinary side `n≥d`, uniformly for large `d`. -/
theorem box_above_half : AboveHalf .box := by
  intro a b high
  by_cases hb : 0<b
  · obtain ⟨D,large⟩ := above_positive a b hb high
    exact ⟨D,fun d n hd hn => large d n hd (hn.2 rfl)⟩
  · have eq : b=0 := by omega
    subst b
    obtain ⟨D,large⟩ := above_positive 2 1 (by decide) (by decide)
    refine ⟨D,fun d n hd hn => ?_⟩
    exact atLeastHalf_mono_rational boxAdj 2 1 a 0 (by omega) (by omega) (large d n hd (hn.2 rfl))

end Bootstrap.Upper
