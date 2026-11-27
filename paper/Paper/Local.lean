import Paper.Upper

namespace Bootstrap.Paper
open ProductPolynomial OneSidedReal RealFine FineScale Faces

private theorem log2_bound {n : ℕ} (hn : 0<n) : (n.log2:ℝ) ≤ 2*Real.log n := by
  have e : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)
  have bound := Real.log_le_log (by positivity) e
  rw [Real.log_pow] at bound
  have half : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) n.log2)
  linarith

/-- Lemma 4.4 with natural logarithms in the hypothesis, observation time,
and one-site failure estimate, uniformly over all sites and both geometries. -/
theorem local_estimate (K : ℕ) (hK : 0<K) :
    ∃ B S : ℕ, ∀ s k ell, S ≤ s → s = k+ell → s ≤ K*k →
    ∀ p : UnitReal, Compact p K hK →
    let N : ℝ := 2*k+ell
    let x := value p
    k ≤ N*x+Real.sqrt (N*x*(1-x)*(Real.log s-B)) →
    ∃ t : ℕ, t ≤ height s+3 ∧ (t:ℝ) ≤ 17+2*Real.log (Real.log (Real.log s)) ∧
    (∀ n, 3 ≤ n → ∀ v : Site k n, value
      (modelProbability p (fun bits : Node k n ell → Bool => ¬BaseEstimate.torusProcess bits t (physical ell v)))
      ≤ Real.exp (-(Real.log s)^3/4096)) ∧
    (∀ n, 3 ≤ n → ∀ lo hi v : Site k n, (∀ i, (lo i).val < (hi i).val) → rectangle lo hi v →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) → value
      (modelProbability p (fun bits : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) bits t (physical ell v)))
      ≤ Real.exp (-(Real.log s)^3/4096)) := by
  obtain ⟨B,S,reg⟩ := Paper.local_filling K hK
  obtain ⟨D,large⟩ := LogScale.diverges 129
  refine ⟨B,S+D+1,?_⟩
  intro s k ell hs sz dim p compact N x test
  have raw := reg s k ell (by omega) sz dim p compact test
  let l := L s
  let t := FineSchedule.stages l+1
  have big : 129 ≤ l := large s (by omega)
  have bigR : (129:ℝ) ≤ l := by exact_mod_cast big
  have lb := log_bounds (n:=s) (by omega)
  change Real.log s - 1 ≤ (l:ℝ) ∧ (l:ℝ) ≤ Real.log s + 1 at lb
  have logLarge : 4 ≤ Real.log s := by linarith
  have ll : 1 ≤ Real.log (Real.log s) := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have lLog : Real.log l ≤ Real.log 2+Real.log (Real.log s) := by
    rw [← Real.log_mul (by norm_num) (by linarith : Real.log s ≠ 0)]
    exact Real.log_le_log (by positivity) (by linarith)
  have jBound := log2_bound (n:=l) (by omega)
  have jLim : ((l.log2+1:ℕ):ℝ) ≤ 5*Real.log (Real.log s) := by
    push_cast; linarith [Real.log_two_lt_d9]
  have jLog := Real.log_le_log (by positivity) jLim
  rw [Real.log_mul (by norm_num) (by linarith : Real.log (Real.log s) ≠ 0)] at jLog
  have outer := log2_bound (n:=l.log2+1) (by omega)
  have tLim : (t:ℝ) ≤ ((l.log2+1).log2:ℝ)+7 := by exact_mod_cast raw.2.1
  have log5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)
  refine ⟨t,raw.1, by linarith, ?_, ?_⟩
  all_goals
    have cap : Real.log s ≤ 2*(l:ℝ) := by linarith
    have cub := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log s) cap 3
    have bigCube : 128 ≤ l^3 := by nlinarith [Nat.pow_le_pow_left big 3]
    have fl : l^3 ≤ 256*(l^3/128) := by omega
    have flr : (l:ℝ)^3 ≤ 256*((l^3/128:ℕ):ℝ) := by exact_mod_cast fl
    have bud : (Real.log s)^3/4096 ≤ ((errorExponent s:ℕ):ℝ)/2 := by
      change _ ≤ ((l^3/128:ℕ):ℝ)/2
      linarith only [cub,flr]
  · intro n hn v
    simpa only [neg_div] using dyadic_exp (raw.2.2.1 n hn v) bud
  · intro n hn lo hi v wide hv pad
    simpa only [neg_div] using dyadic_exp (raw.2.2.2 n hn lo hi v wide hv pad) bud

/-- The simpler sufficient condition in the final sentence of Lemma 4.4. -/
theorem simpler_local_test {k ell : ℕ} {x z : ℝ} (hx : 0 ≤ x)
    (hz : 0 ≤ z) (test : (k:ℝ)-(2*k+ell)*x ≤ Real.sqrt (x*(k+ell)*z)) :
    (k:ℝ) ≤ (2*k+ell)*x+Real.sqrt ((2*k+ell)*x*(1-x)*z) := by
  by_cases low : (k:ℝ) ≤ (2*k+ell)*x
  · linarith [Real.sqrt_nonneg ((2*(k:ℝ)+ell)*x*(1-x)*z)]
  have gain := mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge low))
  have v : x*((k:ℝ)+ell) ≤ (2*k+ell)*x*(1-x) := by nlinarith only [gain]
  linarith [Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right v hz)]

end Bootstrap.Paper
