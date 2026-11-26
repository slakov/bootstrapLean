import Bootstrap.ShortBoxes

/-! The parallel-line lower bound at linear side length in the ordinary box.
All density and slope comparisons use integers with denominators cleared. -/
namespace Bootstrap.Bernoulli

private theorem ratios_mono {x y l u : Nat} (hxy : x ≤ y) (hlu : l ≤ u) :
    y^l*x^u ≤ y^u*x^l := by
  have he : u = l+(u-l) := by omega
  have hh := Nat.mul_le_mul_left (y^l*x^l) (Nat.pow_le_pow_left hxy (u-l))
  calc
    _ = (y^l*x^l)*x^(u-l) := by rw [Nat.mul_assoc, ← Nat.pow_add, ← he]
    _ ≤ _ := hh
    _ = _ := by rw [show y^u=y^l*y^(u-l) by rw [← Nat.pow_add, ← he]]; ac_rfl

theorem amplify_blocks (w B z : Nat) (gap : w < B) (hz : 0 < z) :
    ∃ K, 0 < K ∧ ∀ d, z^(d/K)*w^d ≤ B^d := by
  let K := z*B
  have hp : 0 < B := by omega
  have hK : 0 < K := Nat.mul_pos hz hp
  have hadd : w+(B-w)=B := by omega
  have hd : 1 ≤ B-w := by omega
  have step : z*w^K ≤ B^K := by
    apply Nat.le_of_lt
    have hi := disjoint_trials_rare (u := w) (v := B-w) (m := K) (C := z)
      (by omega) (by
        rw [hadd]
        exact Nat.le_trans (Nat.le_refl K) (by simpa using Nat.mul_le_mul_left K hd))
    rwa [hadd] at hi
  refine ⟨K, hK, fun d => ?_⟩
  have power (u : Nat) : (u^K)^(d/K) * u^(d%K) = u^d := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  calc
    _ = (z*w^K)^(d/K)*w^(d%K) := by
      rw [Nat.mul_pow, Nat.mul_assoc, power]
    _ ≤ (B^K)^(d/K)*B^(d%K) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left step _) (Nat.pow_le_pow_left (Nat.le_of_lt gap) _)
    _ = _ := power B

/-- At density `p=a/(a+b)` and slope `s/t`, the condition
`(a+b)^s < 2^t b^s` says exactly that `p < 1 - 2^(-t/s)` for positive
`s,t`. There is a constant `K` depending only on these four integers
such that the filling probability is less than `2^(-⌊d/K⌋)` whenever
`t n ≤ s d` in dimension `d+1`. -/
theorem linear_box_filling_exponentially_small (a b s t : Nat) (hb : 0 < b)
    (ht : 0 < t) (gap : (a+b)^s < 2^t*b^s) :
    ∃ K, 0 < K ∧ ∀ d n, 2 ≤ n → t*n ≤ s*d →
      2^(d/K) * fillWeight (boxAdj (d := d+1) (n := n)) a b < (a+b)^(n^(d+1)) := by
  obtain ⟨K,hK,boost⟩ := amplify_blocks ((a+b)^s) (2^t*b^s) (2^t) gap (Nat.two_pow_pos _)
  refine ⟨K,hK,fun d n hn hside => ?_⟩
  apply box_fillWeight_rare a b d n (2^(d/K)) hn (by omega)
  let C := 2^(d/K)
  let A := a+b
  have hC : C^t = (2^t)^(d/K) := by dsimp [C]; rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have scale : C^t*A^(s*d) ≤ 2^(t*d)*b^(s*d) := by
    have h := boost d
    dsimp only [A]
    rw [hC, Nat.pow_mul (a+b) s d, Nat.pow_mul 2 t d, Nat.pow_mul b s d]
    simpa only [Nat.mul_pow] using h
  have rr := ratios_mono (show b ≤ A by dsimp [A]; omega) hside
  have positive := Nat.pow_pos (n := s*d) hb
  have hh : (C^t*A^(t*n))*b^(s*d) ≤ (2^(t*d)*b^(t*n))*b^(s*d) := calc
    _ = C^t*(A^(t*n)*b^(s*d)) := by ac_rfl
    _ ≤ C^t*(A^(s*d)*b^(t*n)) := Nat.mul_le_mul_left _ rr
    _ = (C^t*A^(s*d))*b^(t*n) := by ac_rfl
    _ ≤ (2^(t*d)*b^(s*d))*b^(t*n) := Nat.mul_le_mul_right _ scale
    _ = _ := by ac_rfl
  have cleaned := (Nat.mul_le_mul_right_iff positive).mp hh
  have hp : (C*A^n)^t ≤ (2^d*b^n)^t := by
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n t, Nat.mul_comm d t] using cleaned
  apply Classical.byContradiction
  intro h
  have higher : 2^d*b^n < C*A^n := Nat.lt_of_not_ge h
  exact Nat.not_lt_of_ge hp (Nat.pow_lt_pow_left higher (by omega))

/-- The ordinary-box critical density is eventually above every fixed
rational density satisfying the linear empty-line obstruction. The
assumption on `n` holds whenever its limiting aspect ratio is strictly
less than `s/t`. -/
theorem linear_box_below_half (a b s t : Nat) (hb : 0 < b) (ht : 0 < t)
    (gap : (a+b)^s < 2^t*b^s) (n : Nat → Nat)
    (hn : ∀ d, 2 ≤ n d) (hside : ∃ D, ∀ d, D ≤ d → t*n d ≤ s*d) :
    ∃ D, ∀ d, D ≤ d → ¬ AtLeastHalf (boxAdj (d := d+1) (n := n d)) a b := by
  obtain ⟨K,hK,hh⟩ := linear_box_filling_exponentially_small a b s t hb ht gap
  obtain ⟨D,hD⟩ := hside
  refine ⟨max D K, fun d hd hmed => ?_⟩
  have hd1 : D ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
  have hd2 : K ≤ d := Nat.le_trans (Nat.le_max_right _ _) hd
  have hdiv : 1 ≤ d/K := by
    apply (Nat.le_div_iff_mul_le hK).2
    simpa using hd2
  have hpow : 2 ≤ 2^(d/K) := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hdiv
  have total := hmed.2
  rw [sites_length] at total
  exact Nat.not_le_of_lt (hh d (n d) (hn d) (hD d hd1))
    (Nat.le_trans total (Nat.mul_le_mul_right _ hpow))

end Bootstrap.Bernoulli
