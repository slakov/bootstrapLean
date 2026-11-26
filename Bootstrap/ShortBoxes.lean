import Bootstrap.CanonicalLines

/-! The empty-line argument at sublinear side length. The geometric model
uses independent bits on the parallel corner lines; all remaining sites may
depend arbitrarily on these bits and on the extra independent bits. -/
namespace Bootstrap.Bernoulli

/-- Cleared-denominator bound `(1-x)^m ≤ 1/(1+mx)`. -/
theorem disjoint_trials_bound (u v m : Nat) :
    (u+v+m*v) * u^m ≤ (u+v)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (u+v+(m+1)*v)*u ≤ (u+v+m*v)*(u+v) := by
      simp only [Nat.succ_mul, Nat.add_mul, Nat.mul_add]
      rw [Nat.mul_comm u v]
      omega
    calc
      _ = ((u+v+(m+1)*v)*u) * u^m := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((u+v+m*v)*(u+v))*u^m := Nat.mul_le_mul_right _ hs
      _ = ((u+v+m*v)*u^m) * (u+v) := by ac_rfl
      _ ≤ (u+v)^(m+1) * (u+v) := Nat.mul_le_mul_right _ ih
      _ = _ := (Nat.pow_succ _ _).symm

/-- When `m v ≥ C(u+v)`, the probability that every trial misses is
strictly less than `1/C`. -/
theorem disjoint_trials_rare {u v m C : Nat} (hp : 0 < u+v)
    (h : C*(u+v) ≤ m*v) : C * u^m < (u+v)^m := by
  have H := disjoint_trials_bound u v m
  rw [Nat.pow_succ] at H
  by_cases hu : u^m = 0
  · simp [hu, Nat.pow_pos hp]
  have hs : C*(u+v) < u+v+m*v := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hs (Nat.zero_lt_of_ne_zero hu)
  have he : C*(u+v)*u^m = (C*u^m)*(u+v) := by ac_rfl
  rw [he] at hh
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh H)

/-- Quantitative bound for `[n]^(d+1)` when `2^d b^n` dominates `(a+b)^n`. -/
theorem corner_line_filling_rare (a b e d n C : Nat) (hn : 2 ≤ n) (hab : 0 < a+b)
    (h : C*(a+b)^n ≤ 2^d*b^n)
    (outside : Bits (lineLayout e n (2^d)) → Site (d+1) n → Prop) :
    C * weight a b (lineLayout e n (2^d))
        (fun x => Fills boxAdj (d+1) (cornerLineSeeds outside x)) <
      (a+b)^lineLayout e n (2^d) := by
  have hsub : (a+b)^n-b^n + b^n = (a+b)^n :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)
  have hrare := disjoint_trials_rare (u := (a+b)^n-b^n) (v := b^n) (m := 2^d)
    (C := C) (by rw [hsub]; exact Nat.pow_pos hab) (by rwa [hsub])
  rw [hsub] at hrare
  have upper := Nat.mul_le_mul_left C (parallel_corner_line_bound a b e d n hn outside)
  have small := Nat.mul_lt_mul_of_pos_right hrare (Nat.pow_pos (n := e) hab)
  rw [Nat.mul_assoc] at small
  have hpower : (a+b)^lineLayout e n (2^d) = ((a+b)^n)^(2^d)*(a+b)^e := by
    rw [lineLayout_eq, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  rw [hpower]
  exact Nat.lt_of_le_of_lt upper small

/-- A side is sublinear if every fixed integer multiple of it eventually fits
below the dimension. Using dimension `d+1` only shifts the index by one. -/
def SublinearSide (n : Nat → Nat) : Prop := ∀ K, ∃ D, ∀ d, D ≤ d → K*n d ≤ d

private theorem le_two_pow (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ, Nat.mul_two]
    omega

private theorem sublinear_many_lines (a b : Nat) (hb : 0 < b) (n : Nat → Nat)
    (hn : ∀ d, 2 ≤ n d) (hsub : SublinearSide n) (C : Nat) :
    ∃ D, ∀ d, D ≤ d → C*(a+b)^(n d) ≤ 2^d*b^(n d) := by
  obtain ⟨D,hD⟩ := hsub (a+b+C)
  refine ⟨D, fun d hd => ?_⟩
  have hdim := hD d hd
  rw [Nat.add_mul] at hdim
  have hside := hn d
  have hc : C ≤ C*n d := by
    simpa using Nat.mul_le_mul_left C (show 1 ≤ n d by omega)
  have hbase := Nat.pow_le_pow_left (le_two_pow (a+b)) (n d)
  have hnum := Nat.mul_le_mul (le_two_pow C) hbase
  rw [← Nat.pow_mul, ← Nat.pow_add] at hnum
  have he : C+(a+b)*(n d) ≤ d := by omega
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) he
  have hv : 1 ≤ b^(n d) := Nat.pow_pos hb
  exact Nat.le_trans hnum (Nat.le_trans hpow (by simpa using Nat.mul_le_mul_left (2^d) hv))

/-- For sublinear sides, the filling probability tends to zero at every
fixed rational density below one, even if every site outside the lines is
initially infected. The tail bound is uniform in all those outside states. -/
theorem sublinear_box_filling (a b : Nat) (hb : 0 < b) (n : Nat → Nat)
    (hn : ∀ d, 2 ≤ n d) (hsub : SublinearSide n) (C : Nat) :
    ∃ D, ∀ d, D ≤ d → ∀ e
      (outside : Bits (lineLayout e (n d) (2^d)) → Site (d+1) (n d) → Prop),
      C * weight a b (lineLayout e (n d) (2^d))
        (fun x => Fills boxAdj (d+1) (cornerLineSeeds outside x)) <
        (a+b)^lineLayout e (n d) (2^d) := by
  obtain ⟨D,hD⟩ := sublinear_many_lines a b hb n hn hsub C
  exact ⟨D, fun d hd e outside =>
    corner_line_filling_rare a b e d (n d) C (hn d) (by omega) (hD d hd) outside⟩

/-- A finite canonical box fails with probability at least `1-1/C`
whenever the expected number of empty parallel lines is at least `C`. -/
theorem box_fillWeight_rare (a b d s C : Nat) (hn : 2 ≤ s) (hpos : 0 < a+b)
    (h : C*(a+b)^s ≤ 2^d*b^s) :
    C*fillWeight (boxAdj (d := d+1) (n := s)) a b < (a+b)^(s^(d+1)) := by
  have hsum : (a+b)^s - b^s + b^s = (a+b)^s :=
    Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)
  have rare := disjoint_trials_rare (u := (a+b)^s-b^s) (v := b^s) (m := 2^d) (C := C)
    (by rw [hsum]; exact Nat.pow_pos hpos) (by rw [hsum]; exact h)
  rw [hsum] at rare
  have remaining := Nat.mul_lt_mul_of_pos_right rare (Nat.pow_pos (n := s^(d+1)-s*2^d) hpos)
  have hpacked : s*2^d ≤ s^(d+1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn d)
  have total : ((a+b)^s)^(2^d)*(a+b)^(s^(d+1)-s*2^d) = (a+b)^(s^(d+1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_of_le hpacked]
  rw [total] at remaining
  rw [Nat.mul_assoc] at remaining
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left C (box_fillWeight_empty_lines a b d s hn)) remaining

/-- The canonical filling probabilities of boxes of sublinear side
tend to zero for every fixed rational density `a/(a+b)<1`. -/
theorem sublinear_fillWeight (a b : Nat) (hb : 0 < b) (n : Nat → Nat)
    (hn : ∀ d, 2 ≤ n d) (hsub : SublinearSide n) (C : Nat) :
    ∃ D, ∀ d, D ≤ d →
      C * fillWeight (boxAdj (d := d+1) (n := n d)) a b < (a+b)^((n d)^(d+1)) := by
  obtain ⟨D,hD⟩ := sublinear_many_lines a b hb n hn hsub C
  refine ⟨D, fun d hd => ?_⟩
  exact box_fillWeight_rare a b d (n d) C (hn d) (by omega) (hD d hd)

/-- On the rational cut defining the critical density, `p_c → 1` for
boxes of side `2 ≤ n = o(d)`: every fixed rational below one
eventually lies below the half-filling cut. -/
theorem sublinear_box_threshold (a b : Nat) (hb : 0 < b) (n : Nat → Nat)
    (hn : ∀ d, 2 ≤ n d) (hsub : SublinearSide n) :
    ∃ D, ∀ d, D ≤ d → ¬ AtLeastHalf (boxAdj (d := d+1) (n := n d)) a b := by
  obtain ⟨D,hD⟩ := sublinear_fillWeight a b hb n hn hsub 2
  refine ⟨D, fun d hd hmedian => ?_⟩
  exact Nat.not_le_of_lt (hD d hd) (by simpa only [sites_length] using hmedian.2)

end Bootstrap.Bernoulli
