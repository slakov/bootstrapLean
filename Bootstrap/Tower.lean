import Std

/-!
# Tower height and the first crossing

`iterTower k x` is the tower with bottom argument `x` from Section 2.
`height n` is the least `k` with `n ≤ tower k`. The last lemmas formalize the
passage from simultaneous lower and upper tests to the first crossing side,
including the fact that this argument works for arbitrary sets of side lengths.
-/

namespace Bootstrap

def iterTower : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => 2 ^ iterTower k x

def tower (k : Nat) : Nat := iterTower k 1

@[simp] theorem tower_zero : tower 0 = 1 := rfl
@[simp] theorem tower_succ (k : Nat) : tower (k + 1) = 2 ^ tower k := rfl

theorem iterTower_add (a b x : Nat) :
    iterTower (a + b) x = iterTower b (iterTower a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change 2 ^ iterTower (a + b) x = 2 ^ iterTower b (iterTower a x)
    rw [ih]

private theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_two]; omega

theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) :=
  lt_two_pow (tower k)

theorem le_tower_self (k : Nat) : k ≤ tower k := by
  induction k with
  | zero => omega
  | succ k ih => have h := tower_lt_succ k; omega

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · exact Nat.le_trans (ih hab) (Nat.le_of_lt (tower_lt_succ b))
    · have ha : a = b + 1 := by omega
      subst a
      exact Nat.le_refl _

theorem tower_le_iff {a b : Nat} : tower a ≤ tower b ↔ a ≤ b := by
  refine ⟨?_, tower_mono⟩
  intro h
  by_cases hab : a ≤ b
  · exact hab
  · have hba : b + 1 ≤ a := by omega
    have h₁ := tower_mono hba
    have h₂ := tower_lt_succ b
    omega

/-- Searches `0, …, b`, returning `b` when no point satisfies `P`. -/
def leastThrough (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | b + 1 =>
    let previous := leastThrough P b
    if P previous then previous else b + 1

theorem leastThrough_spec (P : Nat → Prop) [DecidablePred P] (b : Nat) :
    leastThrough P b ≤ b ∧
    ∀ k, k ≤ b → P k → P (leastThrough P b) ∧ leastThrough P b ≤ k := by
  induction b with
  | zero =>
    refine ⟨Nat.le_refl _, ?_⟩
    intro k hk hPk
    have h : k = 0 := by omega
    subst k
    exact ⟨hPk, Nat.le_refl _⟩
  | succ b ih =>
    obtain ⟨hb, hmin⟩ := ih
    by_cases hP : P (leastThrough P b)
    · simp only [leastThrough, if_pos hP]
      refine ⟨by omega, ?_⟩
      intro k hk hPk
      refine ⟨hP, ?_⟩
      by_cases hkb : k ≤ b
      · exact (hmin k hkb hPk).2
      · omega
    · simp only [leastThrough, if_neg hP]
      refine ⟨Nat.le_refl _, ?_⟩
      intro k hk hPk
      by_cases hkb : k ≤ b
      · exact False.elim (hP (hmin k hkb hPk).1)
      · have heq : k = b + 1 := by omega
        subst k
        exact ⟨hPk, Nat.le_refl _⟩

def height (n : Nat) : Nat := leastThrough (fun k => n ≤ tower k) n

theorem le_tower_height (n : Nat) : n ≤ tower (height n) :=
  ((leastThrough_spec (fun k => n ≤ tower k) n).2 n (Nat.le_refl _) (le_tower_self n)).1

theorem height_le_iff {n k : Nat} : height n ≤ k ↔ n ≤ tower k := by
  refine ⟨fun h => Nat.le_trans (le_tower_height n) (tower_mono h), ?_⟩
  intro h
  obtain ⟨hb, hmin⟩ := leastThrough_spec (fun i => n ≤ tower i) n
  by_cases hkn : k ≤ n
  · exact (hmin k hkn h).2
  · change leastThrough (fun i => n ≤ tower i) n ≤ k
    omega

@[simp] theorem height_tower (k : Nat) : height (tower k) = k := by
  apply Nat.le_antisymm
  · exact height_le_iff.mpr (Nat.le_refl _)
  · exact tower_le_iff.mp (le_tower_height (tower k))

theorem height_mono {n m : Nat} (h : n ≤ m) : height n ≤ height m :=
  height_le_iff.mpr (Nat.le_trans h (le_tower_height m))

theorem lt_height_iff {k n : Nat} : k < height n ↔ tower k < n := by
  constructor
  · intro h
    by_cases hle : n ≤ tower k
    · have := height_le_iff.mpr hle; omega
    · omega
  · intro h
    by_cases hle : height n ≤ k
    · have := height_le_iff.mp hle; omega
    · omega

theorem height_eq_succ_iff {n k : Nat} :
    height n = k + 1 ↔ tower k < n ∧ n ≤ tower (k + 1) := by
  constructor
  · intro heq
    exact ⟨lt_height_iff.mp (by omega), height_le_iff.mp (by omega)⟩
  · rintro ⟨hlo, hhi⟩
    have h₁ := lt_height_iff.mpr hlo
    have h₂ := height_le_iff.mpr hhi
    omega

/-- The minimum in the definition of `f_p(d)`, with an arbitrary crossing test `P`. -/
def IsFirstSide (P : Nat → Prop) (f : Nat) : Prop :=
  3 ≤ f ∧ P f ∧ ∀ n, 3 ≤ n → P n → f ≤ n

theorem exists_firstSide {P : Nat → Prop} (hex : ∃ n, 3 ≤ n ∧ P n) :
    ∃ f, IsFirstSide P f := by
  classical
  obtain ⟨b, hb⟩ := hex
  let Q := fun n => 3 ≤ n ∧ P n
  obtain ⟨hle, hmin⟩ := leastThrough_spec Q b
  obtain ⟨hQ, _⟩ := hmin b (Nat.le_refl _) hb
  refine ⟨leastThrough Q b, hQ.1, hQ.2, ?_⟩
  intro n hn hPn
  by_cases hnb : n ≤ b
  · exact (hmin n hnb ⟨hn, hPn⟩).2
  · omega

theorem firstSide_unique {P : Nat → Prop} {a b : Nat}
    (ha : IsFirstSide P a) (hb : IsFirstSide P b) : a = b :=
  Nat.le_antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

/-- The two side-length tests in Corollaries 1.2 and 4.2 imply both brackets. -/
theorem firstCrossing_bracket {P : Nat → Prop} {lo hi : Nat}
    (lower : ∀ n, 3 ≤ n → n ≤ tower lo → ¬ P n)
    (valid : 3 ≤ tower hi) (upper : P (tower hi)) :
    ∃ f, IsFirstSide P f ∧ tower lo < f ∧ f ≤ tower hi ∧ lo < height f ∧ height f ≤ hi := by
  obtain ⟨f, hf⟩ := exists_firstSide (P := P) ⟨tower hi, valid, upper⟩
  have hlo : tower lo < f := by
    by_cases h : f ≤ tower lo
    · exact False.elim (lower f hf.1 h hf.2.1)
    · omega
  have hhi := hf.2.2 (tower hi) valid upper
  exact ⟨f, hf, hlo, hhi, lt_height_iff.mpr hlo, height_le_iff.mpr hhi⟩

/-! Clearing denominators gives an exact integer form of the mean-support
calculation. Write `d = h + s` and `p = a / (2a + c)`. The remaining
neighbour count is `h + 2s`. The parameterization covers every rational
density strictly between zero and one half with `a,c > 0`. -/

/-- The expected number of supporting neighbours, multiplied by the
denominator of the seed density. -/
def supportNumerator (h s a c : Nat) : Nat :=
  h * (a + a + c) + (h + s + s) * a

/-- Mean support reaches `d` precisely when `p ≥ pρ`. Here the right side
is the cross-multiplied comparison with `pρ = s / (h + 2s)`. -/
theorem support_reaches_iff_density (h s a c : Nat) :
    (h + s) * (a + a + c) ≤ supportNumerator h s a c ↔
      s * (a + a + c) ≤ (h + s + s) * a := by
  unfold supportNumerator
  rw [Nat.add_mul]
  omega

/-- The inverse comparison is `h / d ≥ c / (a + c) = ρ_p`. -/
theorem density_test_iff_height_test (h s a c : Nat) :
    s * (a + a + c) ≤ (h + s + s) * a ↔
      (h + s) * c ≤ h * (a + c) := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- The exact mean balance on both sides of the curve. -/
theorem support_at_balance_iff (h s a c : Nat) :
    supportNumerator h s a c = (h + s) * (a + a + c) ↔ h * a = s * c := by
  unfold supportNumerator
  simp only [Nat.mul_add, Nat.add_mul]
  omega

/-- The density `1/4` corresponds to height fraction `2/3`. -/
theorem quarter_support_iff (h s : Nat) :
    (h + s) * 4 ≤ supportNumerator h s 1 2 ↔ 2 * (h + s) ≤ 3 * h := by
  change (h + s) * (1 + 1 + 2) ≤ supportNumerator h s 1 2 ↔ _
  rw [support_reaches_iff_density, density_test_iff_height_test]
  omega

end Bootstrap
