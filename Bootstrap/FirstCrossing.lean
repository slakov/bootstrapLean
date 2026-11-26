import Bootstrap.Transition

/-!
# The first crossing as a consequence of the uniform tower curve

The only probabilistic hypothesis in this module is the torus case of the
first-order uniform tower curve. Write the seed density as `a/(2a+c)`.
Its inverse height ratio is `c/(a+c)`. Arbitrary rational lower and upper
bounds on this ratio give the floor and ceiling brackets in Corollary 1.2.
-/
namespace Bootstrap

/-- The ceiling of the quotient, for positive denominator. -/
def ceilQuot (x t : Nat) : Nat := (x + (t-1)) / t

theorem ceilQuot_le_iff {x t m : Nat} (ht : 0 < t) : ceilQuot x t ≤ m ↔ x ≤ m*t := by
  have h := Nat.div_lt_iff_lt_mul (x := x+(t-1)) (y := m+1) ht
  rw [Nat.succ_mul] at h
  unfold ceilQuot
  omega

private theorem margin (q h s : Nat) (hd : 0 < h+s) :
    q*(h+s+s) < (2*q+1)*(h+s) := by
  simp only [Nat.two_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add]
  omega

private theorem lowerDensityGap (a c h s t u : Nat)
    (gap : (h+s) + t*((a+c)*h) ≤ t*(c*(h+s)))
    (slack : (a+(a+c))*(h+s+s) < u*(h+s)) :
    belowBy (u*t) ⟨a,a+(a+c)⟩ ⟨s,h+s+s⟩ := by
  have scaled := Nat.mul_le_mul_left u gap
  unfold belowBy
  dsimp
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    at scaled slack ⊢
  omega

private theorem upperDensityGap (a c h s t u : Nat)
    (gap : (h+s) + t*(c*(h+s)) ≤ t*((a+c)*h))
    (slack : (a+(a+c))*(h+s+s) < u*(h+s)) :
    belowBy (u*t) ⟨s,h+s+s⟩ ⟨a,a+(a+c)⟩ := by
  have scaled := Nat.mul_le_mul_left u gap
  unfold belowBy
  dsimp
  simp only [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]
    at scaled slack ⊢
  omega

private theorem compareProducts (t h l d b c : Nat)
    (hHt : h*t ≤ l*d) (hl : l*b < c*t) :
    d+t*(b*h) ≤ t*(c*d) := by
  have h₁ := Nat.mul_le_mul_left b hHt
  have h₂ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hl)
  simp only [Nat.succ_mul, Nat.mul_comm, Nat.mul_left_comm] at h₁ h₂ ⊢
  omega

private theorem compareProducts_upper (t h u d b c : Nat)
    (hHt : u*d ≤ h*t) (hu : c*t < u*b) :
    d+t*(c*d) ≤ t*(b*h) := by
  have h₁ := Nat.mul_le_mul_left b hHt
  have h₂ := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hu)
  simp only [Nat.succ_mul, Nat.mul_comm, Nat.mul_left_comm] at h₁ h₂ ⊢
  omega

private theorem towerCurve_parts (d n : Nat) :
    let h := min (height n) d
    let s := d-h
    towerCurve d n = ⟨s,h+s+s⟩ := by
  dsimp [towerCurve]
  have hle := Nat.min_le_right (height n) d
  congr 1
  omega

/-- For every rational interval `(l/t,u/t)` about `ρ_p` in `[0,1]`, the
least admissible side at threshold `p=a/(2a+c)` exists for every sufficiently
large dimension and lies between the indicated towers. -/
private theorem firstCrossing_below_one (uniform : UniformTowerCurve .torus)
    (a c l u t : Nat) (ha : 0 < a) (hc : 0 < c) (ht : 0 < t)
    (hl : l*(a+c) < c*t) (hu : c*t < u*(a+c)) (hu1 : u ≤ t) :
    ∃ D, ∀ d, D ≤ d → ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a (a+c)) f ∧
      tower (l*d/t) < f ∧ f ≤ tower (ceilQuot (u*d) t) ∧
      l*d/t < height f ∧ height f ≤ ceilQuot (u*d) t := by
  let q := a+(a+c)
  let scale := 2*q+1
  have hscale : 0 < scale := by dsimp [scale]; omega
  obtain ⟨D, hD⟩ := uniform (scale*t) (Nat.mul_pos hscale ht)
  refine ⟨max D (2*t+1), ?_⟩
  intro d hd
  have hdD : D ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hu0 : 0 < u := by
    by_cases h : u = 0
    · simp [h] at hu
    · omega
  let hi := ceilQuot (u*d) t
  have hhigh : u*d ≤ hi*t := (ceilQuot_le_iff ht).mp (Nat.le_refl hi)
  have hhi : hi ≤ d := (ceilQuot_le_iff ht).mpr (by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right d hu1)
  have hdud : d ≤ u*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ u by omega)
  have hi2 : 2 ≤ hi := Nat.le_of_mul_le_mul_right (by omega : 2*t ≤ hi*t) ht
  apply firstCrossing_bracket
  · intro n hn hnlo
    let h := min (height n) d
    let s := d-h
    have hle : h ≤ d := Nat.min_le_right _ _
    have hsum : h+s = d := Nat.add_sub_of_le hle
    have hlo : h ≤ l*d/t := Nat.le_trans (Nat.min_le_left _ _) (height_le_iff.mpr hnlo)
    have hHt : h*t ≤ l*d := (Nat.le_div_iff_mul_le ht).mp hlo
    have gap := compareProducts t h l d (a+c) c hHt hl
    have hb := lowerDensityGap a c h s t scale (by simpa only [hsum] using gap)
      (margin q h s (by omega))
    have hcurve : towerCurve d n = ⟨s,h+s+s⟩ := towerCurve_parts d n
    exact (hD d hdD hdpos n ⟨hn, by intro he; cases he⟩ a (a+c) (by omega)).1 (hcurve ▸ hb)
  · exact Nat.le_trans (by decide : 3 ≤ tower 2) (tower_mono hi2)
  · have hn := Nat.le_trans (by decide : 3 ≤ tower 2) (tower_mono hi2)
    let s := d-hi
    have hsum : hi+s = d := Nat.add_sub_of_le hhi
    have gap := compareProducts_upper t hi u d (a+c) c hhigh hu
    have hb := upperDensityGap a c hi s t scale (by simpa only [hsum] using gap)
      (margin q hi s (by omega))
    have hcurve : towerCurve d (tower hi) = ⟨s,hi+s+s⟩ := by
      simpa only [height_tower, Nat.min_eq_left hhi] using towerCurve_parts d (tower hi)
    exact (hD d hdD hdpos (tower hi) ⟨hn, by intro he; cases he⟩ a (a+c) (by omega)).2
      (hcurve ▸ hb)

theorem ceilQuot_mono {x y t : Nat} (ht : 0 < t) (hxy : x ≤ y) :
    ceilQuot x t ≤ ceilQuot y t :=
  (ceilQuot_le_iff ht).mpr (Nat.le_trans hxy ((ceilQuot_le_iff ht).mp (Nat.le_refl _)))

/-- Rational two-sided brackets for the first crossing, allowing an upper
height greater than the dimension. -/
theorem firstCrossing_of_uniform (uniform : UniformTowerCurve .torus)
    (a c l u t : Nat) (ha : 0 < a) (hc : 0 < c) (ht : 0 < t)
    (hl : l*(a+c) < c*t) (hu : c*t < u*(a+c)) :
    ∃ D, ∀ d, D ≤ d → ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a (a+c)) f ∧
      tower (l*d/t) < f ∧ f ≤ tower (ceilQuot (u*d) t) ∧
      l*d/t < height f ∧ height f ≤ ceilQuot (u*d) t := by
  have gap : c*t < min u t*(a+c) := by
    by_cases h : u ≤ t
    · simpa only [Nat.min_eq_left h] using hu
    · rw [Nat.min_eq_right (by omega : t ≤ u), Nat.mul_comm t (a+c)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) ht
  obtain ⟨D,hD⟩ := firstCrossing_below_one uniform a c l (min u t) t ha hc ht hl gap
    (Nat.min_le_right _ _)
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨f,hf,hlo,hhi,hHlo,hHhi⟩ := hD d hd
  have h := ceilQuot_mono ht (Nat.mul_le_mul_right d (Nat.min_le_left u t))
  exact ⟨f,hf,hlo,Nat.le_trans hhi (tower_mono h),hHlo,Nat.le_trans hHhi h⟩

/-- The height ratio of the unique first crossing converges to `c/(a+c)`.
The two inequalities are the rational form of absolute error less than
`1/m`. Existence is included in the conclusion for every large dimension. -/
theorem firstCrossing_height_limit (uniform : UniformTowerCurve .torus)
    (a c : Nat) (ha : 0 < a) (hc : 0 < c) :
    ∀ m, 0 < m → ∃ D, ∀ d, D ≤ d → 0 < d ∧
      ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a (a+c)) f ∧
        (m*c)*d < (m*(a+c))*height f + (a+c)*d ∧
        (m*(a+c))*height f < (m*c)*d + (a+c)*d := by
  intro m hm
  let b := a+c
  let t := m*b
  let l := m*c-1
  let u := m*c+1
  have hb : 0 < b := by dsimp [b]; omega
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have ht : 0 < t := Nat.mul_pos hm hb
  have hmc := Nat.mul_pos hm hc
  have hid : (m*c)*b = c*t := by dsimp [t]; ac_rfl
  have hl : l*b < c*t := by
    rw [←hid]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [l]; omega) hb
  have hu : c*t < u*b := by
    rw [←hid]
    exact Nat.mul_lt_mul_of_pos_right (by dsimp [u]; omega) hb
  obtain ⟨D,hD⟩ := firstCrossing_of_uniform uniform a c l u t ha hc ht hl hu
  refine ⟨max D (t+1), ?_⟩
  intro d hd
  have hdD : D ≤ d := by omega
  have hdt : t < d := by omega
  obtain ⟨f,hf,_,_,hlo,hhi⟩ := hD d hdD
  refine ⟨by omega, f,hf,?_⟩
  have h₀ : l*d < height f*t := (Nat.div_lt_iff_lt_mul ht).mp hlo
  have h₁ := Nat.mul_le_mul_right t hhi
  have h₂ := Nat.div_mul_le_self (u*d+(t-1)) t
  change height f*t ≤ ((u*d+(t-1))/t)*t at h₁
  have hloProd : l*d+d = (m*c)*d := by
    rw [←Nat.succ_mul]
    have : l.succ = m*c := by dsimp [l]; omega
    rw [this]
  have hhiProd : u*d = (m*c)*d + d := Nat.succ_mul _ _
  have hd2 := Nat.mul_le_mul_right d hb2
  rw [Nat.two_mul] at hd2
  change (m*c)*d < t*height f + b*d ∧ t*height f < (m*c)*d + b*d
  rw [Nat.mul_comm t (height f)]
  omega

/-- At density `1/4`, this is the displayed tower bracket for
`ε=e/t` throughout the range `0 < ε < 2/3`. -/
theorem quarter_firstCrossing (uniform : UniformTowerCurve .torus)
    (e t : Nat) (he : 0 < e) (small : 3*e < 2*t) :
    ∃ D, ∀ d, D ≤ d →
      ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) 1 3) f ∧
        tower ((2*t-3*e)*d/(3*t)) < f ∧ f ≤ tower (ceilQuot ((2*t+3*e)*d) (3*t)) ∧
        (2*t-3*e)*d/(3*t) < height f ∧ height f ≤ ceilQuot ((2*t+3*e)*d) (3*t) := by
  exact firstCrossing_of_uniform uniform 1 2 (2*t-3*e) (2*t+3*e) (3*t)
    (by decide) (by decide) (by omega) (by omega) (by omega)

end Bootstrap
