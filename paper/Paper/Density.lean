import Paper.RealValues

/-! Every mathlib real density in the unit interval determines a seed law,
including irrational densities and both compact-interval endpoints. -/
namespace Bootstrap.Paper
open ProductPolynomial RealCritical OneSidedReal

private noncomputable def approx (x : ℝ) (i : ℕ) : ℚ :=
  (⌊x*(2:ℝ)^i⌋₊:ℚ) / 2^i

private theorem approx_bounds {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    (0:ℝ) ≤ (approx x i:ℝ) ∧ (approx x i:ℝ) ≤ x ∧ x ≤ (approx x i:ℝ)+1/(2:ℝ)^i := by
  have h := Nat.floor_le (show 0 ≤ x*2^i by positivity)
  have u := Nat.lt_floor_add_one (x*2^i)
  simp only [approx,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).2 h,?_⟩
  rw [← add_div, le_div_iff₀ (by positivity)]
  linarith

private noncomputable def densityName (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : Name where
  val := approx x
  unit := by
    intro i
    obtain ⟨h,l,_⟩ := approx_bounds hx i
    exact ⟨by exact_mod_cast h,by exact_mod_cast l.trans hx'⟩
  cauchy := by
    intro e he
    obtain ⟨N,hN⟩ := inv_tends_zero e he
    refine ⟨N,?_⟩
    intro i j hi hj
    have si : (1:ℝ)/2^i ≤ e := by
      have t : (1:ℚ)/(2:ℚ)^i ≤ e := by simpa using hN i hi
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr t
    have sj : (1:ℝ)/2^j ≤ e := by
      have t : (1:ℚ)/(2:ℚ)^j ≤ e := by simpa using hN j hj
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr t
    obtain ⟨_,li,ui⟩ := approx_bounds hx i
    obtain ⟨_,lj,uj⟩ := approx_bounds hx j
    exact ⟨by exact_mod_cast (show (approx x i:ℝ) ≤ (approx x j:ℝ)+(e:ℝ) by linarith),
      by exact_mod_cast (show (approx x j:ℝ) ≤ (approx x i:ℝ)+(e:ℝ) by linarith)⟩

/-- Bernoulli seed density for a specified ordinary real parameter. -/
noncomputable def density (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : UnitReal :=
  Quotient.mk _ (densityName x hx hx')

private theorem below_density {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {r : ℚ} (hr : ProductPolynomial.Unit r)
    (h : (r:ℝ) ≤ x) : Le (ofRat r hr) (density x hx hx') := by
  intro e he
  obtain ⟨N,hN⟩ := inv_tends_zero e he
  refine ⟨N,fun i hi => ?_⟩
  change r ≤ approx x i+e
  have err : (1:ℝ)/2^i ≤ e := by
      have t : (1:ℚ)/(2:ℚ)^i ≤ e := by simpa using hN i hi
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr t
  exact_mod_cast (show (r:ℝ) ≤ (approx x i:ℝ)+(e:ℝ) by linarith [(approx_bounds hx i).2.2])

private theorem density_below {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {r : ℚ} (hr : ProductPolynomial.Unit r)
    (h : x ≤ (r:ℝ)) : Le (density x hx hx') (ofRat r hr) := by
  apply le_eventually (p:=densityName x hx hx') (q:=constant r hr) 0
  intro i _
  change approx x i ≤ r
  exact_mod_cast (approx_bounds hx i).2.1.trans h

/-- The representation preserves the given real number exactly. -/
@[simp] theorem value_density {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : value (density x hx hx') = x := by
  apply _root_.le_antisymm
  · by_contra! h
    obtain ⟨q,l,u⟩ := exists_rat_btwn h
    have v := (value_unit (density x hx hx')).2
    have hu : ProductPolynomial.Unit q := ⟨by exact_mod_cast hx.trans l.le,by exact_mod_cast u.le.trans v⟩
    have b := value_mono (density_below hx hx' hu l.le)
    rw [value_rat] at b
    linarith
  · by_contra! h
    obtain ⟨q,l,u⟩ := exists_rat_btwn h
    have v := (value_unit (density x hx hx')).1
    have hu : ProductPolynomial.Unit q := ⟨by exact_mod_cast v.trans l.le,by exact_mod_cast u.le.trans hx'⟩
    have b := value_mono (below_density hx hx' hu u.le)
    rw [value_rat] at b
    linarith

theorem compact_density {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) {K : ℕ} (hK : 0<K)
    (lo : 1/(K:ℝ) ≤ x) : Compact (density x hx (by linarith)) K hK := by
  constructor
  · apply below_density
    simpa [lowerBound] using lo
  · apply density_below
    simpa using hx'

/-- A strictly subcritical real density also satisfies the strict rational
cut used in the first-round asymptotic estimates. -/
theorem density_below_half {x : ℝ} (hx : 0 ≤ x) (hi : x < 1/2) :
    Below (density x hx (by linarith)) (1/2) := by
  obtain ⟨q,lo,up⟩ := exists_rat_btwn hi
  have upper : q < (1/2:ℚ) := (Rat.cast_lt (K:=ℝ)).mp (by push_cast; exact up)
  refine ⟨1/2-q,by linarith,?_⟩
  apply atMost_of_eventually (p:=densityName x hx (by linarith)) 0
  intro i _
  change approx x i ≤ 1/2-(1/2-q)
  have h : approx x i ≤ q := by exact_mod_cast (approx_bounds hx i).2.1.trans lo.le
  linarith

/-- A single integer encodes the uniform lower bounds on density and on
the proportion of physical dimensions, over the entire parameter range. -/
theorem compact_parameter {p₀ α : ℝ} (hp : 0<p₀) (hα : 0<α) :
    ∃ K : ℕ, 0<K ∧ 1/(K:ℝ) ≤ p₀ ∧ 1/(K:ℝ) ≤ α := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1/p₀) (1/α))
  have u := lt_of_le_of_lt (le_max_left _ _) hK
  have v := lt_of_le_of_lt (le_max_right _ _) hK
  have kp : (0:ℝ)<K := lt_trans (by positivity : (0:ℝ)<1/p₀) u
  refine ⟨K,by exact_mod_cast kp,(div_le_iff₀ kp).2 ?_,(div_le_iff₀ kp).2 ?_⟩
  · linarith [(div_lt_iff₀ hp).mp u]
  · linarith [(div_lt_iff₀ hα).mp v]

end Bootstrap.Paper
