import Paper.Lower
import Paper.Towers
import Bootstrap.SuperquadraticCover

/-! Fixed-generation extension stated immediately after Proposition 4.3.
The additional deficit pays for the longer outward witness. -/
namespace Bootstrap.Paper
open ProductPolynomial OneSidedReal FineLower FineScale FineInversion
open Bernoulli Witness Backward Multiscale Cover.Periodic

private def rarity (h d : ℕ) := (shiftScale d)^h/2
private def lossCoefficient (h : ℕ) := 2*h*h+2*h+64*h*(h+1)

private theorem super_rarity {h : ℕ} (hh : 5 ≤ h) (z : ℕ) :
    ∃ D, ∀ d ≥ D, z*(d*d) ≤ rarity h d := by
  obtain ⟨D,ready⟩ := shift_budgets z
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨_,large,_,_,budget,_,_,_⟩ := ready d hd
  exact budget.trans (Nat.div_le_div_right (Nat.pow_le_pow_right (by omega : 0 < shiftScale d) hh))

/-- Every fixed h ≥ 5 gives a filling exponent of order (d/log d)^(h/2),
uniformly on both graphs, with constants depending only on h. -/
theorem fixed_generations (h : ℕ) (hh : 5 ≤ h) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ K A : ℕ, ∀ hK : 0<K, ∃ D, ∀ d n H : ℕ,
    D ≤ d → 3 ≤ n → H ≤ d → n ≤ iterTower H (d^A) → ∀ p : UnitReal, Compact p K hK →
    let x := value p
    let N : ℝ := 2*d-H
    (d:ℝ)-H-N*x ≥ Real.sqrt (N*x*(1-x)*Real.log d)+C*Real.sqrt ((d:ℝ)/Real.log d) →
    ∀ g : GridKind, value (probability p (sites n d).length (fillEvent (g.adj d n))) ≤
      Real.exp (-(c*(Real.sqrt ((d:ℝ)/Real.log d))^h)) := by
  let E := lossCoefficient h
  refine ⟨10001+2*(E:ℝ),1/(128*(4:ℝ)^h),by positivity,by positivity,?_⟩
  intro K A hK
  obtain ⟨D,cover⟩ := Cover.Periodic.superquadratic_nonpercolation A h (by omega) (rarity h) (super_rarity hh)
  obtain ⟨U,uniform⟩ := FineLowerBalance.leaf_with_extra K
  obtain ⟨S,scaled⟩ := shift_bounds
  obtain ⟨P,poly⟩ := eventual_poly_le_two_pow 1 h
  obtain ⟨B,bud⟩ := shift_budgets 1
  obtain ⟨V,win⟩ := FineLowerBalance.square_window (16*h+1)
  refine ⟨D+U+S+P+B+V+1,?_⟩
  intro d n H hd hn hH size p compact x N test g
  let s := shiftScale d
  let u := 64*(h+1)*s
  let gap := 2*h+u
  let extra := h*gap+2*h
  let w := Real.sqrt ((d:ℝ)/Real.log d)
  have hp : 0<d := by omega
  obtain ⟨_,s2,sd,room,_,_,_,_⟩ := bud d (by omega)
  change 2 ≤ s at s2
  change 20*s ≤ d at sd
  have sc := scaled d (by omega)
  have bar := win d (by omega)
  have lbig : 16*h+1 ≤ L d := bar.2.1
  have bound_s : (16*h+1)*L d ≤ s := bar.2.2.1
  have sLarge : 16*h+1 ≤ s := (Nat.le_mul_of_pos_right _ (by omega : 0<L d)).trans bound_s
  have hsd : 4*(h*s) ≤ d := by
    have cap : s^2*L d ≤ 4*d := bar.2.2.2.1
    have sq := Nat.le_mul_of_pos_right (s^2) (by omega : 0<L d)
    have line := Nat.mul_le_mul_right s (show 16*h ≤ s by omega)
    nlinarith only [sq,cap,line]
  have baseRoom : 64*s ≤ u := by dsimp [u]; nlinarith [Nat.zero_le (64*h*s)]
  have readRoom : 6*(h+1)*s ≤ u := by dsimp [u]; gcongr; norm_num
  have exbd : extra ≤ E*s := by
    have small := Nat.le_mul_of_pos_right (2*h*h+2*h) (by omega : 0<s)
    dsimp only [extra,gap,u,E,lossCoefficient]
    nlinarith only [small]
  have realEx : (extra:ℝ) ≤ (E:ℝ)*s := by exact_mod_cast exbd
  have scEx := mul_le_mul_of_nonneg_left sc.2.1 (Nat.cast_nonneg (α:=ℝ) E)
  have logCondition := lower_cut_with_extra extra hp hH compact sc.1 sc.2.1 (by
    change (d:ℝ)-H-N*x ≥ _+10001*w+extra
    dsimp only [w] at *
    nlinarith only [test,realEx,scEx])
  have rCap : rarity h d ≤ 2^d := by
    apply (Nat.div_le_self _ 2).trans
    have pp := poly d (by omega)
    exact (Nat.pow_le_pow_left (show shiftScale d ≤ d+1 by change s ≤ d+1; omega) h).trans (by simpa using pp)
  have dyad : AtMost (probability p (sites n d).length (fillEvent (g.adj d n))) (1/((2^(rarity h d/16):ℕ):ℚ)) := by
    apply event_bound (above:=false) (h:=1) hK compact (Nat.two_pow_pos _)
    intro a b ha ab cap side
    have leaf0 := uniform d H a b extra (by omega) hH ha ab cap (logCondition a b ha ab cap side)
    have leaf : d*(b*binomialTailWeight a b (2*d-H) (d-h*(2*h+u)-2*h-H)) ≤ s*(a+b)^(2*d-H+1) := by
      apply le_trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left b (weight_mono ?_))) leaf0
      intro bits marks
      change _ ≤ ones _ bits at marks ⊢
      dsimp only [extra,gap]
      omega
    have transfer := cover d (by omega) n H gap a b hn hH size rCap (by omega)
      (by
        intro j hj v profile proper
        have mark := marked_generations hn hp hH (show 0<a+b by omega) s2 baseRoom readRoom
          (room.trans (Nat.mul_le_mul_right _ baseRoom)) leaf (ProfileInside profile)
          (fun z hz => (profile_support hn profile proper z hz).trans hj) h (Nat.le_refl _) v
        simp only [if_neg (show h ≠ 0 by omega)] at mark
        rw [show (a+b)^(sites n d).length=(a+b)^(n^d) by rw [sites_length]]
        apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (show 2*rarity h d ≤ s^h by dsimp [rarity,s]; omega))) mark)
      (by
        intro v
        apply barrier_three_quarters _ _ _ ab
        have mass := barrier_mass hn hp hH (show 0<a+b by omega) s2 baseRoom readRoom room leaf v
        rw [show (a+b)^(sites n d).length=(a+b)^(n^d) by rw [sites_length]]
        apply Nat.le_of_mul_le_mul_right _ hp
        dsimp only [gap]
        calc
          _ = (_*d)*4 := by ac_rfl
          _ ≤ (h*s*(a+b)^(n^d))*4 := Nat.mul_le_mul_right _ mass
          _ = (4*(h*s))*(a+b)^(n^d) := by ring
          _ ≤ _ := by simpa only [Nat.mul_comm d] using Nat.mul_le_mul_right ((a+b)^(n^d)) hsd)
    have tor := transfer.1
    simp only [Nat.one_mul]
    cases g with
    | torus => exact tor
    | box => exact (Nat.mul_le_mul_left _ (box_weight_le_torus d n a b)).trans tor
  apply dyadic_exp dyad
  have big : 32 ≤ s^h := (Nat.pow_le_pow_left s2 5).trans (Nat.pow_le_pow_right (by omega) hh)
  have fl : s^h ≤ 64*(rarity h d/16) := by dsimp only [rarity,s] at *; omega
  have flr : (s:ℝ)^h ≤ 64*((rarity h d/16:ℕ):ℝ) := by exact_mod_cast fl
  have rate := pow_le_pow_left₀ (Real.sqrt_nonneg _) sc.2.2 h
  rw [mul_pow] at rate
  change 1/(128*4^h)*w^h ≤ _
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)]
  have fin := mul_le_mul_of_nonneg_left flr (show 0 ≤ (4:ℝ)^h by positivity)
  dsimp only [w,s] at *
  nlinarith only [rate,fin]

/-- The unnumbered remark after Proposition 4.3, with the paper's real
power h/2 and constants chosen before the compact density range. -/
theorem fixed_generation_exponent (h : ℕ) (hh : 5 ≤ h) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ p₀ A : ℝ, (hp₀ : 0<p₀) → ∃ D : ℕ, ∀ d n H : ℕ,
    D ≤ d → 3 ≤ n → H ≤ d → (n:ℝ) ≤ realTower H ((d:ℝ)^A) →
    ∀ x : ℝ, (lo : p₀ ≤ x) → (hi : x ≤ 1/2) →
    let N : ℝ := 2*d-H
    (d:ℝ)-H-N*x ≥ Real.sqrt (N*x*(1-x)*Real.log d)+C*Real.sqrt ((d:ℝ)/Real.log d) →
    ∀ g : GridKind, value (probability (density x (by linarith) (by linarith))
      (sites n d).length (fillEvent (g.adj d n))) ≤ Real.exp (-c*((d:ℝ)/Real.log d)^((h:ℝ)/2)) := by
  obtain ⟨C,c,hC,hc,run⟩ := fixed_generations h hh
  refine ⟨C,c,hC,hc,?_⟩
  intro p₀ A positive
  obtain ⟨K,hK,low,_⟩ := compact_parameter positive (by norm_num : (0:ℝ)<1)
  obtain ⟨D,ready⟩ := run K ⌈A⌉₊ hK
  refine ⟨D+2,?_⟩
  intro d n H hd hn hH side x lo hi N test g
  let p := density x (positive.le.trans lo) (by linarith : x ≤ 1)
  have bound := ready d n H (by omega) hn hH (tower_side (by omega) A side) p
    (compact_density _ hi hK (low.trans lo)) (by simpa only [p,value_density,N] using test) g
  have nonneg : 0 ≤ (d:ℝ)/Real.log d := div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤d by omega)))
  have powEq : (Real.sqrt ((d:ℝ)/Real.log d))^h = ((d:ℝ)/Real.log d)^((h:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (((d:ℝ)/Real.log d)^(1/2:ℝ)) h,← Real.rpow_mul nonneg]
    congr 1; ring
  simpa only [p,powEq,neg_mul] using bound

end Bootstrap.Paper
