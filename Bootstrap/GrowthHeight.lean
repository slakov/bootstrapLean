import Bootstrap.Tower
import Bootstrap.ScaleGrowth
import Bootstrap.Absorb

/-! Each upward recursion step costs one level of the base-two tower.
The initial overhead is at most the height of the dimension plus two,
uniformly in the number of steps. -/
namespace Bootstrap.GrowthHeight

def radius (D r : Nat) : Nat → Nat
  | 0 => r
  | i+1 => 2^((radius D r i)^(4*D))

private theorem two_pow_ge_twice {n : Nat} (hn : 0<n) : 2*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n=0
    · subst n; decide
    · have h := ih (by omega)
      rw [Nat.pow_succ]; omega

theorem radius_two {D r i : Nat} (hr : 2≤r) : 2≤radius D r i := by
  induction i with
  | zero => exact hr
  | succ i ih =>
    have pos := Nat.pow_pos (show 0<radius D r i by omega) (n:=4*D)
    exact Nat.le_trans (by decide : 2≤2^1) (Nat.pow_le_pow_right (by decide) pos)

/-- This invariant, with double the recurrence exponent, absorbs every
later factor `8D` without spending a further tower level. -/
theorem majorize {D r H : Nat} (hD : 0<D) (hr : 2≤r) (start : r^(8*D) ≤ tower H) (i : Nat) :
    (radius D r i)^(8*D) ≤ tower (H+i) := by
  induction i with
  | zero => simpa [radius] using start
  | succ i ih =>
    let x := radius D r i
    have big : 8*D ≤ x^(4*D) := Nat.le_trans
      (by rw [show 8*D=2*(4*D) by omega]; exact two_pow_ge_twice (show 0<4*D by omega))
      (Nat.pow_le_pow_left (radius_two hr) _)
    change (2^(x^(4*D)))^(8*D) ≤ 2^tower (H+i)
    rw [←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_trans (Nat.mul_le_mul_left _ big)
    rwa [←Nat.pow_add,show 4*D+4*D=8*D by omega]

theorem padded_radius_le {D r i : Nat} (hD : 0<D) (hr : 2≤r) :
    radius D r i+2 ≤ (radius D r i)^(8*D) := by
  let x := radius D r i
  have hx : 2≤x := radius_two hr
  have twice := Nat.mul_le_mul_left x hx
  calc
    _ ≤ x*x := by dsimp only [x] at *; omega
    _ = x^2 := by simp [Nat.pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private theorem polynomial_start (A K : Nat) : ∃ D₀, ∀ D r, D₀≤D → r≤K*(D+1)^A →
    r^(8*D) ≤ tower (height D+2) := by
  obtain ⟨S,hS⟩ := ScaleGrowth.eventual_ball_budget (A+1)
  obtain ⟨T,hT⟩ := ScaleGrowth.eventual_ball_budget 3
  refine ⟨max 8 (max K (max S T)),?_⟩
  intro D r hD hr
  have h1 : r ≤ 2^(D/2) := by
    apply Nat.le_trans hr
    apply Nat.le_trans _ (hS D (by omega))
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul (by omega : K≤2*D+1)
      (Nat.pow_le_pow_left (by omega : D+1≤2*D+1) A)) (Nat.le_of_eq (Nat.mul_comm ..))
  have h2 : D/2*(8*D) ≤ 2^D := by
    calc
      _ ≤ D*(8*D) := Nat.mul_le_mul_right _ (by omega)
      _ = 8*(D*D) := by ac_rfl
      _ ≤ (2*D+1)*((2*D+1)*(2*D+1)) := Nat.mul_le_mul (by omega)
        (Nat.mul_le_mul (by omega) (by omega))
      _ = (2*D+1)^3 := by simp [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ 2^(D/2) := hT D (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^(D/2))^(8*D) := Nat.pow_le_pow_left h1 _
    _ = 2^(D/2*(8*D)) := (Nat.pow_mul ..).symm
    _ ≤ 2^(2^D) := Nat.pow_le_pow_right (by decide) h2
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (le_tower_height D))

/-- Uniform tower control for every polynomially bounded starting side,
including a fixed constant times a linear function of the dimension. -/
theorem polynomial_majorize (A K : Nat) : ∃ D₀, ∀ D r, D₀≤D → 2≤r → r≤K*(D+1)^A →
    ∀ i, (radius D r i)^(8*D) ≤ tower (height D+2+i) := by
  obtain ⟨S,hS⟩ := polynomial_start A K
  exact ⟨S+1,fun D r hD hr poly i => majorize (by omega) hr (hS D r (by omega) poly) i⟩

/-- At a strict tower-height margin the entire padded recursive box fits. -/
theorem polynomial_fits (A K : Nat) : ∃ D₀, ∀ D r, D₀≤D → 2≤r → r≤K*(D+1)^A →
    ∀ i n, height D+2+i < height n → radius D r i+2 < n := by
  obtain ⟨S,hS⟩ := polynomial_majorize A K
  exact ⟨S+1,fun D r hd hr poly i _ hn => Nat.lt_of_le_of_lt
    (Nat.le_trans (padded_radius_le (by omega) hr) (hS D r (by omega) hr poly i)) (lt_height_iff.mp hn)⟩

/-- The overhead `height D+2` is `o(d)` even for every `D ≤ L*d`. -/
theorem sublinear_overhead (C L : Nat) (hC : 0<C) : ∃ d₀, ∀ d D, d₀≤d → D≤L*d →
    C*(height D+3) ≤ d := by
  obtain ⟨S,hS⟩ := Absorb.linear_le_two_pow L (2*C) (by omega)
  refine ⟨max S (8*C),?_⟩
  intro d D hd hD
  let q := d/(2*C)
  have hq : D ≤ 2^q := by dsimp only [q]; have := hS d (by omega); omega
  have height_bound : height D ≤ q+1 := height_le_iff.mpr
    (Nat.le_trans hq (Nat.pow_le_pow_right (by decide) (le_tower_self q)))
  have quota := Nat.mul_div_le d (2*C)
  change (2*C)*q ≤ d at quota
  have hle := Nat.mul_le_mul_left C (show height D+3 ≤ q+4 by omega)
  simp only [Nat.mul_add] at hle ⊢
  rw [Nat.mul_assoc] at quota
  omega

/-- A fixed rational linear margin above the step count covers the padding
uniformly for every dimension `D ≤ L*d` past the starting cutoff. -/
theorem fits_linear_margin (A K L C : Nat) (hC : 0<C) : ∃ d₀ D₀, ∀ d D r,
    d₀≤d → D₀≤D → D≤L*d → 2≤r → r≤K*(D+1)^A →
    ∀ i n, C*height n ≥ C*i+d → radius D r i+2<n := by
  obtain ⟨S,fit⟩ := polynomial_fits A K
  obtain ⟨T,over⟩ := sublinear_overhead C L hC
  refine ⟨T,S,fun d D r hd hD upper hr poly i n gap => fit D r hD hr poly i n ?_⟩
  have hh := over d D hd upper
  let t := height D+3
  have h : C*(i+t) ≤ C*height n := by rw [Nat.mul_add]; dsimp only [t]; omega
  have := Nat.le_of_mul_le_mul_left h hC
  dsimp only [t] at this
  omega

end Bootstrap.GrowthHeight
