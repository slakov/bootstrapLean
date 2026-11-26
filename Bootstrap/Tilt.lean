import Std

/-! A strict excess over the Bernoulli mean gives a rational exponential
tilt. The proof uses the first two coefficients of positive polynomials. -/
namespace Bootstrap.Tilt

private inductive Poly where
  | const (c : Nat)
  | var
  | add (p q : Poly)
  | mul (p q : Poly)

private def ev : Poly → Rat → Rat
  | .const c, _ => c
  | .var, x => x
  | .add f g, x => ev f x + ev g x
  | .mul f g, x => ev f x * ev g x

private def c₀ : Poly → Nat
  | .const c => c
  | .var => 0
  | .add f g => c₀ f + c₀ g
  | .mul f g => c₀ f * c₀ g

private def c₁ : Poly → Nat
  | .const _ => 0
  | .var => 1
  | .add f g => c₁ f + c₁ g
  | .mul f g => c₁ f * c₀ g + c₀ f * c₁ g

private def rest : Poly → Poly
  | .const _ | .var => .const 0
  | .add f g => .add (rest f) (rest g)
  | .mul f g => .add (.mul (rest f) g)
      (.add (.mul (.add (.const (c₀ f)) (.mul .var (.const (c₁ f)))) (rest g))
        (.const (c₁ f*c₁ g)))

private theorem expand (f : Poly) (x : Rat) :
    ev f x = c₀ f + (c₁ f : Rat)*x + x*x*ev (rest f) x := by
  induction f with
  | const c => simp [ev, c₀, c₁, rest, Rat.add_zero]
  | var => simp [ev, c₀, c₁, rest, Rat.add_zero, Rat.zero_add]
  | add f g hf hg =>
    simp only [ev, c₀, c₁, rest, Rat.natCast_add]
    grind
  | mul f g hf hg =>
    simp only [ev, c₀, c₁, rest, Rat.natCast_add, Rat.natCast_mul]
    grind

private theorem nonneg (f : Poly) {x : Rat} (hx : 0 ≤ x) : 0 ≤ ev f x := by
  induction f with
  | const c => exact Rat.natCast_nonneg
  | var => exact hx
  | add f g h₁ h₂ => change 0 ≤ _ + _; grind
  | mul f g h₁ h₂ => exact Rat.mul_nonneg h₁ h₂

private theorem mono (f : Poly) {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ev f x ≤ ev f y := by
  induction f with
  | const c => exact Rat.le_refl
  | var => exact hxy
  | add f g h₁ h₂ => simp only [ev]; grind
  | mul f g h₁ h₂ =>
    have hnn := nonneg f hx
    have hnn' := nonneg g (x := y) (by grind)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h₂ hnn)
      (Rat.mul_le_mul_of_nonneg_right h₁ hnn')

private def atOne : Poly → Nat
  | .const c => c
  | .var => 1
  | .add f g => atOne f + atOne g
  | .mul f g => atOne f * atOne g

private theorem ev_one (f : Poly) : ev f 1 = (atOne f : Rat) := by
  induction f <;> simp_all [ev, atOne]

private theorem exists_separating (f g : Poly) (h₀ : c₀ f = c₀ g) (h₁ : c₁ f < c₁ g) :
    ∃ u : Nat, 0 < u ∧ ev f (1/(u : Rat)) < ev g (1/(u : Rat)) := by
  let K := atOne (rest f)
  let u := K+1
  let x : Rat := 1/(u : Rat)
  have hpos : 0 < u := by dsimp [u]; omega
  have hxpos : 0 < x := Rat.mul_pos (by decide : (0:Rat)<1) (Rat.inv_pos.mpr (Rat.natCast_lt_natCast.mpr hpos))
  have hu : (u : Rat) = K+1 := by simp [u]
  have hxu : x*(u : Rat) = 1 := by
    dsimp [x]
    have hne : (u : Rat) ≠ 0 := by have := Rat.natCast_lt_natCast.mpr hpos; grind
    grind
  have hxle : x ≤ 1 := by
    have hu' : (1:Rat) ≤ u := Rat.natCast_le_natCast.mpr hpos
    have := Rat.mul_le_mul_of_nonneg_left hu' (c := x) (by grind)
    grind
  have hr := mono (rest f) (by grind : (0:Rat) ≤ x) hxle
  rw [ev_one] at hr
  change ev (rest f) x ≤ (K : Rat) at hr
  have hxK : x*(K : Rat) < 1 := by grind
  have hbound := Rat.mul_le_mul_of_nonneg_left hr (c := x) (by grind)
  have hsmall : x*x*ev (rest f) x < x := by
    have h' : x*ev (rest f) x < 1 := by grind
    have := Rat.mul_pos hxpos ( (Rat.lt_iff_sub_pos _ _).mp h')
    grind
  have hg' := Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ x) (by grind : 0 ≤ x))
    (nonneg (rest g) (x := x) (by grind))
  have hgap : ((c₁ f : Rat) + 1) ≤ (c₁ g : Rat) := by
    have hn : c₁ f+1 ≤ c₁ g := h₁
    simpa using Rat.natCast_le_natCast.mpr hn
  have hlin := Rat.mul_le_mul_of_nonneg_right hgap (c := x) (by grind)
  refine ⟨u, hpos, ?_⟩
  change ev f x < ev g x
  rw [expand f, expand g, h₀]
  grind


private def power (p : Poly) : Nat → Poly
  | 0 => .const 1
  | n+1 => .mul (power p n) p

private theorem power_ev (p : Poly) (n : Nat) (x : Rat) : ev (power p n) x = (ev p x)^n := by
  induction n <;> simp_all [power, ev, Rat.pow_succ]

private theorem power_c₀ (p : Poly) (n : Nat) : c₀ (power p n) = (c₀ p)^n := by
  induction n <;> simp_all [power, c₀, Nat.pow_succ]

private theorem power_c₁ (p : Poly) (n : Nat) : c₁ (power p (n+1)) = (n+1)*(c₀ p)^n*c₁ p := by
  induction n with
  | zero => simp [power, c₀, c₁]
  | succ n ih =>
    change c₁ (power p (n+1))*c₀ p + c₀ (power p (n+1))*c₁ p = _
    rw [ih, power_c₀, Nat.pow_succ]
    rw [Nat.succ_mul, Nat.add_mul]
    grind

private def shifted : Poly := .add (.const 1) .var

private theorem shifted_c₁ (k : Nat) : c₁ (power shifted k) = k := by
  cases k with
  | zero => rfl
  | succ k => simp [power_c₁, shifted, c₀, c₁]

private theorem rat_mul_pow (x y : Rat) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n with
  | zero => simp [Rat.mul_one]
  | succ n ih => rw [Rat.pow_succ, ih, Rat.pow_succ x, Rat.pow_succ y]; grind

private theorem rat_pow_add (x : Rat) (n m : Nat) : x^(n+m) = x^n*x^m := by
  induction m with
  | zero => simp [Rat.mul_one]
  | succ m ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ x m]; grind

private theorem rat_pow_mul (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, rat_pow_add, ih, Rat.pow_succ]

/-- A uniform excess `R/M > a/(a+b)` admits one strictly improving
rational tilt for the read-`k` moment estimate. -/
theorem exists_improving_tilt (a b k M R : Nat) (hk : 0 < k) (hR : R ≤ M)
    (hgap : a*M < (a+b)*R) :
    ∃ u : Nat, 0 < u ∧ (b*u^k+a*(u+1)^k)^M <
      (a+b)^M*(u+1)^(k*R)*u^(k*(M-R)) := by
  cases M with
  | zero => simp_all
  | succ m =>
    let base : Poly := .add (.const b) (.mul (.const a) (power shifted k))
    let f := power base (m+1)
    let g : Poly := .mul (.const ((a+b)^(m+1))) (power shifted (k*R))
    have hc : c₀ base = a+b := by simp [base, power_c₀, shifted, c₀, Nat.add_comm]
    have hl : c₁ base = a*k := by simp [base, c₀, c₁, shifted_c₁]
    have heq : c₀ f = c₀ g := by simp [f, g, power_c₀, shifted, c₀, hc]
    have hab : 0 < a+b := by
      by_cases h : a+b = 0
      · simp [h] at hgap
      · omega
    have hlt : c₁ f < c₁ g := by
      simp only [f, g, power_c₁, hl, hc, c₁, shifted_c₁, Nat.zero_mul, Nat.zero_add, Nat.pow_succ]
      have hh := Nat.mul_lt_mul_of_pos_left hgap
        (Nat.mul_pos hk (Nat.pow_pos (n := m) hab))
      calc
        _ = (k*(a+b)^m)*(a*(m+1)) := by ac_rfl
        _ < _ := hh
        _ = _ := by ac_rfl
    obtain ⟨u, hu, H⟩ := exists_separating f g heq hlt
    refine ⟨u, hu, ?_⟩
    let U : Rat := u
    let z : Rat := 1+1/U
    have hup : 0 < U := Rat.natCast_lt_natCast.mpr hu
    have huz : U ≠ 0 := by grind
    have hprod : z*U = U+1 := by dsimp [z]; grind
    have hform : ((b:Rat)+(a:Rat)*z^k)^(m+1) < ((a+b : Nat):Rat)^(m+1)*z^(k*R) := by
      simpa only [f, g, power_ev, base, ev, shifted, Rat.natCast_pow] using H
    have ho := Rat.mul_lt_mul_of_pos_right hform (Rat.pow_pos (n := k*(m+1)) hup)
    have lhs : ((b:Rat)+(a:Rat)*z^k)^(m+1)*U^(k*(m+1)) =
        ((b:Rat)*U^k+(a:Rat)*(U+1)^k)^(m+1) := by
      rw [rat_pow_mul, ← rat_mul_pow]
      have hzu : z^k*U^k = (U+1)^k := by rw [← rat_mul_pow, hprod]
      apply congrArg (fun v : Rat => v^(m+1))
      rw [Rat.add_mul, Rat.mul_assoc, hzu]
    have hsplit : k*(m+1) = k*R + k*((m+1)-R) := by
      rw [← Nat.mul_add, show R + (m+1-R) = m+1 by omega]
    have rhs : ((a+b:Nat):Rat)^(m+1)*z^(k*R)*U^(k*(m+1)) =
        ((a+b:Nat):Rat)^(m+1)*(U+1)^(k*R)*U^(k*((m+1)-R)) := by
      rw [hsplit, rat_pow_add]
      have hzu : z^(k*R)*U^(k*R) = (U+1)^(k*R) := by rw [← rat_mul_pow, hprod]
      grind
    rw [lhs, rhs] at ho
    apply Rat.natCast_lt_natCast.mp
    simpa only [Rat.natCast_pow, Rat.natCast_add, Rat.natCast_mul] using ho

end Bootstrap.Tilt
