import Bootstrap.LinearLower

namespace Bootstrap.Absorb

/-- Absorb the entropy cost of the deterministic leaf families (quadratic in
dimension) into a strict exponential tilt applied to a cubic incidence mass. -/
theorem absorb_cubic (u B K : Nat) (hu : 0<u) (hB : 0<B) :
    ∃ c s₀, 0<c ∧ ∀ s d W Z N, s₀ ≤ s → d ≤ K*s →
      (W^6)^B*(u+1)^(6*s^3) ≤ ((2^((2*d)*(2*d)))^6)^B*Z^(N*6*B)*u^(6*s^3) →
      2^(s^3/c)*W ≤ Z^N := by
  obtain ⟨A, hA, boost⟩ := Bernoulli.amplify_blocks u (u+1) 2 (by omega) (by decide)
  let c := 2*(A*B)
  refine ⟨c, 8*(A*B)*(K*K), Nat.mul_pos (by decide) (Nat.mul_pos hA hB), ?_⟩
  intro s d W Z N hs hd H
  let r := s^3/c
  let e := (2*d)*(2*d)
  let l := 6*B
  have h₁ : c*r ≤ s^3 := Nat.mul_div_le _ _
  have h₂ : c*e ≤ s^3 := by
    have hh := Nat.mul_le_mul hd hd
    calc
      _ = (8*(A*B))*(d*d) := by dsimp [c,e]; grind
      _ ≤ (8*(A*B))*((K*s)*(K*s)) := Nat.mul_le_mul_left _ hh
      _ = (8*(A*B)*(K*K))*(s*s) := by ac_rfl
      _ ≤ s*(s*s) := Nat.mul_le_mul_right _ hs
      _ = _ := by grind
  have hslope : A*(l*(r+e)) ≤ 6*s^3 := by
    have hh := Nat.add_le_add h₁ h₂
    have hbase : c*r+c*e = 2*((A*B)*(r+e)) := by
      dsimp [c]; rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    rw [hbase] at hh
    have hhalf : (A*B)*(r+e) ≤ s^3 := by omega
    calc
      _ = 6*((A*B)*(r+e)) := by dsimp [l]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hhalf
  have hrate : l*(r+e) ≤ 6*s^3/A := (Nat.le_div_iff_mul_le hA).mpr (by
    simpa only [Nat.mul_comm A] using hslope)
  have hpow : 2^(l*(r+e))*u^(6*s^3) ≤ (u+1)^(6*s^3) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hrate)) (boost _)
  have ht := Nat.le_trans (Nat.mul_le_mul_left ((W^6)^B) hpow) H
  let factor := 2^(l*e)*u^(6*s^3)
  have hfac : 0 < factor := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hu)
  have heq : ((W^6)^B)*(2^(l*(r+e))*u^(6*s^3)) = (2^r*W)^l*factor := by
    dsimp [factor, l]
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul W, ← Nat.pow_mul 2 r]
    rw [Nat.mul_comm r (6*B)]
    ac_rfl
  have heq' : ((2^e)^6)^B * Z^(N*6*B) * u^(6*s^3) = (Z^N)^l*factor := by
    dsimp [l,factor]
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc N,
      Nat.mul_comm e (6*B)]
    ac_rfl
  change ((W^6)^B)*(2^(l*(r+e))*u^(6*s^3)) ≤ ((2^e)^6)^B*Z^(N*6*B)*u^(6*s^3) at ht
  rw [heq, heq'] at ht
  have hfinal := Nat.le_of_mul_le_mul_right ht hfac
  by_cases h : 2^r*W ≤ Z^N
  · exact h
  · have hl : l ≠ 0 := by dsimp [l]; omega
    exact False.elim (Nat.not_lt_of_ge hfinal (Nat.pow_lt_pow_left (by omega) hl))


theorem square_le_two_pow (n : Nat) (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n=3
    · subst n; decide
    · have h := ih (by omega)
      have hm := Nat.mul_le_mul_right n (show 3 ≤ n by omega)
      rw [Nat.pow_succ, Nat.mul_two]
      simp only [Nat.succ_mul, Nat.mul_succ]
      omega

/-- A fixed polynomial prefactor costs an arbitrarily small linear exponent.
This is the linear-factor case; taking powers gives each fixed degree. -/
theorem linear_le_two_pow (K m : Nat) (hm : 0 < m) :
    ∃ S, ∀ s, S ≤ s → K*s+1 ≤ 2^(s/m) := by
  let T := K*m
  refine ⟨m*(2*T+4), ?_⟩
  intro s hs
  let q := s/m
  have hq : 2*T+4 ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm m] using hs)
  have hS : s ≤ m*(q+1) := by
    have hrem := Nat.mod_lt s hm
    have hd := Nat.div_add_mod s m
    change s ≤ m*(s/m+1)
    rw [Nat.mul_succ]
    omega
  have hlin := Nat.mul_le_mul_left K hS
  rw [← Nat.mul_assoc, Nat.mul_succ] at hlin
  change K*s ≤ T*q + T at hlin
  have hh := Nat.mul_le_mul_right q (show T+1 ≤ q by omega)
  rw [Nat.succ_mul] at hh
  exact Nat.le_trans (by omega) (square_le_two_pow q (by omega))

theorem absorb_linear (u B K : Nat) (hu : 0<u) (hB : 0<B) :
    ∃ c s₀, 0<c ∧ ∀ s d W Z N, s₀ ≤ s → d ≤ K*s →
      (W^6)^B*(u+1)^(6*s) ≤ ((2*d+1)^6)^B*Z^(N*6*B)*u^(6*s) →
      2^(s/c)*W ≤ Z^N := by
  obtain ⟨A, hA, boost⟩ := Bernoulli.amplify_blocks u (u+1) 2 (by omega) (by decide)
  let c := 2*(A*B)
  have hc : 0 < c := Nat.mul_pos (by decide) (Nat.mul_pos hA hB)
  obtain ⟨S, hS⟩ := linear_le_two_pow (2*K) c hc
  refine ⟨c, S, hc, ?_⟩
  intro s d W Z N hs hd H
  let r := s/c
  let l := 6*B
  have h₁ : c*r ≤ s := Nat.mul_div_le _ _
  have hrate : l*(r+r) ≤ 6*s/A := (Nat.le_div_iff_mul_le hA).mpr (by
    calc
      (l*(r+r))*A = 6*(c*r) := by dsimp [c,l]; grind
      _ ≤ _ := Nat.mul_le_mul_left _ h₁)
  have hcost : 2*d+1 ≤ 2^r := Nat.le_trans
    (show 2*d+1 ≤ (2*K)*s+1 by have h := Nat.mul_le_mul_left 2 hd; rw [← Nat.mul_assoc] at h; omega)
    (hS s hs)
  have hpow : 2^(l*(r+r))*u^(6*s) ≤ (u+1)^(6*s) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hrate)) (boost _)
  have upper := Nat.le_trans (Nat.mul_le_mul_left ((W^6)^B) hpow) H
  let factor := 2^(l*r)*u^(6*s)
  have hp : 0 < factor := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hu)
  have hbnd : ((2*d+1)^6)^B ≤ 2^(l*r) := by
    have h := Nat.pow_le_pow_left hcost (6*B)
    rw [← Nat.pow_mul 2] at h
    rw [← Nat.pow_mul, show l*r = r*(6*B) by dsimp [l]; ac_rfl]
    exact h
  have hh := Nat.le_trans upper
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (Z^(N*6*B)) hbnd))
  have hlhs : (W^6)^B*(2^(l*(r+r))*u^(6*s)) = (2^r*W)^l*factor := by
    dsimp [factor, l]
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul W, ← Nat.pow_mul 2 r, Nat.mul_comm r (6*B)]
    ac_rfl
  have hrhs : 2^(l*r)*Z^(N*6*B)*u^(6*s) = (Z^N)^l*factor := by
    dsimp [factor,l]; rw [← Nat.pow_mul, Nat.mul_assoc N]; ac_rfl
  rw [hlhs, hrhs] at hh
  have hfinal := Nat.le_of_mul_le_mul_right hh hp
  by_cases h : 2^r*W ≤ Z^N
  · exact h
  · have hl : l ≠ 0 := by dsimp [l]; omega
    exact False.elim (Nat.not_lt_of_ge hfinal (Nat.pow_lt_pow_left (by omega) hl))

end Bootstrap.Absorb
