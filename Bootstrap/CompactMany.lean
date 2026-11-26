import Bootstrap.CompactRarity

/-! Denominator-independent component-size bounds. -/
namespace Bootstrap.LateInfections
open Bernoulli Multiscale

/-- Arbitrarily strong component-size exponential rates on a compact range of densities. -/
theorem many_uniform (H Z : Nat) (hH : 0<H) :
    ∃ L M, 0<L ∧ 2≤M ∧ ∀ f, L≤f → ∀ R, ∃ D, ∀ a b d n, CompactLaw H a b →
      D≤d → 3≤n → ∀ x : Site d n, let G:=2*(d/(8*f))
      2^(Z*d)*weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G R).length)≤
        (a+b)^(sites n d).length := by
  obtain ⟨L,hL,boost⟩:=compact_boost H (2*H) hH (by omega)
  let M:=2*L*(Z+1)+2
  refine ⟨L,M,hL,by dsimp only [M]; omega,?_⟩
  intro f hf R
  obtain ⟨D,poly⟩:=boost (2^R*H^(2*M)) R
  refine ⟨D+L,?_⟩
  intro a b d n law hd hn x
  let P:=4*a*b
  let Q:=(a+b)^2
  have ha:=law.pos
  have p:=law.subcritical
  let G:=2*(d/(8*f))
  let B:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G R).length)
  let W:=(a+b)^(sites n d).length
  let u:=d/L
  have gsmall : G≤u := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    have hm:=Nat.mul_div_le d (8*f)
    change 8*f*(d/(8*f))≤d at hm
    calc
      _ = (2*L)*(d/(8*f)) := by dsimp only [G]; ac_rfl
      _ ≤ (8*f)*(d/(8*f)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d := hm
  have budget:=poly d u (by omega) (Nat.mul_div_le _ _) a b law
  have rate : (2*d+1)^R*(P^d*H^(G+2*M))*2^u ≤ Q^d := by
    apply Nat.le_trans _ budget
    rw [Nat.mul_pow 2 H]
    have ball : (2*d+1)^R≤2^R*(d+1)^R := by rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have small:=Nat.pow_le_pow_right hH gsmall
    rw [Nat.pow_add H]
    calc
      _ = ((2*d+1)^R*H^G)*(H^(2*M)*P^d*2^u) := by ac_rfl
      _ ≤ ((2^R*(d+1)^R)*H^u)*(H^(2*M)*P^d*2^u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ball small)
      _ = _ := by dsimp [P]; ac_rfl
  have raw:=many_centres_exponential hn a b G R (M+1) (by omega) (Nat.le_of_lt p) x
  simp only [Nat.add_sub_cancel] at raw
  have one:=relaxed_mass law d (G+2*M)
  have fine:=Nat.le_trans raw (Nat.mul_le_mul_left W (Nat.pow_le_pow_left (Nat.mul_le_mul_left ((2*d+1)^R) one) (M+1)))
  let V:=(2*d+1)^R*(P^d*H^(G+2*M))
  have final : B*(2^u)^(M+1)≤W := by
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (Nat.pow_pos (show 0<Q by dsimp [Q]; exact Nat.pow_pos (by omega)) (n:=d)) (n:=M+1))).mp
    rw [Nat.pow_mul] at fine
    change B*(Q^d)^(M+1)≤W*V^(M+1) at fine
    calc
      _ = (B*(Q^d)^(M+1))*(2^u)^(M+1) := by ac_rfl
      _ ≤ (W*V^(M+1))*(2^u)^(M+1) := Nat.mul_le_mul_right _ fine
      _ = W*(V*2^u)^(M+1) := by rw [Nat.mul_pow V (2^u)]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate (M+1))
  have u1 : 1≤u := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have tw : d≤2*L*u := by
    have q:=Nat.lt_mul_div_succ d hL
    change d<L*(u+1) at q
    apply Nat.le_trans (Nat.le_of_lt q)
    rw [Nat.mul_assoc 2 L u,show 2*(L*u)=L*(2*u) by ac_rfl]
    exact Nat.mul_le_mul_left _ (by omega)
  have ex : Z*d ≤ u*(M+1) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ tw)
    dsimp only [M]
    grind only
  apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<2) ex))
  rwa [Nat.pow_mul,Nat.mul_comm]

end Bootstrap.LateInfections
