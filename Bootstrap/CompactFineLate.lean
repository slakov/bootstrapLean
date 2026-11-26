import Bootstrap.FineLate
import Bootstrap.CompactLate
import Bootstrap.CompactBox
import Bootstrap.CompactFirst

/-! Compact, denominator-independent late estimates in the compensated window. -/
namespace Bootstrap.CompactFineLate
open Bernoulli Multiscale Cover.Periodic FineLate LateInfections

private theorem uncovered_relative (A H f R K l : Nat) (hf : 0<f) :
    ∃ D, ∀ a b d n, CompactLaw H a b → D≤d → 3≤n → Admissible a b A d n → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G R 4)
      K*(d+1)^l*U*((a+b)^2)^(2*d) ≤ (a+b)^(sites n d).length*(4*a*b)^(2*d) := by
  let B₀:=H^2
  obtain ⟨D,bound⟩:=FineLate.uncovered_uniform H A f R (1+2*B₀) hf
  obtain ⟨S,poly⟩:=eventual_poly_le_two_pow K l
  refine ⟨max S D,?_⟩
  intro a b d n law hd hn gap x
  let P:=4*a*b
  let Q:=(a+b)^2
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 4)
  have ha:=law.pos
  have rare:=bound a b d n law.pos (Nat.le_of_lt law.subcritical) law.low (by omega) hn gap x
  have first : K*(d+1)^l*B₀^(2*d)≤2^((1+2*B₀)*d) := by
    apply Nat.le_trans (Nat.mul_le_mul (poly d (by omega))
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=B₀))) (2*d)))
    rw [←Nat.pow_mul,←Nat.pow_add,show d+B₀*(2*d)=(1+2*B₀)*d by grind only]
    exact Nat.le_refl _
  have h:=Nat.pow_le_pow_left (compact_floor law) (2*d)
  rw [Nat.mul_pow (H^2)] at h
  change K*(d+1)^l*U*Q^(2*d)≤_*P^(2*d)
  calc
    _ ≤ K*(d+1)^l*U*(B₀^(2*d)*P^(2*d)) := Nat.mul_le_mul_left _ h
    _ = ((K*(d+1)^l*B₀^(2*d))*U)*P^(2*d) := by ac_rfl
    _ ≤ (2^((1+2*B₀)*d)*U)*P^(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ first)
    _ ≤ _ := Nat.mul_le_mul_right _ rare

theorem large_relative (A H : Nat) (hH : 0<H) (K l : Nat) :
    ∃ D, ∀ a b d n, CompactLaw H a b → D≤d → 3≤n → Admissible a b A d n → ∀ x : Site d n,
      let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      K*(d+1)^l * B * ((a+b)^2)^(2*d) ≤ (a+b)^(sites n d).length*(4*a*b)^(2*d) := by
  obtain ⟨L,hL,many⟩:=compact_three H hH
  let f:=L
  obtain ⟨S₁,few⟩:=many f (Nat.le_refl _) 22 (2*K) l
  obtain ⟨S₂,uncovered⟩:=uncovered_relative A H f 18 (2*K) l hL
  refine ⟨S₁+S₂+8*f,?_⟩
  intro a b d n law hd hn adm x
  have hi:=few a b law d n (by omega) hn x
  have lo:=uncovered a b d n law (by omega) hn adm x
  let G:=2*(d/(8*f))
  have hG : 2≤G := by
    have one : 1≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let Q:=((a+b)^2)^(2*d)
  let target:=(a+b)^(sites n d).length*(4*a*b)^(2*d)
  let E:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G 18 4)
  let M:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G 22).length)
  have h : E≤U+M:=local_error_weight hn x a b 4 G hG
  change (2*K)*(d+1)^l*U*Q≤target at lo
  change (2*K)*(d+1)^l*M*Q≤target at hi
  change K*(d+1)^l*E*Q≤target
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = ((2*K)*(d+1)^l*E)*Q := by ac_rfl
    _ ≤ ((2*K)*(d+1)^l*(U+M))*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = ((2*K)*(d+1)^l*U*Q)+((2*K)*(d+1)^l*M*Q) := by rw [Nat.mul_add,Nat.add_mul]
    _ ≤ target+target := Nat.add_le_add lo hi
    _ = _ := (Nat.two_mul _).symm


theorem component (A H Z : Nat) (hH : 0<H)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) :
    ∃ M D, 2≤M ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length := by
  obtain ⟨L,M,hL,hM,many⟩:=many_uniform H (Z+1) hH
  let f:=L
  obtain ⟨S₁,few⟩:=many f (Nat.le_refl _) (9*M+4)
  obtain ⟨S₂,uncovered⟩:=FineLate.uncovered_uniform H A f (9*M) (Z+1) hL
  refine ⟨M,S₁+S₂+M*(8*f)+1,hM,?_⟩
  intro a b law d hd adm x
  let G:=2*(d/(8*f))
  have hG : M≤G := by
    have mm : M≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let W:=(a+b)^(sites (n d) d).length
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G (9*M) 4)
  let C:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G (9*M+4)).length)
  let B:=weight a b _ (fun s=>Exceeds (seedSet s) x M)
  have err : B≤U+C:=exceeds_weight_radius (side d) x a b 4 hG
  have bb : 2^((Z+1)*d)*C≤W:=few a b d (n d) law (by omega) (side d) x
  have uu : 2^((Z+1)*d)*U≤W:=uncovered a b d (n d) law.pos (Nat.le_of_lt law.subcritical) law.low (by omega) (side d) adm x
  have sc : 2*2^(Z*d)≤2^((Z+1)*d) := by
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change 2^(Z*d)*B≤W
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = (2*2^(Z*d))*B := by ac_rfl
    _ ≤ 2^((Z+1)*d)*(U+C) := Nat.mul_le_mul sc err
    _ = _ := Nat.mul_add _ _ _
    _ ≤ W+W := Nat.add_le_add uu bb
    _ = _ := (Nat.two_mul _).symm


theorem pairs (A H : Nat) (hH : 0<H) (n : Nat→Nat) (hn : ∀ d, 3≤n d) (K : Nat) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      K*lateWeight a b x≤(K+1)*E ∧ K*E≤(K+1)*lateWeight a b x := by
  apply compact_equivalent_from_error H n hn
  intro J l
  obtain ⟨D,run⟩:=large_relative A H hH J l
  exact ⟨D,fun a b law d hd=>run a b d (n d) law hd (hn d)⟩

theorem torus_wallis (A H : Nat) (hH : 0<H) (n : Nat→Nat) (hn : ∀ d, 3≤n d) (K : Nat) (hK : 0<K) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      Wallis.BelowPi (K*den) ((K+1)*num) ∧ ¬Wallis.BelowPi ((K+1)*den) (K*num) :=
  compact_wallis_from_pairs H n hn _ (pairs A H hH n hn) K hK

theorem torus_site (A H : Nat) (hH : 0<H) (n : Nat→Nat) (hn : ∀ d, 3≤n d) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x≤firstRoundWeight torusAdj d x a b := by
  apply first_uniform_from_pairs H hH n hn
  obtain ⟨D,run⟩:=pairs A H hH n hn 1
  exact ⟨D,fun a b law d hd adm x=>by simpa using (run a b law d hd adm x).1⟩

theorem box_site (A H : Nat) (hH : 0<H) (n : Nat→Nat) (hn : ∀ d, 3≤n d) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x≤firstRoundWeight boxAdj d x a b :=
  compact_box_from_component H hH n hn _ (fun Z=>component A H Z hH n hn)


theorem box_site_all (A H : Nat) (hH : 0<H) (n : Nat→Nat) (side : ∀ d, 2≤n d) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → Admissible a b A d (n d) → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x≤firstRoundWeight boxAdj d x a b := by
  let m (d : Nat):=max 3 (n d)
  obtain ⟨c,D,cp,main⟩:=box_site (A+1) H hH m (fun _=>Nat.le_max_left ..)
  refine ⟨c,D+3,cp,?_⟩
  intro a b law d hd adm x
  by_cases hn : 3≤n d
  · have eq : m d=n d:=Nat.max_eq_right hn
    have w:=admissible_padded (by omega) adm
    have z:=main a b law d (by omega) w
    rw [eq] at z
    exact z x
  · have eq : n d=2 := by have:=side d; omega
    have zero : boxLateWeight a b x=0 := by
      unfold boxLateWeight
      rw [←weight_empty a b (sites (n d) d).length]
      apply weight_congr
      intro s
      revert x s
      rw [eq]
      exact fun y v=>⟨binary_no_late (seedSet v) y,False.elim⟩
    simp [zero]

end Bootstrap.CompactFineLate
