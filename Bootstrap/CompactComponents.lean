import Bootstrap.CompactMany
import Bootstrap.ComponentRarity

/-! Uniform component-size bound for ordinary box comparisons at real seed densities. -/
namespace Bootstrap.LateInfections
open Bernoulli Multiscale

theorem component_uniform (A B H Z : Nat) (ab : A≤B) (hb : 0<B) (hH : 0<H)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : StrictHeightGap A B n) :
    ∃ M D, 2≤M ∧ ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ d, D≤d → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length := by
  obtain ⟨L,M,hL,hM,many⟩:=many_uniform H (Z+1) hH
  obtain ⟨u,v,S,hv,gp,height⟩:=gap
  let f₀:=v*(A+B)
  let f:=L*f₀
  have pf : 0<f₀:=Nat.mul_pos hv (by omega)
  have pos : 0<f:=Nat.mul_pos hL pf
  have lf : L≤f := Nat.le_mul_of_pos_right _ pf
  obtain ⟨S₁,manySites⟩:=many f lf (3*M+1)
  obtain ⟨S₂,uncovered⟩:=uncovered_uniform A B f (3*M) (Z+1) ab hb pos
  refine ⟨M,S+S₁+S₂+M*(8*f)+1,hM,?_⟩
  intro a b law order d hd x
  have ha:=law.pos
  have df:=gap_gives_deficit gp (height d (by omega))
  have gf : HeightDeficit A B 1 f d (n d) := by
    unfold HeightDeficit at *
    have scaled:=Nat.mul_le_mul_left L df
    rw [Nat.mul_add] at scaled
    have err:=Nat.le_mul_of_pos_left (1*((A+B)*d)) hL
    change L*f₀*_+_≤L*f₀*_
    rw [Nat.mul_assoc L f₀,Nat.mul_assoc L f₀]
    exact Nat.le_trans (Nat.add_le_add_left err _) scaled
  let G:=2*(d/(8*f))
  have hG : M≤G := by
    have mm : M≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let W:=(a+b)^(sites (n d) d).length
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G (3*M) 1)
  let C:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G (3*M+1)).length)
  let B:=weight a b _ (fun s=>Exceeds (seedSet s) x M)
  have err : B≤U+C:=exceeds_weight (side d) x a b hG
  have bb : 2^((Z+1)*d)*C≤W:=manySites a b d (n d) law (by omega) (side d) x
  have uu : 2^((Z+1)*d)*U≤W:=uncovered d (n d) (by omega) (side d) gf a b order (by omega) x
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

end Bootstrap.LateInfections
