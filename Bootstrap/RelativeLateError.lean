import Bootstrap.LateGlobal
import Bootstrap.PairCoefficient
import Bootstrap.RateAlgebra

/-! Relative error estimates at the exponential scale of a pair. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale

theorem single_relax (a b d u : Nat) (ha : 0<a) (hb : 0<b) :
    2^(2*d)*(a^(d-u)*b^(2*d-(d-u))) ≤ (4*a*b)^d*b^u := by
  have i:=Nat.pow_le_pow_right ha (Nat.sub_le d u)
  have j:=Nat.pow_le_pow_right hb (show 2*d-(d-u)≤d+u by omega)
  calc
    _ ≤ 2^(2*d)*(a^d*b^(d+u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul i j)
    _ = _ := by rw [Nat.pow_add, Nat.pow_mul,Nat.mul_pow,Nat.mul_pow]; ac_rfl

theorem poly_boost (P Q b : Nat) (gap : P<Q) (hb : 0<b) :
    ∃ L, 0<L ∧ ∀ E l, ∃ D, ∀ d v, D≤d → L*v≤d →
      E*(d+1)^l * b^v * P^d ≤ Q^d := by
  obtain ⟨L,pos,first⟩:=amplify_blocks (2*P) (P+Q) b (by omega) hb
  refine ⟨L,pos,?_⟩
  intro E l
  obtain ⟨D,last⟩:=RateAlgebra.poly_gap (P+Q) (2*Q) E l (by omega)
  refine ⟨D,?_⟩
  intro d v hd hv
  have small:=Nat.pow_le_pow_right hb ((Nat.le_div_iff_mul_le pos).mpr
    (by simpa [Nat.mul_comm] using hv))
  have take:=Nat.le_trans (Nat.mul_le_mul_right ((2*P)^d) small) (first d)
  apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos d)).mp
  calc
    _ = (E*(d+1)^l)*(b^v*(2*P)^d) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (E*(d+1)^l)*(P+Q)^d := Nat.mul_le_mul_left _ take
    _ ≤ (2*Q)^d := last d hd
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

/-- Three near-threshold centres cost a polynomially negligible fraction of
the scale `(4pq)^(2d)`. The loss from the threshold offset is absorbed by
choosing a sufficiently small fixed tolerance `1/f`. -/
theorem three_centres_relative (a b : Nat) (ha : 0<a) (p : a<b) :
    ∃ L, 0<L ∧ ∀ f, L≤f → ∀ R K l, ∃ D, ∀ d n, D≤d → 3≤n → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      let P:=4*a*b
      let Q:=(a+b)^2
      let W:=(a+b)^(sites n d).length
      let B:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G R).length)
      K*(d+1)^l * B * Q^(2*d) ≤ W*P^(2*d) := by
  let P:=4*a*b
  let Q:=(a+b)^2
  have gap : P<Q := by
    obtain ⟨v,ev⟩:=Nat.exists_eq_add_of_le (show a+1≤b by omega)
    dsimp [P,Q]
    rw [ev]
    grind only
  have hb := Nat.lt_trans ha p
  obtain ⟨L,hL,poly⟩:=poly_boost P Q b gap hb
  refine ⟨L,hL,?_⟩
  intro f hf R K l
  let R3:=3*R
  obtain ⟨D,boost⟩:=poly (K*2^R3*b^12) (l+R3)
  refine ⟨D,?_⟩
  intro d n hd hn x
  let G:=2*(d/(8*f))
  let W:=(a+b)^(sites n d).length
  let m:=d/(8*f)
  let B:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G R).length)
  have raw:=many_centres_exponential hn a b G R 3 (by omega) (Nat.le_of_lt p) x
  have one:=single_relax a b d (G+4) ha hb
  change B*((a+b)^(2*d))^3 ≤ W*((2*d+1)^R*(2^(2*d)*(a^(d-(G+4))*b^(2*d-(d-(G+4))))))^3 at raw
  have trim := Nat.le_trans raw (Nat.mul_le_mul_left W (Nat.pow_le_pow_left (Nat.mul_le_mul_left ((2*d+1)^R) one) 3))
  have reduce : B*(Q^(2*d)*Q^d) ≤ W*P^(2*d)*((2*d+1)^R3*(b^12*b^(3*G))*P^d) := by
    calc
      _ = B*((a+b)^(2*d))^3 := by
        dsimp only [Q]
        rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul]
        congr 2 <;> omega
      _ ≤ _ := trim
      _ = _ := by
        dsimp only [P,R3]
        rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
          show (G+4)*3=12+3*G by omega,Nat.pow_add b,show d*3=2*d+d by omega,
          Nat.pow_add (4*a*b),Nat.mul_comm R 3]
        ac_rfl
  have val : L*(3*G)≤d := by
    have v:=Nat.mul_div_le d (8*f)
    change 8*f*m≤d at v
    have h : 6*L≤8*f := by omega
    calc
      _ = (6*L)*m := by dsimp [G,m]; grind only
      _ ≤ (8*f)*m := Nat.mul_le_mul_right _ h
      _ ≤ d := v
  have budget:=boost d (3*G) hd val
  have ball : (2*d+1)^R3≤2^R3*(d+1)^R3 := by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have scale : (K*(d+1)^l)*((2*d+1)^R3*(b^12*b^(3*G))*P^d) ≤ Q^d := by
    apply Nat.le_trans _ budget
    rw [Nat.pow_add]
    calc
      _ = ((2*d+1)^R3)*(K*(d+1)^l*b^12*b^(3*G)*P^d) := by ac_rfl
      _ ≤ (2^R3*(d+1)^R3)*(K*(d+1)^l*b^12*b^(3*G)*P^d) := Nat.mul_le_mul_right _ ball
      _ = _ := by ac_rfl
  change K*(d+1)^l*B*Q^(2*d)≤W*P^(2*d)
  have qpos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (show 0<a+b by omega))
  apply (Nat.mul_le_mul_right_iff qpos).mp
  calc
    _ = K*(d+1)^l*(B*(Q^(2*d)*Q^d)) := by ac_rfl
    _ ≤ K*(d+1)^l*(W*P^(2*d)*((2*d+1)^R3*(b^12*b^(3*G))*P^d)) := Nat.mul_le_mul_left _ reduce
    _ = (W*P^(2*d))*((K*(d+1)^l)*((2*d+1)^R3*(b^12*b^(3*G))*P^d)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ scale

private theorem uncovered_relative (a b f R K l : Nat) (ha : 0<a) (hb : 0<b) (hf : 0<f) :
    ∃ D, ∀ d n, D≤d → 3≤n → HeightDeficit a b 1 f d n → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G R 1)
      K*(d+1)^l*U*((a+b)^2)^(2*d) ≤ (a+b)^(sites n d).length*(4*a*b)^(2*d) := by
  let Q:=(a+b)^2
  obtain ⟨D,bound⟩:=uncovered_arbitrary_exponential a b f R (1+2*Q) hb hf
  obtain ⟨S,poly⟩:=eventual_poly_le_two_pow K l
  refine ⟨max S D,?_⟩
  intro d n hd hn hgap x
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 1)
  have h:=bound d n (by omega) hn hgap x
  have cost : K*(d+1)^l*Q^(2*d)≤2^((1+2*Q)*d) := by
    apply Nat.le_trans (Nat.mul_le_mul (poly d (by omega))
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=Q))) (2*d)))
    rw [←Nat.pow_mul,←Nat.pow_add,show d+Q*(2*d)=(1+2*Q)*d by grind only]
    exact Nat.le_refl _
  change K*(d+1)^l*U*Q^(2*d) ≤ _
  calc
    _ = (K*(d+1)^l*Q^(2*d))*U := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cost
    _ ≤ _ := h
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) hb))

/-- The weight of a component with three or more new infections, even after
multiplication by any fixed polynomial, is negligible at the
`(4pq)^(2d)` scale uniformly along every side sequence with strict height gap. -/
theorem large_component_relative (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) (K l : Nat) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      K*(d+1)^l * B * ((a+b)^2)^(2*d) ≤ (a+b)^(sites (n d) d).length*(4*a*b)^(2*d) := by
  obtain ⟨L,hL,many⟩:=three_centres_relative a b ha p
  obtain ⟨u,v,S,hv,gap,height⟩:=gap
  let f₀:=v*(a+b)
  let f:=L*f₀
  have pos₀ : 0<f₀:=Nat.mul_pos hv (by omega)
  have pos : 0<f:=Nat.mul_pos hL pos₀
  have fL : L≤f := Nat.le_mul_of_pos_right _ pos₀
  obtain ⟨S₁,few⟩:=many f fL 7 (2*K) l
  obtain ⟨S₂,uncovered⟩:=uncovered_relative a b f 6 (2*K) l ha (Nat.lt_trans ha p) pos
  refine ⟨S+S₁+S₂+8*f,?_⟩
  intro d hd x
  have df:=gap_gives_deficit gap (height d (by omega))
  have gf : HeightDeficit a b 1 f d (n d) := by
    unfold HeightDeficit at *
    have scaled:=Nat.mul_le_mul_left L df
    rw [Nat.mul_add] at scaled
    have err:=Nat.le_mul_of_pos_left (1*((a+b)*d)) hL
    change L*f₀*_+_≤L*f₀*_
    rw [Nat.mul_assoc L f₀,Nat.mul_assoc L f₀]
    exact Nat.le_trans (Nat.add_le_add_left err _) scaled
  have hi:=few d (n d) (by omega) (side d) x
  have lo:=uncovered d (n d) (by omega) (side d) gf x
  let G:=2*(d/(8*f))
  have hG : 2≤G := by
    have one : 1≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let Q:=((a+b)^2)^(2*d)
  let target:=(a+b)^(sites (n d) d).length*(4*a*b)^(2*d)
  let E:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G 6 1)
  let M:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G 7).length)
  have h : E≤U+M:=local_error_weight (side d) x a b 1 G hG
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

end Bootstrap.LateInfections
