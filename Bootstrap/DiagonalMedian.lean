import Bootstrap.MedianCalibration

/-! The real median on ordinary boxes at side equal to dimension. -/
namespace Bootstrap.EndpointMedian
open RealCritical ProductPolynomial MedianCalibration Bernoulli

private theorem move_endpoint {d ε p q u v c : Rat} (dp : 0<d) (near : Close (ε/2) (d*(2*p-1)) c)
    (lo : p≤q) (hi : q≤u) (width : u-p=v) (small : 2*d*v≤ε/2) : Close ε (d*(2*q-1)) c := by
  have pp : 0≤2*d := Rat.le_of_lt (Rat.mul_pos (by decide) dp)
  have dl := Rat.mul_le_mul_of_nonneg_left lo pp
  have du := Rat.mul_le_mul_of_nonneg_left hi pp
  have diff := congrArg (fun z : Rat => (2*d)*z) width
  have heps := Rat.div_mul_cancel (a:=ε) (b:=2) (by decide)
  unfold Close at *; grind

private theorem unscale {d ε q c e : Rat} (dp : 0<d) (he : 0<e) (h : Close ε (d*(2*q-1)) c) :
    Close (ε/(2*d)+e) q (1/2+c/(2*d)) := by
  have htwo : 0<2*d := Rat.mul_pos (by decide) dp
  have center := Rat.div_mul_cancel (a:=c) (Rat.ne_of_gt htwo)
  have err := Rat.div_mul_cancel (a:=ε) (Rat.ne_of_gt htwo)
  have hhalf := Rat.div_mul_cancel (a:=1) (b:=2) (by decide)
  have good := Rat.mul_pos he htwo
  have cd : (1/2+c/(2*d))*(2*d)=d+c := by grind
  have r : (ε/(2*d)+e)*(2*d)=ε+e*(2*d) := by grind
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=2*d) _ htwo <;> grind

/-- Proposition 3.7's median expansion on the diagonal. In dimension d,
the center equals 1/2+[ln d−ln(2 ln 2)]/(2d) using Riemann meshes with
vanishing logarithmic error. The allowed error is o(1/d). -/
theorem diagonal_median (ε : Rat) (positive : 0<ε) : ∃ D, ∀ d, D≤d → ∀ hd : 0<d,
    RealCritical.Within (critical (boxAdj (d:=d) (n:=d)) hd hd)
      (1/2+diagonalCenter d/(2*(d:Rat))) (ε/(2*(d:Rat))) := by
  have halfpos : 0<ε/2 := (Rat.lt_div_iff (by decide : (0:Rat)<2)).mpr (by grind)
  obtain ⟨A,near⟩ := diagonal_expansion seed health mass_positive median_mean (ε/2) halfpos
  obtain ⟨B,inv⟩ := inv_tends_zero (ε/2) halfpos
  refine ⟨A+B+2,?_⟩
  intro d dlarge hd
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  let d := i+1
  let adj := boxAdj (d:=d) (n:=d)
  let I : Dyadic.Intervals := ⟨lowerDyadicIndex adj,fun j => (dyadic_bracket adj hd hd j).1,dyadic_nested adj⟩
  let j := scale i
  let N := mesh i
  have frac := Dyadic.bounds I j
  have den : seed i+health i=N := by
    apply Nat.add_sub_of_le
    exact Nat.le_of_lt (I.fit j)
  let p := Dyadic.lower I j
  have got := near i (by omega)
  change Close (ε/2) ((d:Rat)*(2*((seed i:Rat)/((seed i+health i:Nat):Rat))-1)) (diagonalCenter d) at got
  rw [den] at got
  change Close (ε/2) ((d:Rat)*(2*p-1)) (diagonalCenter d) at got
  have Np : 0<(N:Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have dp : 0<(d:Rat) := Rat.natCast_pos.mpr hd
  have w := frac.2.2.2
  change Dyadic.upper I j-p=1/(N:Rat) at w
  have scaleBound : (2*d)*2^d≤N := by
    calc _ ≤ 2^(2*d)*2^d := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
         _ = 2^(2*d+d) := (Nat.pow_add ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [N,j,mesh,scale,d]; omega)
  have num : (2*(d:Rat))*((2^d:Nat):Rat)≤(N:Rat) := by exact_mod_cast scaleBound
  have powp := Rat.natCast_pos.mpr (Nat.two_pow_pos d)
  have norm := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt Np)
  have small := inv d (by dsimp [d]; omega)
  have gap : 2*(d:Rat)*(1/(N:Rat)) ≤ ε/2 := by
    apply Rat.le_trans _ small
    apply Rat.le_of_mul_le_mul_right (c:=((2^d:Nat):Rat)) _ powp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt powp)]
    have h := Rat.mul_le_mul_of_nonneg_right num (Rat.le_of_lt
      ((Rat.lt_div_iff Np).mpr (by grind : (0:Rat)*(N:Rat)<1)))
    grind
  refine ⟨Dyadic.endpointName I false,rfl,fun e he => ⟨j,?_⟩⟩
  intro k jk
  let q := Dyadic.lower I k
  have low : p≤q := (Dyadic.nested I jk).1
  have high : q≤Dyadic.upper I j := Rat.le_trans (Dyadic.bounds I k).2.1 (Dyadic.nested I jk).2
  have nearReal := move_endpoint dp got low high w gap
  exact unscale dp he nearReal

end Bootstrap.EndpointMedian
