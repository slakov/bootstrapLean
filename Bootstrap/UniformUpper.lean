import Bootstrap.UniformLower
import Bootstrap.FirstCrossing
import Bootstrap.TwoRounds
import Bootstrap.BoxDensity

/-! From the fixed-density leading upper bound to uniformity over every
rational density and every admissible side. Finite rational grids replace
the subsequence compactness argument in the manuscript. -/
namespace Bootstrap.Upper

open Bernoulli

/-- Proposition 3.6 at the single slack `epsilon = 1/(a+b)` for each
rational representation below one half. -/
def LeadingBox : Prop :=
  ∀ a b, 0<a → a<b → ∃ D, ∀ d n, D≤d →
    tower (ceilQuot ((b-a+1)*d) b + height d + 2) ≤ n →
    AtLeastHalf (boxAdj (d:=d) (n:=n)) a b

/-- Above one half, every side at least the dimension has supermedian
box filling probability, as given by the linear-side and large-side bounds. -/
def AboveHalf (g : GridKind) : Prop :=
  ∀ a b, b<a → ∃ D, ∀ d n, D≤d → g.admissible d n →
    AtLeastHalf (g.adj d n) a b

theorem torus_above_half : AboveHalf .torus := by
  intro a b hab
  refine ⟨286720,?_⟩
  intro d n hd hn
  have cost := TwoRounds.torus_half_failure hd hn.1
  have h4 : 2 ≤ 4^d := Nat.le_trans (by decide : 2 ≤ 4^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have small := Nat.le_trans (Nat.mul_le_mul_left _ h4) cost
  have sum := weight_add_compl 1 1 (sites n d).length (fillEvent torusAdj)
  apply atLeastHalf_mono_rational torusAdj 1 1 a b (by omega) (by omega)
  refine ⟨by decide,?_⟩
  unfold fillWeight
  change 2^(sites n d).length ≤ _
  change _ = 2^(sites n d).length at sum
  rw [←sites_length n d] at small
  omega

private theorem two_pow_le_tower (n : Nat) : 2^n ≤ tower n := by
  have slack (i : Nat) : i+1 ≤ tower i := by
    induction i with
    | zero => decide
    | succ i ih => have hh := tower_lt_succ i; omega
  cases n with
  | zero => decide
  | succ i => exact Nat.pow_le_pow_right (by decide) (slack i)

/-- Every fixed multiple of the tower-height overhead fits in a linear
dimension margin, uniformly from some dimension onward. -/
theorem height_overhead (K : Nat) : ∃ D, ∀ d, D ≤ d → K*(height d+3) ≤ d := by
  obtain ⟨B,large⟩ := eventual_poly_le_two_pow (4*K) 1
  refine ⟨tower B+1,?_⟩
  intro d hd
  have ht := lt_height_iff.mpr (by omega : tower B<d)
  let i := height d-1
  have heightEq : height d = i+1 := by dsimp [i]; omega
  have lt := lt_height_iff.mp (by omega : i<height d)
  have bound := large i (by omega)
  rw [Nat.pow_one] at bound
  have coeff : i+1+3 ≤ 4*(i+1) := by omega
  calc
    _ = K*(i+1+3) := by rw [heightEq]
    _ ≤ K*(4*(i+1)) := Nat.mul_le_mul_left _ coeff
    _ = (4*K)*(i+1) := by ac_rfl
    _ ≤ 2^i := bound
    _ ≤ d := Nat.le_trans (two_pow_le_tower i) (Nat.le_of_lt lt)

private theorem round_down {m a b h s : Nat} (hm : 0<m) (den : 0<a+b)
    (gap : (m*s+(h+s+s))*(a+b) < m*a*(h+s+s)) :
    ∃ z, 0<z ∧ z≤4*m ∧ 2*z≠4*m ∧ z*(a+b)≤(4*m)*a ∧
      (4*m)*s+2*(h+s) ≤ z*(h+s+s) := by
  let M := 4*m
  let d := a+b
  let B := h+s+s
  let w := M*a/d
  let z := if w=2*m then w-1 else w
  have div_hi : M*a < (w+1)*d := (Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self w)
  have div_lo : w*d ≤ M*a := Nat.div_mul_le_self _ _
  have wm : w ≤ M := Nat.le_of_mul_le_mul_right (Nat.le_trans div_lo (Nat.mul_le_mul_left M (by dsimp [d]; omega))) den
  have bounds : z ≤ w ∧ w ≤ z+1 ∧ 2*z≠M := by
    dsimp [z,M]; split <;> omega
  have enough : (M*s+4*B)*d < M*a*B := by
    calc
      _ = 4*((m*s+B)*d) := by
        rw [←Nat.mul_assoc 4 (m*s+B) d,Nat.mul_add 4 (m*s) B]; dsimp only [M]; ac_rfl
      _ < 4*(m*a*B) := Nat.mul_lt_mul_of_pos_left gap (by decide)
      _ = _ := by dsimp [M]; ac_rfl
  have scaled : M*s+4*B < (z+2)*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    apply Nat.lt_of_lt_of_le enough
    calc
      _ ≤ ((z+2)*d)*B := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt div_hi)
        (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ac_rfl
  rw [Nat.add_mul] at scaled
  have slack : M*s + 2*(h+s) ≤ z*B := by dsimp [B] at scaled ⊢; omega
  have positive : 0<z := by
    by_cases ez : z=0
    · simp [ez] at scaled
      omega
    · omega
  exact ⟨z,positive,Nat.le_trans bounds.1 wm,bounds.2.2,
    Nat.le_trans (Nat.mul_le_mul_right _ bounds.1) div_lo,slack⟩

private theorem reaches_leading_height {a b h s d n : Nat}
    (hab : a<b) (hs : h+s=d) (hh : h≤height n)
    (room : (a+b)*(height d+3) ≤ d) (slack : (a+b)*s+2*d ≤ a*(h+s+s)) :
    tower (ceilQuot ((b-a+1)*d) b + height d + 2) ≤ n := by
  have hb : 0<b := by omega
  have decomp : a+(b-a)=b := by omega
  have eq : b*h+(a+b)*s = a*(h+s+s)+(b-a)*d := by
    rw [←hs,←decomp] at *
    simp only [Nat.mul_add,Nat.add_mul,Nat.add_sub_cancel_left]
    ac_rfl
  have linear : (b-a)*d+2*d ≤ b*h := by omega
  have r := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : b≤a+b)) room
  let P := height d+3
  have scaled : ((b-a)+1)*d+P*b ≤ h*b := by
    rw [Nat.succ_mul,Nat.mul_comm P b,Nat.mul_comm h b]
    change (b-a)*d+d+b*(height d+3) ≤ b*h
    omega
  have ok : P ≤ h := Nat.le_of_mul_le_mul_right (by omega : P*b≤h*b) hb
  have c := (ceilQuot_le_iff (x:=((b-a)+1)*d) (m:=h-P) hb).mpr (by rw [Nat.sub_mul]; omega)
  apply Nat.le_of_lt (lt_height_iff.mp ?_)
  dsimp [P] at *
  omega

private theorem pass_grid {g : GridKind} (leading : LeadingBox) (above : AboveHalf g)
    (M z : Nat) :
    ∃ D, ∀ d, D≤d → 0<z → z≤M → 2*z≠M → ∀ n, g.admissible d n →
      ∀ h s, h+s=d → h≤height n → M*s+2*d ≤ z*(h+s+s) →
      AtLeastHalf (g.adj d n) z (M-z) := by
  by_cases valid : 0<z ∧ z≤M ∧ 2*z≠M
  · have total : z+(M-z)=M := by omega
    by_cases high : M-z < z
    · obtain ⟨D,hD⟩ := above z (M-z) high
      exact ⟨D,fun d hd _ _ _ n hn _ _ _ _ _ => hD d n hd hn⟩
    · have low : z<M-z := by omega
      obtain ⟨D,hD⟩ := leading z (M-z) valid.1 low
      obtain ⟨B,hB⟩ := height_overhead M
      refine ⟨max D B,?_⟩
      intro d hd _ _ _ n _ h s hs hh slack
      have tall := reaches_leading_height low hs hh (by rw [total]; exact hB _ (by omega)) (by rwa [total])
      have box := hD d n (by omega) tall
      cases g with
      | box => exact box
      | torus => exact box_half_implies_torus box
  · exact ⟨0,fun _ _ h₁ h₂ h₃ => (valid ⟨h₁,h₂,h₃⟩).elim⟩

theorem uniform_upper {g : GridKind} (leading : LeadingBox) (above : AboveHalf g) : UniformUpper g := by
  intro m hm
  let M := 4*m
  let P z d := 0<z → z≤M → 2*z≠M → ∀n, g.admissible d n →
    ∀h s, h+s=d → h≤height n → M*s+2*d ≤ z*(h+s+s) → AtLeastHalf (g.adj d n) z (M-z)
  obtain ⟨D,all⟩ := uniform_cutoff P M (fun z _ => pass_grid leading above M z)
  refine ⟨D,?_⟩
  intro d hd _ n hn a b hab gap
  let h := min (height n) d
  let s := d-h
  have sum : h+s=d := Nat.add_sub_of_le (Nat.min_le_right ..)
  have shape : 2*d-h=h+s+s := by omega
  obtain ⟨z,hz,hzM,ne,order,slack⟩ := round_down (h:=h) (s:=s) hm hab
    (by simpa only [belowBy,towerCurve,h,s,shape] using gap)
  have grid := all z hzM d hd hz hzM ne n hn h s sum (Nat.min_le_left ..) (by simpa only [sum] using slack)
  apply atLeastHalf_mono_rational _ z (M-z) a b hab _ grid
  rw [show z+(M-z)=M by dsimp [M] at *; omega]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) order

theorem torus_curve (leading : LeadingBox) : UniformTowerCurve .torus :=
  (uniformTowerCurve_iff _).2 ⟨uniformLower_torus,uniform_upper leading torus_above_half⟩

theorem box_curve (leading : LeadingBox) (above : AboveHalf .box) : UniformTowerCurve .box :=
  (uniformTowerCurve_iff _).2 ⟨uniformLower_box,uniform_upper leading above⟩

/-- The inverse-height limit for the actual torus crossing now uses only
the fixed-density box assertion of Proposition 3.6. -/
theorem first_crossing (leading : LeadingBox) (a c : Nat) (ha : 0<a) (hc : 0<c) :
    ∀ m, 0<m → ∃ D, ∀ d, D≤d → 0<d ∧
      ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a (a+c)) f ∧
        (m*c)*d < (m*(a+c))*height f + (a+c)*d ∧
        (m*(a+c))*height f < (m*c)*d + (a+c)*d :=
  firstCrossing_height_limit (torus_curve leading) a c ha hc

end Bootstrap.Upper
