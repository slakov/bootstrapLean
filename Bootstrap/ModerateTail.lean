import Bootstrap.SharpTail
import Bootstrap.BaseEstimate

/-! Finite lattice estimates for the moderate-deviation argument. A change
of Bernoulli parameter makes the requested threshold the mean. The mass
of this mean is bounded by summing nearby atoms under the tilted law. -/
namespace Bootstrap.ModerateTail
open Bernoulli

private theorem window_ratio {a b r t w j : Nat} (hb : 0<b) (hj : j<w) (fit : w≤t)
    (high : a*t≤b*r) (slow : 2*w*((b*r-a*t)+(a+b)*w)≤b*r) :
    let m := r+t
    let P := pointMass a b m (r+j)
    let Q := pointMass a b m (r+j+1)
    Q≤P ∧ (2*w-1)*P ≤ (2*w)*Q := by
  intro m P Q
  let den := b*(r+j+1)
  let num := a*(t-j)
  let gap := (b*r-a*t)+(a*j+b*(j+1))
  have denpos : 0<den := Nat.mul_pos hb (Nat.succ_pos _)
  have ratio : Q*den=P*num := by
    simpa only [Nat.add_sub_add_left] using pointMass_successive a b (r+t) (r+j)
  have diff : num+gap=den := by
    dsimp only [num,den,gap]
    simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_one]
    have le := Nat.mul_le_mul_left a (by omega : j≤t)
    omega
  have cap : gap ≤ (b*r-a*t)+(a+b)*w := by
    dsimp only [gap]; rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left a (by omega))
      (Nat.mul_le_mul_left b (by omega))) _
  have keep : 2*w*gap≤den := Nat.le_trans (Nat.mul_le_mul_left _ cap)
    (Nat.le_trans slow (Nat.mul_le_mul_left _ (by omega)))
  have scaled := congrArg (fun x => (2*w)*x) diff
  change (2*w)*(num+gap)=(2*w)*den at scaled
  rw [Nat.mul_add] at scaled
  have lower : (2*w-1)*den≤(2*w)*num := by rw [Nat.sub_mul,Nat.one_mul]; omega
  constructor
  · exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.le_of_eq ratio) (Nat.mul_le_mul_left P (by omega))) denpos
  · apply Nat.le_of_mul_le_mul_right _ denpos
    calc _ = P*((2*w-1)*den) := by ac_rfl
         _ ≤ P*((2*w)*num) := Nat.mul_le_mul_left _ lower
         _ = (2*w)*(Q*den) := by rw [ratio]; ac_rfl
         _ = _ := by ac_rfl

/-- Summing `w` successive masses when the per-step ratio is close to one. -/
theorem tail_window (a b r t w : Nat) (hb : 0<b) (hw : 0<w) (fit : w≤t)
    (high : a*t≤b*r) (slow : 2*w*((b*r-a*t)+(a+b)*w)≤b*r) :
    w*pointMass a b (r+t) r ≤ 2*binomialTailWeight a b (r+t) r := by
  let f (j : Nat) := pointMass a b (r+t) (r+j)
  have band (j : Nat) (hj : j≤w) : f j≤f 0 ∧ (2*w-j)*f 0≤2*w*f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have next := window_ratio hb (by omega : j<w) fit high slow
      change f (j+1) ≤ f j ∧ (2*w-1)*f j ≤ 2*w*f (j+1) at next
      refine ⟨Nat.le_trans next.1 prev.1,?_⟩
      have le := next.2
      rw [Nat.sub_mul,Nat.one_mul] at le
      have eq : (2*w-j)*f 0=(2*w-(j+1))*f 0+f 0 := by
        rw [show 2*w-j=(2*w-(j+1))+1 by omega,Nat.succ_mul]
      rw [eq] at prev
      have enough := prev.2
      omega
  have bound (j : Nat) (hj : j≤w) : f 0≤2*f j := by
    have half := (band j hj).2
    apply Nat.le_of_mul_le_mul_left _ hw
    calc _ ≤ (2*w-j)*f 0 := Nat.mul_le_mul_right _ (by omega)
         _ ≤ _ := Nat.le_trans half (Nat.le_of_eq (by ac_rfl))
  have sum (i : Nat) (hi : i≤w) : i*f 0+
      2*binomialTailWeight a b (r+t) (r+i) ≤ 2*binomialTailWeight a b (r+t) r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have bi := bound i (by omega)
      have eq := tail_split a b (r+t) (r+i)
      change binomialTailWeight a b (r+t) (r+i) = f i + binomialTailWeight a b (r+t) (r+(i+1)) at eq
      rw [eq,Nat.mul_add] at h
      rw [Nat.succ_mul]; omega
  have h := sum w (Nat.le_refl _)
  change w*f 0 ≤ _
  omega

/-- Under the parameter `r/(r+t)`, the point mass at its mean is at
most `2/w` when the variance is large enough for a window of width `w`. -/
theorem mode_upper (r t w : Nat) (hw : 0<w) (fit : w≤t)
    (variance : (2*w*w)*(r+t)≤r*t) :
    w*pointMass r t (r+t) r ≤ 2*(r+t)^(r+t) := by
  have ht : 0<t := by omega
  have eq : r*t=t*r := Nat.mul_comm ..
  have slow : 2*w*((t*r-r*t)+(r+t)*w)≤t*r := by
    rw [←eq,Nat.sub_self,Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) variance
  exact Nat.le_trans (tail_window r t r t w ht hw fit (Nat.le_of_eq eq) slow)
    (Nat.mul_le_mul_left _ (weight_le_total _ _ _ _))

/-- The binomial upper tail is at most its first atom times the reciprocal
gap in the successive-mass ratios. -/
theorem first_atom_upper (a b r t : Nat) :
    (b*r-a*t)*binomialTailWeight a b (r+t) r ≤ b*r*pointMass a b (r+t) r := by
  have h := excess_identity a b (r+t) r
  rw [Nat.add_sub_cancel_left] at h
  rw [Nat.sub_mul]; omega

/-- The moderate-deviation upper bound with a finite likelihood ratio
and its tail prefactor. The width can be chosen of order `sqrt(r+t)`
on every compact parameter interval. -/
theorem tilted_tail_upper (a b r t w : Nat) (hw : 0<w) (fit : w≤t)
    (variance : (2*w*w)*(r+t)≤r*t) :
    (b*r-a*t)*w*(r^r*t^t)*binomialTailWeight a b (r+t) r ≤
      (2*b*r)*(r+t)^(r+t)*(a^r*b^t) := by
  have tilt : pointMass a b (r+t) r*(r^r*t^t) = pointMass r t (r+t) r*(a^r*b^t) := by
    simp only [pointMass_formula,Nat.add_sub_cancel_left]; ac_rfl
  calc
    _ = ((b*r-a*t)*binomialTailWeight a b (r+t) r)*(w*(r^r*t^t)) := by ac_rfl
    _ ≤ (b*r*pointMass a b (r+t) r)*(w*(r^r*t^t)) :=
      Nat.mul_le_mul_right _ (first_atom_upper a b r t)
    _ = (b*r*w)*(pointMass a b (r+t) r*(r^r*t^t)) := by ac_rfl
    _ = (b*r*(a^r*b^t))*(w*pointMass r t (r+t) r) := by rw [tilt]; ac_rfl
    _ ≤ (b*r*(a^r*b^t))*(2*(r+t)^(r+t)) := Nat.mul_le_mul_left _ (mode_upper r t w hw fit variance)
    _ = _ := by ac_rfl

private theorem right_of_mode {r t : Nat} (ht : 0<t) (j : Nat) :
    pointMass r t (r+t) (r+j) ≤ pointMass r t (r+t) r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have pos : 0<t*(r+j+1) := Nat.mul_pos ht (Nat.succ_pos _)
    have ratio := pointMass_successive r t (r+t) (r+j)
    rw [Nat.add_sub_add_left] at ratio
    apply Nat.le_trans _ ih
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [←Nat.add_assoc r j 1,ratio]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_comm t (r+j+1)]
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)

private theorem right_mode_window (r t w : Nat) (hr : 0<r) (ht : 0<t) (hw : 0<w)
    (large : r*t≤(r+t)*(w*w)) :
    binomialTailWeight r t (r+t) r ≤ (2*w)*pointMass r t (r+t) r := by
  let N := r+t
  let M := pointMass r t N r
  have split (i : Nat) : binomialTailWeight r t N r ≤ i*M+binomialTailWeight r t N (r+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [tail_split r t N (r+i)] at ih
      have b : pointMass r t N (r+i) ≤ M := right_of_mode ht i
      rw [Nat.succ_mul,←Nat.add_assoc r i 1]; omega
  have exc := excess_identity r t (r+t) r
  rw [Nat.add_sub_cancel_left,Nat.mul_comm t r] at exc
  have id : N*excess r t N r=r*t*M := by dsimp [N,M]; omega
  have far : w*binomialTailWeight r t N (r+w) ≤ excess r t N r := by
    let E := fun (s : Bits N) => r+w≤ones N s
    have eq : binomialTailWeight r t N (r+w)=weight r t N (fun s=>w≤ones N s-r) := by
      apply weight_congr; intro s; omega
    rw [eq]; exact markov _ _ _ w (fun s=>ones N s-r)
  have cap : binomialTailWeight r t N (r+w) ≤ w*M := by
    apply Nat.le_of_mul_le_mul_left _ hw
    apply Nat.le_of_mul_le_mul_left _ (by dsimp [N]; omega : 0<N)
    calc _ ≤ N*excess r t N r := Nat.mul_le_mul_left _ far
         _ = _ := id
         _ ≤ ((r+t)*(w*w))*M := Nat.mul_le_mul_right _ large
         _ = _ := by dsimp only [N]; ac_rfl
  have lo := split w
  change binomialTailWeight r t N r ≤ (2*w)*M
  rw [Nat.two_mul,Nat.add_mul]; omega

/-- Matching `1/sqrt(N)` order for the mass at the tilted mean.
The exact binomial excess identity bounds the mass outside a central window. -/
theorem mode_lower (r t w : Nat) (hr : 0<r) (ht : 0<t) (hw : 0<w)
    (large : r*t≤(r+t)*(w*w)) :
    (r+t)^(r+t) ≤ (4*w)*pointMass r t (r+t) r := by
  let N := r+t
  let E := fun (s : Bits N) => r≤ones N s
  let F := fun (s : Bits N) => t≤ones N (BaseEstimate.flip s)
  have inc : (r+t)^N ≤ weight r t N (fun s => E s ∨ F s) := by
    rw [←weight_univ]
    apply weight_mono; intro s _
    change r≤ones N s ∨ t≤ones N (BaseEstimate.flip s)
    rw [BaseEstimate.ones_flip]; dsimp only [N]; omega
  have all := Nat.le_trans inc (weight_union_le _ _ _ E F)
  have flip : weight r t N F=binomialTailWeight t r N t :=
    BaseEstimate.flip_interchange r t N (fun s=>t≤ones N s)
  have mass : pointMass t r N t=pointMass r t N r := by
    rw [pointMass,←BaseEstimate.flip_interchange r t N (fun s=>ones N s=t)]
    apply weight_congr; intro s
    rw [BaseEstimate.ones_flip]; have := ones_le s; dsimp only [N] at *; omega
  have rev := right_mode_window t r w ht hr hw (by simpa [Nat.mul_comm,Nat.add_comm] using large)
  rw [Nat.add_comm t r] at rev
  change binomialTailWeight t r N t ≤ (2*w)*pointMass t r N t at rev
  rw [mass] at rev
  have cap : weight r t N E≤2*w*pointMass r t N r := right_mode_window r t w hr ht hw large
  change (r+t)^N ≤ 4*w*pointMass r t N r
  rw [flip] at all
  rw [show (4 : Nat)=2+2 by decide,Nat.add_mul,Nat.add_mul]
  omega

/-- Matching lower likelihood bound, using a width `L` for the tilted mode
and `w` consecutive atoms in the upper tail of the original law. -/
theorem tilted_tail_lower (a b r t L w : Nat) (hr : 0<r) (ht : 0<t) (hb : 0<b)
    (hL : 0<L) (hw : 0<w) (fit : w≤t) (large : r*t≤(r+t)*(L*L))
    (high : a*t≤b*r) (slow : 2*w*((b*r-a*t)+(a+b)*w)≤b*r) :
    w*(r+t)^(r+t)*(a^r*b^t) ≤ (8*L)*(r^r*t^t)*binomialTailWeight a b (r+t) r := by
  have mode := mode_lower r t L hr ht hL large
  have tail := tail_window a b r t w hb hw fit high slow
  have changeLaw : pointMass r t (r+t) r*(a^r*b^t)=pointMass a b (r+t) r*(r^r*t^t) := by
    simp only [pointMass_formula,Nat.add_sub_cancel_left]; ac_rfl
  calc
    _ ≤ (w*((4*L)*pointMass r t (r+t) r))*(a^r*b^t) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mode)
    _ = (4*L*w)*(pointMass r t (r+t) r*(a^r*b^t)) := by ac_rfl
    _ = (4*L*(r^r*t^t))*(w*pointMass a b (r+t) r) := by rw [changeLaw]; ac_rfl
    _ ≤ (4*L*(r^r*t^t))*(2*binomialTailWeight a b (r+t) r) := Nat.mul_le_mul_left _ tail
    _ = _ := by rw [show (8:Nat)=4*2 by decide]; ac_rfl

end Bootstrap.ModerateTail
