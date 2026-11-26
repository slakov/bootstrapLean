import Bootstrap.AdjacentProbability
import Bootstrap.BoundarySum
import Bootstrap.Density

/-! Binomial point masses and successive ratios in Proposition 2.5. -/
namespace Bootstrap.Bernoulli

open Faces

noncomputable def pointMass (a b k r : Nat) :=
  weight a b k (fun s=>ones k s=r)

private theorem above {a b k r : Nat} (hr : k<r) : pointMass a b k r=0 := by
  rw [pointMass,←weight_empty a b k]
  exact weight_congr (fun s=>⟨fun h=>(Nat.not_le_of_lt hr) (h ▸ ones_le s),False.elim⟩)

private theorem pascal_mass (a b k r : Nat) :
    pointMass a b (k+1) (r+1) = b*pointMass a b k (r+1) + a*pointMass a b k r := by
  simp only [pointMass,weight,ones,prepend_zero,Bool.false_eq_true,↓reduceIte,Nat.zero_add,prepend_succ]
  congr 1
  apply congrArg (a*·)
  exact weight_congr (fun s=>by change (1+ones k s=r+1) ↔ ones k s=r; omega)

/-- Closed point-mass numerator with full endpoint conventions. -/
theorem pointMass_formula (a b k r : Nat) :
    pointMass a b k r = choose k r*a^r*b^(k-r) := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp [pointMass,weight,ones,choose]
    | succ r => simp [above (Nat.zero_lt_succ r),choose]
  | succ k ih =>
    cases r with
    | zero =>
      have step : pointMass a b (k+1) 0=b*pointMass a b k 0 := by
        simp only [pointMass,weight,ones,prepend_zero,prepend_succ,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
        simp
      rw [step, ih]
      simp only [choose,Nat.pow_zero,Nat.mul_one,Nat.sub_zero,Nat.pow_succ]
      cases k <;> simp [choose,Nat.mul_comm]
    | succ r =>
      rw [pascal_mass,ih,ih]
      by_cases h : r<k
      · have diff : k-r=(k-(r+1))+1 := by omega
        simp only [choose,Nat.add_mul,Nat.pow_succ,Nat.add_sub_add_right,diff]
        ac_rfl
      · have hi := choose_large k (r+1) (by omega)
        simp only [choose,hi,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_sub_add_right,Nat.pow_succ]
        ac_rfl

private theorem choose_zero (k : Nat) : choose k 0=1 := by cases k <;> rfl

theorem choose_next (k r : Nat) : choose k (r+1)*(r+1) = choose k r*(k-r) := by
  induction k generalizing r with
  | zero => simp [choose]
  | succ k ih =>
    by_cases out : k<r
    · have z:=choose_large (k+1) (r+1) (by omega)
      by_cases e : r=k+1
      · rw [z,e]; simp
      · simp [z,choose_large (k+1) r (by omega)]
    · cases r with
      | zero =>
        simp only [choose,choose_zero,Nat.sub_zero,Nat.one_mul]
        have h:=ih 0
        simpa [choose_zero] using h
      | succ j =>
        have e₁:=ih j
        have e₂:=ih (j+1)
        have h₁ : k-(j+1)+(j+1+1)=k+1 := by omega
        have h₂ : k-j+(j+1)=k+1 := by omega
        calc
          _ = choose k (j+1+1)*(j+1+1) + choose k (j+1)*(j+1+1) := by rw [choose,Nat.add_mul]
          _ = choose k (j+1)*(k+1) := by rw [e₂,←Nat.mul_add,h₁]
          _ = choose k (j+1)*(k-j) + choose k j*(k-j) := by rw [←e₁,←Nat.mul_add,h₂]
          _ = _ := by rw [choose,Nat.add_mul,Nat.add_sub_add_right]

/-- Successive point-mass ratio, valid including zero weights and
thresholds above the support. -/
theorem pointMass_successive (a b k r : Nat) :
    pointMass a b k (r+1)*(b*(r+1)) = pointMass a b k r*(a*(k-r)) := by
  by_cases hr : r<k
  · have d : k-r=k-(r+1)+1 := by omega
    rw [pointMass_formula,pointMass_formula,Nat.pow_succ,d,Nat.pow_succ]
    have h:=choose_next k r
    rw [d] at h
    calc
      _ = (choose k (r+1)*(r+1)) * (a^r*a*b^(k-(r+1))*b) := by ac_rfl
      _ = _ := by rw [h]; ac_rfl
  · have z:=above (a:=a) (b:=b) (k:=k) (r:=r+1) (by omega)
    simp [z,show k-r=0 by omega]

/-- The binomial survival function decomposes into its first atom and the
remaining upper tail. -/
theorem tail_split (a b k r : Nat) :
    binomialTailWeight a b k r=pointMass a b k r + binomialTailWeight a b k (r+1) := by
  classical
  simp only [binomialTailWeight,pointMass,weight_eq_moment,←moment_add]
  apply congrArg (moment a b k)
  funext s
  by_cases h : ones k s=r
  · simp [h]
  · by_cases hr : r≤ones k s
    · simp [h,hr,show r+1≤ones k s by omega]
    · simp [h,hr,show ¬r+1≤ones k s by omega]

private theorem tail_zero {a b k r : Nat} (high : k<r) : binomialTailWeight a b k r=0 := by
  rw [binomialTailWeight,←weight_empty a b k]
  exact weight_congr (fun s=>⟨fun h=>(Nat.not_le_of_lt high) (Nat.le_trans h (ones_le s)),False.elim⟩)

private theorem geometric_step (a b k r : Nat) (h : k≤2*r+1) :
    b*pointMass a b k (r+1)≤a*pointMass a b k r := by
  apply (Nat.mul_le_mul_right_iff (show 0<r+1 by omega)).mp
  calc
    _ = pointMass a b k (r+1)*(b*(r+1)) := by ac_rfl
    _ = pointMass a b k r*(a*(k-r)) := pointMass_successive _ _ _ _
    _ ≤ pointMass a b k r*(a*(r+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ac_rfl

/-- Above the middle, for `p<1/2`, the tail is at most its first atom
times `(1-p)/(1-2p)`. -/
theorem binomial_geometric_upper (a b k r : Nat) (hab : a≤b) (mid : k≤2*r+1) :
    (b-a)*binomialTailWeight a b k r ≤ b*pointMass a b k r := by
  have aux (j r : Nat) (endpt : k<r+j) (mid : k≤2*r+1) :
      (b-a)*binomialTailWeight a b k r ≤ b*pointMass a b k r := by
    induction j generalizing r with
    | zero => simp [tail_zero (by omega : k<r)]
    | succ j ih =>
      have tail := ih (r+1) (by omega) (by omega)
      have step:=geometric_step a b k r mid
      rw [tail_split a b k r,Nat.mul_add]
      have eq : (b-a)*pointMass a b k r+a*pointMass a b k r=b*pointMass a b k r := by
        rw [←Nat.add_mul,Nat.sub_add_cancel hab]
      omega
  exact aux (k+1) r (by omega) mid

/-- Numerator of `1+(U/V)+...+(U/V)^J` over `V^J`. -/
def geometricNumerator (U V : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => V^(j+1)+U*geometricNumerator U V j

private theorem lower_from_steps (a b k U V J r : Nat) (steps : ∀ i, r≤i → i<r+J →
    U*pointMass a b k i ≤ V*pointMass a b k (i+1)) :
    geometricNumerator U V J * pointMass a b k r ≤ V^J * binomialTailWeight a b k r := by
  induction J generalizing r with
  | zero =>
    simp only [geometricNumerator,Nat.one_mul,Nat.pow_zero]
    rw [tail_split]
    omega
  | succ J ih =>
    have rest:=ih (r+1) (fun i lo hi=>steps i (by omega) (by omega))
    have now:=steps r (by omega) (by omega)
    rw [geometricNumerator,Nat.add_mul,tail_split a b k r,Nat.mul_add]
    apply Nat.add_le_add_left
    calc
      _ = geometricNumerator U V J*(U*pointMass a b k r) := by ac_rfl
      _ ≤ geometricNumerator U V J*(V*pointMass a b k (r+1)) := Nat.mul_le_mul_left _ now
      _ = V*(geometricNumerator U V J*pointMass a b k (r+1)) := by ac_rfl
      _ ≤ V*(V^J*binomialTailWeight a b k (r+1)) := Nat.mul_le_mul_left _ rest
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- The first `J+1` masses give a geometric lower bound. For fixed `J`
and `k=2d+O(1), r=d+O(1)`, the ratio of the two factors in this
geometric sum approaches `a/b`, giving the matching tail constant. -/
theorem binomial_geometric_lower (a b k r J : Nat) :
    let U := a*(k-(r+J))
    let V := b*(r+J+1)
    geometricNumerator U V J * pointMass a b k r ≤ V^J * binomialTailWeight a b k r := by
  apply lower_from_steps
  intro i hlo hhi
  calc
    _ ≤ (a*(k-i))*pointMass a b k i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = pointMass a b k i*(a*(k-i)) := Nat.mul_comm _ _
    _ = pointMass a b k (i+1)*(b*(i+1)) := (pointMass_successive _ _ _ _).symm
    _ ≤ pointMass a b k (i+1)*(b*(r+J+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := Nat.mul_comm _ _

private theorem shift_one (a b k r : Nat) (within : r<k) :
    a*binomialTailWeight a b k r ≤ (a+b*(r+1))*binomialTailWeight a b k (r+1) := by
  have point : a*pointMass a b k r ≤ b*(r+1)*pointMass a b k (r+1) := by
    calc
      _ ≤ (a*pointMass a b k r)*(k-r) := Nat.le_mul_of_pos_right _ (by omega)
      _ = pointMass a b k r*(a*(k-r)) := by ac_rfl
      _ = _ := by rw [←pointMass_successive]; ac_rfl
  have tail := weight_mono (a:=a) (b:=b) (E:=fun s=>ones k s=r+1)
    (F:=fun s=>r+1≤ones k s) (fun _ h=>Nat.le_of_eq h.symm)
  change pointMass a b k (r+1)≤binomialTailWeight a b k (r+1) at tail
  rw [tail_split a b k r,Nat.mul_add,Nat.add_mul,Nat.add_comm (a*pointMass a b k r)]
  exact Nat.add_le_add_left (Nat.le_trans point (Nat.mul_le_mul_left _ tail)) _

/-- The polynomial loss incurred by lowering a box site's first-round
threshold by `M`, uniformly over every degree `k≥d`. -/
theorem box_shifted_tail (a b k d M : Nat) (degree : d≤k) :
    a^M*binomialTailWeight a b k (d-M) ≤ (a+b*d)^M*binomialTailWeight a b k d := by
  induction M with
  | zero => simp
  | succ M ih =>
    have step : a*binomialTailWeight a b k (d-(M+1)) ≤
        (a+b*d)*binomialTailWeight a b k (d-M) := by
      by_cases h : M<d
      · have eq : d-(M+1)+1=d-M := by omega
        have s:=shift_one a b k (d-(M+1)) (by omega)
        rw [eq] at s
        exact Nat.le_trans s (Nat.mul_le_mul_right _ (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
      · rw [show d-(M+1)=0 by omega,show d-M=0 by omega]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    calc
      _ = a^M*(a*binomialTailWeight a b k (d-(M+1))) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ a^M*((a+b*d)*binomialTailWeight a b k (d-M)) := Nat.mul_le_mul_left _ step
      _ = (a+b*d)*(a^M*binomialTailWeight a b k (d-M)) := by ac_rfl
      _ ≤ (a+b*d)*((a+b*d)^M*binomialTailWeight a b k d) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

end Bootstrap.Bernoulli
