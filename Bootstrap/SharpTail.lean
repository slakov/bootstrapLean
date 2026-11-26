import Bootstrap.BinomialRatios

/-! Quantitative central binomial-tail equivalence for Proposition 2.5. -/
namespace Bootstrap.Bernoulli

/-- Integrated upper tail, i.e. the first moment of the excess over `r`. -/
def excess (a b k r : Nat) := moment a b k (fun s=>ones k s-r)

theorem excess_split (a b k r : Nat) :
    excess a b k r = excess a b k (r+1)+binomialTailWeight a b k (r+1) := by
  classical
  simp only [excess,binomialTailWeight,weight_eq_moment,←moment_add]
  apply congrArg (moment a b k)
  funext s
  split <;> omega

theorem excess_zero (a b k r : Nat) (h : k≤r) : excess a b k r=0 := by
  unfold excess
  rw [show (fun s=>ones k s-r)=(fun _=>0) from funext (fun s=>Nat.sub_eq_zero_of_le (Nat.le_trans (ones_le s) h))]
  exact moment_zero a b k

private theorem tail_zero (a b k r : Nat) (high : k<r) : binomialTailWeight a b k r=0 := by
  rw [binomialTailWeight,←weight_empty a b k]
  exact weight_congr (fun s=>⟨fun h=>(Nat.not_le_of_lt high) (Nat.le_trans h (ones_le s)),False.elim⟩)

/-- Summation by parts of the successive binomial probability ratios. -/
theorem excess_identity (a b k r : Nat) :
    b*r*binomialTailWeight a b k r + (a+b)*excess a b k r =
      b*r*pointMass a b k r + a*(k-r)*binomialTailWeight a b k r := by
  have aux (j r : Nat) (finish : k<r+j) :
      b*r*binomialTailWeight a b k r + (a+b)*excess a b k r =
        b*r*pointMass a b k r + a*(k-r)*binomialTailWeight a b k r := by
    induction j generalizing r with
    | zero =>
      have high : k<r := by omega
      have empty := tail_zero a b k r high
      have split := tail_split a b k r
      have p : pointMass a b k r=0 := by omega
      simp [empty,p,excess_zero a b k r (Nat.le_of_lt high)]
    | succ j ih =>
      have next:=ih (r+1) (by omega)
      have rat:=pointMass_successive a b k r
      by_cases h : r<k
      · have diff : k-r=k-(r+1)+1 := by omega
        rw [diff] at rat
        rw [tail_split a b k r,excess_split a b k r,diff]
        grind only
      · have empty:=tail_zero a b k (r+1) (by omega)
        rw [tail_split a b k r,empty,excess_zero a b k r (by omega)]
        simp [show k-r=0 by omega]
  exact aux (k+1) r (by omega)

private theorem excess_bound (a b k r : Nat) (hab : a≤b) (mid : k≤2*r+1) :
    (b-a)*excess a b k r ≤ a*binomialTailWeight a b k r := by
  have aux (j r : Nat) (endpt : k<r+j) (mid : k≤2*r+1) :
      (b-a)*excess a b k r ≤ a*binomialTailWeight a b k r := by
    induction j generalizing r with
    | zero => simp [excess_zero a b k r (by omega)]
    | succ j ih =>
      have next := ih (r+1) (by omega) (by omega)
      have u:=binomial_geometric_upper a b k r hab mid
      have re:=(Nat.sub_add_cancel hab)
      have e:=tail_split a b k r
      have e₁:=congrArg (b*·) e
      have e₂:=congrArg (·*binomialTailWeight a b k r) re
      dsimp only at e₁ e₂
      rw [Nat.add_mul] at e₂
      rw [Nat.mul_add] at e₁
      rw [excess_split,Nat.mul_add]
      have rest:=congrArg (·*binomialTailWeight a b k (r+1)) re
      dsimp only at rest
      rw [Nat.add_mul] at rest
      omega
  exact aux (k+1) r (by omega) mid

/-- A sharp lower bound on the central upper tail. The denominator excess
over `(b-a)^2*r` is bounded independently of `r` whenever `2*r-k`
is bounded. The upper bound in `binomial_geometric_upper` is matching. -/
theorem central_tail_lower (a b k r : Nat) (hab : a≤b) (support : r≤k) (mid : k≤2*r) :
    (b-a)*b*r*pointMass a b k r ≤
      ((b-a)^2*r + a*(b-a)*(2*r-k) + (a+b)*a)*binomialTailWeight a b k r := by
  let T:=binomialTailWeight a b k r
  let E:=excess a b k r
  let M:=pointMass a b k r
  let c:=b-a
  have ident:=excess_identity a b k r
  change b*r*T+(a+b)*E=b*r*M+a*(k-r)*T at ident
  have e:=excess_bound a b k r hab (by omega)
  change c*E≤a*T at e
  have split : c+a=b := Nat.sub_add_cancel hab
  have degree : (k-r)+(2*r-k)=r := by omega
  have scale:=(Nat.mul_le_mul_left (a+b) e)
  have eq : c*b*r*M = c^2*r*T + a*c*(2*r-k)*T + (a+b)*(c*E) := by
    have h:=congrArg (c*·) ident
    grind only
  change c*b*r*M ≤ (c^2*r+a*c*(2*r-k)+(a+b)*a)*T
  rw [eq]
  calc
    _ ≤ c^2*r*T+a*c*(2*r-k)*T+(a+b)*(a*T) := Nat.add_le_add_left scale _
    _ = _ := by grind only

/-- Uniform relative form at every location within fixed distance `H`
from the middle. No limit of a varying geometric sum is required. -/
theorem central_tail_uniform (Q H K : Nat) :
    ∃ R, ∀ a b, a<b → a+b≤Q*(b-a) → ∀ k r, R≤r → r≤k → k≤2*r → 2*r-k≤H →
      K*b*pointMass a b k r ≤ (K+1)*(b-a)*binomialTailWeight a b k r ∧
      (b-a)*binomialTailWeight a b k r ≤ b*pointMass a b k r := by
  refine ⟨K*Q^2*(H+1)+1,?_⟩
  intro a b p ratio k r large support mid gap
  let c:=b-a
  let C:=a*c*H+(a+b)*a
  refine ⟨?_,binomial_geometric_upper a b k r (Nat.le_of_lt p) (by omega)⟩
  have pos : 0<c := by dsimp only [c]; omega
  have rpos : 0<r := by omega
  let T:=binomialTailWeight a b k r
  let M:=pointMass a b k r
  have low:=central_tail_lower a b k r (Nat.le_of_lt p) support mid
  change c*b*r*M≤(c^2*r + a*c*(2*r-k) + (a+b)*a)*T at low
  have err : a*c*(2*r-k)+(a+b)*a≤C := Nat.add_le_add_right (Nat.mul_le_mul_left _ gap) _
  have absorb : K*C≤c^2*r := by
    have s : a+b≤Q*c:=ratio
    have e : a*c ≤(a+b)^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul (Nat.le_add_right _ _) (show c≤a+b by dsimp [c]; omega)
    have e' : (a+b)*a ≤ (a+b)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have sq:=Nat.pow_le_pow_left s 2
    have h : C≤(a+b)^2*(H+1) := by
      dsimp only [C]
      rw [Nat.mul_succ]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ e) e'
    calc
      _ ≤ K*((Q*c)^2*(H+1)) := Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_right _ sq))
      _ = c^2*(K*Q^2*(H+1)) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ c^2*r := Nat.mul_le_mul_left _ (by omega)
  have bound : K*(c^2*r+a*c*(2*r-k)+(a+b)*a) ≤ (K+1)*(c^2*r) := by
    rw [Nat.add_assoc,Nat.mul_add]
    have := Nat.mul_le_mul_left K err
    rw [Nat.add_mul K 1,Nat.one_mul]
    omega
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos pos rpos)).mp
  change (K*b*M)*(c*r) ≤ ((K+1)*c*T)*(c*r)
  calc
    _ = K*(c*b*r*M) := by ac_rfl
    _ ≤ K*((c^2*r+a*c*(2*r-k)+(a+b)*a)*T) := Nat.mul_le_mul_left _ low
    _ = K*(c^2*r+a*c*(2*r-k)+(a+b)*a)*T := (Nat.mul_assoc _ _ _).symm
    _ ≤ (K+1)*(c^2*r)*T := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [Nat.pow_two]; ac_rfl

theorem central_tail_asymptotic (a b H K : Nat) (p : a<b) :
    ∃ R, ∀ k r, R≤r → r≤k → k≤2*r → 2*r-k≤H →
      K*b*pointMass a b k r ≤ (K+1)*(b-a)*binomialTailWeight a b k r ∧
      (b-a)*binomialTailWeight a b k r ≤ b*pointMass a b k r := by
  obtain ⟨R,h⟩:=central_tail_uniform (a+b) H K
  exact ⟨R,h a b p (Nat.le_mul_of_pos_right _ (by omega))⟩

end Bootstrap.Bernoulli
