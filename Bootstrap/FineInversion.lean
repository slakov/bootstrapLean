import Bootstrap.FirstCrossing
import Bootstrap.FineLower
import Bootstrap.LogScale

/-! Inversion of the refined balance at a prescribed rational density. The
parameter `L` is an additive-constant approximation to the natural logarithm
of the dimension. The square roots are rounded downward; the error from
rounding is included explicitly. No monotonicity in the side is used. -/
namespace Bootstrap.FineInversion

/-- The exact floor of the nonnegative square root. -/
def root : Nat → Nat
  | 0 => 0
  | n+1 => let k := root n; if (k+1)^2 ≤ n+1 then k+1 else k

theorem root_spec (n : Nat) : (root n)^2 ≤ n ∧ n < (root n+1)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only [root]; split
    · rename_i h
      have gt := Nat.pow_lt_pow_left (show root n+1<root n+1+1 by omega) (by decide : 2≠0)
      exact ⟨h,by omega⟩
    · omega

theorem root_le_iff {x k : Nat} : k≤root x ↔ k^2 ≤ x := by
  constructor
  · intro h; exact Nat.le_trans (Nat.pow_le_pow_left h _) (root_spec x).1
  · intro h; by_cases le : k≤root x
    · exact le
    · have := Nat.pow_le_pow_left (show root x+1≤k by omega) 2
      have := (root_spec x).2; omega

/-- Clearing the denominator of `sqrt(p d L)` for `p=a/(a+b)` leaves
`sqrt(a(a+b)dL)`. The resulting integer misses the exact term by less
than one in these cleared units. -/
def correction (a b d L : Nat) := root (a*(a+b)*d*L)

def lowHeight (a b d L E : Nat) := ((b-a)*d-(correction a b d L+E))/b
def highHeight (a b d L E : Nat) := ceilQuot ((b-a)*d+E-correction a b d L) b

/-- Finite form of the two implications for `F(H,p)` in Section 4. The
numerator of the balance is `(b-a)d-bH-sqrt(a(a+b)dL)`. -/
structure BalanceTests (a b d L E : Nat) (P : Nat → Prop) : Prop where
  below : ∀ n, 3≤n → b*height n+correction a b d L+E ≤ (b-a)*d → ¬P n
  above : ∀ n, 3≤n → (b-a)*d+E ≤ b*height n+correction a b d L → P n

/-- Finite inversion. The two error inequalities are the signed bound
`| b H(f) + sqrt(a(a+b)dL) - (b-a)d | ≤ E+b+1` with integer square
root. The theorem also brackets the least filling side by explicit towers. -/
theorem first_crossing {a b d L E : Nat} (P : Nat → Prop) (hb : 0<b)
    (room : correction a b d L+E+2*b ≤ (b-a)*d) (tests : BalanceTests a b d L E P) :
    ∃ f, IsFirstSide P f ∧ tower (lowHeight a b d L E)<f ∧ f≤tower (highHeight a b d L E) ∧
      (b-a)*d ≤ b*height f+correction a b d L+E ∧
      b*height f+correction a b d L ≤ (b-a)*d+E+b := by
  let s := correction a b d L
  let z := (b-a)*d
  let l := lowHeight a b d L E
  let u := highHeight a b d L E
  have hl : l*b≤z-(s+E) := Nat.div_mul_le_self _ _
  have right : z-(s+E)<(l+1)*b := by
    simpa only [Nat.mul_comm b] using Nat.lt_mul_div_succ (z-(s+E)) hb
  have hu : z+E-s≤u*b := (ceilQuot_le_iff (x:=z+E-s) (m:=u) hb).mp (Nat.le_refl _)
  have upper : u*b ≤ z+E-s+b := by
    have h := Nat.div_mul_le_self (z+E-s+(b-1)) b
    dsimp only [u,highHeight,ceilQuot,s,z] at *; omega
  have hu2 : 2≤u := by
    change s+E+2*b ≤ z at room
    by_cases he : 2≤u
    · exact he
    · have := Nat.mul_le_mul_right b (show u≤1 by omega)
      simp only [Nat.one_mul] at this; omega
  have valid : 3≤tower u := Nat.le_trans (by decide : 3≤tower 2) (tower_mono hu2)
  have low (n : Nat) (hn : 3≤n) (side : n≤tower l) : ¬P n := by
    have he := Nat.mul_le_mul_right b (height_le_iff.mpr side)
    apply tests.below n hn
    rw [Nat.mul_comm b]; change height n*b+s+E≤z
    change s+E+2*b ≤ z at room; omega
  have high : P (tower u) := tests.above _ valid (by
    rw [height_tower,Nat.mul_comm b]; change z+E≤u*b+s; omega)
  obtain ⟨f,hf,lf,fu,lh,hu'⟩ := firstCrossing_bracket low valid high
  refine ⟨f,hf,lf,fu,?_,?_⟩
  · change l<height f at lh
    have h : (l+1)*b ≤ height f*b := Nat.mul_le_mul_right b lh
    change s+E+2*b≤z at room
    rw [Nat.mul_comm b]; change z≤height f*b+s+E; omega
  · have h := Nat.mul_le_mul_right b hu'
    rw [Nat.mul_comm b]; change height f*b+s≤z+E+b
    change s+E+2*b≤z at room; omega

/-- At `floor((1-2p)d/(1-p))`, the exact deficiency is at most `b-1`.
Thus the stronger growth conclusion at the uncorrected height follows
from precisely the same upper balance test. -/
theorem at_balance_height {a b d L E : Nat} (P : Nat → Prop) (hb : 0<b)
    (upper : ∀ n, 3≤n → (b-a)*d+E ≤ b*height n+correction a b d L → P n)
    (positive : 2*b ≤ (b-a)*d) (margin : E+b ≤ correction a b d L) :
    P (tower ((b-a)*d/b)) := by
  let h := (b-a)*d/b
  have h2 : 2≤h := (Nat.le_div_iff_mul_le hb).mpr positive
  apply upper _ (Nat.le_trans (by decide : 3≤tower 2) (tower_mono h2))
  rw [height_tower]
  have cut := Nat.lt_mul_div_succ ((b-a)*d) hb
  rw [Nat.mul_succ] at cut
  dsimp only [h]; omega

/-- The height coefficient is `2/3` at `p=1/4`. The density coefficient
at height fraction `2/3` is instead `3/8`, since its square equals
`(1/3)/(4/3)^3 = 9/64`. -/
theorem quarter_correction (d L : Nat) :
    2*root (d*L) ≤ correction 1 3 d L ∧ correction 1 3 d L ≤ 2*root (d*L)+1 := by
  let x := d*L
  have mul : 1*(1+3)*d*L=4*x := by dsimp only [x]; simp; ac_rfl
  change 2*root x ≤ root _ ∧ root _ ≤ 2*root x+1
  rw [mul]
  constructor
  · apply root_le_iff.mpr
    rw [Nat.mul_pow]; exact Nat.mul_le_mul_left 4 (root_spec x).1
  · by_cases h : root (4*x) ≤ 2*root x+1
    · exact h
    · have impossible := root_le_iff.mp (show 2*(root x+1)≤root (4*x) by omega)
      rw [Nat.mul_pow] at impossible
      have hs := Nat.mul_lt_mul_of_pos_left (root_spec x).2 (by decide : 0<4)
      omega

theorem quarter_density_coefficient :
    (3:Rat)/8>0 ∧ ((3:Rat)/8)^2 = ((1:Rat)-(2:Rat)/3)/((2:Rat)-(2:Rat)/3)^3 := by
  decide +kernel

theorem quarter_height {d L E : Nat} (P : Nat → Prop) (room : correction 1 3 d L+E+6≤2*d)
    (tests : BalanceTests 1 3 d L E P) :
    ∃ f, IsFirstSide P f ∧ 2*d ≤ 3*height f+2*root (d*L)+E+1 ∧
      3*height f+2*root (d*L) ≤ 2*d+E+3 := by
  obtain ⟨f,hf,_,_,h₁,h₂⟩ := first_crossing P (by decide : 0<3) room tests
  have ⟨l,u⟩ := quarter_correction d L
  exact ⟨f,hf,by omega,by omega⟩

/-- The integer width used for the signed error in the inverse theorem. -/
def window (d L : Nat) := root (d/L)

/-- It suffices for the rounding and range conditions that the logarithm
parameter diverge and that `L=o(d)`. The hypotheses here are the finite
versions of those two facts. -/
theorem scalar_room {a b K d L : Nat} (ha : 0<a) (hab : a<b)
    (grow : (K+b)^2 ≤ L) (small : (16*a*(a+b))*L≤d)
    (large : 16*K^2+8*b≤d) :
    correction a b d L+K*window d L+2*b≤(b-a)*d ∧
    K*window d L+b ≤ correction a b d L := by
  let A := a*(a+b)
  let r := correction a b d L
  let w := window d L
  have apos : 0<A := Nat.mul_pos ha (by omega)
  have bpos : 0<b := by omega
  have lone : 1≤L := Nat.le_trans (Nat.pow_pos (by omega)) grow
  have dl : L≤d := Nat.le_trans (by
    have h := Nat.mul_le_mul_right L (show 1≤16*a*(a+b) from
      Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)); simpa using h) small
  have ws : w^2≤d := Nat.le_trans (root_spec (d/L)).1 (Nat.div_le_self ..)
  have wo : 1≤w := root_le_iff.mpr (by
    rw [Nat.one_pow]; apply (Nat.le_div_iff_mul_le lone).mpr; simpa using dl)
  have rs : r^2≤A*d*L := (root_spec _).1
  have rr : 4*r≤d := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by
    calc (4*r)^2 = 16*r^2 := Nat.mul_pow .. 
         _ ≤ 16*(A*d*L) := Nat.mul_le_mul_left _ rs
         _ = ((16*a*(a+b))*L)*d := by dsimp only [A]; ac_rfl
         _ ≤ d*d := Nat.mul_le_mul_right _ small
         _ = _ := by simp [Nat.pow_succ])
  have kw : 4*(K*w)≤d := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by
    calc (4*(K*w))^2 = (16*K^2)*w^2 := by simp only [Nat.mul_pow,show 4^2=16 by decide]; ac_rfl
         _ ≤ d*d := Nat.mul_le_mul (by omega) ws
         _ = _ := by simp [Nat.pow_succ])
  have zd : d≤(b-a)*d := by
    have h := Nat.mul_le_mul_right d (show 1≤b-a by omega); simpa using h
  refine ⟨by change r+K*w+2*b ≤ (b-a)*d; omega,?_⟩
  apply root_le_iff.mpr
  have enlarged : K*w+b ≤ (K+b)*w := by
    have h := Nat.mul_le_mul_left b wo; rw [Nat.add_mul]; simp only [Nat.mul_one] at h; omega
  calc _ ≤ ((K+b)*w)^2 := Nat.pow_le_pow_left enlarged _
       _ = (K+b)^2 * w^2 := Nat.mul_pow ..
       _ ≤ L*d := Nat.mul_le_mul grow ws
       _ ≤ (A*d)*L := by
         rw [Nat.mul_comm L d]; apply Nat.mul_le_mul_right; simpa using Nat.mul_le_mul_right d apos

/-- The inverse theorem in sequence form, with an exact integer
representative of both square roots. Only the upper and lower probability
tests and two scalar properties of the chosen logarithm are inputs. -/
theorem eventual_height (a b K : Nat) (ha : 0<a) (hab : a<b) (L : Nat→Nat)
    (diverges : ∀ M, ∃ D, ∀ d, D≤d → M≤L d)
    (sublinear : ∀ M, ∃ D, ∀ d, D≤d → M*L d≤d)
    (tests : ∃ D, ∀ d, D≤d → BalanceTests a b d (L d) (K*window d (L d))
      (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) a b)) :
    ∃ D C, ∀ d, D≤d → ∃ f,
      IsFirstSide (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) a b) f ∧
        (b-a)*d ≤ b*height f+correction a b d (L d)+C*window d (L d) ∧
        b*height f+correction a b d (L d) ≤ (b-a)*d+C*window d (L d) ∧
        AtLeastHalf (torusAdj (d:=d) (n:=tower ((b-a)*d/b))) a b := by
  obtain ⟨D₁,h₁⟩ := diverges ((K+b)^2)
  obtain ⟨D₂,h₂⟩ := sublinear (16*a*(a+b))
  obtain ⟨D₃,h₃⟩ := tests
  obtain ⟨D₄,h₄⟩ := sublinear 1
  refine ⟨D₁+D₂+D₃+D₄+16*K^2+8*b,K+b,?_⟩
  intro d hd
  let l := L d
  let w := window d l
  have hL := h₁ d (by omega); have room := scalar_room ha hab hL (h₂ d (by omega)) (by omega)
  obtain ⟨f,hf,_,_,lb,ub⟩ := first_crossing _ (by omega) room.1 (h₃ d (by omega))
  have hl : 0<l := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hL
  have wo : 1≤w := root_le_iff.mpr ((Nat.le_div_iff_mul_le hl).mpr (by simpa [l] using h₄ d (by omega)))
  have ew : K*w+b≤(K+b)*w := by
    have hs := Nat.mul_le_mul_left b wo; simp only [Nat.mul_one] at hs
    rw [Nat.add_mul]; omega
  refine ⟨f,hf,?_,?_,at_balance_height _ (by omega) (h₃ d (by omega)).above (by have := room.1; omega) room.2⟩
  · change _ ≤ _ + (K+b)*w
    change _ ≤ _ + K*w at lb; omega
  · change _ ≤ _ + (K+b)*w
    change _ ≤ _ + K*w+b at ub; omega

/-- Canonical version of the refined first-crossing bracket. Its only input
is the pair of uniform probability tests at this density. The sequence
`logFloor d` is within one of the unit-mesh endpoints for the integral of
`1/x` from `1` to `d`. -/
theorem prescribed_density (a b K : Nat) (ha : 0<a) (hab : a<b)
    (tests : ∃ D, ∀ d, D≤d →
      BalanceTests a b d (LogScale.logFloor d) (K*window d (LogScale.logFloor d))
        (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) a b)) :
    ∃ D C, ∀ d, D≤d → ∃ f,
      IsFirstSide (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) a b) f ∧
        (b-a)*d ≤ b*height f+correction a b d (LogScale.logFloor d)+C*window d (LogScale.logFloor d) ∧
        b*height f+correction a b d (LogScale.logFloor d) ≤ (b-a)*d+C*window d (LogScale.logFloor d) ∧
        AtLeastHalf (torusAdj (d:=d) (n:=tower ((b-a)*d/b))) a b :=
  eventual_height a b K ha hab _ LogScale.diverges LogScale.sublinear tests

/-- At height H in dimension d the leading critical probability is
`(d-H)/(2d-H)`. Squaring the coefficient avoids any choice of irrational
square-root representative. -/
def criticalCurve (d H : Rat) := (d-H)/(2*d-H)
def sigmaSquared (d H : Rat) := criticalCurve d H*(d/(2*d-H))^2
def deficit (d H p : Rat) := (1-2*p)*d-(1-p)*H

theorem deficit_at_curve (d H p : Rat) (positive : 0<2*d-H) :
    deficit d H p=(2*d-H)*(criticalCurve d H-p) := by
  have eq := Rat.div_mul_cancel (a:=d-H) (Rat.ne_of_gt positive)
  unfold deficit criticalCurve; grind

theorem variance_identity (d H p : Rat) :
    (2*d-H)*p*(1-p)=p*(d+deficit d H p) := by unfold deficit; grind

theorem corrected_square {d H L p s₀ : Rat} (hd : 0<d) (width : 0<2*d-H)
    (root : s₀*s₀ = criticalCurve d H*d*L)
    (shift : (2*d-H)*(criticalCurve d H-p)=s₀) :
    (criticalCurve d H-p)^2 = sigmaSquared d H*(L/d) := by
  let w := 2*d-H
  have eq := Rat.div_mul_cancel (a:=d) (Rat.ne_of_gt width)
  have eqL := Rat.div_mul_cancel (a:=L) (Rat.ne_of_gt hd)
  have e : ((criticalCurve d H-p)^2)*(w*w)=
      (sigmaSquared d H*(L/d))*(w*w) := by
    dsimp only [sigmaSquared,w]; simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind
  have hp : 0<w*w := Rat.mul_pos width width
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hp)] using congrArg (fun z : Rat => z/(w*w)) e

/-- At `p=pρ−σρ sqrt(L/d)` the signed balance is between zero and L.
Both square roots are specified by their defining equations, so these
algebraic inequalities hold for every exact rational instance. -/
theorem corrected_balance {d H L p s₀ s : Rat} (hd : 0<d) (hh : H≤d) (hL : 0≤L)
    (sPos : 0≤s) (s₀Pos : 0≤s₀) (square : s*s = p*d*L)
    (square₀ : s₀*s₀=criticalCurve d H*d*L)
    (shift : (2*d-H)*(criticalCurve d H-p)=s₀) :
    0≤deficit d H p-s ∧ deficit d H p-s≤L := by
  let w := 2*d-H
  have wpos : 0<w := by dsimp [w]; grind
  have eq : deficit d H p=s₀ := (deficit_at_curve _ _ _ wpos).trans shift
  have shiftPos : 0≤criticalCurve d H-p := by
    by_cases e : 0≤criticalCurve d H-p
    · exact e
    · have hn := Rat.not_le.mp e
      have bad := Rat.mul_lt_mul_of_pos_left hn wpos
      change w*(criticalCurve d H-p)=s₀ at shift
      grind
  have dL : 0≤d*L := by have := Rat.mul_le_mul_of_nonneg_left hL (Rat.le_of_lt hd); grind
  have gain := Rat.mul_le_mul_of_nonneg_right shiftPos dL
  have diff : s≤s₀ := by
    by_cases e : s≤s₀
    · exact e
    · have e' := Rat.not_le.mp e
      have h₁ := Rat.mul_lt_mul_of_pos_right e' (show 0<s by grind)
      have h₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt e') s₀Pos
      grind
  rw [eq]
  refine ⟨by grind,?_⟩
  by_cases pos : 0<s₀+s
  · have identity : ((s₀-s)*w)*(s₀+s) = s₀*(d*L) := by dsimp only [w]; grind
    have bound := Rat.mul_le_mul_of_nonneg_right (show s₀≤s₀+s by grind) dL
    have linear : (s₀-s)*w≤d*L := by
      by_cases le : (s₀-s)*w≤d*L
      · exact le
      · have strict := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp le) pos
        grind
    have end' := Rat.mul_le_mul_of_nonneg_right (show d≤w by dsimp only [w]; grind) hL
    by_cases ok : s₀-s≤L
    · exact ok
    · have strict := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp ok) wpos
      grind
  · grind

/-- Shifting the trial density by e changes the mean deficit by exactly
`(2d−H)e`; monotonicity of the nonnegative square roots strengthens that
shift. These are the scalar comparisons used to bracket the median. -/
theorem perturb_balance {d H L p e s sLow sHigh : Rat}
    (sLow_le : sLow≤s) (sHigh_ge : s≤sHigh)
    (base : 0≤deficit d H p-s ∧ deficit d H p-s≤L) :
    (2*d-H)*e ≤ deficit d H (p-e)-sLow ∧
      deficit d H (p+e)-sHigh ≤ L-(2*d-H)*e := by
  unfold deficit at *; grind

/-- Replacing L by L+1 in the leading square root alters it by at most a
constant times the next-order window. This is the cost of using a unit
Riemann-sum approximation of ln d in the inverse threshold. -/
theorem root_log_rounding {A d L : Nat} (hA : 0<A) (hL : 0<L) (hLd : L≤d) :
    root (A*d*(L+1)) ≤ root (A*d*L)+1+4*A*window d L := by
  let w := window d L
  let r := root (A*d*L)
  have wo : 1≤w := root_le_iff.mpr ((Nat.le_div_iff_mul_le hL).mpr (by simpa using hLd))
  have lower : w^2*L ≤ d := (Nat.le_div_iff_mul_le hL).mp (root_spec _).1
  have upper : d < (w+1)^2*L := (Nat.div_lt_iff_lt_mul hL).mp (root_spec _).2
  have wr : w*L ≤ r := root_le_iff.mpr (by
    have bound := Nat.mul_le_mul_right L lower
    have big := Nat.mul_le_mul_right d hA
    simp only [Nat.one_mul] at big
    calc (w*L)^2 = (w^2*L)*L := by rw [Nat.mul_pow]; simp [Nat.pow_succ,Nat.mul_assoc]
         _ ≤ d*L := bound
         _ ≤ _ := Nat.mul_le_mul_right _ big)
  have x := Nat.pow_le_pow_left (show w+1≤2*w by omega) 2
  rw [Nat.mul_pow] at x
  have top : A*d ≤ (4*A*w)*r := by
    have dcap : d≤(4*w^2)*L := Nat.le_trans (Nat.le_of_lt upper) (Nat.mul_le_mul_right L x)
    calc A*d ≤ A*((4*w^2)*L) := Nat.mul_le_mul_left _ dcap
         _ = (4*A*w)*(w*L) := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ wr
  have e := (root_spec (A*d*L)).2
  have square (k z : Nat) : (k+1)^2+z*k ≤ (k+1+z)^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have H := square r (4*A*w)
  have none : A*d*(L+1)<(r+1+4*A*w)^2 := by
    change A*d*L<(r+1)^2 at e
    rw [Nat.mul_succ]; omega
  have h := (root_spec (A*d*(L+1))).1
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (Nat.lt_of_le_of_lt h none))

/-- A rational instance is available even when the true square root is
irrational. -/
def rootRat (x : Rat) : Rat := root x.floor.toNat

theorem rootRat_bounds {x : Rat} (hx : 0≤x) :
    0≤rootRat x ∧ (rootRat x)*(rootRat x)≤x ∧ x<(rootRat x+1)*(rootRat x+1) := by
  let y := x.floor.toNat
  let r := root y
  have floor0 : 0≤x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  have eq : (y:Rat)=(x.floor:Rat) := by exact_mod_cast (Int.toNat_of_nonneg floor0)
  have lo : r*r≤y := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using (root_spec y).1
  have hi : y+1≤(r+1)*(r+1) := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using (root_spec y).2
  have rl : (r:Rat)*(r:Rat)≤(y:Rat) := by exact_mod_cast lo
  have rh : (y:Rat)+1≤((r:Rat)+1)*((r:Rat)+1) := by exact_mod_cast hi
  have a := Rat.floor_le x
  have b := Rat.lt_floor_add_one x
  change (0:Rat)≤r ∧ (r:Rat)*(r:Rat)≤x ∧ x<((r:Rat)+1)*((r:Rat)+1)
  refine ⟨Rat.natCast_nonneg,?_,?_⟩ <;> simp only [Rat.intCast_add] at b <;> grind

/-- With computable integer square-root approximations at both densities,
the bound at the corrected center is [-1,L+1]. Here the trial density is
chosen by the displayed exact linear equation, and both root evaluations
exist for every nonnegative radicand. -/
theorem rounded_corrected_balance {d H L p : Rat} (hd : 0<d) (hh : H≤d) (hL : 0≤L)
    (nonneg : 0≤p*d*L) (nonneg₀ : 0≤criticalCurve d H*d*L)
    (shift : (2*d-H)*(criticalCurve d H-p)=rootRat (criticalCurve d H*d*L)) :
    -1 ≤ deficit d H p-rootRat (p*d*L) ∧ deficit d H p-rootRat (p*d*L) ≤ L+1 := by
  let s := rootRat (p*d*L)
  let t := rootRat (criticalCurve d H*d*L)
  let w := 2*d-H
  have wp : 0<w := by dsimp [w]; grind
  have ht := rootRat_bounds nonneg₀
  have hs := rootRat_bounds nonneg
  change 0≤s ∧ s*s≤p*d*L ∧ p*d*L<(s+1)*(s+1) at hs
  change 0≤t ∧ t*t≤criticalCurve d H*d*L ∧ criticalCurve d H*d*L<(t+1)*(t+1) at ht
  change w*(criticalCurve d H-p)=t at shift
  have eq : deficit d H p=t := (deficit_at_curve _ _ _ wp).trans shift
  have ord : p≤criticalCurve d H := by
    by_cases he : p≤criticalCurve d H
    · exact he
    · have h := Rat.mul_lt_mul_of_pos_left (Rat.not_le.mp he) wp
      grind
  have pos : 0≤d*L := by have := Rat.mul_le_mul_of_nonneg_left hL (Rat.le_of_lt hd); grind
  have hl := Rat.mul_le_mul_of_nonneg_right ord pos
  change -1≤deficit d H p-s ∧ deficit d H p-s≤L+1
  rw [eq]
  constructor
  · by_cases h : -1≤t-s
    · exact h
    · have he : t+1<s := by grind
      have h₁ := Rat.mul_lt_mul_of_pos_right he (show 0<s by grind)
      have h₂ := Rat.mul_lt_mul_of_pos_left he (show 0<t+1 by grind)
      grind
  · have rho : (t*t-(s+1)*(s+1))*w ≤ t*(d*L) := by
      have order : t*t-(s+1)*(s+1) ≤ (criticalCurve d H-p)*(d*L) := by grind
      have he := Rat.mul_le_mul_of_nonneg_right order (Rat.le_of_lt wp)
      have rearr : (criticalCurve d H-p)*(d*L)*w = t*(d*L) := by rw [←shift, Rat.mul_comm ((criticalCurve d H-p)*(d*L)) w, Rat.mul_assoc]
      rwa [rearr] at he
    have hr := Rat.mul_le_mul_of_nonneg_right (show t≤t+(s+1) by grind) pos
    have h : (t-(s+1))*w≤d*L := by
      by_cases he : (t-(s+1))*w≤d*L
      · exact he
      · have bad := Rat.mul_lt_mul_of_pos_right (Rat.not_le.mp he) (show 0<t+(s+1) by grind)
        grind
    have end' := Rat.mul_le_mul_of_nonneg_right (show d≤w by dsimp [w]; grind) hL
    by_cases he : t-s≤L+1
    · exact he
    · have bad := Rat.mul_lt_mul_of_pos_right (show L<t-(s+1) by grind) wp
      grind

end Bootstrap.FineInversion
