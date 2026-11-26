import Bootstrap.GrowthStep

/-! The natural-exponential radii and failure bounds of Proposition 3.3.
Comparison with exp(x) for nonnegative integer x uses the supremum of
Euler's positive rational approximants (1+1/m)^(mx). A rational exponent
is cleared by taking a positive integer power. -/
namespace Bootstrap.NaturalGrowth
open Faces Growth

def num (m : Nat) := (m+1)^m
def den (m : Nat) := m^m

/-- Euler's rational approximants to e are at most 3. -/
theorem euler_cap (m : Nat) (hm : 0<m) : num m≤3*den m := by
  have sub (r : Nat) (hr : r≤m) : (m+1)^r*m^2≤m^r*(m^2+r*m+r^2) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have rr : r*r≤r*m := Nat.mul_le_mul_left _ (by omega)
      have step : (m^2+r*m+r^2)*(m+1) ≤ m*(m^2+(r+1)*m+(r+1)^2) := by grind
      calc
        _ = ((m+1)^r*m^2)*(m+1) := by rw [Nat.pow_succ (m+1) r]; ac_rfl
        _ ≤ (m^r*(m^2+r*m+r^2))*(m+1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ ≤ _ := by rw [Nat.mul_assoc,Nat.pow_succ m r,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ step
  apply Nat.le_of_mul_le_mul_right (c:=m^2) _ (Nat.pow_pos hm)
  have bound := sub m (Nat.le_refl _)
  simpa only [num,den,show m^2+m*m+m^2=3*m^2 by grind,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using bound

/-- w/z ≤ exp(-j/r), with r>0, expressed by rational comparisons. -/
def ExpBound (w z r j : Nat) : Prop :=
  ∀ m, 0<m → w^r*(num m)^j≤z^r*(den m)^j

/-- The least integer that bounds every Euler approximant to exp(x). -/
noncomputable def ceilExp (x : Nat) : Nat := by
  classical
  exact leastThrough (fun n=>∀ m, 0<m → (num m)^x≤n*(den m)^x) (3^x)

theorem ceilExp_spec (x : Nat) :
    (∀ m, 0<m → (num m)^x≤ceilExp x*(den m)^x) ∧
    ∀ n, (∀ m, 0<m → (num m)^x≤n*(den m)^x) → ceilExp x≤n := by
  classical
  let P := fun n => ∀ m, 0<m → (num m)^x≤n*(den m)^x
  have h := leastThrough_spec P (3^x)
  have cap : P (3^x) := by
    intro m hm
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (euler_cap m hm) x
  refine ⟨(h.2 _ (Nat.le_refl _) cap).1,?_⟩
  intro n up
  by_cases small : n≤3^x
  · exact (h.2 _ small up).2
  · exact Nat.le_trans h.1 (by omega)

theorem ceilExp_range (x : Nat) : 2^x≤ceilExp x ∧ ceilExp x≤4^x := by
  have h := ceilExp_spec x
  refine ⟨by simpa only [num,den,Nat.pow_one,Nat.one_pow,Nat.mul_one] using h.1 1 (by decide),?_⟩
  apply h.2
  intro m hm
  have cap := Nat.le_trans (euler_cap m hm) (Nat.mul_le_mul_right _ (by decide : 3≤4))
  simpa only [Nat.mul_pow] using Nat.pow_le_pow_left cap x

noncomputable def radius (D S : Nat) : Nat → Nat
  | 0 => S
  | i+1 => ceilExp ((radius D S i)^(4*D))

theorem radius_step {D S : Nat} (dpos : 0<D) (i : Nat) : radius D S i≤radius D S (i+1) := by
  let x := radius D S i
  exact Nat.le_trans (Nat.le_self_pow (by omega : 4*D≠0) x)
    (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (ceilExp_range _).1)

theorem radius_start {D S : Nat} (dpos : 0<D) (i : Nat) : S≤radius D S i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (radius_step dpos i)

theorem polynomial_majorize (A B : Nat) : ∃ D₀, ∀ D S, D₀≤D → 1000*D≤S → S≤B*(D+1)^A →
    ∀ i, (radius D S i)^(8*D)≤tower (height D+2+i) := by
  obtain ⟨E,grows⟩ := GrowthHeight.polynomial_majorize A B
  refine ⟨E+1,?_⟩
  intro D S large floor polynomial i
  induction i with
  | zero => exact grows D S (by omega) (by omega) polynomial 0
  | succ i ih =>
    let x := radius D S i
    have start := radius_start (S:=S) (by omega : 0<D) i
    have big : 16*D≤x^(4*D) := Nat.le_trans (by dsimp [x]; omega) (Nat.le_self_pow (by omega) x)
    apply Nat.le_trans (Nat.pow_le_pow_left (ceilExp_range _).2 _)
    change (4^(x^(4*D)))^(8*D) ≤ 2^tower (height D+2+i)
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_mul,←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ = (x^(4*D))*(16*D) := by grind
      _ ≤ (x^(4*D))*(x^(4*D)) := Nat.mul_le_mul_left _ big
      _ = x^(8*D) := by rw [←Nat.pow_add]; congr 1; omega
      _ ≤ _ := ih

theorem dyadic {w z j : Nat} (h : ExpBound w z 1 j) : w*2^j≤z := by
  simpa only [num,den,Nat.pow_one,Nat.one_pow,Nat.mul_one] using h 1 (by decide)

theorem from_four {w z j : Nat} (h : w*4^j≤z) : ExpBound w z 1 j := by
  intro m hm
  have cap := Nat.le_trans (euler_cap m hm) (Nat.mul_le_mul_right _ (by decide : 3≤4))
  calc
    _ ≤ w*((4*den m)^j) := by rw [Nat.pow_one]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap j)
    _ ≤ _ := by rw [Nat.mul_pow,←Nat.mul_assoc,Nat.pow_one]; exact Nat.mul_le_mul_right _ h

private theorem block_rate {w z D n r : Nat} (rp : 0<r)
    (h : w*2^(8*D*(n/r+1))≤z) : ExpBound w z r (5*D*n) := by
  have ncap : n≤(n/r+1)*r := by simpa only [Nat.mul_comm r] using Nat.le_of_lt (Nat.lt_mul_div_succ n rp)
  have exp : 3^(5*D*n)≤(2^(8*D*(n/r+1)))^r := by
    calc _ = (3^5)^(D*n) := by rw [←Nat.pow_mul]; congr 1; ac_rfl
         _ ≤ (2^8)^(D*n) := Nat.pow_le_pow_left (by decide) _
         _ ≤ _ := by
            rw [←Nat.pow_mul,←Nat.pow_mul]
            apply Nat.pow_le_pow_right (by decide)
            have := Nat.mul_le_mul_left (8*D) ncap
            simpa only [Nat.mul_assoc] using this
  intro m hm
  calc _ ≤ w^r*((3*den m)^(5*D*n)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (euler_cap m hm) _)
       _ ≤ _ := by
         rw [Nat.mul_pow,←Nat.mul_assoc]
         apply Nat.mul_le_mul_right
         exact Nat.le_trans (Nat.mul_le_mul_left _ exp) (by simpa only [←Nat.mul_pow] using Nat.pow_le_pow_left h r)

private theorem starting_radius (K : Nat) : ∃ D₀, ∀ a b D S s, D₀≤D → 1000*D≤S → s≤D →
    0<a → a+b≤K*a → ∀ (base : Nat → Nat → Prop) [DecidableRel base], (∀ ell, base 0 ell) →
    (∀ k ell T, k+ell=s → base k ell → (ell+1)*(2*S+2)^k≤T →
      ExpBound (maxFailure a b k ell S T) ((a+b)^T) 1 (100*D)) →
    ∀ k ell T, k+ell=s → let R := radius D S (stepsToBase base k ell)
      (ell+1)*(2*R+2)^k≤T → ExpBound (maxFailure a b k ell R T) ((a+b)^T) 1 (100*D) := by
  obtain ⟨E,grow⟩ := GrowthStep.dimension_step_strong K
  refine ⟨E+1,?_⟩
  intro a b D S s large wide sD ha density base inst zero input k
  induction k with
  | zero => intro ell T he; exact input 0 ell T he (zero ell)
  | succ k ih =>
    intro ell T he
    by_cases here : base (k+1) ell
    · simpa only [stepsToBase,if_pos here,radius] using input (k+1) ell T he here
    simp only [stepsToBase,if_neg here]
    let i := stepsToBase base k (ell+1)
    let R := radius D S i
    let N := radius D S (i+1)
    intro norm
    change (ell+1)*(2*N+2)^(k+1)≤T at norm
    have start : S≤R := radius_start (by omega) _
    have next : R≤N := radius_step (by omega) _
    have enough : (ell+2)*(2*R+2)^k≤T := by
      have more : ell+2≤(ell+1)*(2*N+2) :=
        Nat.le_trans (by omega : ell+2≤(ell+1)*2) (Nat.mul_le_mul_left _ (by omega))
      have cap := Nat.mul_le_mul more (Nat.pow_le_pow_left (by omega : 2*R+2≤2*N+2) k)
      rw [Nat.pow_succ] at norm
      exact Nat.le_trans cap (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) norm)
    have prior := ih (ell+1) T (by omega) enough
    have result := grow a b k ell D R N T ha density (by omega) (by omega) (by omega)
      (ceilExp_range _).1 norm (dyadic prior)
    apply from_four
    simpa only [show (4:Nat)=2^2 by decide,←Nat.pow_mul,show 2*(100*D)=200*D by omega] using result

/-- Proposition 3.3 with the natural exponential in the initial hypothesis,
both probability bounds, and every upward step of the radius schedule. -/
theorem growth (K : Nat) : ∃ D₀, ∀ a b D S, D₀≤D → 1000*D≤S → 0<a → a+b≤K*a →
    ∀ (base : Nat → Nat → Prop) [DecidableRel base], (∀ ell, base 0 ell) →
    (∀ k ell T, k+ell≤D → base k ell → (ell+1)*(2*S+2)^k≤T →
      ExpBound (maxFailure a b k ell S T) ((a+b)^T) 1 (100*D)) →
    ∀ k ell n T, k+ell≤D → let R := radius D S (stepsToBase base k ell)
      R≤n → (ell+1)*(2*n+2)^k≤T →
      ExpBound (maxFailure a b k ell R T) ((a+b)^T) 1 (100*D) ∧
      ExpBound (maxFailure a b k ell n T) ((a+b)^T) R (5*D*n) := by
  obtain ⟨E,initial⟩ := starting_radius K
  refine ⟨E+1,?_⟩
  intro a b D S large wide ha density base inst zero input k ell n T dim R rn norm
  have small := Nat.le_trans (Nat.mul_le_mul_left (ell+1) (Nat.pow_le_pow_left (by omega : 2*R+2≤2*n+2) k)) norm
  have start := initial a b D S (k+ell) (by omega) wide dim ha density base zero
    (fun k' ell' T' sum yes fit => input k' ell' T' (by omega) yes fit) k ell T rfl small
  have hR := radius_start (S:=S) (by omega : 0<D) (stepsToBase base k ell)
  change S≤R at hR
  exact ⟨start,block_rate (by omega : 0<R) (BlockGrowth.maxFailure_block_tail_eight a b k ell R n D T
    (by omega) (by omega) rn (by omega) norm (dyadic start))⟩

end Bootstrap.NaturalGrowth
