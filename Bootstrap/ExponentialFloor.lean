import Bootstrap.RealCoverSharp

/-! The integer part of exp(K/v) for a nonnegative completed-real K,
including exact integer values. Rational comparisons use Euler's positive
approximants to the natural exponential. -/
namespace Bootstrap.ExponentialFloor
open NaturalGrowth RealCoverSharp

private theorem rate_cap (K : Poisson.Mean) {j r : Nat} (ok : rateLE K j r) : j≤r*K.bound := by
  have rp : 0<(r:Rat) := by exact_mod_cast ok.1
  have twice : 0<2*(r:Rat) := Rat.mul_pos (by decide) rp
  let e : Rat := 1/(2*(r:Rat))
  have ep : 0<e := (Rat.lt_div_iff twice).mpr (by grind only)
  have he : e*(2*(r:Rat))=1 := Rat.div_mul_cancel (Rat.ne_of_gt twice)
  obtain ⟨N,cut⟩ := ok.2 e ep
  have h := cut N (Nat.le_refl _)
  have bound := Rat.mul_le_mul_of_nonneg_left (K.range N).2 (Rat.le_of_lt rp)
  have half : (2:Rat)*j ≤ 2*((r:Rat)*K.bound)+1 := by grind only
  have discrete : 2*j≤2*(r*K.bound)+1 := by exact_mod_cast half
  omega

def Lower (K : Poisson.Mean) (v n : Nat) : Prop :=
  ∀ X Y, 0<Y → X<n^v*Y →
    ∃ j r m, rateLE K j r ∧ 0<m ∧ X^r*(den m)^j < Y^r*(num m)^j

private theorem ceiling_estimate (K : Poisson.Mean) {v : Nat} (hv : 0<v) {j r m : Nat}
    (ok : rateLE K j r) (hm : 0<m) :
    (num m)^j ≤ (4^K.bound)^(v*r)*(den m)^j := by
  have bound := Nat.le_trans (euler_cap m hm) (Nat.mul_le_mul_right _ (by decide : 3≤4))
  have exponent : j≤K.bound*(v*r) := by
    have jr := rate_cap K ok
    have rr := Nat.le_mul_of_pos_left r hv
    apply Nat.le_trans jr
    simpa only [Nat.mul_comm K.bound r] using Nat.mul_le_mul_left K.bound rr
  calc
    _ ≤ (4*den m)^j := Nat.pow_le_pow_left bound _
    _ ≤ _ := by rw [Nat.mul_pow,←Nat.pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exponent)

private theorem maximal (K : Poisson.Mean) (v : Nat) (hv : 0<v) :
    ∃ L, Lower K v L ∧ ∀ n, Lower K v n → n≤L := by
  refine Box.exists_max_on (C:=Lower K v) id ?_ (4^K.bound) ?_
  · refine ⟨0,?_⟩
    intro X Y _ less
    simp [Nat.zero_pow hv] at less
  · intro n low
    change n≤4^K.bound
    by_cases fits : n≤4^K.bound
    · exact fits
    have pw := Nat.pow_lt_pow_left (by omega : 4^K.bound<n) (by omega : v≠0)
    obtain ⟨j,r,m,ok,mp,h⟩ := low ((4^K.bound)^v) 1 (by decide) (by simpa only [Nat.mul_one] using pw)
    have top := ceiling_estimate K hv ok mp
    rw [←Nat.pow_mul,Nat.one_pow,Nat.one_mul] at h
    omega

noncomputable def floorExp (K : Poisson.Mean) (v : Nat) (hv : 0<v) : Nat :=
  (maximal K v hv).choose

/-- Every rational strictly below floor(exp(K/v))^v is exceeded by an
Euler approximant to exp(K). -/
theorem floor_lower (K : Poisson.Mean) (v : Nat) (hv : 0<v) :
    ∀ X Y, 0<Y → X<(floorExp K v hv)^v*Y →
      ∃ j r m, rateLE K j r ∧ 0<m ∧ X^r*(den m)^j < Y^r*(num m)^j :=
  (maximal K v hv).choose_spec.1

theorem floor_pos (K : Poisson.Mean) (v : Nat) (hv : 0<v) : 0<floorExp K v hv := by
  apply (maximal K v hv).choose_spec.2 1
  intro X Y _ strict
  have zero : rateLE K 0 1 := by
    refine ⟨by decide,fun e ep=>⟨0,fun i _=>?_⟩⟩
    have pos := (K.range i).1
    change 0≤1*(K.val i+e)
    grind only
  refine ⟨0,1,1,zero,by decide,?_⟩
  simpa only [Nat.one_pow,Nat.pow_one,Nat.pow_zero,Nat.mul_one,Nat.one_mul] using strict

/-- A rational upper bound for exp(K) lies strictly below (L+1)^v. This
distinguishes the floor from the preceding integer even at equality. -/
theorem strict_upper (K : Poisson.Mean) (v : Nat) (hv : 0<v) :
    ∃ X Y, 0<Y ∧ X<(floorExp K v hv+1)^v*Y ∧ ∀ j r m, rateLE K j r → 0<m →
      Y^r*(num m)^j≤X^r*(den m)^j := by
  classical
  let L := floorExp K v hv
  apply Classical.byContradiction
  intro no
  have next : Lower K v (L+1) := by
    intro X Y yp small
    apply Classical.byContradiction
    intro never
    apply no
    refine ⟨X,Y,yp,small,?_⟩
    intro j r m jr mp
    by_cases cap : Y^r*(num m)^j≤X^r*(den m)^j
    · exact cap
    · exact False.elim (never ⟨j,r,m,jr,mp,by omega⟩)
  have h := (maximal K v hv).choose_spec.2 (L+1) next
  change L+1≤L at h
  omega

/-- The next integer bounds every Euler approximant. -/
theorem floor_upper (K : Poisson.Mean) (v : Nat) (hv : 0<v) :
    ∀ j r m, rateLE K j r → 0<m →
      (num m)^j≤(floorExp K v hv+1)^(v*r)*(den m)^j := by
  let L := floorExp K v hv
  intro j r m ok mp
  by_cases within : (num m)^j≤(L+1)^(v*r)*(den m)^j
  · exact within
  have major : Lower K v (L+1) := by
    intro X Y yp cut
    refine ⟨j,r,m,ok,mp,?_⟩
    have scaled := Nat.pow_le_pow_left (Nat.le_of_lt cut) r
    calc _ ≤ ((L+1)^v*Y)^r*(den m)^j := Nat.mul_le_mul_right _ scaled
         _ = Y^r*((L+1)^(v*r)*(den m)^j) := by rw [Nat.mul_pow,←Nat.pow_mul]; ac_rfl
         _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos yp)
  have impossible := (maximal K v hv).choose_spec.2 (L+1) major
  change L+1≤L at impossible
  omega

end Bootstrap.ExponentialFloor
