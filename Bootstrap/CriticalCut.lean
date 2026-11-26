import Bootstrap.Continuity

/-! The rational critical-density cut is independent of the choice of
numerator and denominator. The dyadic bisection constructs nested intervals
of length exactly `2⁻ʲ` whose left endpoint lies below the cut and whose
right endpoint belongs to it. -/

namespace Bootstrap

open Bernoulli

private theorem prepend_const (k : Nat) (b : Bool) :
    prepend b (fun _ : Fin k => b) = fun _ => b := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

open Classical in
private theorem weight_zero_seed (b k : Nat) (E : Bits k → Prop) :
    weight 0 b k E = if E (fun _ => false) then b^k else 0 := by
  induction k with
  | zero =>
    have h : (fun i : Fin 0 => (Fin.elim0 i : Bool)) = fun _ => false := by
      funext i; exact Fin.elim0 i
    simp [weight, h]
  | succ k ih =>
    simp only [weight, Nat.zero_mul, Nat.add_zero, ih, prepend_const]
    by_cases h : E (fun _ => false) <;> simp [h, Nat.pow_succ, Nat.mul_comm]

open Classical in
private theorem weight_one_seed (a k : Nat) (E : Bits k → Prop) :
    weight a 0 k E = if E (fun _ => true) then a^k else 0 := by
  induction k with
  | zero =>
    have h : (fun i : Fin 0 => (Fin.elim0 i : Bool)) = fun _ => true := by
      funext i; exact Fin.elim0 i
    simp [weight, h]
  | succ k ih =>
    simp only [weight, Nat.zero_mul, Nat.zero_add, ih, prepend_const]
    by_cases h : E (fun _ => true) <;> simp [h, Nat.pow_succ, Nat.mul_comm]

theorem fillWeight_one {d n : Nat} (adj : Site d n → Site d n → Prop) (a : Nat) :
    fillWeight adj a 0 = a^(sites n d).length := by
  classical
  have hf : fillEvent adj (fun _ => true) := by
    intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_sites x)
    exact closure_contains_seed x ⟨i,hi,rfl⟩
  simp only [fillWeight, weight_one_seed, hf, if_true]

theorem fillWeight_zero {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0 < d) (hn : 0 < n) (b : Nat) : fillWeight adj 0 b = 0 := by
  classical
  have hf : ¬ fillEvent adj (fun _ => false) := by
    intro h
    let x : Site d n := fun _ => ⟨0,hn⟩
    apply closure_least (C := fun _ => False) (fun _ hs => ?_) (fun _ hs => ?_) x (h x)
    · obtain ⟨_,_,he⟩ := hs
      contradiction
    · obtain ⟨f, _, hf⟩ := hs
      exact (hf ⟨0,hd⟩).2
  simp only [fillWeight, weight_zero_seed, hf, if_false]

theorem atLeastHalf_one {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a : Nat) (ha : 0 < a) : AtLeastHalf adj a 0 := by
  constructor
  · omega
  · rw [fillWeight_one, Nat.add_zero]
    omega

theorem not_atLeastHalf_zero {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0 < d) (hn : 0 < n) (b : Nat) : ¬ AtLeastHalf adj 0 b := by
  intro h
  have hb : 0 < b := by simpa only [Nat.zero_add] using h.1
  have hh := h.2
  rw [fillWeight_zero adj hd hn, Nat.zero_add, Nat.mul_zero] at hh
  exact Nat.not_le_of_lt (Nat.pow_pos hb) hh

theorem atLeastHalf_scale {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b m : Nat) (hm : 0 < m) : AtLeastHalf adj (m*a) (m*b) ↔ AtLeastHalf adj a b := by
  unfold AtLeastHalf fillWeight
  rw [← Nat.mul_add, Nat.mul_pow, weight_scale, show ∀ w z : Nat, 2*(w*z) = w*(2*z) by
    intro w z; ac_rfl, Nat.mul_le_mul_left_iff (Nat.pow_pos hm)]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    have hp := h.1
    by_cases he : a+b = 0
    · simp [he] at hp
    · omega
  · exact fun h => ⟨Nat.mul_pos hm h.1, h.2⟩

/-- The cut is upper closed for the ordinary order on rational densities,
including when the two densities use different denominators. -/
theorem atLeastHalf_mono_rational {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b u v : Nat) (huv : 0 < u+v) (horder : (u+v)*a ≤ (a+b)*u)
    (h : AtLeastHalf adj a b) : AtLeastHalf adj u v := by
  let c := (a+b)*u-(u+v)*a
  have hsum : (u+v)*a+(u+v)*b = (a+b)*u+(a+b)*v := by simp only [Nat.add_mul]; ac_rfl
  have hf : (u+v)*a+c = (a+b)*u := by dsimp [c]; omega
  have hs : (a+b)*v+c = (u+v)*b := by omega
  have hlow := (atLeastHalf_scale adj a b (u+v) huv).mpr h
  rw [← hs] at hlow
  have hhigh := atLeastHalf_mono_density adj ((u+v)*a) ((a+b)*v) c hlow
  rw [hf] at hhigh
  exact (atLeastHalf_scale adj u v (a+b) h.1).mp hhigh

theorem atLeastHalf_congr_rational {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b u v : Nat) (hab : 0 < a+b) (huv : 0 < u+v)
    (h : (u+v)*a = (a+b)*u) : AtLeastHalf adj a b ↔ AtLeastHalf adj u v :=
  ⟨atLeastHalf_mono_rational adj a b u v huv (Nat.le_of_eq h),
   atLeastHalf_mono_rational adj u v a b hab (Nat.le_of_eq h.symm)⟩

def dyadicCut {d n : Nat} (adj : Site d n → Site d n → Prop) (j i : Nat) : Prop :=
  AtLeastHalf adj i (2^j-i)

open Classical in
noncomputable def lowerDyadicIndex {d n : Nat} (adj : Site d n → Site d n → Prop) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let l := lowerDyadicIndex adj j
    if dyadicCut adj (j+1) (2*l+1) then 2*l else 2*l+1

private theorem dyadicDouble {d n : Nat} (adj : Site d n → Site d n → Prop) (j i : Nat) :
    dyadicCut adj (j+1) (2*i) ↔ dyadicCut adj j i := by
  have heq : 2^(j+1)-2*i = 2*(2^j-i) := by rw [Nat.pow_succ, Nat.mul_sub]; omega
  unfold dyadicCut
  rw [heq]
  exact atLeastHalf_scale adj i (2^j-i) 2 (by decide)

/-- Consecutive dyadic intervals are nested. Their endpoints are the
integers `l,l+1` divided by `2^j`. -/
theorem dyadic_nested {d n : Nat} (adj : Site d n → Site d n → Prop) (j : Nat) :
    2*(lowerDyadicIndex adj j) ≤ lowerDyadicIndex adj (j+1) ∧
      lowerDyadicIndex adj (j+1)+1 ≤ 2*(lowerDyadicIndex adj j+1) := by
  simp only [lowerDyadicIndex]
  split <;> omega

theorem dyadic_bracket {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0 < d) (hn : 0 < n) (j : Nat) :
    lowerDyadicIndex adj j < 2^j ∧
    ¬ dyadicCut adj j (lowerDyadicIndex adj j) ∧
    dyadicCut adj j (lowerDyadicIndex adj j+1) := by
  classical
  induction j with
  | zero =>
    refine ⟨by change 0 < 1; decide, not_atLeastHalf_zero adj hd hn 1, atLeastHalf_one adj 1 (by decide)⟩
  | succ j ih =>
    let l := lowerDyadicIndex adj j
    have hsz : l < 2^j := ih.1
    have hL : ¬ dyadicCut adj (j+1) (2*l) := fun h => ih.2.1 ((dyadicDouble adj j l).1 h)
    have hU := (dyadicDouble adj j (l+1)).mpr ih.2.2
    have eu : 2*(l+1) = 2*l+1+1 := by omega
    rw [eu] at hU
    change (if dyadicCut adj (j+1) (2*l+1) then 2*l else 2*l+1) < 2^(j+1) ∧ _
    by_cases h : dyadicCut adj (j+1) (2*l+1)
    · simp only [lowerDyadicIndex, show lowerDyadicIndex adj j = l by rfl, h,if_true,Nat.pow_succ]
      exact ⟨by omega, hL, True.intro⟩
    · simp only [lowerDyadicIndex, show lowerDyadicIndex adj j = l by rfl, h,if_false,Nat.pow_succ]
      exact ⟨by omega, id, hU⟩

/-- The bisection brackets the entire rational cut. Every rational at or
below the left endpoint fails the half-probability test. Every rational at
or above the right endpoint passes it. -/
theorem dyadic_separates_cut {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0 < d) (hn : 0 < n) (j a b : Nat) (hab : 0 < a+b) :
    (2^j*a ≤ (a+b)*lowerDyadicIndex adj j → ¬ AtLeastHalf adj a b) ∧
    ((a+b)*(lowerDyadicIndex adj j+1) ≤ 2^j*a → AtLeastHalf adj a b) := by
  let l := lowerDyadicIndex adj j
  obtain ⟨hl, hL, hU⟩ := dyadic_bracket adj hd hn j
  change l < 2^j at hl
  have es : l+(2^j-l) = 2^j := by omega
  have et : (l+1)+(2^j-(l+1)) = 2^j := by omega
  constructor
  · intro h hhalf
    apply hL
    apply atLeastHalf_mono_rational adj a b l (2^j-l) _ _ hhalf
    · rw [es]; exact Nat.pow_pos (by decide)
    · rwa [es]
  · intro h
    apply atLeastHalf_mono_rational adj (l+1) (2^j-(l+1)) a b hab _ hU
    rwa [et]

/-- Both endpoint filling probabilities approach one half. For an interval
at level `j`, each normalized error is at most `n^d / 2^j`. -/
theorem dyadic_half_error {d n : Nat} (adj : Site d n → Site d n → Prop)
    (hd : 0 < d) (hn : 0 < n) (j : Nat) :
    let m := 2^j
    let l := lowerDyadicIndex adj j
    let k := n^d
    m*(m^k-2*fillWeight adj l (m-l)) ≤ 2*k*m^k ∧
    m*(2*fillWeight adj (l+1) (m-(l+1))-m^k) ≤ 2*k*m^k := by
  let m := 2^j
  let l := lowerDyadicIndex adj j
  let k := n^d
  let L := fillWeight adj l (m-l)
  let U := fillWeight adj (l+1) (m-(l+1))
  change m*(m^k-2*L) ≤ 2*k*m^k ∧ m*(2*U-m^k) ≤ 2*k*m^k
  obtain ⟨hl,hL,hU⟩ := dyadic_bracket adj hd hn j
  change l < m at hl
  have hm : 0 < m := Nat.pow_pos (by decide)
  have eL : l+(m-l) = m := by omega
  have eU : l+1+(m-(l+1)) = m := by omega
  have hleft : 2*L < m^k := by
    apply Classical.byContradiction
    intro h
    apply hL
    constructor
    · rw [eL]; exact hm
    · rw [eL, sites_length]
      exact Nat.le_of_not_lt h
  have hright : m^k ≤ 2*U := by
    have hu := hU.2
    change (l+1+(m-(l+1)))^(sites n d).length ≤ 2*U at hu
    simpa only [eU,sites_length] using hu
  have hdif : m*U ≤ m*L+k*m^k := by
    have h := Bernoulli.weight_shift_le l (m-(l+1)) 1 (sites n d).length (fillEvent adj)
    have eT : l+(m-(l+1))+1 = m := by omega
    have eb : m-(l+1)+1 = m-l := by omega
    simpa only [eT, eb, sites_length, Nat.mul_one, k] using h
  have hL' := Nat.mul_le_mul_left m (Nat.le_of_lt hleft)
  have hU' := Nat.mul_le_mul_left m hright
  have hgap := Nat.mul_le_mul_left 2 hdif
  simp only [Nat.mul_add] at hgap
  have e (x : Nat) : m*(2*x) = 2*(m*x) := by ac_rfl
  rw [e] at hL' hU'
  simp only [Nat.mul_sub, e, Nat.mul_assoc]
  omega

end Bootstrap
