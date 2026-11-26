import Bootstrap.ReadChernoff

/-! Integer optimization of the upper read-`k` Chernoff bound. -/
namespace Bootstrap.Bernoulli

theorem reciprocal_binomial (u m : Nat) (h : m≤u) :
    (u-m)*(u+1)^m ≤ u^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (u-(m+1))*(u+1) ≤ (u-m)*u := by
      rw [show u-m=(u-(m+1))+1 by omega, Nat.mul_add, Nat.succ_mul, Nat.mul_one]
      omega
    calc
      _ = ((u-(m+1))*(u+1))*(u+1)^m := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((u-m)*u)*(u+1)^m := Nat.mul_le_mul_right _ hstep
      _ = ((u-m)*(u+1)^m)*u := by ac_rfl
      _ ≤ u^(m+1)*u := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := (Nat.pow_succ _ _).symm

/-- Elementary `(1+1/u)^k ≤ 4` for `1≤k≤u`. -/
private theorem step_four (k u : Nat) (hk : 0<k) (h : k≤u) : (u+1)^k ≤ 4*u^k := by
  have hpos : 0<u := by omega
  have hb := reciprocal_binomial (2*u) k (by omega)
  rw [Nat.pow_succ] at hb
  have half : (2*u+1)^k ≤ 2*(2*u)^k := by
    apply (Nat.mul_le_mul_left_iff hpos).mp
    calc
      _ ≤ (2*u-k)*(2*u+1)^k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := hb
      _ = _ := by ac_rfl
  have hs : (4*u)*(u+1) ≤ (2*u+1)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    grind
  have raised := Nat.pow_le_pow_left hs k
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 2 k, Nat.pow_mul] at raised
  have hweak := Nat.le_trans raised (Nat.pow_le_pow_left half 2)
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (n:=k) (Nat.mul_pos (by decide : 0<4) hpos))).mp
  calc
    _ ≤ _ := hweak
    _ = _ := by
      rw [Nat.mul_pow 2 ((2*u)^k), ← Nat.pow_mul, Nat.mul_comm k 2, Nat.pow_mul,
        Nat.mul_pow 2 u 2, Nat.mul_pow 4 (u^2) k, Nat.pow_two u, Nat.mul_pow u u k, Nat.mul_pow 4 u k]
      change 4*(4^k*(u^k*u^k)) = 4^k*u^k*(4*u^k)
      ac_rfl

theorem bernoulli_linear (u r : Nat) : (u+r)*u^r ≤ u*(u+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have one : (u+(r+1))*u ≤ (u+r)*(u+1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    calc
      _ = ((u+(r+1))*u)*u^r := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((u+r)*(u+1))*u^r := Nat.mul_le_mul_right _ one
      _ = ((u+r)*u^r)*(u+1) := by ac_rfl
      _ ≤ (u*(u+1)^r)*(u+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem relaxed_exponential (l r : Nat) (hl : 0<l) :
    (l+r)^l ≤ 4^r*l^l := by
  have h := Nat.pow_le_pow_left (bernoulli_linear l r) l
  have perm (x : Nat) : (x^r)^l=(x^l)^r := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  rw [Nat.mul_pow, Nat.mul_pow, perm (l+1)] at h
  have hh := Nat.le_trans h (Nat.mul_le_mul_left (l^l) (Nat.pow_le_pow_left (step_four l l hl (Nat.le_refl _)) r))
  rw [Nat.mul_pow 4 (l^l), ← perm l] at hh
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (n:=l) (Nat.pow_pos (n:=r) hl))).mp
  exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))

theorem bracket_root (k M G : Nat) (hk : 0<k) (hM : 0<M) (start : M*k^k ≤ G) :
    ∃ t, k≤t ∧ M*t^k ≤ G ∧ G < M*(t+1)^k := by
  have search (v : Nat) (hv : k≤v) (exceeds : G<M*v^k) :
      ∃ t, k≤t ∧ M*t^k≤G ∧ G<M*(t+1)^k := by
    induction v with
    | zero => omega
    | succ v ih =>
      have hlow : k≤v := by
        by_cases h : k=v+1
        · rw [← h] at exceeds
          omega
        · omega
      by_cases h : G<M*v^k
      · exact ih hlow h
      · exact ⟨v,hlow,by omega,exceeds⟩
  let v := max k (G+1)
  have hkv : k≤v := Nat.le_max_left _ _
  have hx : G+1≤v := Nat.le_max_right _ _
  have hvp : v≤v^k := by
    simpa using Nat.pow_le_pow_right (n:=v) (by omega) (show 1≤k by omega)
  have hmul : v^k≤M*v^k := by simpa using Nat.mul_le_mul_right (v^k) hM
  exact search v hkv (by omega)

theorem swap_powers (x a b : Nat) : (x^a)^b=(x^b)^a := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]

private theorem absorb_tilt (l k r M W P t u : Nat) (hl : 0<l) (hW : 0<W) (hu : 0<u)
    (hr : r≤l) (hscale : t^k*M ≤ u^k*(r*W))
    (raw : l^l*((P*(t^r*u^(l-r)))^k*W^l) ≤
      W^k*(t^k*M+u^k*(l*W-M))^l) :
    P^k * (t^k)^r ≤ W^k*(4*u^k)^r := by
  let T := t^k
  let U := u^k
  have hB : t^k*M+u^k*(l*W-M) ≤ (U*W)*(l+r) := by
    have hh := Nat.add_le_add hscale (Nat.mul_le_mul_left U (Nat.sub_le (l*W) M))
    exact Nat.le_trans hh (Nat.le_of_eq (by dsimp only [U]; rw [Nat.mul_add]; ac_rfl))
  let common := l^l*W^l*U^(l-r)
  have hcommon : 0<common := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hl) (Nat.pow_pos hW))
    (Nat.pow_pos (Nat.pow_pos hu))
  apply (Nat.mul_le_mul_right_iff hcommon).mp
  have heq : U^l=U^r*U^(l-r) := by rw [← Nat.pow_add, Nat.add_sub_of_le hr]
  calc
    _ = l^l*((P*(t^r*u^(l-r)))^k*W^l) := by
      dsimp only [common,U]
      rw [Nat.mul_pow P, Nat.mul_pow (t^r), swap_powers t r k, swap_powers u (l-r) k]
      ac_rfl
    _ ≤ _ := raw
    _ ≤ W^k*((U*W)*(l+r))^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB l)
    _ = W^k*((U*W)^l*(l+r)^l) := by rw [Nat.mul_pow (U*W)]
    _ ≤ W^k*((U*W)^l*(4^r*l^l)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (relaxed_exponential l r hl))
    _ = _ := by
      dsimp only [common]
      change _ = W^k*(4*U)^r*(l^l*W^l*U^(l-r))
      rw [Nat.mul_pow U W, heq, Nat.mul_pow 4 U]
      ac_rfl

/-- Optimized read-`k` Chernoff upper tail. For positive total weight and
`0<r≤l` with `μ≤r`, this is the integer form of
`Pr[Z≥r]^k ≤ (16 μ/r)^r`, where `μ=E Z`. The constant is uniform in `k`. -/
theorem read_k_upper_optimized (a b n l k r : Nat) (hab : 0<a+b) (hk : 0<k)
    (hr : 0<r) (hrl : r≤l) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k)
    (gap : meanNumerator a b I ≤ r*(a+b)^n) :
    weight a b n (fun s=>r≤successes I s)^k * (r*(a+b)^n)^r ≤
      ((a+b)^n)^k * (16*meanNumerator a b I)^r := by
  let P := weight a b n (fun s=>r≤successes I s)
  let M := meanNumerator a b I
  let W := (a+b)^n
  have hW : 0<W := Nat.pow_pos hab
  by_cases hz : M=0
  · have hm : P*r ≤ M := by
      rw [show M=weightedValue a b n (successes I) from meanNumerator_eq_expectation a b n l I]
      exact weighted_markov a b n _ _ _ (fun _ h=>h)
    have hpr : P*r=0 := by omega
    have hp : P=0 := (Nat.mul_eq_zero.mp hpr).resolve_right (by omega)
    change P^k*(r*W)^r ≤ W^k*(16*M)^r
    cases k with
    | zero => omega
    | succ k => simp [hp]
  let U := k^k
  let G := U*(r*W)
  have hstart : M*k^k ≤ G := by simpa only [Nat.mul_comm M] using Nat.mul_le_mul_left U gap
  obtain ⟨t,hkt,ht,ht'⟩ := bracket_root k M G hk (by omega) hstart
  have small := absorb_tilt l k r M W P t k (by omega) hW hk hrl
    (by simpa only [Nat.mul_comm (t^k)] using ht)
    (read_k_upper_mean a b n l k t k r hk hkt mask I dep read)
  have bound : (r*W)*U ≤ (4*M)*t^k := by
    have h := Nat.le_trans (Nat.le_of_lt ht') (Nat.mul_le_mul_left M (step_four k t hk hkt))
    change U*(r*W) ≤ M*(4*t^k) at h
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  have hU : 0<U^r := Nat.pow_pos (Nat.pow_pos hk)
  change P^k*(r*W)^r ≤ W^k*(16*M)^r
  apply (Nat.mul_le_mul_right_iff hU).mp
  calc
    _ = P^k*((r*W)*U)^r := by rw [Nat.mul_pow (r*W)]; ac_rfl
    _ ≤ P^k*((4*M)*t^k)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound r)
    _ = (P^k*(t^k)^r)*(4*M)^r := by rw [Nat.mul_pow (4*M)]; ac_rfl
    _ ≤ (W^k*(4*U)^r)*(4*M)^r := Nat.mul_le_mul_right _ small
    _ = _ := by
      rw [Nat.mul_pow 4 U, Nat.mul_pow 4 M, Nat.mul_pow 16 M,
        show (16:Nat)=4*4 by decide,Nat.mul_pow 4 4]
      ac_rfl

/-- Uniform-marginal version without conditions on the mean or the number of
tests. The right-hand side covers the trivial regime as well. -/
theorem read_k_upper_uniform (a b n l k r B : Nat) (hab : 0<a+b) (hk : 0<k)
    (hr : 0<r) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k)
    (hm : ∀ i, weight a b n (fun s=>I i s=true) ≤ B) :
    weight a b n (fun s=>r≤successes I s)^k * (r*(a+b)^n)^r ≤
      ((a+b)^n)^k * (16*(l*B))^r := by
  have hμ := meanNumerator_le_uniform a b n l B I hm
  by_cases hl : r≤l
  · by_cases gap : meanNumerator a b I ≤ r*(a+b)^n
    · exact Nat.le_trans (read_k_upper_optimized a b n l k r hab hk hr hl mask I dep read gap)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hμ) r))
    · have hlow : r*(a+b)^n ≤ 16*(l*B) := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (weight_le_total _ _ _ _) k)
        (Nat.pow_le_pow_left hlow r)
  · have he : (fun s=>r≤successes I s) = (fun _=>False) := by
      funext s
      apply propext
      constructor
      · intro h
        exact hl (Nat.le_trans h (ones_le _))
      · exact False.elim
    rw [he, weight_empty]
    cases k with
    | zero => omega
    | succ k => simp

end Bootstrap.Bernoulli
