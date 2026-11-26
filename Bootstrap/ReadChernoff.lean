import Bootstrap.Finner

/-! Read-`k` Chernoff bounds at arbitrary rational exponential tilts. -/
namespace Bootstrap.Bernoulli

/-- Number of successful tests in a seed configuration. -/
def successes (I : Fin l → Bits n → Bool) (s : Bits n) : Nat := ones l (fun i => I i s)

private theorem weighted_switch (a b n : Nat) (I : Bits n → Bool) (t u : Nat) :
    weightedValue a b n (fun s => if I s then t else u) =
      t*weight a b n (fun s => I s=true) + u*weight a b n (fun s => I s=false) := by
  induction n with
  | zero =>
    cases h : I (fun j => Fin.elim0 j) <;> simp [weightedValue, weight, h]
  | succ n ih =>
    simp only [weightedValue, weight]
    rw [ih (fun s => I (prepend false s)), ih (fun s => I (prepend true s))]
    simp only [Nat.mul_add]
    ac_rfl

theorem count_product (l t u : Nat) (bits : Bits l) :
    finProduct (fun i => if bits i then t else u) = t^(ones l bits)*u^(l-ones l bits) := by
  rw [← atom_eq]
  induction l with
  | zero => simp [atom]
  | succ l ih =>
    rw [finProduct_succ, ih (fun i => bits i.succ)]
    rfl

theorem weighted_markov (a b n : Nat) (E : Bits n → Prop) (f : Bits n → Nat) (c : Nat)
    (h : ∀ s, E s → c ≤ f s) : weight a b n E*c ≤ weightedValue a b n f := by
  induction n with
  | zero =>
    by_cases he : E (fun i => Fin.elim0 i)
    · simpa [weight, weightedValue, he] using h _ he
    · simp [weight, weightedValue, he]
  | succ n ih =>
    have h0 := ih (fun s => E (prepend false s)) (fun s => f (prepend false s))
      (fun s => h (prepend false s))
    have h1 := ih (fun s => E (prepend true s)) (fun s => f (prepend true s))
      (fun s => h (prepend true s))
    simpa only [weight, weightedValue, Nat.add_mul, Nat.mul_assoc] using
      Nat.add_le_add (Nat.mul_le_mul_left b h0) (Nat.mul_le_mul_left a h1)

/-- Exact generating-function bound from Finner. For `u>0`, normalize the
weights and divide each test factor by `u^k` to obtain the moment bound for
`(t/u)^Z`, where `Z` is the number of successful tests. -/
theorem read_k_generating_bound (a b n l k t u : Nat) (hk : 0<k)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k) :
    (weightedValue a b n (fun s => t^(successes I s)*u^(l-successes I s)))^k * ((a+b)^n)^l ≤
      ((a+b)^n)^k * finProduct (fun i => t^k * weight a b n (fun s => I i s=true) +
        u^k * weight a b n (fun s => I i s=false)) := by
  let F := fun i (s : Bits n) => if I i s then t else u
  have hd (i : Fin l) : UsesOnly (mask i) (F i) := by
    intro s z h
    simp only [F, dep i s z h]
  have H := finner_read_k a b n l k hk mask F hd read
  have left (s : Bits n) : finProduct (fun i=>F i s) = t^(successes I s)*u^(l-successes I s) :=
    count_product l t u (fun i => I i s)
  have right (i : Fin l) : weightedValue a b n (fun s => (F i s)^k) =
      t^k * weight a b n (fun s => I i s=true) + u^k * weight a b n (fun s => I i s=false) := by
    rw [← weighted_switch a b n (I i) (t^k) (u^k)]
    apply congrArg (weightedValue a b n)
    funext s
    cases h : I i s <;> simp [F,h]
  simpa only [left,right] using H

theorem tilt_up {l t u r z : Nat} (htu : u≤t) (hr : r≤z) (hz : z≤l) :
    t^r*u^(l-r) ≤ t^z*u^(l-z) := by
  have hp := Nat.pow_le_pow_left htu (z-r)
  calc
    _ = t^r * (u^(z-r)*u^(l-z)) := by rw [← Nat.pow_add, show (z-r)+(l-z)=l-r by omega]
    _ ≤ t^r * (t^(z-r)*u^(l-z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_add, show r+(z-r)=z by omega]

theorem tilt_down {l t u r z : Nat} (htu : t≤u) (hz : z≤r) (hr : r≤l) :
    t^r*u^(l-r) ≤ t^z*u^(l-z) := by
  have h := tilt_up (l:=l) (r:=l-r) (z:=l-z) htu (by omega) (by omega)
  rw [show l-(l-r)=r by omega, show l-(l-z)=z by omega, Nat.mul_comm (u^(l-r)),
    Nat.mul_comm (u^(l-z))] at h
  exact h

private theorem read_k_tail (a b n l k t u : Nat) (hk : 0<k)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k)
    (E : Bits n → Prop) (c : Nat)
    (h : ∀ s, E s → c ≤ t^(successes I s)*u^(l-successes I s)) :
    (weight a b n E*c)^k * ((a+b)^n)^l ≤
      ((a+b)^n)^k * finProduct (fun i => t^k * weight a b n (fun s => I i s=true) +
        u^k * weight a b n (fun s => I i s=false)) := by
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (weighted_markov a b n E _ c h) k))
    (read_k_generating_bound a b n l k t u hk mask I dep read)

/-- Upper-tail Chernoff bound at a rational tilt `t/u ≥ 1`. -/
theorem read_k_upper_tail (a b n l k t u r : Nat) (hk : 0<k) (htu : u≤t)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k) :
    (weight a b n (fun s => r≤successes I s) * (t^r*u^(l-r)))^k * ((a+b)^n)^l ≤
      ((a+b)^n)^k * finProduct (fun i => t^k * weight a b n (fun s => I i s=true) +
        u^k * weight a b n (fun s => I i s=false)) :=
  read_k_tail a b n l k t u hk mask I dep read _ _ (fun _ h => tilt_up htu h (ones_le _))

/-- Lower-tail Chernoff bound at a rational tilt `t/u ≤ 1`. -/
theorem read_k_lower_tail (a b n l k t u r : Nat) (hk : 0<k) (htu : t≤u) (hr : r≤l)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k) :
    (weight a b n (fun s => successes I s≤r) * (t^r*u^(l-r)))^k * ((a+b)^n)^l ≤
      ((a+b)^n)^k * finProduct (fun i => t^k * weight a b n (fun s => I i s=true) +
        u^k * weight a b n (fun s => I i s=false)) :=
  read_k_tail a b n l k t u hk mask I dep read _ _ (fun _ h => tilt_down htu h hr)

def functionSum {l : Nat} (f : Fin l → Nat) := (List.ofFn f).sum

theorem functionSum_succ (f : Fin (l+1) → Nat) :
    functionSum f = f 0 + functionSum (fun i : Fin l => f i.succ) := by
  simp [functionSum,List.ofFn_succ]

theorem functionSum_add {l : Nat} (f g : Fin l → Nat) :
    functionSum (fun i=>f i+g i) = functionSum f + functionSum g := by
  induction l with
  | zero => simp [functionSum]
  | succ l ih =>
    rw [functionSum_succ, functionSum_succ f, functionSum_succ g, ih (fun i=> f i.succ) (fun i=>g i.succ)]
    omega

theorem functionSum_mul {l : Nat} (c : Nat) (f : Fin l → Nat) :
    functionSum (fun i=>c*f i) = c*functionSum f := by
  induction l with
  | zero => simp [functionSum]
  | succ l ih => rw [functionSum_succ, functionSum_succ f, ih (fun i=>f i.succ), Nat.mul_add]

theorem functionSum_const (l c : Nat) : functionSum (fun _ : Fin l=>c) = l*c := by
  induction l with
  | zero => simp [functionSum]
  | succ l ih => rw [functionSum_succ,ih,Nat.succ_mul,Nat.add_comm]

/-- `W` times the expected number of successful tests, with `W=(a+b)^n`. -/
noncomputable def meanNumerator (a b : Nat) (I : Fin l → Bits n → Bool) : Nat :=
  functionSum (fun i=>weight a b n (fun s=>I i s=true))

theorem meanNumerator_le_uniform (a b n l R : Nat) (I : Fin l → Bits n → Bool)
    (h : ∀ i, weight a b n (fun s => I i s=true) ≤ R) :
    meanNumerator a b I ≤ l*R := by
  induction l with
  | zero => simp [meanNumerator,functionSum]
  | succ l ih =>
    change functionSum (fun i : Fin (l+1) => weight a b n (fun s=>I i s=true)) ≤ _
    rw [functionSum_succ, Nat.succ_mul, Nat.add_comm (l*R) R]
    exact Nat.add_le_add (h 0) (ih (fun i=>I i.succ) (fun i=>h i.succ))

private theorem value_add (a b n : Nat) (F G : Bits n → Nat) :
    weightedValue a b n (fun s => F s+G s) = weightedValue a b n F + weightedValue a b n G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weightedValue, ih, Nat.mul_add]
    omega

private theorem value_zero (a b n : Nat) : weightedValue a b n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [weightedValue, ih]

theorem meanNumerator_eq_expectation (a b n l : Nat) (I : Fin l → Bits n → Bool) :
    meanNumerator a b I = weightedValue a b n (successes I) := by
  induction l with
  | zero =>
    change functionSum (l:=0) _ = weightedValue a b n (fun _=>0)
    simp [functionSum, value_zero]
  | succ l ih =>
    let J := fun j : Fin l => I j.succ
    have he : successes I = fun s => (if I 0 s then 1 else 0) + successes J s := rfl
    rw [he, value_add, weighted_switch a b n (I 0)]
    change functionSum (fun i : Fin (l+1)=>weight a b n (fun s=>I i s=true)) = _
    rw [functionSum_succ, ← ih J]
    simp [meanNumerator,J]

private theorem aggregate_marginals (a b n l k t u : Nat) (I : Fin l → Bits n → Bool) :
    l^l*finProduct (fun i=>t^k*weight a b n (fun s=>I i s=true) +
      u^k*weight a b n (fun s=>I i s=false)) ≤
      (t^k*meanNumerator a b I + u^k*(l*(a+b)^n - meanNumerator a b I))^l := by
  let yes := fun i => weight a b n (fun s=>I i s=true)
  let no := fun i => weight a b n (fun s=>I i s=false)
  have one (i : Fin l) : yes i + no i = (a+b)^n := by
    have he : (fun s=>I i s=false) = (fun s=>¬I i s=true) := by
      funext s
      cases I i s <;> simp
    dsimp only [yes,no]
    rw [he, weight_add_compl]
  have total : functionSum yes + functionSum no = l*(a+b)^n := by
    rw [← functionSum_add]
    simp only [one, functionSum_const]
  have hn : functionSum no = l*(a+b)^n - functionSum yes := by omega
  let C := fun i=> t^k*yes i + u^k*no i
  have hg := scaled_amgm (List.ofFn C)
  simp only [List.length_ofFn] at hg
  change l^l * finProduct C ≤ (functionSum C)^l at hg
  have hsum : functionSum C = t^k*functionSum yes + u^k*(l*(a+b)^n-functionSum yes) := by
    dsimp only [C]
    rw [functionSum_add, functionSum_mul, functionSum_mul, hn]
  rw [hsum] at hg
  exact hg

private theorem aggregate_cut (a b n l k t u X : Nat) (I : Fin l → Bits n → Bool)
    (h : X ≤ ((a+b)^n)^k*finProduct (fun i=>t^k*weight a b n (fun s=>I i s=true) +
      u^k*weight a b n (fun s=>I i s=false))) :
    l^l*X ≤ ((a+b)^n)^k *
      (t^k*meanNumerator a b I + u^k*(l*(a+b)^n - meanNumerator a b I))^l := by
  have hg := aggregate_marginals a b n l k t u I
  exact Nat.le_trans (Nat.mul_le_mul_left (l^l) h)
    (by rw [← Nat.mul_left_comm _ (l^l)]; exact Nat.mul_le_mul_left _ hg)

/-- Mean-only read-`k` upper-tail estimate. After division, with `z=t/u`
and `μ=E Z`, this is `Pr[Z≥r]^k z^(kr) ≤ (1+(μ/l)(z^k−1))^l`. -/
theorem read_k_upper_mean (a b n l k t u r : Nat) (hk : 0<k) (htu : u≤t)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k) :
    l^l * ((weight a b n (fun s => r≤successes I s)*(t^r*u^(l-r)))^k * ((a+b)^n)^l) ≤
      ((a+b)^n)^k*(t^k*meanNumerator a b I + u^k*(l*(a+b)^n-meanNumerator a b I))^l :=
  aggregate_cut a b n l k t u _ I (read_k_upper_tail a b n l k t u r hk htu mask I dep read)

/-- Mean-only lower-tail bound at every rational tilt `0≤t/u≤1`. -/
theorem read_k_lower_mean (a b n l k t u r : Nat) (hk : 0<k) (htu : t≤u) (hr : r≤l)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ k) :
    l^l * ((weight a b n (fun s => successes I s≤r)*(t^r*u^(l-r)))^k * ((a+b)^n)^l) ≤
      ((a+b)^n)^k*(t^k*meanNumerator a b I + u^k*(l*(a+b)^n-meanNumerator a b I))^l :=
  aggregate_cut a b n l k t u _ I (read_k_lower_tail a b n l k t u r hk htu hr mask I dep read)

private theorem quarter_power (P W z g l : Nat) (h : (P*z)^5*4^l ≤ W^5*g^l) :
    P^80*z^80*(4^16)^l ≤ W^80*(g^16)^l := by
  have eq (x : Nat) : (x^l)^16=(x^16)^l := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  have eq' (x : Nat) : (x^5)^16=x^80 := (Nat.pow_mul x 5 16).symm
  have hh := Nat.pow_le_pow_left h 16
  rwa [Nat.mul_pow ((P*z)^5) (4^l), Nat.mul_pow (W^5) (g^l), eq' (P*z), eq' W,
    Nat.mul_pow P z 80, eq 4, eq g] at hh

/-- A numerical lower-tail estimate for the two-round filling argument.
If all test probabilities are at least one quarter and each bit enters at
most five tests, the probability of at most `l/8` successes is at most
`2^(-l/80)`. The tilt used here is `7/8`. -/
theorem quarter_read_five (a b n l r : Nat) (hab : 0<a+b) (hr : 8*r≤l)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j) ≤ 5)
    (marginal : ∀ i, (a+b)^n ≤ 4*weight a b n (fun s=>I i s=true)) :
    2^l * weight a b n (fun s=>successes I s≤r)^80 ≤ ((a+b)^n)^80 := by
  let W := (a+b)^n
  let P := weight a b n (fun s=>successes I s≤r)
  let z := 7^r*8^(l-r)
  let g := 3*8^5+7^5
  let term := fun i => 7^5*weight a b n (fun s=>I i s=true) + 8^5*weight a b n (fun s=>I i s=false)
  have one (i : Fin l) : 4*term i ≤ W*g := by
    let y := weight a b n (fun s=>I i s=true)
    let v := weight a b n (fun s=>I i s=false)
    have he : (fun s=>I i s=false) = (fun s=>¬I i s=true) := by
      funext s; cases I i s <;> simp
    have total : y+v=W := by dsimp only [y,v,W]; rw [he,weight_add_compl]
    have h : W ≤ 4*y := marginal i
    change 4*(16807*y+32768*v) ≤ W*115111
    omega
  have prod := finProduct_mono one
  rw [finProduct_mul (fun _=>4) term, finProduct_const,finProduct_const] at prod
  have tail : (P*z)^5*W^l ≤ W^5*finProduct term :=
    read_k_lower_tail a b n l 5 7 8 r (by decide) (by decide) (by omega) mask I dep read
  have cmp : ((P*z)^5*4^l)*W^l ≤ (W^5*g^l)*W^l := calc
    _ = 4^l*((P*z)^5*W^l) := by ac_rfl
    _ ≤ 4^l*(W^5*finProduct term) := Nat.mul_le_mul_left _ tail
    _ = W^5*(4^l*finProduct term) := by ac_rfl
    _ ≤ W^5*((W*g)^l) := Nat.mul_le_mul_left _ prod
    _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have hmul := (Nat.mul_le_mul_right_iff (Nat.pow_pos (Nat.pow_pos hab))).mp cmp
  have rise : (7^10*8^70)^l ≤ z^80 := by
    have h := tilt_down (l:=80*l) (t:=7) (u:=8) (r:=10*l) (z:=80*r)
      (by decide) (by omega) (by omega)
    rw [show 80*l-10*l=70*l by omega,show 80*l-80*r=80*(l-r) by omega] at h
    simp only [z,Nat.mul_pow, ← Nat.pow_mul]
    simpa only [Nat.mul_comm 80 r,Nat.mul_comm 80 (l-r)] using h
  have hfixed : 2*g^16 ≤ 4^16*(7^10*8^70) := by decide
  have norm := quarter_power P W z g l hmul
  change 2^l*P^80 ≤ W^80
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (n:=l) (by decide : 0<g^16))).mp
  calc
    _ = P^80*(2*g^16)^l := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ P^80*(4^16*(7^10*8^70))^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfixed l)
    _ = P^80*(7^10*8^70)^l*(4^16)^l := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ P^80*z^80*(4^16)^l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rise)
    _ ≤ _ := norm

end Bootstrap.Bernoulli
