import Bootstrap.OptimizedChernoff

/-! Sharp read-k upper-tail constant. Optimizing the rational tilt on
arbitrarily fine grids removes rounding losses. Its finite Euler factor
(1+1/l)^l, for l indicators, is bounded above by e. -/
namespace Bootstrap.Bernoulli

theorem remove_rounding {X Y m : Nat}
    (est : ∀ u, 0<u → ∃ t, u≤t ∧ X*t^m≤Y*(t+1)^m) : X≤Y := by
  obtain ⟨t,hu,ht⟩ := est ((X+1)*(m+1)) (Nat.mul_pos (by omega) (by omega))
  have base : m<t := by
    exact Nat.le_trans (Nat.le_mul_of_pos_left (m+1) (show 0<X+1 by omega)) hu
  have pos := Nat.pow_pos (by omega : 0<t) (n:=m)
  have rb := reciprocal_binomial t m (by omega)
  have h : ((t-m)*X)*t^m ≤ (Y*t)*t^m := by
    calc
      _ = (t-m)*(X*t^m) := Nat.mul_assoc ..
      _ ≤ (t-m)*(Y*(t+1)^m) := Nat.mul_le_mul_left _ ht
      _ = Y*((t-m)*(t+1)^m) := by ac_rfl
      _ ≤ Y*t^(m+1) := Nat.mul_le_mul_left _ rb
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  have cmp := Nat.le_of_mul_le_mul_right h pos
  by_cases xy : X≤Y
  · exact xy
  have force := Nat.mul_le_mul_right t (show Y+1≤X by omega)
  have big : X*m<t := by rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at hu; omega
  have decomp : (t-m)*X+m*X=t*X := by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [Nat.succ_mul] at force
  rw [Nat.mul_comm m X,Nat.mul_comm t X] at decomp
  omega

private theorem finite_tilt {l r k M W P t u : Nat} (hr : r≤l) (hw : 0<W) (hu : 0<u)
    (lower : t^k*M≤u^k*(r*W))
    (raw : l^l*((P*(t^r*u^(l-r)))^k*W^l)≤W^k*(t^k*M+u^k*(l*W-M))^l) :
    (P^k*(t^k)^r)*l^l≤(W^k*(l+r)^l)*(u^k)^r := by
  let U := u^k
  let c := W^l*U^(l-r)
  have cpos : 0<c := Nat.mul_pos (Nat.pow_pos hw) (Nat.pow_pos (Nat.pow_pos hu))
  have cap : t^k*M+U*(l*W-M)≤(U*W)*(l+r) := by
    apply Nat.le_trans (Nat.add_le_add lower (Nat.mul_le_mul_left U (Nat.sub_le (l*W) M)))
    exact Nat.le_of_eq (by rw [Nat.mul_add]; ac_rfl)
  have add : U^l=U^r*U^(l-r) := by rw [←Nat.pow_add,Nat.add_sub_of_le hr]
  apply Nat.le_of_mul_le_mul_right _ cpos
  calc
    _ = l^l*((P*(t^r*u^(l-r)))^k*W^l) := by
      rw [Nat.mul_pow P,Nat.mul_pow (t^r),swap_powers t r k,swap_powers u (l-r) k]
      dsimp only [c,U]; ac_rfl
    _ ≤ _ := raw
    _ ≤ W^k*((U*W)*(l+r))^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap l)
    _ = _ := by rw [Nat.mul_pow (U*W),Nat.mul_pow U W,add]; dsimp only [c,U]; ac_rfl

/-- Scalar optimization of a read-k moment bound, for any finite product law. -/
theorem upper_from_tilts (l k r P W M : Nat) (wp : 0<W) (hk : 0<k) (hr : 0<r)
    (hrl : r≤l) (gap : M≤r*W) (markov : P*r≤M)
    (tilts : ∀ t u, u≤t → l^l*((P*(t^r*u^(l-r)))^k*W^l)≤
      W^k*(t^k*M+u^k*(l*W-M))^l) :
    (P^k*(r*W)^r)*l^l≤(W^k*M^r)*(l+r)^l := by
  by_cases zero : M=0
  · have pzero := (Nat.mul_eq_zero.mp (show P*r=0 by omega)).resolve_right (Nat.ne_of_gt hr)
    rw [pzero,Nat.zero_pow hk]; simp
  change (P^k*(r*W)^r)*l^l≤(W^k*M^r)*(l+r)^l
  apply remove_rounding (m:=k*r)
  intro u up
  let v := max u k
  let G := v^k*(r*W)
  have vp : 0<v := Nat.lt_of_lt_of_le up (Nat.le_max_left ..)
  have start : M*k^k≤G := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_max_right ..) _) gap
  obtain ⟨t,_,lo,hi⟩ := bracket_root k M G hk (by omega) start
  have vt : v≤t := by
    by_cases too : t<v
    · have bad : M*(t+1)^k≤G := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left too _))
        (Nat.le_trans (Nat.mul_le_mul_right _ gap) (Nat.le_of_eq (Nat.mul_comm ..)))
      omega
    · omega
  refine ⟨t,Nat.le_trans (Nat.le_max_left ..) vt,?_⟩
  have low := finite_tilt hrl wp vp (by simpa only [Nat.mul_comm M] using lo)
    (tilts t v vt)
  have high : ((r*W)*(v^k))^r≤(M*(t+1)^k)^r :=
    Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm ..)) (Nat.le_of_lt hi)) _
  apply Nat.le_of_mul_le_mul_right (c:=(v^k)^r) _ (Nat.pow_pos (Nat.pow_pos vp))
  change _ ≤ (W^k*M^r*(l+r)^l)*(t+1)^(k*r)*(v^k)^r
  calc
    _ = ((P^k*(t^k)^r)*l^l)*((r*W)*v^k)^r := by rw [Nat.mul_pow (r*W),Nat.pow_mul]; ac_rfl
    _ ≤ ((W^k*(l+r)^l)*(v^k)^r)*(M*(t+1)^k)^r := Nat.mul_le_mul low high
    _ = _ := by rw [Nat.mul_pow M,Nat.pow_mul]; ac_rfl

/-- The optimized finite Chernoff bound, with the rational factor
(1+r/l)^l before comparison to the exponential. -/
theorem read_k_upper_finite (a b n l k r : Nat) (hab : 0<a+b) (hk : 0<k) (hr : 0<r)
    (hrl : r≤l) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (gap : meanNumerator a b I≤r*(a+b)^n) :
    let P := weight a b n (fun s => r≤successes I s)
    let W := (a+b)^n
    (P^k*(r*W)^r)*l^l ≤ (W^k*(meanNumerator a b I)^r)*(l+r)^l := by
  intro P W
  apply upper_from_tilts _ _ _ _ _ _ (Nat.pow_pos hab) hk hr hrl gap
  · rw [meanNumerator_eq_expectation]; exact weighted_markov a b n _ _ _ (fun _ h=>h)
  · exact fun t u htu=>read_k_upper_mean a b n l k t u r hk htu mask I dep read

/-- Finite Euler majorant for the upper read-k bound. The per-indicator
Bernoulli upper envelope B may exceed the actual mean of any indicator. -/
theorem read_k_upper_euler (a b n l k r B : Nat) (hab : 0<a+b) (hk : 0<k) (hr : 0<r)
    (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (hm : ∀ i, weight a b n (fun s=>I i s=true) ≤ B) :
    let P := weight a b n (fun s => r≤successes I s)
    let W := (a+b)^n
    P^k*(r*W*l^l)^r ≤ W^k*((l*B)*(l+1)^l)^r := by
  intro P W
  by_cases possible : r≤l
  · have lp : 0<l := by omega
    have bound := meanNumerator_le_uniform a b n l B I hm
    by_cases gap : meanNumerator a b I≤r*W
    · have raw := read_k_upper_finite a b n l k r hab hk hr possible mask I dep read gap
      change (P^k*(r*W)^r)*l^l ≤ (W^k*(meanNumerator a b I)^r)*(l+r)^l at raw
      have grow := Nat.pow_le_pow_left (bernoulli_linear l r) l
      rw [Nat.mul_pow,Nat.mul_pow,swap_powers l r l,swap_powers (l+1) r l] at grow
      apply Nat.le_of_mul_le_mul_right (c:=l^l) _ (Nat.pow_pos lp)
      calc
        _ = ((P^k*(r*W)^r)*l^l)*(l^l)^r := by rw [Nat.mul_pow (r*W)]; ac_rfl
        _ ≤ ((W^k*(meanNumerator a b I)^r)*(l+r)^l)*(l^l)^r := Nat.mul_le_mul_right _ raw
        _ ≤ ((W^k*(l*B)^r)*l^l)*((l+1)^l)^r := by
          apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _))))
          simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (W^k*(l*B)^r) grow
        _ = _ := by rw [Nat.mul_pow (l*B)]; ac_rfl
    · have hM : r*W≤l*B := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (weight_le_total _ _ _ _) _)
        (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.pow_le_pow_left (Nat.le_succ _) _)) _)
  · have eq : (fun s => r≤successes I s) = (fun _=>False) := by
      funext s; apply propext; exact ⟨fun h=>possible (Nat.le_trans h (ones_le _)),False.elim⟩
    dsimp only [P]
    rw [eq,weight_empty,Nat.zero_pow hk,Nat.zero_mul]
    exact Nat.zero_le _

/-- Every Euler approximant from above dominates the finite constant in
the read bound. Equivalently (1+1/l)^l (1-1/j)^j ≤ 1 for every j≥1.
The second factor tends to the zero probability of a Poisson(1) law. -/
theorem euler_cross (l j : Nat) (hl : 0<l) (hj : 0<j) :
    (l+1)^l*(j-1)^j≤l^l*j^j := by
  have w := weighted_amgm l j ((l+1)*j) ((j-1)*l)
  have balance : l*((l+1)*j)+j*((j-1)*l)=(l+j)*(l*j) := by
    have eq : j-1+1=j := by omega
    have part := congrArg (fun x=>l*j*x) eq
    dsimp only at part
    rw [Nat.mul_add,Nat.mul_one] at part
    grind only
  have pw : ((l+1)*j)^l*((j-1)*l)^j≤(l*j)^(l+j) := by
    rw [balance,Nat.mul_pow (l+j)] at w
    exact Nat.le_of_mul_le_mul_left w (Nat.pow_pos (by omega))
  apply Nat.le_of_mul_le_mul_right (c:=j^l*l^j) _ (Nat.mul_pos (Nat.pow_pos hj) (Nat.pow_pos hl))
  calc
    _ = ((l+1)*j)^l*((j-1)*l)^j := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ _ := pw
    _ = _ := by rw [Nat.pow_add,Nat.mul_pow,Nat.mul_pow]; ac_rfl

end Bootstrap.Bernoulli
