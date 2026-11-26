import Bootstrap.ReadChernoff
import Bootstrap.ShortBoxes

/-! Lower-tail estimate for the outward gains in the refined upper bound,
in terms of the actual sum of the individual Bernoulli probabilities. -/
namespace Bootstrap.Bernoulli

private theorem miss_half {x H t : Nat} (hp : 0<H) (le : x≤H) (enough : H≤t*x) :
    2*(H-x)^t ≤ H^t := by
  have uv := Nat.sub_add_cancel le
  have h := disjoint_trials_bound (H-x) x t
  rw [uv,Nat.pow_succ] at h
  have h' := Nat.le_trans (Nat.mul_le_mul_right ((H-x)^t) (by omega : 2*H≤H+t*x)) h
  apply Nat.le_of_mul_le_mul_right (c:=H) _ hp
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h'

/-- If the expected number of independent hits is at least 2b, the chance
of no hits is at most 2^(-b). -/
theorem misses_dyadic {x H l b : Nat} (hH : 0<H) (le : x≤H)
    (enough : 2*b*H ≤ l*x) : 2^b*(H-x)^l ≤ H^l := by
  by_cases z : b=0
  · subst b; simpa using Nat.pow_le_pow_left (Nat.sub_le H x) l
  have hb : 0<b := Nat.zero_lt_of_ne_zero z
  let t := l/b
  have split : l=b*t+l%b := (Nat.div_add_mod l b).symm
  have remain : (l%b)*x ≤ b*H := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt _ hb)) le
  have big : b*H ≤ b*(t*x) := by
    rw [split,Nat.add_mul,Nat.mul_assoc] at enough
    rw [Nat.two_mul,Nat.mul_assoc b t x] at enough
    omega
  have group := miss_half hH le (Nat.le_of_mul_le_mul_left big hb)
  have power := Nat.pow_le_pow_left group b
  calc
    _ = (2*(H-x)^t)^b * (H-x)^(l%b) := by
      rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc,←Nat.pow_add,Nat.mul_comm t b,←split]
    _ ≤ (H^t)^b*H^(l%b) := Nat.mul_le_mul power (Nat.pow_le_pow_left (Nat.sub_le H x) _)
    _ = _ := by rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm t b,←split]

/-- For read-k indicators, if the mean is at least 4k(r+h), the chance of
at most r hits is at most 2^(-h). Each indicator may have its own marginal. -/
theorem read_lower_rare (a b n l k r h : Nat) (hab : 0<a+b) (hl : 0<l) (hk : 0<k)
    (hr : r≤l) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i => mask i j) ≤ k)
    (mu : (4*k*(r+h))*(a+b)^n ≤ meanNumerator a b I) :
    weight a b n (fun s => successes I s ≤ r) * 2^h ≤ (a+b)^n := by
  let P := weight a b n (fun s => successes I s ≤ r)
  let W := (a+b)^n
  let M := meanNumerator a b I
  let U := 2^k
  let H := U*(l*W)
  let x := (U-1)*M
  let j := k*(r+h)
  have hW : 0<W := Nat.pow_pos hab
  have hU : 2 ≤ U := Nat.pow_le_pow_right (n:=2) (by decide) hk
  have hM : M≤l*W := meanNumerator_le_uniform a b n l W I (fun _ => weight_le_total ..)
  have hH : 0<H := Nat.mul_pos (by omega) (Nat.mul_pos hl hW)
  have xH : x≤H := Nat.mul_le_mul (Nat.sub_le U 1) hM
  have discount : 2*j*H ≤ l*x := by
    have mu' : 4*j*W ≤ M := by
      simpa only [j,W,Nat.mul_assoc] using mu
    have comp : 2*U ≤ 4*(U-1) := by omega
    calc
      _ = l*((2*U)*(j*W)) := by dsimp [H]; ac_rfl
      _ ≤ l*((4*(U-1))*(j*W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ comp)
      _ = l*((U-1)*(4*j*W)) := by ac_rfl
      _ ≤ l*x := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mu')
  have rare := misses_dyadic hH xH discount
  have raw := read_k_lower_mean a b n l k 1 2 r hk (by decide) hr mask I dep read
  have form : M+U*(l*W-M)=H-x := by
    have h1 : l*W-M+M=l*W := Nat.sub_add_cancel hM
    have h2 : U-1+1=U := by omega
    have eq : (M+U*(l*W-M))+x=H := calc
      _ = U*(l*W-M)+((U-1)+1)*M := by dsimp [x]; rw [Nat.add_mul,Nat.one_mul]; omega
      _ = U*(l*W-M+M) := by rw [h2,Nat.mul_add]
      _ = H := by rw [h1]
    omega
  simp only [Nat.one_pow,Nat.one_mul] at raw
  change l^l*((P*2^(l-r))^k*W^l) ≤ W^k*(M+U*(l*W-M))^l at raw
  rw [form] at raw
  have o := Nat.le_trans (Nat.mul_le_mul_left (2^j) raw)
    (by rw [Nat.mul_left_comm (2^j) (W^k)]; exact Nat.mul_le_mul_left _ rare)
  have clear : 2^j*l^l*((P*2^(l-r))^k*W^l) =
      (P*2^h)^k*(H^l) := by
    dsimp only [j,H,U]
    rw [Nat.mul_pow P,Nat.mul_pow P,Nat.mul_pow (2^k),Nat.mul_pow l W,
      ←Nat.pow_mul 2 (l-r) k,←Nat.pow_mul 2 h k,←Nat.pow_mul 2 k l]
    have exp : k*(r+h)+(l-r)*k = h*k+k*l := by
      have rl : l-r+r=l := Nat.sub_add_cancel hr
      have hh := congrArg (fun z => k*z) rl
      simp only [Nat.mul_add] at hh ⊢
      grind
    have combine := congrArg (fun s : Nat => 2^s) exp
    change 2^(k*(r+h)+(l-r)*k) = 2^(h*k+k*l) at combine
    rw [Nat.pow_add,Nat.pow_add] at combine
    calc _ = (2^(k*(r+h))*2^((l-r)*k))*(l^l*P^k*W^l) := by ac_rfl
         _ = _ := by rw [combine]; ac_rfl
  rw [←Nat.mul_assoc (2^j) (l^l),clear] at o
  exact (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp (Nat.le_of_mul_le_mul_right o (Nat.pow_pos hH))

end Bootstrap.Bernoulli
