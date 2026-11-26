import Bootstrap.GridProbability

/-! Finite Bernoulli probabilities on rational parameters. Scaling both
integer weights leaves the probability unchanged. At equal denominators the
probability of an increasing event changes by at most the number of bits
times the change in density. -/
namespace Bootstrap.Bernoulli

/-- Changing the representation of a rational density scales its event
weight and its normalizing constant by the same factor. -/
theorem weight_scale (a b m k : Nat) (E : Bits k → Prop) :
    weight (m*a) (m*b) k E = m^k * weight a b k E := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    simp only [weight, ih, Nat.pow_succ, Nat.mul_add]
    ac_rfl

/-- One-sided modulus of continuity, in integer weights. The two parameters
are `a/(a+b+c)` and `(a+c)/(a+b+c)`; the statement also holds for events
that are not increasing. -/
theorem weight_shift_le (a b c k : Nat) (E : Bits k → Prop) :
    (a+b+c) * weight (a+c) b k E ≤
      (a+b+c) * weight a (b+c) k E + k*c*(a+b+c)^k := by
  let T := a+b+c
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    let E₀ (s : Bits k) := E (prepend false s)
    let E₁ (s : Bits k) := E (prepend true s)
    let L₀ := weight a (b+c) k E₀
    let L₁ := weight a (b+c) k E₁
    let H₀ := weight (a+c) b k E₀
    let H₁ := weight (a+c) b k E₁
    let err := k*c*T^k
    have h₀ : T*H₀ ≤ T*L₀ + err := ih E₀
    have h₁ : T*H₁ ≤ T*L₁ + err := ih E₁
    have hL₁ : L₁ ≤ T^k := by
      simpa only [T, Nat.add_assoc] using weight_le_total a (b+c) k E₁
    change T*(b*H₀+(a+c)*H₁) ≤ T*((b+c)*L₀+a*L₁) + (k+1)*c*T^(k+1)
    calc
      T*(b*H₀+(a+c)*H₁) = b*(T*H₀)+(a+c)*(T*H₁) := by
        rw [Nat.mul_add]; ac_rfl
      _ ≤ b*(T*L₀+err)+(a+c)*(T*L₁+err) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h₀) (Nat.mul_le_mul_left _ h₁)
      _ = T*(b*L₀+a*L₁) + T*c*L₁ + T*err := by
        dsimp only [T]
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
      _ ≤ T*(b*L₀+a*L₁) + T*c*T^k + T*err := by
        exact Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left (T*c) hL₁) _) _
      _ ≤ T*((b+c)*L₀+a*L₁) + T*c*T^k + T*err := by
        apply Nat.add_le_add_right
        apply Nat.add_le_add_right
        exact Nat.mul_le_mul_left T (Nat.add_le_add_right
          (Nat.mul_le_mul_right L₀ (by omega : b ≤ b+c)) _)
      _ = T*((b+c)*L₀+a*L₁) + (k+1)*c*T^(k+1) := by
        simp only [err, Nat.pow_succ, Nat.add_mul, Nat.one_mul]
        ac_rfl

/-- With denominator `T`, the absolute increment of the normalized
probability of an increasing event is bounded by `k*c/T`.
All factors are retained to cover zero bits without division. -/
theorem increasing_weight_lipschitz (a b c k : Nat) (E : Bits k → Prop)
    (hE : Increasing E) :
    (a+b+c) * (weight (a+c) b k E - weight a (b+c) k E) ≤ k*c*(a+b+c)^k := by
  have hmono := weight_mono_density a b c k E hE
  have hbound := weight_shift_le a b c k E
  rw [Nat.mul_sub]
  omega

/-- The same estimate for arbitrary rational representations, obtained by
passing to the product denominator. For positive denominators this is exactly
the inequality `P_{p'}(E) - P_p(E) ≤ k (p' - p)` when `p ≤ p'`. -/
theorem rational_weight_lipschitz (a b u v k : Nat) (E : Bits k → Prop)
    (hE : Increasing E) (horder : (u+v)*a ≤ (a+b)*u) :
    ((a+b)*(u+v)) * ((a+b)^k * weight u v k E - (u+v)^k * weight a b k E) ≤
      k * ((a+b)*u - (u+v)*a) * ((a+b)*(u+v))^k := by
  let c := (a+b)*u - (u+v)*a
  have sums : (u+v)*a + (u+v)*b = (a+b)*u + (a+b)*v := by
    simp only [Nat.add_mul]
    ac_rfl
  have h₁ : (u+v)*a + c = (a+b)*u := by dsimp [c]; omega
  have h₂ : (a+b)*v + c = (u+v)*b := by omega
  have hT : (u+v)*a + (a+b)*v + c = (a+b)*(u+v) := by
    rw [Nat.mul_add]
    omega
  have h := increasing_weight_lipschitz ((u+v)*a) ((a+b)*v) c k E hE
  rw [hT, h₁, h₂, weight_scale, weight_scale] at h
  exact h

end Bootstrap.Bernoulli

namespace Bootstrap

/-- The finite graph filling probability is Lipschitz in rational seed
density with constant `n^d`. Both sides are cleared of denominators. -/
theorem fillWeight_lipschitz {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b u v : Nat) (horder : (u+v)*a ≤ (a+b)*u) :
    ((a+b)*(u+v)) *
      ((a+b)^(n^d)*fillWeight adj u v - (u+v)^(n^d)*fillWeight adj a b) ≤
      n^d * ((a+b)*u - (u+v)*a) * ((a+b)*(u+v))^(n^d) := by
  simpa only [fillWeight, sites_length] using
    Bernoulli.rational_weight_lipschitz a b u v (sites n d).length
      (fillEvent adj) (fillEvent_increasing adj) horder

end Bootstrap
