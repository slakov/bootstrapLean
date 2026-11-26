import Bootstrap.BoxDensity

/-! Clearing denominators in the sharp exponential-rate induction. -/
namespace Bootstrap.RateAlgebra

/-- Absorb any fixed polynomial into the gap between two distinct integer
bases, even after taking a fixed root of the exponential. -/
theorem poly_gap (x y c d : Nat) (gap : x<y) :
    ∃ S, ∀ n, S≤n → c*(n+1)^d*x^n ≤ y^n := by
  obtain ⟨L,hL,boost⟩ := Bernoulli.amplify_blocks x y 2 gap (by decide)
  obtain ⟨J,poly⟩ := eventual_poly_le_two_pow (c*(L+1)^d) d
  refine ⟨J*L,?_⟩
  intro n hn
  have hj : J≤n/L := (Nat.le_div_iff_mul_le hL).2 hn
  have lo : n+1≤(L+1)*(n/L+1) := by
    have hr := Nat.mod_lt n hL
    have hd := Nat.div_add_mod n L
    rw [Nat.succ_mul,Nat.mul_succ]; omega
  have bound : c*(n+1)^d ≤ 2^(n/L) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _))
    simpa only [Nat.mul_pow,Nat.mul_assoc] using poly _ hj
  exact Nat.le_trans (Nat.mul_le_mul_right (x^n) bound) (boost n)

/-- Propagate the bound of a lower-dimensional patch through the two
summands in the failure probability of a single slab. -/
theorem slab_numerator {W L C q h x y Z : Nat} (xp : 0<x)
    (face : W*Z^h ≤ L*x^h) (nuc : Z^h ≤ 2^q)
    (poly : (C+1)*x^h ≤ y^h) :
    (L+C*W*2^q)*Z^h ≤ (L*2^q)*y^h := by
  have head : L*Z^h ≤ (L*2^q)*x^h := Nat.le_trans (Nat.mul_le_mul_left _ nuc)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos xp))
  have tail := Nat.mul_le_mul_left (C*2^q) face
  calc
    _ = L*Z^h+(C*2^q)*(W*Z^h) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ (L*2^q)*x^h+(C*2^q)*(L*x^h) := Nat.add_le_add head tail
    _ = (L*2^q)*((C+1)*x^h) := by rw [Nat.succ_mul,Nat.mul_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ poly

/-- The two spare layers and the last incomplete slab lose m−h*r sites
in the exponent. A strict gap of bases absorbs that loss. -/
theorem amplified {U V Z x y h r m : Nat} (xp : 0<x) (xm : h*r≤m)
    (localBound : U*Z^h ≤ V*x^h) (loss : Z^(m-h*r)*x^m ≤ y^m) :
    U^r*Z^m ≤ V^r*y^m := by
  have power := Nat.pow_le_pow_left localBound r
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at power
  calc
    _ = (U^r*Z^(h*r))*Z^(m-h*r) := by rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le xm]
    _ ≤ (V^r*x^(h*r))*Z^(m-h*r) := Nat.mul_le_mul_right _ power
    _ = V^r*(Z^(m-h*r)*x^(h*r)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right xp xm)) loss)

/-- The final full-width face cost is polynomial. The denominator V^r
of the auxiliary slab bound cancels because it is positive. -/
theorem cube_numerator {W H L V U r m Z x y C d : Nat} (vp : 0<V)
    (recursion : W*V^r ≤ d*(L*U^r+C*H*V^r))
    (amp : U^r*Z^m ≤ V^r*x^m) (face : H*Z^m≤L*x^m)
    (poly : d*(C+1)*x^m≤y^m) : W*Z^m≤L*y^m := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos vp (n:=r))
  calc
    _ = (W*V^r)*Z^m := by ac_rfl
    _ ≤ (d*(L*U^r+C*H*V^r))*Z^m := Nat.mul_le_mul_right _ recursion
    _ = d*(L*(U^r*Z^m)+(C*V^r)*(H*Z^m)) := by rw [Nat.mul_assoc,Nat.add_mul]; ac_rfl
    _ ≤ d*(L*(V^r*x^m)+(C*V^r)*(L*x^m)) := Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ amp) (Nat.mul_le_mul_left _ face))
    _ = (L*(d*(C+1)*x^m))*V^r := by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ poly)

theorem change_fraction {W L X Z A B m : Nat} (zp : 0<Z)
    (bound : W*Z^m≤L*X^m) (slack : X*B ≤ A*Z) : W*B^m≤L*A^m := by
  have aux := Nat.pow_le_pow_left slack m
  simp only [Nat.mul_pow] at aux
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos zp (n:=m))
  calc
    _ = (W*Z^m)*B^m := by ac_rfl
    _ ≤ (L*X^m)*B^m := Nat.mul_le_mul_right _ bound
    _ ≤ _ := by rw [Nat.mul_assoc,Nat.mul_assoc L]; exact Nat.mul_le_mul_left _ aux

end Bootstrap.RateAlgebra
