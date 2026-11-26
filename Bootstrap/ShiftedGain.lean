import Bootstrap.FineGain

/-! Quadratic loss in the binomial rate after allowing missing backward
neighbours and shifting the required gain by Az. -/
namespace Bootstrap.FineGain

private theorem square_le {x y : Rat} (hx : 0≤x) (h : x≤y) : x*x≤y*y :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h hx)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans hx h))

/-- `X` is the initial excess above the mean. If the shift crosses the
depleted mean, the required tilted count may be rounded up to the mean.
The rounding and depletion have a bounded cost in the doubled rate. -/
theorem shifted_square {V v L C A X z u D : Rat}
    (vpos : 0<v) (variance : v≤V) (comparable : V≤2*v)
    (posA : 0<A) (posX : 0≤X) (posz : 0≤z) (posD : 0≤D) (posU : 1≤u)
    (room : 2*(C+4*z)≤L) (hc : 1≤C) (scale : 32*V≤A*A*L)
    (start : X*X≤V*(L-C)) (error : (2*X+u)*u≤V)
    (lost : (V-v)*L≤V)
    (shift : D≤u ∨ D≤X-A*z+u) :
    D*D≤v*(L-C-4*z+4) := by
  have Vpos : 0<V := by grind
  have Vnn := Rat.le_of_lt Vpos
  have vnn := Rat.le_of_lt vpos
  have ann := Rat.le_of_lt posA
  have unn : 0≤u := by grind
  have nonneg := Rat.mul_nonneg posX unn
  have az := Rat.mul_nonneg ann posz
  have lnn : 0≤L-C-4*z := by grind
  have low (small : D≤u) : D*D ≤ V := by
    have h := square_le posD small
    grind
  have budget : D*D ≤ V*(L-C-4*z)+V := by
    rcases shift with h|h
    · have := low h; have := Rat.mul_nonneg Vnn lnn; grind
    by_cases crosses : X≤A*z
    · have := low (by grind)
      have := Rat.mul_nonneg Vnn lnn; grind
    have onsite : X-A*z ≥ 0 := by grind
    have dec := square_le posD h
    have xu := Rat.mul_nonneg az unn
    have disk : D*D≤(X-A*z)*(X-A*z)+V := by grind
    by_cases steep : 4*V≤A*X
    · have save := Rat.mul_le_mul_of_nonneg_right steep posz
      have p := Rat.mul_nonneg az onsite
      grind
    · have shall : A*X≤4*V := Rat.le_of_lt (Rat.not_le.mp steep)
      have sq := square_le (Rat.mul_nonneg ann posX) shall
      have xx := Rat.mul_nonneg posX posX
      have expan := Rat.mul_le_mul_of_nonneg_right scale xx
      have t : X*X*(32*V) ≤ 16*V*V*L := by
        have lpositive : 0≤L := by grind
        have up := Rat.mul_le_mul_of_nonneg_right sq lpositive
        grind
      have h₀ : 2*(X*X)≤V*L := by
        apply Rat.le_of_mul_le_mul_right (c:=16*V) _ (by grind)
        grind
      have hgap := Rat.mul_le_mul_of_nonneg_left room Vnn
      have cut := square_le onsite (by grind : X-A*z≤X)
      grind
  have nv : 0 ≤ V-v := by grind
  have toll := Rat.mul_le_mul_of_nonneg_left (by grind : L-C-4*z≤L) nv
  grind

end Bootstrap.FineGain
