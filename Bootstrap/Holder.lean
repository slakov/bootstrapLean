import Bootstrap.Mean

/-! Two-outcome Hölder with integer weights and all denominators cleared. -/
namespace Bootstrap

/-- Finite product over `Fin k`, in increasing index order. -/
def finProduct {k : Nat} (v : Fin k → Nat) : Nat := listProduct (List.ofFn v)

@[simp] theorem finProduct_zero (v : Fin 0 → Nat) : finProduct v = 1 := by
  simp [finProduct, listProduct]

theorem finProduct_succ (v : Fin (k+1) → Nat) :
    finProduct v = v 0 * finProduct (fun i : Fin k => v i.succ) := by
  simp [finProduct, List.ofFn_succ]

theorem finProduct_const (k c : Nat) : finProduct (fun _ : Fin k => c) = c^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [finProduct_succ, ih, Nat.pow_succ, Nat.mul_comm]

theorem finProduct_mul {k : Nat} (f g : Fin k → Nat) :
    finProduct (fun i => f i*g i) = finProduct f*finProduct g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [finProduct_succ, finProduct_succ f, finProduct_succ g,
      ih (fun i => f i.succ) (fun i => g i.succ)]
    ac_rfl

theorem finProduct_pow {k : Nat} (v : Fin k → Nat) (u : Nat) :
    finProduct (fun i => (v i)^u) = (finProduct v)^u := by
  induction k with
  | zero => simp
  | succ k ih => rw [finProduct_succ, finProduct_succ v, Nat.mul_pow, ih]

theorem finProduct_mono {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i ≤ g i) :
    finProduct f ≤ finProduct g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [finProduct_succ, finProduct_succ g]
    exact Nat.mul_le_mul (h 0) (ih (fun i => h i.succ))

private theorem product_append (xs ys : List Nat) :
    listProduct (xs++ys) = listProduct xs * listProduct ys := by
  induction xs with
  | nil => simp [listProduct]
  | cons x xs ih => simp [ih, Nat.mul_assoc]

private theorem product_replicate (n x : Nat) : listProduct (List.replicate n x) = x^n := by
  induction n with
  | zero => simp [listProduct]
  | succ n ih => rw [List.replicate_succ, listProduct_cons, ih, Nat.pow_succ, Nat.mul_comm]

private theorem sum_replicate (n x : Nat) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem weighted_amgm
    (u v s t : Nat) : (u+v)^(u+v)*(s^u*t^v) ≤ (u*s+v*t)^(u+v) := by
  simpa only [List.length_append, List.length_replicate, sum_append, sum_replicate,
    product_append, product_replicate] using scaled_amgm (List.replicate u s ++ List.replicate v t)

/-- Two-outcome finite Hölder. When the geometric means of `A` and `B`
dominate `X` and `Y`, respectively, their weighted sum is bounded by the
geometric mean of the coordinatewise weighted sums. -/
theorem two_point_holder
    (a b X Y k : Nat) (A B : Fin k → Nat)
    (hX : X^k ≤ finProduct A) (hY : Y^k ≤ finProduct B) :
    (b*X+a*Y)^k ≤ finProduct (fun i => b*A i+a*B i) := by
  by_cases hx : X=0
  · have h := finProduct_mono (fun i : Fin k => Nat.le_add_left (a*B i) (b*A i))
    rw [finProduct_mul (fun _ => a) B, finProduct_const] at h
    simpa [hx, Nat.mul_pow] using Nat.le_trans (Nat.mul_le_mul_left (a^k) hY) h
  by_cases hy : Y=0
  · have h := finProduct_mono (fun i : Fin k => Nat.le_add_right (b*A i) (a*B i))
    rw [finProduct_mul (fun _ => b) A, finProduct_const] at h
    simpa [hy, Nat.mul_pow] using Nat.le_trans (Nat.mul_le_mul_left (b^k) hX) h
  let u := b*X
  let v := a*Y
  let T := u+v
  let H (i : Fin k) := b*A i+a*B i
  change T^k ≤ finProduct H
  by_cases ht : T=0
  · cases k with
    | zero => simp
    | succ k => simp [ht]
  have one (i : Fin k) :
      T^T*((A i*Y)^u*(B i*X)^v) ≤ ((X*Y)*H i)^T := by
    have h := weighted_amgm u v (A i*Y) (B i*X)
    have he : u*(A i*Y)+v*(B i*X)=(X*Y)*H i := by
      dsimp only [u,v,H]
      rw [Nat.mul_add]
      ac_rfl
    rwa [he] at h
  have all := finProduct_mono one
  have lhs :
      finProduct (fun i => T^T*((A i*Y)^u*(B i*X)^v)) =
        (T^T)^k * (((finProduct A*Y^k)^u) * ((finProduct B*X^k)^v)) := by
    rw [finProduct_mul (fun _ => T^T), finProduct_const,
      finProduct_mul (fun i => (A i*Y)^u) (fun i => (B i*X)^v),
      finProduct_pow, finProduct_pow, finProduct_mul A (fun _ => Y),
      finProduct_mul B (fun _ => X), finProduct_const, finProduct_const]
  have rhs : finProduct (fun i => ((X*Y)*H i)^T) = ((X*Y)^k*finProduct H)^T := by
    rw [finProduct_pow, finProduct_mul (fun _ => X*Y) H, finProduct_const]
  rw [lhs, rhs] at all
  have hscaled :
      (X^k*Y^k)^u * (Y^k*X^k)^v ≤
        (finProduct A*Y^k)^u * (finProduct B*X^k)^v :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hX) _)
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hY) _)
  have hs : (X^k*Y^k)^u * (Y^k*X^k)^v = ((X*Y)^k)^T := by
    rw [Nat.mul_comm (Y^k) (X^k), ← Nat.pow_add, Nat.mul_pow X Y k]
  have exceptScale := Nat.le_trans (Nat.mul_le_mul_left ((T^T)^k) hscaled) all
  rw [hs, Nat.mul_pow ((X*Y)^k) (finProduct H) T] at exceptScale
  have he : (T^T)^k=(T^k)^T := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
  rw [he, Nat.mul_comm (((X*Y)^k)^T)] at exceptScale
  have hpos : 0 < ((X*Y)^k)^T := Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by omega) (by omega)))
  exact (Nat.pow_le_pow_iff_left ht).mp ((Nat.mul_le_mul_right_iff hpos).mp exceptScale)

end Bootstrap
