import Std

/-! Integer cube-root scale for slabs grouped in blocks of width `h+2`. -/
namespace Bootstrap.SlabScale

private theorem cube_floor (m : Nat) : ∃ h, h^3≤m ∧ m<(h+1)^3 := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨h,lo,hi⟩:=ih
    by_cases small : m+1<(h+1)^3
    · exact ⟨h,by omega,small⟩
    · have eq : m+1=(h+1)^3 := by omega
      exact ⟨h+1,by omega,eq ▸ Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)⟩

/-- An integral slab scale that grows unboundedly, with vanishing relative
rounding loss and enough slabs to absorb fixed linear penalties. -/
theorem cubeRoot_slab (K S : Nat) (_hK : 0<K) (_hS : 0<S) :
    ∃ M, ∀ m, M≤m → ∃ h, S≤h ∧ h≤m ∧ m≤(h+1)^3 ∧ K*h≤m/h ∧
      K*(m-h*(m/(h+2)))≤m := by
  let t:=4*K+S+3
  refine ⟨t^3,?_⟩
  intro m hm
  obtain ⟨h,lo,hi⟩:=cube_floor m
  have large : t≤h := by
    apply Nat.le_of_not_gt
    intro short
    have bad:=Nat.pow_le_pow_left (show h+1≤t by omega) 3
    omega
  have h2 : 2≤h := by dsimp only [t] at large; omega
  have hK : 4*K≤h := by dsimp only [t] at large; omega
  have pos : 0<h := by omega
  have hle : h≤m := Nat.le_trans (Nat.le_self_pow (by decide : 3≠0) h) lo
  have cubic : h*h*h≤m := by simpa [Nat.pow_succ] using lo
  have pen : K*h≤m/h := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show K≤h by omega))) cubic
  let q:=m/(h+2)
  have units : K*(h+2)≤q := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<h+2)).mpr
    calc
      _ ≤ K*(2*h)*(2*h) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = (4*K)*h*h := by change _ = (2*2*K)*h*h; ac_rfl
      _ ≤ h*h*h := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK)
      _ ≤ m := cubic
  have rem := Nat.mod_lt m (by omega : 0<h+2)
  have div := Nat.mod_add_div m (h+2)
  change m%(h+2) + (h+2)*q=m at div
  rw [Nat.add_mul] at div
  have lost : m-h*q=m%(h+2)+2*q := by omega
  have rbound : K*(m%(h+2))≤q :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt rem)) units
  have overhead : (2*K+1)*q≤h*q := Nat.mul_le_mul_right _ (by dsimp only [t] at large; omega)
  rw [Nat.add_mul,Nat.one_mul] at overhead
  refine ⟨h,by dsimp only [t] at large; omega,hle,Nat.le_of_lt hi,pen,?_⟩
  change K*(m-h*q)≤m
  rw [lost,Nat.mul_add,show K*(2*q)=(2*K)*q by ac_rfl]
  omega

end Bootstrap.SlabScale
