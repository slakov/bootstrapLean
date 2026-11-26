import Bootstrap.FixedInternal
import Bootstrap.InternalPacking
import Bootstrap.BaseEstimate

/-! Uniform initialization of the growth recursion for the finitely many
small dimensions. A face that spans from its internal physical seeds also
spans in the exterior and private-bit model. -/
namespace Bootstrap.BoundedBase
open Faces BlockGrowth InternalTail Bernoulli

theorem max_from_internal (a b k ell m T C : Nat) (hm : 0<m)
    (norm : (ell+1)*(2*m+2)^k ≤ T) (rare : RareAt a b k m C) :
    maxFailure a b k ell m T * C ≤ (a+b)^T := by
  apply maxFailure_mul_le
  intro w
  let N := paddedLength w
  have hN : m+2 ≤ N := by dsimp [N,paddedLength]; split <;> omega
  have fit (i : Fin k) : m+(w i).val<N := by
    dsimp [N,paddedLength]; split
    · rename_i h; rw [h i]; omega
    · have := (w i).isLt; omega
  let lo : Site k N := fun _ => ⟨1,by omega⟩
  let hi : Site k N := fun i => ⟨m+(w i).val,fit i⟩
  let F := rectangle lo hi
  have span := rare lo hi (fun i => by dsimp [lo,hi]; omega)
    (fun i => by dsimp [lo,hi]; have := (w i).isLt; omega)
  let E := fun s : Node k N 0 → Bool => ¬internallySpans F s
  have dom : modelWeight a b (fun s : Node k N ell → Bool => ¬succeeds F s) ≤
      modelWeight a b (fun s => E (fun z => s (physical ell z.2))) :=
    modelWeight_mono (fun s hf hg => hf (InternalPacking.internal_reaches (fun _ h => h) s hg))
  have inj (x y : Node k N 0) (eq : physical ell x.2 = physical ell y.2) : x=y :=
    Prod.ext (Fin.ext (by have := x.1.isLt; have := y.1.isLt; omega)) (congrArg (fun z : Node k N ell => z.2) eq)
  rw [model_projection a b (fun z : Node k N 0 => physical ell z.2) inj E] at dom
  have sz : inputCount k N 0 ≤ inputCount k N ell := Nat.mul_le_mul_right _ (by omega)
  have normal : inputCount k N ell ≤ T := Nat.le_trans (normalizer_fits w ell) norm
  have base : modelWeight a b E*C ≤ (a+b)^(inputCount k N 0) := by simpa [inputCount] using span
  change (modelWeight a b (fun s : Node k N ell → Bool => ¬succeeds F s)*(a+b)^(T-inputCount k N ell))*C ≤ _
  calc
    _ = (modelWeight a b (fun s : Node k N ell → Bool => ¬succeeds F s)*C)*(a+b)^(T-inputCount k N ell) := by ac_rfl
    _ ≤ ((modelWeight a b E*C)*(a+b)^(inputCount k N ell-inputCount k N 0))*(a+b)^(T-inputCount k N ell) := by
      apply Nat.mul_le_mul_right
      exact Nat.le_trans (Nat.mul_le_mul_right C dom) (Nat.le_of_eq (by ac_rfl))
    _ ≤ ((a+b)^inputCount k N 0*(a+b)^(inputCount k N ell-inputCount k N 0))*(a+b)^(T-inputCount k N ell) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ base)
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le sz,←Nat.pow_add,Nat.add_sub_of_le normal]

/-- At all k≤K and every ℓ, a single constant multiple of d makes the
failure probability at most 2^(-100d). -/
theorem fixed_range (a b K : Nat) (ha : 0<a) :
    ∃ C, 0<C ∧ ∀ k, k≤K → ∀ ell m d T, 0<d → C*d≤m →
      (ell+1)*(2*m+2)^k≤T → maxFailure a b k ell m T*2^(100*d) ≤ (a+b)^T := by
  have one (k : Nat) : ∃ C, 0<C ∧ ∀ ell m d T, 0<d → C*d≤m →
      (ell+1)*(2*m+2)^k≤T → maxFailure a b k ell m T*2^(100*d) ≤ (a+b)^T := by
    obtain ⟨R,hR,ready⟩ := FixedInternal.exponential a b ha k
    refine ⟨100*R,by omega,?_⟩
    intro ell m d T hd wide hT
    have plenty : 100*d ≤ m/R := (Nat.le_div_iff_mul_le hR).2 (by simpa [Nat.mul_right_comm] using wide)
    have Rm : R≤m := Nat.le_trans (by simpa using Nat.mul_le_mul_left R (by omega : 1≤100*d))
      (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using wide)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) plenty))
      (max_from_internal a b k ell m T _ (by omega) hT (ready m Rm))
  induction K with
  | zero =>
    obtain ⟨C,hc,h⟩ := one 0
    exact ⟨C,hc,fun k hk => (Nat.eq_zero_of_le_zero hk) ▸ h⟩
  | succ K ih =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨B,hb,h'⟩ := one (K+1)
    refine ⟨max C B,by omega,?_⟩
    intro k hk ell m d T hd wide fits
    by_cases ex : k=K+1
    · subst k; exact h' _ _ _ _ hd (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) wide) fits
    · exact h k (by omega) _ _ _ _ hd (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) wide) fits

end Bootstrap.BoundedBase
