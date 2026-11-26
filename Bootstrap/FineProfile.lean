import Bootstrap.FineLocal
import Bootstrap.ProfileGrowth
import Bootstrap.UniformMarks

/-! Uniform exterior-seed local tests for the base pairs in Proposition
4.5. In relatively low active dimension the private support is sufficient
to use one round at the fixed reference density 1/K. -/
namespace Bootstrap.FineProfile

open Faces Bernoulli BaseEstimate FineScale ProfileGrowth

theorem survivor_mono {k n ell : Nat} (a b u v t : Nat)
    (order : (u+v)*a≤(a+b)*u) (F : Site k n → Prop) (x : Site k n) :
    modelWeight u v (fun s => ¬faceProcess F s t (physical ell x))*(a+b)^inputCount k n ell ≤
    modelWeight a b (fun s => ¬faceProcess F s t (physical ell x))*(u+v)^inputCount k n ell := by
  let N := (enumNodes k n ell).length
  let E (s : Bits N) := faceProcess F (fun z => s (idx z)) t (physical ell x)
  have inc : Increasing E := fun s t' sub =>
    BlockGrowth.seed_mono_round F _ _ (fun z => sub (idx z)) t _
  have comp := LateInfections.increasing_cross E inc order
  have old := congrArg (fun w => (u+v)^N*w) (weight_add_compl a b N E)
  have new' := congrArg (fun w => (a+b)^N*w) (weight_add_compl u v N E)
  dsimp only at old new'
  simp only [Nat.mul_add] at old new'
  rw [Nat.mul_comm ((a+b)^N) ((u+v)^N)] at new'
  rw [←enum_length]
  change weight u v N (fun s => ¬E s)*(a+b)^N ≤ weight a b N (fun s => ¬E s)*(u+v)^N
  rw [Nat.mul_comm _ ((a+b)^N), Nat.mul_comm _ ((u+v)^N)]
  omega

theorem sparse_reference_wide (u v : Nat) (hu : 0<u) :
    ∃ J, ∀ k ell m a b, J≤k → (a+b)*u≤(u+v)*a → 25*k*(u+v)^2≤u^2*(k+ell) →
      LocalTest a b k ell m := by
  obtain ⟨c,hc,h⟩ := private_sparse_wide u v hu
  obtain ⟨J,pay⟩ := Absorb.linear_le_two_pow 64 (16*c) (by omega)
  refine ⟨J+1,?_⟩
  intro k ell m a b cutoff density thin
  let s := k+ell
  let M := 2^(s/c)
  have scale := pay s (by dsimp only [s]; omega)
  refine ⟨1,M,by decide,?_,?_⟩
  · have branch : 32*(k+1)≤2^(s/(16*c)) := Nat.le_trans (by dsimp only [s]; omega) scale
    apply Nat.le_trans (Nat.pow_le_pow_left branch _)
    change (2^(s/(16*c)))^16≤2^(s/c)
    rw [←Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [Nat.mul_assoc]; exact Nat.div_mul_le_self _ _
  · intro w x hx
    let F := @activeWidths k m (paddedLength w) w
    let P := fun bits : Node k (paddedLength w) ell → Bool => ¬faceProcess F bits 1 (physical ell x)
    let N := inputCount k (paddedLength w) ell
    have old : M*modelWeight u v P≤(u+v)^N := h k _ ell thin _ x hx
    have up : modelWeight a b P*(u+v)^N≤modelWeight u v P*(a+b)^N :=
      survivor_mono u v a b 1 density F x
    apply Nat.le_of_mul_le_mul_right (c:=(u+v)^N) _ (Nat.pow_pos (by omega))
    change (modelWeight a b P*M)*(u+v)^N ≤ (a+b)^N*(u+v)^N
    calc
      _ = (modelWeight a b P*(u+v)^N)*M := by ac_rfl
      _ ≤ (modelWeight u v P*(a+b)^N)*M := Nat.mul_le_mul_right _ up
      _ = (a+b)^N*(M*modelWeight u v P) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ old

theorem sparse_reference (u v : Nat) (hu : 0<u) :
    ∃ J, ∀ k ell m a b, J≤k → (a+b)*u≤(u+v)*a → 100*k*(u+v)^2≤u^2*(k+ell) →
      LocalTest a b k ell m := by
  obtain ⟨J,apply⟩ := sparse_reference_wide u v hu
  refine ⟨J,?_⟩
  intro k ell m a b cutoff den narrow
  exact apply k ell m a b cutoff den (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 25*k≤100*k)) narrow)

theorem sparse_local (K : Nat) (hK : 0<K) :
    ∃ J, ∀ k ell m a b, J≤k → 0<a → a+b≤K*a → 100*K^2*k≤k+ell →
      LocalTest a b k ell m := by
  obtain ⟨J,run⟩ := sparse_reference 1 (K-1) (by decide)
  have tot : 1+(K-1)=K := by omega
  refine ⟨J,?_⟩
  intro k ell m a b cutoff _ density thin
  apply run k ell m a b cutoff (by simpa only [Nat.mul_one,tot] using density)
  simpa only [tot,Nat.one_pow,Nat.one_mul,Nat.mul_right_comm] using thin

/-- Beyond a fixed active dimension, the printed base test implies the
full local path hypothesis on every padded rectangle simultaneously. -/
theorem local_tests (K : Nat) (hK : 0<K) :
    ∃ k₀, ∀ k ell m a b, k₀<k → 2≤m → 0<a → a≤b → a+b≤K*a →
      ((a+b)*k-a*(2*k+ell))^2≤a*(a+b)*(k+ell)*(L (k+ell)-FineLocal.margin (100*K^2)) →
      LocalTest a b k ell m := by
  let K' := 100*K^2
  have inc : K≤K' := by
    have kp : K≤K^2 := by simpa using Nat.pow_le_pow_right hK (by decide : 1≤2)
    dsimp only [K']; omega
  obtain ⟨I,sparse⟩ := sparse_local K hK
  obtain ⟨S,regular⟩ := FineLocal.local_filling K' (by omega)
  obtain ⟨D,branch⟩ := FineTorus.path_budget
  refine ⟨I+S+D+32,?_⟩
  intro k ell m a b cutoff hm ha ab density test
  let s := k+ell
  by_cases large : s≤K'*k
  · let t := FineSchedule.stages (L s)+1
    have den := Nat.le_trans density (Nat.mul_le_mul_right a inc)
    have fit := regular s k ell a b (by dsimp only [s]; omega) rfl large ha ab den (FineLocal.simpler_test rfl test)
    obtain ⟨_,_,_,onBox⟩ := fit
    have path := branch s (by dsimp only [s]; omega)
    refine ⟨t,2^errorExponent s,by dsimp only [t]; omega,?_,?_⟩
    · have base : 32*(k+1)≤(2*s+1)^2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul (by dsimp only [s]; omega) (by dsimp only [s]; omega)
      apply Nat.le_trans (Nat.pow_le_pow_left base _)
      rw [←Nat.pow_mul]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2*(16*t)≤56*t)) path
    · intro w x hx
      let n := paddedLength w
      have hn : m+2≤n := by dsimp [n,paddedLength]; split <;> omega
      have pad (i : Fin k) : m+(w i).val+1 < n := by
        dsimp [n,paddedLength]; split
        · rename_i h; rw [h i]; omega
        · have := (w i).isLt; omega
      let lo : Site k n := fun _ => ⟨1,by omega⟩
      let hi : Site k n := fun i => ⟨m+(w i).val,by have := pad i; omega⟩
      have full : rectangle lo hi = activeWidths w := rfl
      apply onBox n (by omega) lo hi x (fun i => by dsimp [lo,hi]; omega) hx
      intro y h i; have yi := h i; have pi := pad i
      change 1≤(y i).val ∧ (y i).val+1<n
      change 1≤(y i).val ∧ (y i).val≤m+(w i).val at yi
      omega
  · exact sparse k ell m a b (by omega) ha density (by change K'*k≤s; omega)

end Bootstrap.FineProfile
