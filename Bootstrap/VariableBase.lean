import Bootstrap.BaseEstimate
import Bootstrap.GrowthStep

/-! A local-to-global bound with an observation time that can grow with
the dimension. The survival estimate is compared to the actual path
branching factor and volume of the padded grid. -/
namespace Bootstrap.VariableBase
open Faces Bernoulli

theorem volume {n m k : Nat} (hk : k≤m) (hn : n≤2*m+2) :
    n^k ≤ (8*(k+1))^m := by
  cases k with
  | zero => simpa using (Nat.pow_pos (by decide : 0<8) (n:=m))
  | succ k =>
    let j := k+1
    let q := m/j
    have hj : 0<j := Nat.succ_pos _
    have top : m<j*(q+1) := Nat.lt_mul_div_succ m hj
    have room : n ≤ (4*(j+1))*(q+1) := by
      have h := Nat.mul_le_mul_right (q+1) (by omega : 2*j≤4*(j+1))
      rw [Nat.mul_assoc] at h
      omega
    have base : q+1≤2^q := Nat.lt_two_pow_self
    have endq : q*j≤m := Nat.div_mul_le_self m j
    calc
      _ ≤ ((4*(j+1))*(q+1))^j := Nat.pow_le_pow_left room j
      _ = (4*(j+1))^j*(q+1)^j := Nat.mul_pow .. 
      _ ≤ (4*(j+1))^m*(2^q)^j := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_left base _)
      _ ≤ (4*(j+1))^m*2^m := by rw [←Nat.pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) endq)
      _ = _ := by rw [←Nat.mul_pow]; congr 1; dsimp only [j]; omega

theorem local_to_base_entropy (c : Nat) {a b k ell m t T M : Nat} (hab : 0<a+b)
    (hm : 2≤m) (km : k≤m) (ht : 0<t) (norm : (ell+1)*(2*m+2)^k≤T)
    (hmpos : 0<M) (br : ((2*k+1)^(2*t))^4≤M)
    (entropy : ((8*c)*(k+1))^(m*(8*t))≤M^(m-1))
    (one : ∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
      modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*M ≤
      (a+b)^(inputCount k (paddedLength w) ell)) :
    maxFailure a b k ell m T * c^m ≤ (a+b)^T := by
  apply maxFailure_mul_le
  intro w
  let n := paddedLength w
  have limits : m+2≤n ∧ n≤2*m+2 := by dsimp [n,paddedLength]; split <;> omega
  have pad (i : Fin k) : m+(w i).val+1 < n := by
    dsimp [n,paddedLength]; split
    · rename_i h; rw [h i]; omega
    · have := (w i).isLt; omega
  let lo : Site k n := fun _ => ⟨1,by omega⟩
  let hi : Site k n := fun i => ⟨m+(w i).val,by have := pad i; omega⟩
  have F : rectangle lo hi = activeWidths w := rfl
  have path := FaceSurvival.failure_bound (ell:=ell) (t:=t) (w:=m-1) (N:=1) (M:=M) lo hi
    BlockGrowth.box_degree ht (by omega) (fun i => by dsimp [lo,hi]; omega) hab hmpos
    (by simpa using br) (fun x hx => by rw [F] at hx ⊢; simpa using one w x hx)
  rw [F] at path; simp only [Nat.one_pow,Nat.mul_one] at path
  let W := rectWeight a b ell n w
  let Z := (a+b)^inputCount k n ell
  change W^(8*t)*M^(m-1) ≤ (n^k*Z)^(8*t) at path
  have cap : (c^m*n^k)^(8*t) ≤ M^(m-1) := calc
    _ ≤ (c^m*(8*(k+1))^m)^(8*t) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (volume km limits.2)) _
    _ = ((8*c)*(k+1))^(m*(8*t)) := by rw [←Nat.mul_pow,←Nat.pow_mul,show c*(8*(k+1))=(8*c)*(k+1) by ac_rfl]
    _ ≤ _ := entropy
  have total := Nat.le_trans (Nat.mul_le_mul_left (W^(8*t)) cap) path
  have final : W*c^m ≤ Z := by
    apply (Nat.pow_le_pow_iff_left (by omega : 8*t≠0)).1
    apply Nat.le_of_mul_le_mul_right (c:=(n^k)^(8*t)) _ (Nat.pow_pos (Nat.pow_pos (by omega)))
    calc
      _ = W^(8*t)*(c^m*n^k)^(8*t) := by simp only [Nat.mul_pow]; ac_rfl
      _ ≤ _ := total
      _ = _ := by rw [Nat.mul_pow,Nat.mul_comm]
  have fits := Nat.le_trans (normalizer_fits w ell) norm
  change (W*(a+b)^(T-inputCount k n ell))*c^m ≤ _
  calc
    _ = (W*c^m)*(a+b)^(T-inputCount k n ell) := by ac_rfl
    _ ≤ Z*(a+b)^(T-inputCount k n ell) := Nat.mul_le_mul_right _ final
    _ = _ := by unfold Z; rw [←Nat.pow_add,Nat.add_sub_of_le fits]

/-- Failure at most c^(-m) under the displayed single-site estimate. -/
theorem local_to_base_rate (c : Nat) (hc : 0<c) {a b k ell m t T M : Nat} (hab : 0<a+b)
    (hm : 2≤m) (km : k≤m) (ht : 0<t) (norm : (ell+1)*(2*m+2)^k≤T)
    (strong : ((8*c)*(k+1))^(16*t) ≤ M)
    (one : ∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
      modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*M ≤
      (a+b)^(inputCount k (paddedLength w) ell)) :
    maxFailure a b k ell m T * c^m ≤ (a+b)^T := by
  have base : 8≤8*c := by simpa using Nat.mul_le_mul_left 8 hc
  have branch : 2*k+1≤(8*c)*(k+1) := by
    have x := Nat.mul_le_mul_right (k+1) base; omega
  have bpos : 0<(8*c)*(k+1) := Nat.mul_pos (by omega) (by omega)
  have hmpos : 0<M := Nat.lt_of_lt_of_le (Nat.pow_pos bpos) strong
  have br : ((2*k+1)^(2*t))^4 ≤ M := by
    rw [←Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left branch _)
      (Nat.le_trans (Nat.pow_le_pow_right bpos (by omega : (2*t)*4≤16*t)) strong)
  apply local_to_base_entropy c hab hm km ht norm hmpos br _ one
  calc
    ((8*c)*(k+1))^(m*(8*t)) ≤ ((8*c)*(k+1))^((16*t)*(m-1)) := by
      apply Nat.pow_le_pow_right bpos
      have h := Nat.mul_le_mul_right (8*t) (by omega : m≤2*(m-1))
      exact Nat.le_trans h (Nat.le_of_eq (by grind))
    _ ≤ M^(m-1) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left strong _

/-- The branching factor (2k+1) from the printed local estimate suffices
for all large dimensions; bounded dimensions have a separate estimate. -/
theorem printed_local_to_base {a b k ell m t T M : Nat} (hab : 0<a+b)
    (hk : 1024≤k) (hm : 4≤m) (km : k≤m) (ht : 0<t) (norm : (ell+1)*(2*m+2)^k≤T)
    (strong : (2*k+1)^(16*t)≤M)
    (one : ∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
      modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*M ≤
      (a+b)^(inputCount k (paddedLength w) ell)) :
    maxFailure a b k ell m T * 4^m ≤ (a+b)^T := by
  let P := 2*k+1
  have pos : 0<P := by dsimp [P]; omega
  have br : (P^(2*t))^4 ≤ M := by
    rw [←Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right pos (by omega)) strong
  apply local_to_base_entropy 4 hab (by omega) km ht norm (Nat.lt_of_lt_of_le (Nat.pow_pos pos) strong) br _ one
  have pair : (32*(k+1))^2≤P^3 := by
    rw [Nat.mul_pow,show (32:Nat)^2=1024 by decide,Nat.pow_succ P 2,Nat.mul_comm (P^2)]
    exact Nat.mul_le_mul (by dsimp [P]; omega) (Nat.pow_le_pow_left (by dsimp [P]; omega) _)
  have time := Nat.mul_le_mul_right (4*t) (by omega : 3*m≤4*(m-1))
  change (32*(k+1))^(m*(8*t))≤M^(m-1)
  calc
    _ = ((32*(k+1))^2)^(m*(4*t)) := by rw [←Nat.pow_mul]; congr 1; grind
    _ ≤ (P^3)^(m*(4*t)) := Nat.pow_le_pow_left pair _
    _ ≤ (P^(16*t))^(m-1) := by
      rw [←Nat.pow_mul,←Nat.pow_mul]
      apply Nat.pow_le_pow_right pos
      grind
    _ ≤ M^(m-1) := Nat.pow_le_pow_left strong _

/-- Failure of a face rectangle is at most 4^(-m) if every site has
sufficiently small survival probability by time t. -/
theorem local_to_base {a b k ell m t T M : Nat} (hab : 0<a+b)
    (hm : 2≤m) (km : k≤m) (ht : 0<t) (norm : (ell+1)*(2*m+2)^k≤T)
    (strong : (32*(k+1))^(16*t) ≤ M)
    (one : ∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
      modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*M ≤
      (a+b)^(inputCount k (paddedLength w) ell)) :
    maxFailure a b k ell m T * 4^m ≤ (a+b)^T :=
  local_to_base_rate 4 (by decide) hab hm km ht norm strong one

end Bootstrap.VariableBase
