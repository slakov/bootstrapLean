import Bootstrap.VariableBase
import Bootstrap.LeadingUpper
import Bootstrap.LinearUpper

/-! A uniform local-to-global statement for profiles of base pairs,
including the positive deficits in the refined upper bound. -/
namespace Bootstrap.ProfileGrowth
open Faces Growth Bernoulli

def LocalTest (a b k ell S : Nat) : Prop :=
  ∃ t M, 0<t ∧ (32*(k+1))^(16*t) ≤ M ∧
    ∀ (w : Fin k → Fin (S+1)) (x : Site k (paddedLength w)), activeWidths w x →
      modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*M ≤
        (a+b)^(inputCount k (paddedLength w) ell)

/-- Every sufficiently small face dimension can use the same linear base
side uniformly in all p≥1/K. -/
theorem bounded_uniform (K k₀ : Nat) (hK : 0<K) :
    ∃ C, 0<C ∧ ∀ a b k ell d S T, 0<a → a+b≤K*a → k≤k₀ → 0<d → C*d≤S →
      (ell+1)*(2*S+2)^k≤T → maxFailure a b k ell S T*2^(100*d) ≤ (a+b)^T := by
  obtain ⟨C,hC,h⟩ := BoundedBase.fixed_range 1 (K-1) k₀ (by decide)
  refine ⟨C,hC,?_⟩
  intro a b k ell d S T ha density small hd wide cap
  have order : (a+b)*1 ≤ (1+(K-1))*a := by simpa [show 1+(K-1)=K by omega] using density
  have mono := LinearUpper.max_failure_mono 1 (K-1) a b k ell S T order cap
  have old := h k small ell S d T hd wide cap
  have cross : (maxFailure a b k ell S T *2^(100*d))*(1+(K-1))^T ≤ (a+b)^T*(1+(K-1))^T := by
    calc _ = (maxFailure a b k ell S T*(1+(K-1))^T)*2^(100*d) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ mono
         _ = (maxFailure 1 (K-1) k ell S T*2^(100*d))*(a+b)^T := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ old
         _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right cross (Nat.pow_pos (by omega))

/-- Propagate the starting bounds for the selected face pairs, then sum
over all cells of the ordinary box at a common denominator. -/
theorem box_from_base (K : Nat) :
    ∃ D, ∀ a b d n J S, D≤d → 1000*d≤S → 0<a → a+b≤K*a →
    ∀ (base : Nat → Nat → Prop) [DecidableRel base], (∀ ell, base 0 ell) →
      (∀ k ell T, k+ell≤d → base k ell → (ell+1)*(2*S+2)^k≤T →
        maxFailure a b k ell S T*2^(100*d)≤(a+b)^T) →
      (∀ j, j≤d → stepsToBase base j 0 ≤ J) → GrowthHeight.radius d S J+2≤n →
      weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s)*2^(2*d)≤(a+b)^(n^d) := by
  obtain ⟨S₀,grow⟩ := GrowthStep.from_base_and_tail_uniform K
  refine ⟨S₀+2,?_⟩
  intro a b d n J S hd big ha hp base inst zero hbase steps wide
  have start := GrowthStep.radius_start_le (S:=S) (by omega : 0<d) J
  have hn : 4≤n := by omega
  let m := n-2
  let T := (2*m+2)^d
  let g := fun j => maxFailure a b j 0 m T
  have each (j : Nat) (_hj : 0<j) (jd : j≤d) : g j * 2^(2*d+3*d) ≤ (a+b)^T := by
    let t := stepsToBase base j 0
    have mono (z : Nat) : ∀ z', z'≤z → GrowthHeight.radius d S z'≤GrowthHeight.radius d S z := by
      induction z with
      | zero => intro z' e; rw [Nat.eq_zero_of_le_zero e]; exact Nat.le_refl _
      | succ z ih =>
        intro z' e; by_cases endNow : z'=z+1
        · rw [endNow]; exact Nat.le_refl _
        · exact Nat.le_trans (ih z' (by omega)) (GrowthStep.radius_step_le (by omega) _)
    have room : GrowthHeight.radius d S t ≤ m := by
      have hh := mono J t (steps j jd)
      dsimp only [m]; omega
    have norm : (0+1)*(2*m+2)^j≤T := by simpa [T] using Nat.pow_le_pow_right (show 0<2*m+2 by omega) jd
    have tail := (grow a b d S j base ha hp (by omega) big (by omega) jd zero
      (fun k ell T' eq hit fit => hbase _ _ _ (by omega) hit fit) j 0 m T (by omega) room norm).2
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) ?_)) tail
    rw [show 2*d+3*d=5*d by omega]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_pos _))
  have totals := FaceTwoRounds.summed_cells_mass g each
  have group := boundary_face_maximum d n a b hn
  let W := weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s)
  change W*(a+b)^(T-n^d) ≤ _ at group
  have raw := Nat.le_trans (Nat.mul_le_mul_right _ group) totals
  have fits : n^d≤T := Nat.pow_le_pow_left (by dsimp [m]; omega : n≤2*m+2) _
  rw [show (a+b)^T=(a+b)^(n^d)*(a+b)^(T-n^d) by rw [←Nat.pow_add,Nat.add_sub_of_le fits],
    Nat.mul_right_comm W] at raw
  exact Nat.le_of_mul_le_mul_right raw (Nat.pow_pos (by omega))


/-- Fill all boundary cells using the selected base pairs. The same
integer C works for every permitted density and every selection of pairs.
The input n≥R_J+2 also covers J=0 and a linear target side. -/
theorem box_from_local (K k₀ : Nat) (hK : 0<K) :
    ∃ C d₀, 0<C ∧ ∀ a b d n J, d₀≤d → 0<a → a+b≤K*a →
    ∀ (base : Nat → Nat → Prop) [DecidableRel base],
      (∀ ell, base 0 ell) →
      (∀ k ell, k+ell≤d → k₀<k → base k ell → LocalTest a b k ell (C*d)) →
      (∀ j, j≤d → stepsToBase base j 0 ≤ J) →
      GrowthHeight.radius d (C*d) J + 2 ≤ n →
      weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s)*2^(2*d) ≤ (a+b)^(n^d) := by
  obtain ⟨C₀,hC,init⟩ := bounded_uniform K k₀ hK
  obtain ⟨S₀,grow⟩ := box_from_base K
  let C := max 1000 C₀
  refine ⟨C,S₀+2,by dsimp [C]; omega,?_⟩
  intro a b d n J hd ha hp base inst zero localTest steps wide
  let S := C*d
  change GrowthHeight.radius d S J+2 ≤ n at wide
  have big : 1000*d≤S := Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have small : C₀*d≤S := Nat.mul_le_mul_right _ (Nat.le_max_right ..)
  have hbase (k ell T' : Nat) (sum : k+ell≤d) (hit : base k ell) (norm : (ell+1)*(2*S+2)^k≤T') :
      maxFailure a b k ell S T'*2^(100*d) ≤ (a+b)^T' := by
    by_cases sm : k≤k₀
    · exact init a b k ell d S T' ha hp sm (by omega) small norm
    obtain ⟨t,M,ht,hM,h⟩ := localTest k ell sum (by omega) hit
    have bound := VariableBase.local_to_base (by omega : 0<a+b) (by omega : 2≤S)
      (by omega : k≤S) ht norm hM h
    have power : 2^(100*d) ≤ 4^S := by
      change 2^(100*d) ≤ (2^2)^S
      rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ power) bound
  exact grow a b d n J S (by omega) big ha hp base zero hbase steps wide

/-- If the credited support per coordinate is nonincreasing, the largest
number of steps to reach a base pair occurs at the top dimension d. The
credit can be represented by lower integer approximations so long as the
displayed rate condition is preserved. -/
theorem steps_of_credit (a b d : Nat) (ha : a≤b) (hb : 0<b) (hd : 0<d)
    (credit : Nat → Nat) (rate : ∀ j, j≤d → credit d*j ≤ credit j*d)
    (base : Nat → Nat → Prop) [DecidableRel base]
    (selected : ∀ k ell, atBaseDeficit a b (credit (k+ell)) 0 k ell → base k ell) :
    ∀ j, j≤d → stepsToBase base j 0 ≤ ceilQuot ((b-a)*d-credit d) b := by
  let J := ceilQuot ((b-a)*d-credit d) b
  have root : (b-a)*d ≤ credit d+J*b := by
    have h := (ceilQuot_le_iff hb).1 (Nat.le_refl J); omega
  intro j hj
  by_cases endNow : j≤J
  · exact Nat.le_trans (stepsToBase_le ..) endNow
  have product : (b-a)*j ≤ credit j+J*b := by
    apply Nat.le_of_mul_le_mul_right _ hd
    have h₁ := Nat.mul_le_mul_right j root
    have h₂ := rate j hj
    have h₃ := Nat.mul_le_mul_left (J*b) hj
    rw [Nat.add_mul, Nat.mul_right_comm (b-a)] at h₁
    rw [Nat.add_mul]; omega
  apply stepsToBase_min base j 0 J (by omega)
  apply selected
  unfold atBaseDeficit
  have back : j-J+J=j := Nat.sub_add_cancel (by omega)
  simp only [Nat.zero_add,Nat.add_zero,back]
  have hb' : a+(b-a)=b := Nat.add_sub_of_le ha
  have eq : (j-J)*(a+b)+J*b = (j-J+(j-J)+J)*a+(b-a)*j := by
    have p := congrArg (fun v => v*b) back
    have p' := congrArg (fun v => v*a) back
    have red := congrArg (fun v => v*j) hb'
    dsimp only at p p' red
    simp only [Nat.add_mul,Nat.mul_add] at *
    grind
  omega

end Bootstrap.ProfileGrowth
