import Bootstrap.BoundedBase
import Bootstrap.GrowthStep
import Bootstrap.UniformUpper
import Bootstrap.FaceTwoRounds

/-! Proposition 3.6 and its consequences for the torus. The unit of
probability slack is 1/(f(a+b)), for arbitrary positive integer f. -/
namespace Bootstrap.LeadingUpper
open Bernoulli Faces Growth GrowthHeight

private def base (a b f k ell : Nat) : Prop :=
  k=0 ∨ atBaseDeficit (f*a) (f*b) 0 (k+ell) k ell

private theorem reach_base (a b f j d : Nat) (hab : a≤b) (hb : 0<b) (hf : 0<f) (hj : j≤d) :
    @stepsToBase (base a b f) (fun _ _ => Classical.propDecidable _) j 0 ≤
      ceilQuot ((f*(b-a)+1)*d) (f*b) := by
  classical
  let J := ceilQuot ((f*(b-a)+1)*d) (f*b)
  by_cases done : j≤J
  · exact Nat.le_trans (stepsToBase_le _ _ _) done
  have good : (f*(b-a)+1)*d ≤ J*(f*b) := (ceilQuot_le_iff (Nat.mul_pos hf hb)).1 (Nat.le_refl J)
  have disc : (f*(b-a)+1)*j ≤ J*(f*b) := Nat.le_trans (Nat.mul_le_mul_left _ hj) good
  apply stepsToBase_min _ j 0 J (by omega)
  right
  unfold atBaseDeficit
  have sum : a+(b-a)=b := Nat.add_sub_of_le hab
  let t := b-a
  have hb' : b=a+t := sum.symm
  change (f*t+1)*j ≤ J*(f*b) at disc
  rw [hb'] at disc ⊢
  have add : j-J+J=j := Nat.sub_add_cancel (by omega)
  have rel : (j-J)*(f*a+f*(a+t)) + (j-J+(0+J)) ≤ (j-J+(j-J)+(0+J))*(f*a)+0 := by
    simp only [Nat.zero_add,Nat.add_zero]
    rw [←add] at disc
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at disc ⊢
    grind
  exact rel

/-- The fixed-density upper estimate, uniform in the side and with
failure at most 4^(-d). -/
theorem large_height (a b f : Nat) (ha : 0<a) (hab : a≤b) (hf : 0<f) :
    ∃ d₀, ∀ d n, d₀≤d →
      tower (ceilQuot ((f*(b-a)+1)*d) (f*b)+height d+2) ≤ n →
      weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s)*2^(2*d) ≤ (a+b)^(n^d) := by
  classical
  obtain ⟨s₀,m₀,neg⟩ := BaseEstimate.negative_deficit_base a b f ha hf
  obtain ⟨C,hC,small⟩ := BoundedBase.fixed_range a b s₀ ha
  obtain ⟨S₀,grow⟩ := GrowthStep.from_base_and_tail a b ha
  let B := max 1000 C
  obtain ⟨D₀,hHeight⟩ := polynomial_majorize 1 B
  refine ⟨D₀+m₀+S₀+2,?_⟩
  intro d n hd side
  let S := B*d
  have hbig : 1000*d≤S := Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have hsmall : C*d≤S := Nat.mul_le_mul_right _ (Nat.le_max_right ..)
  have hdS : d≤S := by omega
  have hbase (k ell T : Nat) (_bd : k+ell≤d) (isbase : base a b f k ell)
      (norm : (ell+1)*(2*S+2)^k ≤ T) : maxFailure a b k ell S T*2^(100*d) ≤ (a+b)^T := by
    by_cases low : k+ell<s₀
    · exact small _ (by omega) _ _ _ _ (by omega) hsmall norm
    rcases isbase with rfl|enough
    · simp [zero_dim_maxFailure]
    · apply neg k ell d S T (by omega) (by omega) hdS _ norm
      unfold atBaseDeficit at enough
      rw [Nat.two_mul]
      simpa only [Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,
        Nat.two_mul] using enough
  let J := ceilQuot ((f*(b-a)+1)*d) (f*b)
  have towerFits (j : Nat) (hj : j≤d) :
      radius d S (stepsToBase (base a b f) j 0)+2 ≤ n := by
    let h := stepsToBase (base a b f) j 0
    have step : h ≤ J := reach_base a b f j d hab (by omega) hf hj
    have upper := hHeight d S (by omega) (by omega) (by dsimp [S]; simp; exact Nat.mul_le_mul_left _ (by omega)) h
    apply Nat.le_trans (padded_radius_le (by omega) (by omega)) (Nat.le_trans upper ?_)
    apply Nat.le_trans (tower_mono (b:=J+height d+2) (by omega)) side
  have top : 4≤n := by
    have h := towerFits 0 (by omega)
    have h' := GrowthStep.radius_start_le (S:=S) (by omega : 0<d) (stepsToBase (base a b f) 0 0)
    omega
  let m := n-2
  let T := (2*m+2)^d
  let g := fun j => maxFailure a b j 0 m T
  have each (j : Nat) (_positive : 0<j) (hj : j≤d) : g j * 2^(2*d+3*d) ≤ (a+b)^T := by
    have growj := grow d S j (base a b f) (by omega) hbig (by omega) hj (fun _ => Or.inl rfl)
      (fun k ell T hs yes norm => hbase k ell T (by omega) yes norm)
      j 0 m T (by omega)
    let R := radius d S (stepsToBase (base a b f) j 0)
    have fit : R≤m := by have := towerFits j hj; dsimp [R,m]; omega
    have norm : (0+1)*(2*m+2)^j ≤ T := by simp [T,Nat.pow_le_pow_right (show 0<2*m+2 by omega) hj]
    have out := (growj fit norm).2
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) ?_)) out
    change 2*d+3*d ≤ 5*d*(m/R+1)
    rw [show 2*d+3*d=5*d by omega]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left (5*d) (Nat.succ_pos _))
  have agg := FaceTwoRounds.summed_cells_mass g each
  have orig := boundary_face_maximum d n a b top
  let W := weight a b (sites n d).length (fun s => ¬fillEvent boxAdj s)
  change W*(a+b)^(T-n^d) ≤ _ at orig
  have bound := Nat.le_trans (Nat.mul_le_mul_right (2^(2*d)) orig) agg
  have ndT : n^d≤T := Nat.pow_le_pow_left (by dsimp [m]; omega : n≤2*m+2) _
  rw [show (a+b)^T=(a+b)^(n^d)*(a+b)^(T-n^d) by rw [←Nat.pow_add,Nat.add_sub_of_le ndT],
    Nat.mul_right_comm W] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by omega))


/-- Proposition 3.6 at exactly one half on ordinary boxes of linear side. -/
theorem half_box : ∃ C D, 0<C ∧ ∀ d n, D≤d → C*d≤n →
    weight 1 1 (sites n d).length (fun s => ¬fillEvent boxAdj s) * 4^d ≤ 2^(n^d) := by
  obtain ⟨C,hC,low⟩ := BoundedBase.fixed_range 1 1 286720 (by decide)
  refine ⟨C+3,655362,by omega,?_⟩
  intro d n hd hn
  rw [Nat.add_mul] at hn
  have cd : d ≤ C*d := by simpa using Nat.mul_le_mul_right d hC
  apply FaceTwoRounds.box_failure_from_small_faces (by omega) (by omega)
  intro j _ hj small
  have norm : (0+1)*(2*(n-2)+2)^j ≤ (2*(n-2)+2)^d :=
    by simpa using Nat.pow_le_pow_right (show 0<2*(n-2)+2 by omega) small
  have r := low j (by omega) 0 (n-2) d _ (by omega) (by omega) norm
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 5*d≤100*d))) r

theorem leading_box : Upper.LeadingBox := by
  intro a b ha hab
  obtain ⟨D,h⟩ := large_height a b 1 ha (by omega) (by decide)
  refine ⟨max D 1,?_⟩
  intro d n hd hn
  have upper := h d n (by omega) (by simpa only [Nat.one_mul] using hn)
  have pow : 2≤2^(2*d) := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1≤2*d)
  have tail := Nat.le_trans (Nat.mul_le_mul_left _ pow) upper
  have part := weight_add_compl a b (sites n d).length (fillEvent boxAdj)
  refine ⟨by omega,?_⟩
  unfold fillWeight; rw [←sites_length n d] at tail
  omega

/-- The first-order uniform torus transition on the rational half-filling cut. -/
theorem torus_transition : UniformTowerCurve .torus := Upper.torus_curve leading_box

/-- The first-crossing height limit at each rational p=a/(2a+c)<1/2. -/
theorem first_crossing (a c : Nat) (ha : 0<a) (hc : 0<c) :
    ∀ m, 0<m → ∃ D, ∀ d, D≤d → 0<d ∧
      ∃ f, IsFirstSide (fun n => AtLeastHalf (GridKind.torus.adj d n) a (a+c)) f ∧
        (m*c)*d < (m*(a+c))*height f + (a+c)*d ∧
        (m*(a+c))*height f < (m*c)*d + (a+c)*d :=
  Upper.first_crossing leading_box a c ha hc

end Bootstrap.LeadingUpper
