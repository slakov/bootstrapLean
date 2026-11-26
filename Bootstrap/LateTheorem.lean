import Bootstrap.RelativeLateError

/-! Sharp post-first-round torus density from Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale Wallis

noncomputable def lateWeight {d n : Nat} (a b : Nat) (x : Site d n) :=
  weight a b _ (fun s=>AfterOne (seedSet s) x)

private theorem pair_scale_floor (a b : Nat) (ha : 0<a) (p : a<b) :
    ∃ D, ∀ d, D≤d → ∀ n, 3≤n →
      ((a+b)^(sites n d).length)*(4*a*b)^(2*d) ≤
        (16*a*(b-a))*(2*d*edgeTerm a b n d)*((a+b)^2)^(2*d) := by
  obtain ⟨T,main⟩:=canonical_pair_wallis a b 1 ha p
  refine ⟨T+2,?_⟩
  intro d hd n hn
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  have small:=(main t (by dsimp [t]; omega) n hn).1
  simp only [dim,Nat.one_mul] at small
  let tau : Nat:=if n=3 then 1 else 0
  let W:=(a+b)^(n^d)
  let P:=4*a*b
  let Q:=(a+b)^2
  let E:=2*d*edgeTerm a b n d
  have four:= (central_wallis_enclosure 1 (by decide) _ _).2 small
  change (b^2*W*P^(2*d-tau))*4 < (2*(2*a*(b-a)*E*(a+b)^(2*(2*d-tau))))*16 at four
  rw [Nat.pow_mul] at four
  have base : b^2*W*P^(2*d-tau)≤(16*a*(b-a))*E*Q^(2*d-tau) := by
    apply (Nat.mul_le_mul_right_iff (by decide : 0<4)).mp
    apply Nat.le_trans (Nat.le_of_lt four)
    dsimp only [Q]
    grind only
  have qgap : P≤Q := by
    obtain ⟨v,ev⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt p)
    dsimp [P,Q]
    rw [ev]
    grind only
  have tauSmall : tau≤2*d := by dsimp [tau]; split <;> omega
  have exp : 2*d-tau+tau=2*d := Nat.sub_add_cancel tauSmall
  rw [sites_length]
  change W*P^(2*d)≤(16*a*(b-a))*E*Q^(2*d)
  calc
    _ ≤ (b^2*W)*P^(2*d) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    _ = (b^2*W*P^(2*d-tau))*P^tau := by rw [Nat.mul_assoc (b^2*W),←Nat.pow_add,exp]
    _ ≤ ((16*a*(b-a))*E*Q^(2*d-tau))*Q^tau := Nat.mul_le_mul base (Nat.pow_le_pow_left qgap _)
    _ = _ := by rw [Nat.mul_assoc ((16*a*(b-a))*E),←Nat.pow_add,exp]

/-- On a torus sequence below the strict-height curve, the weight of a late
infection is asymptotic to the sum of the `2d` adjacent-pair weights. -/
theorem late_equivalent_from_component (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d)
    (budget : ∀ B k, ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let weightBad:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      B*(d+1)^k*weightBad*((a+b)^2)^(2*d)≤(a+b)^(sites (n d) d).length*(4*a*b)^(2*d))
    (K : Nat) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      K*lateWeight a b x≤(K+1)*E ∧ K*E≤(K+1)*lateWeight a b x := by
  let C:=16*a*(b-a)
  have posC : 0<C:=Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)
  obtain ⟨S,lower⟩:=pair_scale_floor a b ha p
  obtain ⟨D,err⟩:=budget (2*(K+1)*C) 1
  refine ⟨S+D+1,?_⟩
  intro d hd x
  let E:=2*d*edgeTerm a b (n d) d
  let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=lateWeight a b x
  let Q:=((a+b)^2)^(2*d)
  have posQ : 0<Q:=Nat.pow_pos (Nat.pow_pos (by omega))
  have raw:=Nat.le_trans (err d (by omega) x) (lower d (by omega) (n d) (side d))
  change (2*(K+1)*C)*(d+1)^1*B*Q≤C*E*Q at raw
  rw [Nat.pow_one] at raw
  have large : (K+1)*(2*(d+1))*B ≤ E := by
    apply (Nat.mul_le_mul_left_iff posC).mp
    calc
      _ = (2*(K+1)*C)*(d+1)*B := by ac_rfl
      _ ≤ C*E := (Nat.mul_le_mul_right_iff posQ).mp raw
  have hlow : (K+1)*(2*d*B) ≤ E := by
    apply Nat.le_trans _ large
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hhigh : K*B ≤ E := by
    apply Nat.le_trans _ large
    have h : K≤(K+1)*(2*(d+1)) := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ h
  obtain ⟨left,right⟩:=canonical_late_pair_error (side d) x a b
  change U≤E+B at left
  change E≤U+2*d*B at right
  have h₁:=Nat.mul_le_mul_left K left
  have h₂:=Nat.mul_le_mul_left (K+1) right
  rw [Nat.mul_add] at h₁ h₂
  rw [Nat.add_mul K 1,Nat.one_mul] at h₂
  change K*U≤(K+1)*E ∧ K*E≤(K+1)*U
  rw [Nat.add_mul K 1,Nat.one_mul]
  omega

theorem late_equivalent_to_pairs (a b : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) (K : Nat) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      K*lateWeight a b x≤(K+1)*E ∧ K*E≤(K+1)*lateWeight a b x :=
  late_equivalent_from_component a b ha p n side (large_component_relative a b ha p n side gap) K

/-- Proposition 2.5, torus two-site formula. For fixed rational
`p=a/(a+b)<1/2` and every side sequence with the strict height gap, the
probability of `x ∈ A∞ ∖ A₁` divided by
`q²(4pq)^(2d−τ)/(2p(q−p))` tends uniformly in the site to `1/π`.
The two comparisons express a relative tolerance `1/K` in the Wallis
rational cut. -/
theorem torus_late_from_pairs (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d)
    (equiv : ∀ k, ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      k*lateWeight a b x≤(k+1)*E ∧ k*E≤(k+1)*lateWeight a b x) (K : Nat) (hK : 0<K) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi ((K+1)*den) (K*num) := by
  let J:=3*K+1
  obtain ⟨S,pairs⟩:=canonical_pair_wallis a b J ha p
  obtain ⟨D,close⟩:=equiv J
  refine ⟨S+D+2,?_⟩
  intro d hd x
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  have pair:=pairs t (by dsimp [t]; omega) (n d) (side d)
  simp only [dim] at pair
  let tau : Nat:=if n d=3 then 1 else 0
  let den:=b^2*(a+b)^((n d)^d)*(4*a*b)^(2*d-tau)
  let mult:=2*a*(b-a)*(a+b)^(2*(2*d-tau))
  let U:=lateWeight a b x
  let E:=2*d*edgeTerm a b (n d) d
  have scaled (v : Nat) : 2*a*(b-a)*v*(a+b)^(2*(2*d-tau))=mult*v := by dsimp only [mult]; ac_rfl
  change BelowPi (J*den) ((J+1)*(2*a*(b-a)*E*(a+b)^(2*(2*d-tau)))) ∧
    ¬BelowPi den (2*a*(b-a)*E*(a+b)^(2*(2*d-tau))) at pair
  rw [scaled] at pair
  change BelowPi (K*den) ((K+1)*(2*a*(b-a)*U*(a+b)^(2*(2*d-tau)))) ∧
    ¬BelowPi ((K+1)*den) (K*(2*a*(b-a)*U*(a+b)^(2*(2*d-tau))))
  rw [scaled]
  have rel:=close d (by omega) x
  change J*U≤(J+1)*E ∧ J*E≤(J+1)*U at rel
  have budget : K*(J+1)^2≤(K+1)*J^2 := by dsimp [J]; grind only
  have pos : 0<J:=by dsimp [J]; omega
  constructor
  · obtain ⟨m,hm⟩:=pair.1
    refine ⟨m,?_⟩
    apply (Nat.mul_lt_mul_right (Nat.pow_pos pos (n:=2))).mp
    calc
      _ = ((J*den)*(lower m).den)*(K*J) := by rw [Nat.pow_two]; ac_rfl
      _ < ((J+1)*(mult*E)*(lower m).num)*(K*J) :=
        Nat.mul_lt_mul_of_pos_right hm (Nat.mul_pos hK pos)
      _ = K*(J+1)*(mult*(lower m).num)*(J*E) := by ac_rfl
      _ ≤ K*(J+1)*(mult*(lower m).num)*((J+1)*U) := Nat.mul_le_mul_left _ rel.2
      _ = K*(J+1)^2*(mult*U*(lower m).num) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ (K+1)*J^2*(mult*U*(lower m).num) := Nat.mul_le_mul_right _ budget
      _ = _ := by ac_rfl
  · rintro ⟨m,hm⟩
    apply pair.2
    refine ⟨m,?_⟩
    apply (Nat.mul_lt_mul_right pos).mp
    have budget' : K*(J+1)≤(K+1)*J := by dsimp [J]; grind only
    have first:=Nat.mul_lt_mul_of_pos_right hm pos
    have last:=Nat.mul_le_mul_left (K*mult*(lower m).num) rel.1
    have positive : 0<K+1 := by omega
    apply (Nat.mul_lt_mul_right positive).mp
    calc
      _ = ((K+1)*den*(lower m).den)*J := by ac_rfl
      _ < (K*(mult*U)*(lower m).num)*J := first
      _ = (K*mult*(lower m).num)*(J*U) := by ac_rfl
      _ ≤ (K*mult*(lower m).num)*((J+1)*E) := last
      _ = (K*(J+1))*(mult*E*(lower m).num) := by ac_rfl
      _ ≤ ((K+1)*J)*(mult*E*(lower m).num) := Nat.mul_le_mul_right _ budget'
      _ = _ := by ac_rfl

theorem torus_late_infection_asymptotic (a b : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) (K : Nat) (hK : 0<K) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi ((K+1)*den) (K*num) :=
  torus_late_from_pairs a b ha p n side (late_equivalent_to_pairs a b ha p n side gap) K hK

end Bootstrap.LateInfections
