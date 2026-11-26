import Bootstrap.CompactRarity
import Bootstrap.LateTheorem

/-! Uniform sharp late-density asymptotics on compact subintervals of
the subcritical parameter range. -/
namespace Bootstrap.LateInfections
open Wallis Multiscale Bernoulli

private theorem pair_floor_uniform (H : Nat) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → ∀ n, 3≤n →
      ((a+b)^(sites n d).length)*(4*a*b)^(2*d) ≤
        16*(2*d*edgeTerm a b n d)*((a+b)^2)^(2*d) := by
  obtain ⟨T,main⟩:=canonical_pair_uniform H 1
  refine ⟨T+2,?_⟩
  intro a b law d hd n hn
  have ha:=law.pos
  have p:=law.subcritical
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  have small:=(main a b ha p law.high t (by dsimp [t]; omega) n hn).1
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
  change W*P^(2*d)≤16*E*Q^(2*d)
  have bp : 0<b^2:=Nat.pow_pos (Nat.lt_trans ha p)
  apply (Nat.mul_le_mul_left_iff bp).mp
  have cost : 16*a*(b-a)≤b^2*16 := by
    have m:=Nat.mul_le_mul (Nat.le_of_lt p) (Nat.sub_le b a)
    rw [Nat.pow_two]
    calc
      _ = (a*(b-a))*16 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ m
  calc
    _ = (b^2*W*P^(2*d-tau))*P^tau := by rw [Nat.mul_assoc (b^2*W),←Nat.pow_add,exp]; ac_rfl
    _ ≤ ((16*a*(b-a))*E*Q^(2*d-tau))*Q^tau := Nat.mul_le_mul base (Nat.pow_le_pow_left qgap _)
    _ = (16*a*(b-a))*(E*Q^(2*d)) := by rw [Nat.mul_assoc ((16*a*(b-a))*E),←Nat.pow_add,exp]; ac_rfl
    _ ≤ (b^2*16)*(E*Q^(2*d)) := Nat.mul_le_mul_right _ cost
    _ = _ := by ac_rfl

theorem compact_equivalent_from_error (H : Nat) (n : Nat→Nat) (side : ∀ d, 3≤n d)
    (T : Nat→Nat→Nat→Prop)
    (component : ∀ J l, ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      J*(d+1)^l * B * ((a+b)^2)^(2*d) ≤ (a+b)^(sites (n d) d).length*(4*a*b)^(2*d))
    (K : Nat) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      K*lateWeight a b x≤(K+1)*E ∧ K*E≤(K+1)*lateWeight a b x := by
  let C:=16
  have posC : 0<C:=by decide
  obtain ⟨S,lower⟩:=pair_floor_uniform H
  obtain ⟨D,err⟩:=component (2*(K+1)*C) 1
  refine ⟨S+D+1,?_⟩
  intro a b law d hd test x
  have lpos:=law.pos
  let E:=2*d*edgeTerm a b (n d) d
  let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=lateWeight a b x
  let Q:=((a+b)^2)^(2*d)
  have posQ : 0<Q:=Nat.pow_pos (Nat.pow_pos (by omega))
  have raw:=Nat.le_trans (err a b law d (by omega) test x) (lower a b law d (by omega) (n d) (side d))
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

theorem compact_equivalent (A B H : Nat) (ab : A≤B) (hb : 0<B) (hH : 0<H) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : StrictHeightGap A B n) (K : Nat) :
    ∃ D, ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ d, D≤d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      K*lateWeight a b x≤(K+1)*E ∧ K*E≤(K+1)*lateWeight a b x := by
  let T:=fun a b (_ : Nat)=>(A+B)*a≤(a+b)*A
  have comp (J l : Nat) := compact_large_component A B H ab hb hH n side gap J l
  obtain ⟨D,bound⟩:=compact_equivalent_from_error H n side T (fun J l=> by
    obtain ⟨D,bound⟩:=comp J l
    exact ⟨D,fun a b law d hd test x=>bound a b law test d hd x⟩) K
  exact ⟨D,fun a b law test d hd x=>bound a b law d hd test x⟩

theorem compact_wallis_from_pairs (H : Nat) (n : Nat→Nat) (side : ∀ d,3≤n d)
    (T : Nat→Nat→Nat→Prop)
    (equiv : ∀ J, ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      let E:=2*d*edgeTerm a b (n d) d
      J*lateWeight a b x≤(J+1)*E ∧ J*E≤(J+1)*lateWeight a b x)
    (K : Nat) (hK : 0<K) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi ((K+1)*den) (K*num) := by
  let J:=3*K+1
  obtain ⟨S,pairs⟩:=canonical_pair_uniform H J
  obtain ⟨D,close⟩:=equiv J
  refine ⟨S+D+2,?_⟩
  intro a b law d hd test x
  have lpos:=law.pos
  have ha:=law.pos
  have p:=law.subcritical
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  have pair:=pairs a b ha p law.high t (by dsimp [t]; omega) (n d) (side d)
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
  have rel:=close a b law d (by omega) test x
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

theorem compact_late_wallis (A B H : Nat) (ab : A≤B) (hb : 0<B) (hH : 0<H)
    (n : Nat→Nat) (side : ∀ d,3≤n d) (gap : StrictHeightGap A B n) (K : Nat) (hK : 0<K) :
    ∃ D, ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ d, D≤d → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi ((K+1)*den) (K*num) := by
  let T:=fun a b (_ : Nat)=>(A+B)*a≤(a+b)*A
  obtain ⟨D,bound⟩:=compact_wallis_from_pairs H n side T (fun J=> by
    obtain ⟨D,bound⟩:=compact_equivalent A B H ab hb hH n side gap J
    exact ⟨D,fun a b law d hd test x=>bound a b law test d hd x⟩) K hK
  exact ⟨D,fun a b law test d hd x=>bound a b law d hd test x⟩

end Bootstrap.LateInfections
