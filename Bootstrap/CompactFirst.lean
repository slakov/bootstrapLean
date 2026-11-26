import Bootstrap.CompactLate
import Bootstrap.LateDensity

/-! Uniform exponential first-round domination on the torus. -/
namespace Bootstrap.LateInfections
open Bernoulli Multiscale Wallis

private theorem first_scale_uniform {d n H a b : Nat} (law : CompactLaw H a b)
    (hd : 0<d) (hn : 3≤n) (x : Site d n) :
    (a+b)^(sites n d).length*(4*a*b)^d ≤ 4*d*firstRoundWeight torusAdj d x a b*((a+b)^2)^d := by
  have ha:=law.pos
  have p:=law.subcritical
  apply (Nat.mul_le_mul_left_iff (Nat.lt_trans ha p)).mp
  apply Nat.le_trans (first_scale_with_centre a b hd hn x)
  have lim:=Nat.mul_le_mul_left (2*d) (show a+b≤2*b by omega)
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lim)) (by grind only)

private theorem pair_ceiling_uniform (H : Nat) (hH : 0<H) :
    ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → ∀ n, 3≤n →
      (2*d*edgeTerm a b n d)*((a+b)^2)^(2*d) ≤
        H^4*((a+b)^(sites n d).length)*(4*a*b)^(2*d) := by
  obtain ⟨S,wallis⟩:=canonical_pair_uniform H 1
  refine ⟨S+2,?_⟩
  intro a b law d hd n hn
  have ha:=law.pos
  have p:=law.subcritical
  let t:=d-2
  have dim : t+2=d := by dsimp [t]; omega
  let tau:Nat:=if n=3 then 1 else 0
  let E:=2*d*edgeTerm a b n d
  let W:=(a+b)^(n^d)
  let P:=4*a*b
  let Q:=(a+b)^2
  let v:=2*d-tau
  have h:=(wallis a b ha p law.high t (by dsimp [t]; omega) n hn).2
  simp only [dim] at h
  have raw : b^2*W*P^v ≥ (2*a*(b-a)*E*(a+b)^(2*v))*2 := by
    apply Nat.le_of_not_gt
    intro z
    apply h
    refine ⟨0,?_⟩
    change b^2*W*P^v*1 < (2*a*(b-a)*E*(a+b)^(2*v))*2
    simpa using z
  rw [Nat.pow_mul] at raw
  let I:=a*(b-a)
  have Ip : 0<I:=Nat.mul_pos ha (by omega)
  have bnd : b^2≤H^2*I := by
    have u:=law.low
    have v:=law.high
    have g:=Nat.mul_le_mul (show b≤H*a by omega) (show b≤H*(b-a) by omega)
    dsimp only [I]
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.le_trans g (Nat.le_of_eq (by ac_rfl))
  have base : E*Q^v≤H^2*W*P^v := by
    apply (Nat.mul_le_mul_left_iff Ip).mp
    calc
      _ ≤ (2*a*(b-a)*E*Q^v)*2 := by dsimp [I]; grind only
      _ ≤ b^2*W*P^v := raw
      _ ≤ (H^2*I)*W*P^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bnd)
      _ = _ := by ac_rfl
  have tau1 : tau≤1 := by dsimp [tau]; split <;> omega
  have et : v+tau=2*d := Nat.sub_add_cancel (by omega)
  have top:=Nat.pow_le_pow_left (compact_floor law) tau
  rw [Nat.mul_pow] at top
  have hh : (H^2)^tau≤H^2 := by simpa using Nat.pow_le_pow_right (Nat.pow_pos hH (n:=2)) tau1
  have top' : Q^tau≤H^2*P^tau:=Nat.le_trans top (Nat.mul_le_mul_right _ hh)
  rw [sites_length]
  change E*Q^(2*d)≤H^4*W*P^(2*d)
  rw [←et,Nat.pow_add,Nat.pow_add]
  calc
    _ = (E*Q^v)*Q^tau := by ac_rfl
    _ ≤ (H^2*W*P^v)*(H^2*P^tau) := Nat.mul_le_mul base top'
    _ = _ := by rw [show H^4=H^2*H^2 by rw [←Nat.pow_add]]; ac_rfl

theorem first_uniform_from_pairs (H : Nat) (hH : 0<H) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (T : Nat→Nat→Nat→Prop)
    (equiv : ∃ D, ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      lateWeight a b x≤2*(2*d*edgeTerm a b (n d) d)) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x ≤ firstRoundWeight torusAdj d x a b := by
  let F:=2*H^4
  obtain ⟨c,cp,poly⟩:=compact_boost H 2 hH (by decide)
  obtain ⟨D,budget⟩:=poly (4*F) 1
  obtain ⟨S,close⟩:=equiv
  obtain ⟨B,ceil⟩:=pair_ceiling_uniform H hH
  refine ⟨c,D+S+B+1,cp,?_⟩
  intro a b law d hd test x
  let P:=4*a*b
  let Q:=(a+b)^2
  let U:=lateWeight a b x
  let N:=firstRoundWeight torusAdj d x a b
  let E:=2*d*edgeTerm a b (n d) d
  let W:=(a+b)^(sites (n d) d).length
  have ha:=law.pos
  have ub:=close a b law d (by omega) test x
  change U≤2*E at ub
  have top:=ceil a b law d (by omega) (n d) (side d)
  change E*Q^(2*d)≤H^4*W*P^(2*d) at top
  have low:=first_scale_uniform law (by omega) (side d) x
  change W*P^d≤(4*d)*N*Q^d at low
  have small:=budget d (d/c) (by omega) (Nat.mul_div_le _ _) a b law
  rw [Nat.pow_one] at small
  let scale:=2^(d/c)
  have used : scale*F*(4*d)*P^d≤Q^d := by
    apply Nat.le_trans _ small
    calc
      _ = d*(4*F*scale*P^d) := by ac_rfl
      _ ≤ (d+1)*(4*F*scale*P^d) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by dsimp only [scale,P]; ac_rfl
  have fin : U*(Q^d*Q^d)≤F*(W*P^d)*P^d := by
    rw [←Nat.pow_add,show d+d=2*d by omega]
    apply Nat.le_trans (Nat.mul_le_mul_right _ ub)
    rw [Nat.mul_assoc 2]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 top)
    dsimp only [F]
    rw [show 2*d=d+d by omega,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  have pos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (by omega))
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos pos pos)).mp
  change (scale*U)*(Q^d*Q^d)≤N*(Q^d*Q^d)
  calc
    _ = scale*(U*(Q^d*Q^d)) := by ac_rfl
    _ ≤ scale*(F*(W*P^d)*P^d) := Nat.mul_le_mul_left _ fin
    _ ≤ scale*(F*((4*d)*N*Q^d)*P^d) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ low))
    _ = (scale*F*(4*d)*P^d)*(N*Q^d) := by ac_rfl
    _ ≤ Q^d*(N*Q^d) := Nat.mul_le_mul_right _ used
    _ = _ := by ac_rfl

end Bootstrap.LateInfections
