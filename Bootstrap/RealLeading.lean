import Bootstrap.RealCritical
import Bootstrap.LeadingUpper

/-! The first-order exponential filling bound above the transition for
every real seed density. A rational height slope h/t specifies any fixed
positive margin above the inverse phase curve. -/
namespace Bootstrap.RealLeading
open RealCritical ProductPolynomial Bernoulli

private theorem eval_not (p : Rat) (k : Nat) (E : Bits k→Prop) :
    eval p k (fun s => ¬E s)+eval p k E=1 := by
  classical
  induction k with
  | zero => by_cases a : E (fun i => Fin.elim0 i) <;> simp [eval,a] <;> decide +kernel
  | succ k ih =>
    have lo := ih (fun s=>E (prepend false s))
    have hi := ih (fun s=>E (prepend true s))
    change (1-p)*eval _ _ _+p*eval _ _ _+((1-p)*eval _ _ _+p*eval _ _ _)=1
    grind only

theorem above_curve (p : UnitReal) (h t : Nat) (ht : 0<t) (hh : h≤t)
    (low : Above p (curveAt h t)) (high : Below p (1/2)) :
    ∃D,∀d n,D≤d → tower (ceilQuot (h*d) t+height d+2)≤n → ∀g : GridKind,
    AtMost (probability p _ (fun s=>¬fillEvent (g.adj d n) s)) (1/((4^d:Nat):Rat)) := by
  induction p using Quotient.inductionOn with | _ p =>
  obtain ⟨a,c,I,ha,hc,gap,param⟩ := above_curve_anchor p h t ht hh low high
  let b := a+c
  have pz : 0<a+b := by dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  obtain ⟨D,box⟩ := LeadingUpper.large_height a b t ha (by dsimp [b]; omega) ht
  refine ⟨D,?_⟩
  intro d n large side g
  let j := ceilQuot (h*d) t
  have top := (ceilQuot_le_iff (x:=h*d) (m:=j) ht).mp (Nat.le_refl _)
  have dg := Nat.mul_le_mul_right d (show t*(b-a)+1≤h*b by dsimp only [b]; rw [show a+c-a=c by omega,Nat.mul_comm t]; omega)
  have ub : ceilQuot ((t*(b-a)+1)*d) (t*b)≤j := by
    apply (ceilQuot_le_iff (Nat.mul_pos ht bp)).mpr
    exact Nat.le_trans dg (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_right b top)
  have fail := box d n large (Nat.le_trans (tower_mono (by change _≤j+height d+2; omega)) side)
  let k := (sites n d).length
  let E := fillEvent (g.adj d n)
  let r := (a:Rat)/((a+b:Nat):Rat)
  have wf : 4^d*weight a b k (fun s=>¬E s)≤1*(a+b)^k := by
    have le : weight a b k (fun s=>¬E s) ≤ weight a b k (fun s=>¬fillEvent boxAdj s) := by
      apply weight_mono; intro s no yes; apply no; dsimp only [E]; cases g <;> first | exact yes | exact box_fills_torus yes
    rw [Nat.pow_mul] at fail
    simpa only [Nat.mul_comm (4^d),Nat.one_mul,k,sites_length] using
      Nat.le_trans (Nat.mul_le_mul_right (4^d) le) fail
  have orig := (RealDensity.scaled_eval_iff a b k (4^d) 1 pz (fun s=>¬E s)).mpr wf
  apply atMost_of_eventually (p:=eventName p k (fun s=>¬E s)) I
  intro i hi; rw [eventName_val]
  have move := eval_density_mono (rat_unit a b pz) (p.unit i) (param i hi) E (fillEvent_increasing _)
  have x := eval_not r k E
  have y := eval_not (p.val i) k E
  change _≤(1:Rat)/((4^d:Nat):Rat)
  have pp := Rat.natCast_pos.mpr (Nat.pow_pos (n:=d) (by decide : 0<4))
  apply Rat.le_of_mul_le_mul_right _ pp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pp)]
  have dy : eval (p.val i) k (fun s=>¬E s)≤eval r k (fun s=>¬E s) := by change eval r k E≤_ at move; grind
  have mg := Rat.mul_le_mul_of_nonneg_left dy (Rat.le_of_lt pp)
  change ((4^d:Nat):Rat)*eval r k (fun s=>¬E s)≤1 at orig
  grind only

end Bootstrap.RealLeading
