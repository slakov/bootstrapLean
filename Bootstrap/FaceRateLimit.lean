import Bootstrap.RealFixedRate
import Bootstrap.OneSidedReal

/-! The limiting exponential rate on a fixed-dimensional face, tested
directly against every strict rational upper and lower bound. -/
namespace Bootstrap.RealFixedRate
open Faces Bernoulli ProductPolynomial RealCritical RealLinear OneSidedReal

private theorem nat_cross {a b c d : Nat} (hb : 0<b) (hd : 0<d)
    (h : (a:Rat)/(b:Rat)≤(c:Rat)/(d:Rat)) : a*d≤c*b := by
  have bp := Rat.natCast_pos.mpr hb
  have dp := Rat.natCast_pos.mpr hd
  have ord:=(ratio_mono bp dp).mp h
  exact_mod_cast ord

private theorem upper_from_name (p : Name) (a b j ell A B : Nat) (ha : 0<a) (hb : 0<b) (hj : 0<j) (ab : A<B)
    (anchor : ∃N,∀ i, N≤i → ((a:Rat)/((a+b:Nat):Rat))≤p.val i) (gap : b^(j+ell)*B<(a+b)^(j+ell)*A) :
    ∃M,∀m,M≤m → ∀w : Fin j→Fin (m+1), AtMost (probability (Quotient.mk _ p) _ (failure ell w)) (bound A B m) := by
  obtain ⟨M,est⟩ := FixedRate.sharp_upper a b ha hb j ell A B hj ab gap
  refine ⟨M,?_⟩
  intro m hm w
  obtain ⟨N,hN⟩ := anchor
  apply atMost_of_eventually (p:=eventName p _ (failure ell w)) N
  intro i hi; rw [eventName_val]
  obtain ⟨u,v,uv,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
  have ord := nat_cross (by omega : 0<a+b) uv (a:=a) (c:=u) (by rw [eq]; exact hN i hi)
  rw [←eq]
  let T := (ell+1)*(2*m+2)^j
  have up := est m T hm (Nat.le_refl _)
  apply Rat.le_trans (move a b u v j ell m T (by omega) uv (Nat.le_refl _) w (by rw [Nat.mul_comm,Nat.mul_comm (a+b)]; omega))
  exact (compare_fraction (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) _ (evaluated a b j ell m T (by omega) (Nat.le_refl _) w)).1.mpr
    (Nat.le_trans (Nat.mul_le_mul_right _ (individual_le_max a b j ell m T w)) up)

private theorem lower_from_name (p : Name) (a b j ell A B : Nat) (ha : 0<a) (hb : 0<b) (hj : 0<j) (hB : 0<B)
    (anchor : ∃N,∀ i, N≤i → p.val i≤((a:Rat)/((a+b:Nat):Rat))) (gap : (a+b)^(j+ell)*A<b^(j+ell)*B) :
    ∃M,∀m,M≤m → ∃w : Fin j→Fin (m+1),
      ∀q : Name, Quotient.mk _ q=probability (Quotient.mk _ p) _ (failure ell w) →
        ∀e : Rat, 0<e → ∃N,∀i,N≤i → bound A B m≤q.val i+e := by
  obtain ⟨M,est⟩ := FixedRate.sharp_lower a b hb j ell A B hj gap
  refine ⟨M,?_⟩
  intro m hm
  let T := (ell+1)*(2*m+2)^j
  obtain ⟨w,att⟩ := attains a b j ell m T
  refine ⟨w,?_⟩
  intro q eq e he
  obtain ⟨N,hN⟩ := anchor
  have same : Same (eventName p _ (failure ell w)) q := Quotient.exact eq.symm
  obtain ⟨P,hP⟩ := same e he
  refine ⟨P+N,?_⟩
  intro i hi
  have close := (hP i (by omega)).1
  rw [eventName_val] at close
  apply Rat.le_trans _ close
  obtain ⟨u,v,uv,eqv⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
  have ord := nat_cross uv (by omega : 0<a+b) (a:=u) (c:=a) (by rw [eqv]; exact hN i (by omega))
  rw [←eqv]
  apply Rat.le_trans _ (move u v a b j ell m T uv (by omega) (Nat.le_refl _) w (by rw [Nat.mul_comm,Nat.mul_comm (u+v)]; omega))
  exact (compare_fraction (Nat.pow_pos (by omega)) (Nat.pow_pos hB) _ (evaluated a b j ell m T (by omega) (Nat.le_refl _) w)).2.mpr
    (Nat.le_trans (est m T hm (Nat.le_refl _)) (Nat.mul_le_mul_right _ att))


/-- The rate (1−p)^k, as the probability of k independent healthy bits. -/
noncomputable def healthyPower (p : UnitReal) (k : Nat) : UnitReal :=
  probability p k (fun s=>∀ i, s i=false)

private theorem rational_healthy (p : Name) (i k a b : Nat) (mass : 0<a+b)
    (eq : (a:Rat)/((a+b:Nat):Rat)=p.val i) :
    (((a+b)^k:Nat):Rat)*(eventName p k (fun s=>∀ j,s j=false)).val i = (b^k:Nat) := by
  rw [eventName_val,←eq,Rat.natCast_pow,←FixedFaces.weight_zeros a b k]
  exact eval_eq_weight a b k mass _

private theorem nontrivial (q : Name) (pos : Above (Quotient.mk _ q) 0) (small : Below (Quotient.mk _ q) 1) :
    ∃ N, ∀ i, N≤i → ∃ a b : Nat, 0<a ∧ 0<b ∧ (a:Rat)/((a+b:Nat):Rat)=q.val i := by
  obtain ⟨l,lp,A,low⟩:=above_rep q 0 pos
  obtain ⟨h,_,hi,B,high⟩:=below_rep small
  refine ⟨A+B,?_⟩
  intro i large
  obtain ⟨a,b,tot,eq⟩:=weights_of_rat (q.unit i).1 (q.unit i).2
  have v:=low i (by omega)
  have w:=high i (by omega)
  have ap : 0<a := by
    by_cases z : a=0
    · rw [z] at eq; simp at eq; grind
    · omega
  have bp : 0<b := by
    by_cases z : b=0
    · rw [z,Nat.add_zero] at eq
      have ar:=Rat.natCast_pos.mpr ap
      have one : (a:Rat)/(a:Rat)=1:=by simp [Rat.div_def,Rat.mul_inv_cancel _ (Rat.ne_of_gt ar)]
      rw [one] at eq; grind
    · omega
  exact ⟨a,b,ap,bp,eq⟩

private theorem normalized {v x y : Rat} (vp : 0<v) (mass : v*x=y) : x=y/v := by
  have c : (y/v)*v=y:=Rat.div_mul_cancel (Rat.ne_of_gt vp)
  have eq : x*v=(y/v)*v:=by rw [c,Rat.mul_comm,mass]
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right (c:=v) _ vp
    rw [eq]; exact Rat.le_refl
  · apply Rat.le_of_mul_le_mul_right (c:=v) _ vp
    rw [eq]; exact Rat.le_refl

/-- Any strict rational majorant below one for the limiting rate eventually
bounds the m-th root of the failure probability of every allowed shape. -/
theorem rate_upper (p : UnitReal) (positive : Above p 0) (small : Below p 1) (j ell A B : Nat)
    (dim : 0<j) (proper : A<B) (gap : Below (healthyPower p (j+ell)) ((A:Rat)/B)) :
    ∃ M, ∀ m, M≤m → ∀ w : Fin j→Fin (m+1), AtMost (probability p _ (failure ell w)) (bound A B m) := by
  let I:=realIntervals p
  obtain ⟨q,rep,val⟩:=inside_name p (Dyadic.lower I) (fun i=>⟨Rat.le_refl,(Dyadic.bounds I i).2.1⟩)
  rw [←rep] at gap positive small ⊢
  obtain ⟨S,inter⟩:=nontrivial q positive small
  let k:=j+ell
  let E:=eventName q k (fun s=>∀ i,s i=false)
  obtain ⟨r,_,lt,N,upper⟩:=below_rep (p:=E) gap
  let i:=S+N
  obtain ⟨a,b,ap,bp,eq⟩:=inter i (by dsimp [i]; omega)
  have mass:=rational_healthy q i k a b (by omega) eq
  have er : E.val i<(A:Rat)/B:=by have u:=upper i (by dsimp [i]; omega); grind
  have Eform : E.val i=((b^k:Nat):Rat)/(((a+b)^k:Nat):Rat) := by
    exact normalized (Rat.natCast_pos.mpr (Nat.pow_pos (by omega : 0<a+b) (n:=k))) mass
  rw [Eform] at er
  have cross:=strict_cross (Nat.pow_pos (by omega : 0<a+b) (n:=k)) (by omega : 0<B) er
  apply upper_from_name q a b j ell A B ap bp dim proper _ (by simpa only [Nat.mul_comm] using cross)
  refine ⟨i,fun l hl=>?_⟩
  rw [eq,val i,val l]; exact (Dyadic.nested I hl).1

/-- Every strict positive rational minorant of the rate eventually bounds
from below the m-th root of the worst shape's failure probability. -/
theorem rate_lower (p : UnitReal) (positive : Above p 0) (small : Below p 1) (j ell A B : Nat)
    (dim : 0<j) (den : 0<B) (gap : Above (healthyPower p (j+ell)) ((A:Rat)/B)) :
    ∃ M, ∀ m, M≤m → ∃ w : Fin j→Fin (m+1),
      ∀ z : Name, Quotient.mk _ z=probability p _ (failure ell w) →
      ∀ e : Rat, 0<e → ∃ N, ∀ i, N≤i → bound A B m≤z.val i+e := by
  let I:=realIntervals p
  obtain ⟨q,rep,val⟩:=inside_name p (Dyadic.upper I) (fun i=>⟨(Dyadic.bounds I i).2.1,Rat.le_refl⟩)
  rw [←rep] at gap positive small ⊢
  obtain ⟨S,inter⟩:=nontrivial q positive small
  let k:=j+ell
  let E:=eventName q k (fun s=>∀ i,s i=false)
  obtain ⟨r,lt,N,lower⟩:=above_rep E ((A:Rat)/B) gap
  let i:=S+N
  obtain ⟨a,b,ap,bp,eq⟩:=inter i (by dsimp [i]; omega)
  have mass:=rational_healthy q i k a b (by omega) eq
  have er : (A:Rat)/B<E.val i:=by have u:=lower i (by dsimp [i]; omega); grind
  have Eform : E.val i=((b^k:Nat):Rat)/(((a+b)^k:Nat):Rat) := by
    exact normalized (Rat.natCast_pos.mpr (Nat.pow_pos (by omega : 0<a+b) (n:=k))) mass
  rw [Eform] at er
  have cross:=strict_cross den (Nat.pow_pos (by omega : 0<a+b) (n:=k)) er
  apply lower_from_name q a b j ell A B ap bp dim den _ (by simpa only [Nat.mul_comm] using cross)
  refine ⟨i,fun l hl=>?_⟩
  rw [eq,val i,val l]; exact (Dyadic.nested I hl).2

end Bootstrap.RealFixedRate
