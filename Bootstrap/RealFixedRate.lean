import Bootstrap.FixedRate
import Bootstrap.LinearUpper
import Bootstrap.RealCritical

/-! The sharp fixed-dimensional face rate for arbitrary real density.
The upper statement bounds every width vector. The lower statement gives
one width vector attaining the required lower bound. The tests A/B run
through the strict rational upper and lower cuts of (1-p)^(j+ell). -/
namespace Bootstrap.RealFixedRate
open Faces Bernoulli ProductPolynomial RealCritical

def failure {j m : Nat} (ell : Nat) (w : Fin j→Fin (m+1)) :
    Bits (enumNodes j (paddedLength w) ell).length → Prop :=
  fun s => ¬succeeds (activeWidths w) (fun z => s (idx z))

theorem evaluated (a b j ell m T : Nat) (pos : 0<a+b) (fit : (ell+1)*(2*m+2)^j≤T)
    (w : Fin j→Fin (m+1)) :
    (((a+b)^T:Nat):Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) _ (failure ell w) = (rectangleFailure a b ell T w:Rat) := by
  let N := (enumNodes j (paddedLength w) ell).length
  have f : N≤T := Nat.le_trans (by rw [show N=inputCount j (paddedLength w) ell from enum_length ..]; exact normalizer_fits w ell) fit
  have h := eval_eq_weight a b N pos (failure ell w)
  change ((a+b:Nat):Rat)^N*eval _ _ _ = (rectWeight a b ell (paddedLength w) w:Rat) at h
  change (((a+b)^T:Nat):Rat)*_ = ((rectWeight a b ell (paddedLength w) w*((a+b)^(T-inputCount j (paddedLength w) ell)):Nat):Rat)
  rw [←enum_length]; change (((a+b)^T:Nat):Rat)*_ = ((rectWeight a b ell (paddedLength w) w*((a+b)^(T-N)):Nat):Rat)
  rw [show (a+b)^T=(a+b)^(T-N)*(a+b)^N by rw [←Nat.pow_add,Nat.sub_add_cancel f]]
  simp only [Rat.natCast_mul,Rat.natCast_pow]
  rw [Rat.mul_assoc,h,Rat.mul_comm]

theorem attains (a b j ell m T : Nat) :
    ∃w : Fin j→Fin (m+1), maxFailure a b j ell m T≤rectangleFailure a b ell T w := by
  classical
  by_cases z : maxFailure a b j ell m T=0
  · exact ⟨fun _=>0,by rw [z]; omega⟩
  apply Classical.byContradiction
  intro bad
  have h := maxFailure_le (a:=a) (b:=b) (j:=j) (ell:=ell) (m:=m) (T:=T) (U:=maxFailure a b j ell m T-1) (fun w => by
    have hn : ¬maxFailure a b j ell m T≤rectangleFailure a b ell T w := fun h => bad ⟨w,h⟩
    omega)
  omega

theorem move (a b u v j ell m T : Nat) (pos : 0<a+b) (pos' : 0<u+v)
    (_fit : (ell+1)*(2*m+2)^j≤T) (w : Fin j→Fin (m+1))
    (ord : (u+v)*a≤(a+b)*u) :
    eval ((u:Rat)/((u+v:Nat):Rat)) _ (failure ell w) ≤ eval ((a:Rat)/((a+b:Nat):Rat)) _ (failure ell w) := by
  have cmp := LinearUpper.model_failure_mono (n:=paddedLength w) (ell:=ell) a b u v ord (activeWidths w)
  let N := (enumNodes j (paddedLength w) ell).length
  let old := rectWeight a b ell (paddedLength w) w
  let newW := rectWeight u v ell (paddedLength w) w
  let dx := (a+b)^N
  let dy := (u+v)^N
  change newW*(a+b)^inputCount j (paddedLength w) ell≤old*(u+v)^inputCount j (paddedLength w) ell at cmp
  rw [←enum_length] at cmp
  have rat : (newW:Rat)*dx≤(old:Rat)*dy := by exact_mod_cast cmp
  have ox := eval_eq_weight a b N pos (failure ell w)
  have oy := eval_eq_weight u v N pos' (failure ell w)
  simp only [←Rat.natCast_pow] at ox oy
  change (dx:Rat)*_=(old:Rat) at ox
  change (dy:Rat)*_=(newW:Rat) at oy
  have cp := Rat.mul_pos (Rat.natCast_pos.mpr (Nat.pow_pos pos (n:=N))) (Rat.natCast_pos.mpr (Nat.pow_pos pos' (n:=N)))
  apply Rat.le_of_mul_le_mul_left (c:=(dx:Rat)*dy) _ cp
  rw [show (dx:Rat)*dy*eval _ _ (failure ell w)=(dx:Rat)*((dy:Rat)*eval ((u:Rat)/((u+v:Nat):Rat)) _ (failure ell w)) from Rat.mul_assoc ..,oy]
  rw [Rat.mul_comm (dx:Rat) (dy:Rat),Rat.mul_assoc,ox]
  simpa only [Rat.mul_comm] using rat

def bound (A B m : Nat) : Rat := ((A^m:Nat):Rat)/((B^m:Nat):Rat)

theorem compare_fraction {d A B W : Nat} (dp : 0<d) (bp : 0<B) (x : Rat) (eq : (d:Rat)*x=W) :
    (x≤(A:Rat)/B ↔ W*B≤d*A) ∧ ((A:Rat)/B≤x ↔ d*A≤W*B) := by
  have dpos := Rat.natCast_pos.mpr dp
  have bpos := Rat.natCast_pos.mpr bp
  have rat := Rat.div_mul_cancel (a:=(A:Rat)) (Rat.ne_of_gt bpos)
  have zz := Rat.mul_pos dpos bpos
  have e1 : ((d:Rat)*B)*x=(W:Rat)*B := by rw [←eq]; grind
  have e2 : ((d:Rat)*B)*((A:Rat)/B)=(d:Rat)*A := by grind
  constructor <;> constructor <;> intro h
  · have res := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt zz)
    rw [e1,e2] at res; exact_mod_cast res
  · apply Rat.le_of_mul_le_mul_left _ zz; rw [e1,e2]; exact_mod_cast h
  · have res := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt zz)
    rw [e2,e1] at res; exact_mod_cast res
  · apply Rat.le_of_mul_le_mul_left _ zz; rw [e2,e1]; exact_mod_cast h

/-- Any rational majorant separated from (1-p)^(j+ell) eventually
bounds the m-th root of the largest rectangle failure probability. -/
theorem upper (p : UnitReal) (a b j ell A B : Nat) (ha : 0<a) (hb : 0<b) (hj : 0<j) (ab : A<B)
    (anchor : Above p ((a:Rat)/((a+b:Nat):Rat))) (gap : b^(j+ell)*B<(a+b)^(j+ell)*A) :
    ∃M,∀m,M≤m → ∀w : Fin j→Fin (m+1), AtMost (probability p _ (failure ell w)) (bound A B m) := by
  obtain ⟨M,est⟩ := FixedRate.sharp_upper a b ha hb j ell A B hj ab gap
  refine ⟨M,?_⟩
  intro m hm w
  induction p using Quotient.inductionOn with | _ q =>
  obtain ⟨r,hr,N,hN⟩ := above_rep q _ anchor
  apply atMost_of_eventually (p:=eventName q _ (failure ell w)) N
  intro i hi; rw [eventName_val]
  obtain ⟨u,v,uv,eq⟩ := weights_of_rat (q.unit i).1 (q.unit i).2
  have ord := strict_cross (by omega : 0<a+b) uv (a:=a) (c:=u) (by rw [eq]; have hh:=hN i hi; grind)
  rw [←eq]
  let T := (ell+1)*(2*m+2)^j
  have up := est m T hm (Nat.le_refl _)
  apply Rat.le_trans (move a b u v j ell m T (by omega) uv (Nat.le_refl _) w (by rw [Nat.mul_comm,Nat.mul_comm (a+b)]; omega))
  exact (compare_fraction (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) _ (evaluated a b j ell m T (by omega) (Nat.le_refl _) w)).1.mpr
    (Nat.le_trans (Nat.mul_le_mul_right _ (individual_le_max a b j ell m T w)) up)

theorem lower (p : UnitReal) (a b j ell A B : Nat) (ha : 0<a) (hb : 0<b) (hj : 0<j) (hB : 0<B)
    (anchor : Below p ((a:Rat)/((a+b:Nat):Rat))) (gap : (a+b)^(j+ell)*A<b^(j+ell)*B) :
    ∃M,∀m,M≤m → ∃w : Fin j→Fin (m+1),
      ∀q : Name, Quotient.mk _ q=probability p _ (failure ell w) →
        ∀e : Rat, 0<e → ∃N,∀i,N≤i → bound A B m≤q.val i+e := by
  obtain ⟨M,est⟩ := FixedRate.sharp_lower a b hb j ell A B hj gap
  refine ⟨M,?_⟩
  intro m hm
  let T := (ell+1)*(2*m+2)^j
  obtain ⟨w,att⟩ := attains a b j ell m T
  refine ⟨w,?_⟩
  induction p using Quotient.inductionOn with | _ p =>
  intro q eq e he
  obtain ⟨r,_,hr,N,hN⟩ := below_rep anchor
  have same : Same (eventName p _ (failure ell w)) q := Quotient.exact eq.symm
  obtain ⟨P,hP⟩ := same e he
  refine ⟨P+N,?_⟩
  intro i hi
  have close := (hP i (by omega)).1
  rw [eventName_val] at close
  apply Rat.le_trans _ close
  obtain ⟨u,v,uv,eqv⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
  have ord := strict_cross uv (by omega : 0<a+b) (a:=u) (c:=a) (by rw [eqv]; have hh:=hN i (by omega); grind)
  rw [←eqv]
  apply Rat.le_trans _ (move u v a b j ell m T uv (by omega) (Nat.le_refl _) w (by rw [Nat.mul_comm,Nat.mul_comm (u+v)]; omega))
  exact (compare_fraction (Nat.pow_pos (by omega)) (Nat.pow_pos hB) _ (evaluated a b j ell m T (by omega) (Nat.le_refl _) w)).2.mpr
    (Nat.le_trans (est m T hm (Nat.le_refl _)) (Nat.mul_le_mul_right _ att))

end Bootstrap.RealFixedRate
