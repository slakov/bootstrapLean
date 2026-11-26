import Bootstrap.OneScaleSharp
import Bootstrap.UniformEvents

/-! Lemma 2.3 for arbitrary real iid seed density and any local mark event. -/
namespace Bootstrap.RealCover
open ProductPolynomial Bernoulli Cover Cover.Periodic LocalIndependence Multiscale FineInversion
private theorem mul_left_comm (a b c : Rat) : a*(b*c)=b*(a*c) := by
  rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]


theorem one_scale_at_side {d n t R L k : Nat} (hd : 2≤d) (hl : 8≤L)
    (hn : 8*L<n) (time : t^2≤L) (radius : R^2≤L)
    (loc : Fin k→Site d n) (marks : Bits k→List (Site d n))
    (locality : ∀ y, DependsOn (fun s=>y∈marks s) (fun i=>Window R y (loc i)))
    (p : UnitReal) (q : Rat) (hq : 0≤q) (scale : q*((L^(16*d):Nat):Rat)≤1)
    (marg : ∀ y, AtMost (probability p k (fun s=>y∈marks s)) q) :
    let v := (2*L+2*t+1)^d
    ∃ keep : Bits k→List (Rect d),
      (∀ s, ∀ D ∈ keep s, Short L D) ∧
      (∀ s A, A∈keep s → ∀ C, C∈keep s → A≠C → ¬Mergeable n (2*t) A C) ∧
      (∀ s, ∀ x∈marks s, InFamily (Contains (n:=n) (by omega)) (keep s) x ∨ Rare t R L (marks s) x) ∧
      (∀ x, DependsOn (fun s=>Rare t R L (marks s) x) (fun i=>Window (3*L+R) x (loc i))) ∧
      (∀ x, AtMost (probability p k (fun s=>Rare t R L (marks s) x)) (1/((4^(root L+1):Nat):Rat))) ∧
      (∀ x, AtMost (probability p k (fun s=>Hits (n:=n) (by omega) t x (keep s))) ((v:Rat)*q)) ∧
      (((v:Rat)*q)^2≤q) := by
  intro v
  let c := L^(8*d)
  have cp : 2≤c := Nat.le_trans (by omega : 2≤L) (Nat.le_self_pow (by omega : 8*d≠0) L)
  have cpos : (0:Rat)<c := by exact_mod_cast (show 0<c by omega)
  have scale' : q*((c:Rat)*(c:Rat))≤1 := by
    rw [←Rat.natCast_mul]; apply Rat.le_trans _ scale
    apply Rat.mul_le_mul_of_nonneg_left _ hq
    exact_mod_cast (by dsimp only [c]; rw [←Nat.pow_add,show 8*d+8*d=16*d by omega]; exact Nat.le_refl _ : c*c≤L^(16*d))
  have tl : 2*t≤L := by
    by_cases ht : 2≤t
    · exact Nat.le_trans (Nat.mul_le_mul_right t ht) (by simpa only [Nat.pow_two] using time)
    · omega
  have vol : v≤c := by
    have r := Nat.mul_le_mul_left L (by omega : 4≤L)
    have l : 2*L+2*t+1≤L^2 := by rw [Nat.pow_two]; omega
    exact Nat.le_trans (Nat.pow_le_pow_left l d) (by rw [←Nat.pow_mul]; apply Nat.pow_le_pow_right (by omega); omega)
  let good s := torus_merge_cover (n:=n) (by omega : 0<n) t L (by omega) (marks s)
  let keep s := Classical.choose (good s)
  let drop s := Classical.choose (Classical.choose_spec (good s))
  have cov s := Classical.choose_spec (Classical.choose_spec (good s))
  refine ⟨keep,fun s D inD=>((cov s).retained D inD).2,fun s=>(cov s).separated,?_,
    rare_is_local loc marks locality,?_,?_,?_⟩
  · intro s x hx
    rcases (cov s).covered x hx with kept | ⟨D,mem,inside⟩
    · exact Or.inl kept
    · exact Or.inr (discarded_is_rare hn tl (by omega) _ (cov s) _ mem _ inside)
  · induction p using Quotient.inductionOn with
    | _ p =>
      let e := 1/((c:Rat)*(c:Rat))
      have ep : 0<e := (Rat.lt_div_iff (Rat.mul_pos cpos cpos)).2 (by simp only [Rat.zero_mul]; decide)
      obtain ⟨D,test⟩ := uniform_event_cut p k q e ep
      intro x
      apply atMost_of_eventually (p:=eventName p k _) D
      intro i hi
      obtain ⟨a,b,mass,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
      have site y := test i hi _ (marg y)
      have site' (y : Site d n) : weight a b k (fun s=>y∈marks s)≤(a+b)^k/c := by
        apply (Nat.le_div_iff_mul_le (by omega : 0<c)).2
        have bnd := site y
        rw [←eq] at bnd
        have val := Rat.mul_le_mul_of_nonneg_right bnd (Rat.le_of_lt cpos)
        have ec := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt (Rat.mul_pos cpos cpos))
        change e*((c:Rat)*(c:Rat))=1 at ec
        have step : (q+e)*(c:Rat)≤1 := by
          apply Rat.le_of_mul_le_mul_right (c:=(c:Rat)) _ cpos
          rw [Rat.mul_assoc,Rat.add_mul,ec,Rat.one_mul]
          have cr : (2:Rat)≤c := by exact_mod_cast cp
          exact Rat.le_trans (Rat.add_le_add_right.mpr scale') (by rw [show (1:Rat)+1=2 by decide +kernel]; exact cr)
        have sc := (RealDensity.scaled_eval_iff a b k c 1 mass _).1
          (Rat.le_trans (by rwa [Rat.mul_comm] : (c:Rat)*eval _ k _≤(q+e)*(c:Rat)) step)
        simpa only [Nat.mul_comm c,Nat.one_mul] using sc
      obtain ⟨_,_,_,_,_,rare,_⟩ := Cover.Periodic.one_scale_at_side hd hl hn time radius loc marks locality
        (Nat.pow_pos mass) site' (Nat.div_mul_le_self _ c)
      rw [eventName_val,←eq]
      apply cut_scaled (j:=1) (Nat.pow_pos (by decide : 0<4))
      apply (RealDensity.scaled_eval_iff a b k _ 1 mass _).2
      simpa only [Nat.one_mul,Nat.mul_comm (weight ..)] using rare x
  · induction p using Quotient.inductionOn with
    | _ p =>
      intro x ε ep
      have vp : 0<v := Nat.pow_pos (by omega)
      have vr : (0:Rat)<v := by exact_mod_cast vp
      have tiny : 0<ε/(v:Rat) := (Rat.lt_div_iff vr).2 (by simpa only [Rat.zero_mul] using ep)
      obtain ⟨D,test⟩ := uniform_event_cut p k q _ tiny
      refine ⟨D,fun i hi=>?_⟩
      change (eventName p k _).val i≤_
      rw [eventName_val]
      obtain ⟨a,b,mass,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
      let W (y : Site d n) := weight a b k (fun s=>y∈marks s)
      obtain ⟨y,_,high⟩ := Box.exists_max_on (C:=fun _=>True) W ⟨x,trivial⟩ ((a+b)^k)
        (fun z _=>weight_le_total ..)
      have hit' := hit_weight_le (a:=a) (b:=b) (M:=(a+b)^k) (N:=W y) hn marks keep drop cov
        (fun z=>by rw [Nat.mul_comm ((a+b)^k)]; exact Nat.mul_le_mul_right _ (high z trivial)) x
      have wlim : weight a b k (fun s => Hits (n:=n) (by omega) t x (keep s))≤v*W y := by
        apply Nat.le_of_mul_le_mul_right (c:=(a+b)^k) _ (Nat.pow_pos mass)
        exact Nat.le_trans hit' (Nat.le_of_eq (by dsimp [v]; ac_rfl))
      have ev := eval_mul_le mass wlim
      rw [eq] at ev
      have mt := Rat.mul_le_mul_of_nonneg_left (test i hi _ (marg y)) (Rat.le_of_lt vr)
      have ca := Rat.div_mul_cancel (a:=ε) (Rat.ne_of_gt vr)
      change _≤(v:Rat)*q+ε
      apply Rat.le_trans ev
      rw [Rat.mul_add,Rat.mul_comm (v:Rat) (ε/(v:Rat)),ca] at mt
      exact mt
  · have vc : (v:Rat)*(v:Rat)≤(c:Rat)*(c:Rat) := by exact_mod_cast Nat.mul_le_mul vol vol
    have vv := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left vc hq) scale'
    have pp := Rat.mul_le_mul_of_nonneg_right vv hq
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    rw [Rat.one_mul] at pp
    apply Rat.le_trans _ pp
    simp only [Rat.mul_comm,mul_left_comm]; exact Rat.le_refl

end Bootstrap.RealCover
