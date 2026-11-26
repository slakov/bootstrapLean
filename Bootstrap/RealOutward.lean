import Bootstrap.UniformEvents
import Bootstrap.OutwardProbability

/-! Lemma 2.1 for arbitrary real product density. A Cauchy sequence of
outward-witness maxima satisfies the cleared Euler recurrence pointwise. -/
namespace Bootstrap.RealOutward
open ProductPolynomial Bernoulli OutwardProbability RealCritical Witness Backward
private theorem mul_left_comm (a b c : Rat) : a*(b*c)=b*(a*c) := by
  rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]


def leafEvent (m r : Nat) (s : Bits (m+1)) := s 0=false ∧ r≤ones m (fun j=>s j.succ)

private theorem leaf_weight (a b m r : Nat) :
    weight a b _ (leafEvent m r)=b*binomialTailWeight a b m r := by
  change b*weight a b m (fun s=>leafEvent m r (prepend false s))+
    a*weight a b m (fun s=>leafEvent m r (prepend true s))=_
  simp [leafEvent,binomialTailWeight]

private theorem product_power (a b : Rat) (k : Nat) : (a*b)^k=a^k*b^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,Rat.pow_succ a,Rat.pow_succ b,ih]; grind only

private theorem clear_recurrence (T X Y A B s u : Nat) (tp : 0<T) (x y : Rat)
    (hx : (T:Rat)*x=(X:Rat)) (hy : (T:Rat)*y=(Y:Rat))
    (step : X^s*(T*A)^u≤T^s*(Y*B)^u) : x^s*(A:Rat)^u≤(y*B)^u := by
  have raw : (X:Rat)^s*((T:Rat)*A)^u≤(T:Rat)^s*((Y:Rat)*B)^u := by exact_mod_cast step
  rw [←hx,←hy,Rat.mul_assoc (T:Rat) y,product_power (T:Rat) x,product_power (T:Rat) (A:Rat),
    product_power (T:Rat) (y*B)] at raw
  have pos : 0<(T:Rat) := by exact_mod_cast tp
  apply Rat.le_of_mul_le_mul_left (c:=(T:Rat)^s*(T:Rat)^u) _
    (Rat.mul_pos (Rat.pow_pos pos) (Rat.pow_pos pos))
  simpa only [Rat.mul_assoc,Rat.mul_comm,mul_left_comm] using raw

private theorem volume {n : Nat} (hn : 3≤n) (d : Nat) : 2*d+1≤n^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have z := Nat.mul_le_mul ih hn
    rw [Nat.pow_succ]; omega

set_option maxHeartbeats 600000 in
/-- A single bounded real envelope dominates all levels of marks. At each
rational approximation its initial value is bounded by the healthy-root
binomial event and its subsequent values satisfy the finite Euler bound.
The powers and positive coefficients clear the fractional exponent in (2.1). -/
theorem witness_recurrence {d n : Nat} (hn : 3≤n) (h g H : Nat) (hu : 2*h<g) (hH : H≤2*d)
    (F : Site d n→Prop) (forced : ∀z, ¬F z → countOn F (neighbours z)≤H) (p : UnitReal) :
    ∃ q : Name, Quotient.mk _ q=p ∧ ∃ w : Nat→Name,
      (∀ j, (w 0).val j≤eval (q.val j) (2*d-H+1) (leafEvent (2*d-H) (d-h*g-2*h-H))) ∧
      (∀ i j, ((w (i+1)).val j)^(2*(i+2))*(((g-2*h)*(2*d)^(2*d):Nat):Rat)^(g-2*h)≤
        (((w i).val j)*(((2*d)*(2*d+1)^(2*d):Nat):Rat))^(g-2*h)) ∧
      ∀ i, i≤h → ∀ x : Site d n,
        Le (probability p _ (fun s=>marks neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) d h g i x))
          (Quotient.mk _ (w i)) := by
  induction p using Quotient.inductionOn with
  | _ p =>
    let N := (sites n d).length
    let fam (l : Nat) (z : Site d n × Site d n) (s : Bits N) :=
      outward neighbours (fun y=>seedsOn (sites n d) s y ∨ F y) (distance z.1) d h g (2*h) l z.2
    have coeff j := weights_of_rat (p.unit j).1 (p.unit j).2
    let a j := Classical.choose (coeff j)
    let b j := Classical.choose (Classical.choose_spec (coeff j))
    have params j : 0<a j+b j ∧ (a j:Rat)/((a j+b j:Nat):Rat)=p.val j :=
      Classical.choose_spec (Classical.choose_spec (coeff j))
    let Z j := (a j+b j)^N
    have weighted l z j : (Z j:Rat)*eval (p.val j) N (fam l z)=
        (weight (a j) (b j) N (fam l z):Rat) := by
      rw [←(params j).2]; simpa only [Z,Rat.natCast_pow] using eval_eq_weight _ _ _ (params j).1 (fam l z)
    let zero : Site d n := fun _ => ⟨0,by omega⟩
    let W l j z := weight (a j) (b j) N (fam l z)
    have choose l j := Box.exists_max_on (C:=fun _=>True) (W l j) ⟨(zero,zero),trivial⟩ (Z j)
      (fun z _=>weight_le_total ..)
    let win l j := Classical.choose (choose l j)
    have maximum l j z : W l j z≤W l j (win l j) := (Classical.choose_spec (choose l j)).2 z trivial
    have high l j z : eval (p.val j) N (fam l z)≤eval (p.val j) N (fam l (win l j)) := by
      apply Rat.le_of_mul_le_mul_left (c:=(Z j:Rat)) _ (by exact_mod_cast Nat.pow_pos (n:=N) (params j).1)
      rw [weighted,weighted]; exact_mod_cast maximum l j z
    let w (l : Nat) : Name := {
      val j := eval (p.val j) N (fam l (win l j))
      unit j := eval_unit (p.unit j) _
      cauchy := by
        intro e he
        obtain ⟨D,cl⟩ := events_cauchy p N e he
        refine ⟨D,fun i j hi hj=>?_⟩
        have ci := (cl i j hi hj (fam l (win l i))).1
        have cj := (cl i j hi hj (fam l (win l j))).2
        exact ⟨Rat.le_trans ci (Rat.add_le_add_right.mpr (high l j (win l i))),
          Rat.le_trans cj (Rat.add_le_add_right.mpr (high l i (win l j)))⟩
    }
    refine ⟨p,rfl,w,?_,?_,?_⟩
    · intro j
      let m := 2*d-H+1
      let r := d-h*g-2*h-H
      let z := win 0 j
      have room : m≤n^d := by have := volume hn d; dsimp [m]; omega
      have raw := outward_leaf_bound hn (a j) (b j) h g H hH F forced z.1 z.2
      let extra := (a j+b j)^(n^d-m)
      have eq : Z j=(a j+b j)^m*extra := by
        dsimp only [Z,N,extra]; rw [sites_length,←Nat.pow_add,show m+(n^d-m)=n^d by omega]
      let base := leafEvent (2*d-H) r
      have ew := eval_eq_weight (a j) (b j) m (params j).1 base
      rw [(params j).2,←Rat.natCast_pow,leaf_weight] at ew
      change eval (p.val j) N (fam 0 z)≤eval (p.val j) m base
      apply Rat.le_of_mul_le_mul_left (c:=(Z j:Rat)) _ (by exact_mod_cast Nat.pow_pos (n:=N) (params j).1)
      rw [weighted,eq,Rat.natCast_mul,Rat.mul_comm _ (extra:Rat),Rat.mul_assoc,ew,Rat.mul_comm (extra:Rat)]
      exact_mod_cast raw
    · intro i j
      let z := win (i+1) j
      let y := win i j
      have raw := outward_step_euler hn (a j) (b j) h g i (W i j y) (params j).1 hu F z.1 z.2
        (fun v _ _=>maximum i j (z.1,v))
      have eq : Z j=(a j+b j)^(n^d) := by simp [Z,N,sites_length]
      exact clear_recurrence (Z j) (W (i+1) j z) (W i j y) _ _ _ _ (Nat.pow_pos (params j).1)
        _ _ (weighted _ z j) (weighted _ y j) (by
          change (W (i+1) j z)^_ * ((g-2*h)*(a j+b j)^(n^d)*(2*d)^(2*d))^_ ≤
            ((a j+b j)^(n^d))^_ * ((2*d*W i j y)*(2*d+1)^(2*d))^_ at raw
          rw [←eq] at raw
          rw [Nat.mul_comm (g-2*h) (Z j),Nat.mul_assoc (Z j),
            Nat.mul_comm (2*d) (W i j y),Nat.mul_assoc (W i j y)] at raw
          exact raw)
    · intro i hi x
      apply le_eventually (p:=eventName p N _) 0
      intro j _
      rw [eventName_val]
      apply Rat.le_trans _ (high i j (x,x))
      rw [←(params j).2]
      apply Rat.le_trans (eval_mul_le (C:=1) (params j).1 (by
        simpa only [Nat.one_mul] using (weight_mono (a:=a j) (b:=b j)
          (fun s hmark=>torus_outward hn x _ i hi hmark))))
      rw [show ((1:Nat):Rat)=1 by rfl,Rat.one_mul]; exact Rat.le_refl

end Bootstrap.RealOutward
