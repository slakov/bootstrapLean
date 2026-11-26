import Bootstrap.EndpointFilling

/-! The Poisson and filling endpoint limits for arbitrary, dimension-dependent
real Bernoulli densities represented in the Cauchy completion. -/
namespace Bootstrap.EndpointFilling
open CornerEdges ProductPolynomial Poisson Bernoulli

private def finiteMax (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 => max (f (i+1)) (finiteMax f i)

private theorem below_max (f : Nat → Nat) {i j : Nat} (h : i≤j) : f i≤finiteMax f j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i; exact Nat.le_max_left .. 
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right ..)

/-- Two-index convergence has a diagonal choice of inner cutoffs that
works for all outer accuracies at once. -/
private theorem diagonalize (P : Nat → Nat → Rat → Prop) (down : ∀ d i e f, e≤f → P d i e → P d i f)
    (limit : ∀e : Rat, 0<e → ∃D,∀ d, D≤d → ∃I,∀ i,I≤i → P d i e) :
    ∃ I : Nat → Nat, ∀e : Rat, 0<e → ∃D,∀d,D≤d → ∀i,I d≤i → P d i e := by
  classical
  let r (j : Nat) : Rat := 1/((j+1:Nat):Rat)
  have rp (j : Nat) : 0<r j := by
    apply (Rat.lt_div_iff (by exact_mod_cast (Nat.zero_lt_succ j))).mpr
    simp; decide
  let outer := fun j => Classical.choose (limit _ (rp j))
  have feasible (j d : Nat) : ∃I, outer j≤d → ∀i,I≤i → P d i (r j) := by
    by_cases h : outer j≤d
    · obtain ⟨I,good⟩ := Classical.choose_spec (limit _ (rp j)) d h
      exact ⟨I,fun _ => good⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  let inner := fun j d => Classical.choose (feasible j d)
  refine ⟨fun d => finiteMax (fun j => inner j d) d,?_⟩
  intro e he
  obtain ⟨C,pC,cap⟩ := reciprocal e he
  refine ⟨max C (outer C),?_⟩
  intro d hd i hi
  have small : r C≤e := by
    have pos : (0:Rat)<((C+1:Nat):Rat) := by exact_mod_cast (Nat.zero_lt_succ C)
    apply Rat.le_of_mul_le_mul_right (c:=((C+1:Nat):Rat)) _ pos
    dsimp only [r]
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.natCast_add,Rat.natCast_ofNat]
    grind
  exact down d i _ _ small (Classical.choose_spec (feasible C d) (by omega) i
    (Nat.le_trans (below_max (fun j => inner j d) (by omega : C≤d)) hi))

private theorem worst_choice (I : Nat → Nat) (P : Nat → Nat → Prop)
    (all : ∀ f : Nat → Nat, (∀d, I d≤f d) → ∃D, ∀d,D≤d → P d (f d)) :
    ∃D,∀d,D≤d → ∀i,I d≤i → P d i := by
  classical
  let bad d := ∃i,I d≤i ∧ ¬P d i
  let f d := if ex : bad d then Classical.choose ex else I d
  have valid d : I d≤f d := by
    dsimp only [f]; split
    next h => exact (Classical.choose_spec h).1
    next => exact Nat.le_refl _
  obtain ⟨D,h⟩ := all f valid
  refine ⟨D,?_⟩
  intro d hd i hi
  by_cases ex : bad d
  · have failed : ¬P d (f d) := by simpa only [f,dif_pos ex] using (Classical.choose_spec ex).2
    exact (failed (h d hd)).elim
  · exact Classical.byContradiction (fun no => ex ⟨i,hi,no⟩)

theorem expected_rat (a b N n : Nat) (mass : 0<a+b) :
    (N:Rat)*((b^n:Nat):Rat)/(((a+b)^n:Nat):Rat)=(N:Rat)*(1-density a b)^n := by
  let W := ((a+b:Nat):Rat)
  have wpos : 0<W := by dsimp [W]; exact_mod_cast mass
  have p : density a b*W=(a:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wpos)
  have w : W=(a:Rat)+(b:Rat) := Rat.natCast_add ..
  have h : (1-density a b)*W=(b:Rat) := by grind
  have pow (i : Nat) : (1-density a b)^i*W^i=(b:Rat)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ]
      calc
        _ = ((1-density a b)^i*W^i)*((1-density a b)*W) := by grind
        _ = _ := by rw [ih,h]
  have nz : (((a+b)^n:Nat):Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.pow_pos (n:=n) mass))
  have cleared := Rat.div_mul_cancel (a:=(N:Rat)*((b^n:Nat):Rat)) nz
  have multiplied : (N:Rat)*((b^n:Nat):Rat)/(((a+b)^n:Nat):Rat)*(((a+b)^n:Nat):Rat)=
      (N:Rat)*(1-density a b)^n*(((a+b)^n:Nat):Rat) := by
    rw [cleared,Rat.natCast_pow,Rat.natCast_pow,Rat.mul_assoc]
    exact congrArg ((N:Rat)*·) (pow n).symm
  have pos : 0<(((a+b)^n:Nat):Rat) := by exact_mod_cast (Nat.pow_pos (n:=n) mass)
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [multiplied]; exact Rat.le_refl) pos) (Rat.le_of_mul_le_mul_right (by rw [multiplied]; exact Rat.le_refl) pos)

/-- For each real seed density, the expected count is approximated along
its rational Cauchy name. The quantifiers first take the finite-dimensional
probability and then the limit in dimension. -/
def RealMeanConverges (n : Nat → Nat) (p : Nat → Name) (μ : Mean) : Prop :=
  ∀e : Rat, 0<e → ∃D,∀d,D≤d → ∃I,∀i,I≤i → Close e
    ((edgeTotal d:Rat)*(1-(p d).val i)^(n d)) (μ.val d)

/-- Proposition 3.7 for arbitrary real parameter sequences. The same
outer cutoff and inner cutoff control every count event. -/
theorem real_endpoint (n : Nat → Nat) (p : Nat → Name) (hn : ∀d,2≤n d)
    (μ : Mean) (positive : PositiveMean μ) (conv : RealMeanConverges n p μ)
    (side : (∃D,∀d,D≤d → n d=d+1) ∨ ∃ α : Name, InteriorAspect n α) :
    ∀e : Rat, 0<e → ∃D,∀d,D≤d → ∃I,∀i,I≤i →
      (∀E : Nat → Prop, Close e
        ((eventName (p d) (sites (n d) (d+1)).length (fun bits => E (emptyCount (hn d) bits))).val i)
        ((lawName μ E).val d)) ∧
      Close e ((eventName (p d) (sites (n d) (d+1)).length (fillEvent boxAdj)).val i)
        ((1-μ.val d/(eulerSize μ d:Rat))^(eulerSize μ d)) := by
  classical
  let mean d i := (edgeTotal d:Rat)*(1-(p d).val i)^(n d)
  have weak (d i : Nat) (e f : Rat) (le : e≤f) (h : Close e (mean d i) (μ.val d)) :
      Close f (mean d i) (μ.val d) := by obtain ⟨a,b⟩ := h; constructor <;> grind
  obtain ⟨I,diagonal⟩ := diagonalize (fun d i e => Close e (mean d i) (μ.val d)) weak conv
  intro e he
  let P d i := (∀E : Nat → Prop, Close e
        ((eventName (p d) (sites (n d) (d+1)).length (fun bits => E (emptyCount (hn d) bits))).val i)
        ((lawName μ E).val d)) ∧
      Close e ((eventName (p d) (sites (n d) (d+1)).length (fillEvent boxAdj)).val i)
        ((1-μ.val d/(eulerSize μ d:Rat))^(eulerSize μ d))
  have all (f : Nat → Nat) (good : ∀d,I d≤f d) : ∃D,∀d,D≤d → P d (f d) := by
    have weights d := weights_of_rat ((p d).unit (f d)).1 ((p d).unit (f d)).2
    let a d := Classical.choose (weights d)
    let b d := Classical.choose (Classical.choose_spec (weights d))
    have facts d : 0<a d+b d ∧ density (a d) (b d)=(p d).val (f d) :=
      Classical.choose_spec (Classical.choose_spec (weights d))
    have converges : MeanConverges n a b μ := by
      intro eps pos
      obtain ⟨D,h⟩ := diagonal eps pos
      refine ⟨D,fun d hd => ?_⟩
      rw [expected_rat _ _ _ _ (facts d).1,(facts d).2]
      exact h d hd _ (good d)
    obtain ⟨D,large⟩ := printed_endpoint n a b hn (fun d => (facts d).1) μ positive converges side e he
    refine ⟨D,fun d hd => ?_⟩
    simpa only [P,eventName_val,←(facts d).2] using large d hd
  obtain ⟨D,h⟩ := worst_choice I P all
  exact ⟨D,fun d hd => ⟨I d,h d hd⟩⟩

end Bootstrap.EndpointFilling
