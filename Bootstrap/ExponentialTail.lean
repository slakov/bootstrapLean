import Bootstrap.FineCrossing
import Bootstrap.Poisson

/-! Comparison between the dyadic failure bound and the Euler
exponential in Corollary 4.2. -/
namespace Bootstrap.FineCrossing
open ProductPolynomial RealCritical Poisson Bernoulli

private def meanNat (d : Nat) : Mean where
  val _ := d
  bound := d
  range _ := ⟨Rat.natCast_nonneg,Rat.le_refl⟩
  cauchy := by intro e he; exact ⟨0,fun _ _ _ _ => by unfold Close; constructor <;> grind only⟩

/-- The Euler limit for exp(−d), namely the zero mass at Poisson mean d. -/
noncomputable def expNeg (d : Nat) := law (meanNat d) (fun j => j=0)

private theorem add_pow (x : Rat) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => simp [Rat.mul_one]
  | succ n ih => rw [Nat.add_succ,Rat.pow_succ,Rat.pow_succ x n,ih]; grind only

private theorem mul_pow (x : Rat) (m n : Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,add_pow,ih,Rat.pow_succ]

private theorem power_order {x y : Rat} (nn : 0≤x) (le : x≤y) (n : Nat) : x^n≤y^n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih nn)
      (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg (Rat.le_trans nn le)))

private theorem linear_power {x : Rat} (xp : 0≤x) (small : x≤1) (m : Nat) :
    1-(m:Rat)*x≤(1-x)^m := by
  induction m with
  | zero => simp; grind
  | succ m ih =>
    rw [Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    have h:=Rat.mul_le_mul_of_nonneg_right ih (show 0≤1-x by grind only)
    have pos:=Rat.mul_nonneg (Rat.natCast_nonneg (a:=m)) (Rat.mul_nonneg xp xp)
    grind only

private theorem quarter_power (d : Nat) : ((1:Rat)/4)^d=1/((4^d:Nat):Rat) := by
  have unit : ((1:Rat)/4)^d*((4^d:Nat):Rat)=1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Rat.pow_succ,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat]
      have eq := Rat.div_mul_cancel (a:=(1:Rat)) (b:=4) (by decide)
      grind only
  have pp : (0:Rat)<((4^d:Nat):Rat) := by exact_mod_cast (Nat.pow_pos (by decide : 0<4) : 0<4^d)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=((4^d:Nat):Rat)) _ pp <;>
    rw [unit,Rat.div_mul_cancel (Rat.ne_of_gt pp)] <;> exact Rat.le_refl

/-- The familiar inequality 4^(−d) ≤ exp(−d), with exp given by its
Euler representative. -/
theorem fourth_le_exponential (d : Nat) :
    let x:=1/((4^d:Nat):Rat)
    ∃ hx : Unit x, Le (ofRat x hx) (expNeg d) := by
  let M := fun i : Nat => 2^(i+1)
  let trial := fun i : Nat => 1/((M i:Nat):Rat)
  have pos (i : Nat) : (0:Rat)<((M i:Nat):Rat) := by exact_mod_cast Nat.two_pow_pos (i+1)
  have reciprocal (i : Nat) : trial i*((M i:Nat):Rat)=1 := Rat.div_mul_cancel (Rat.ne_of_gt (pos i))
  have unit (i : Nat) : Unit (trial i) := by
    have one : (1:Rat)≤((M i:Nat):Rat) := by exact_mod_cast Nat.two_pow_pos (i+1)
    refine ⟨Rat.le_of_lt ((Rat.lt_div_iff (pos i)).2 (by grind)),?_⟩
    apply Rat.le_of_mul_le_mul_right (c:=((M i:Nat):Rat)) _ (pos i)
    rw [reciprocal,Rat.one_mul]; exact one
  have exactMean (i : Nat) : ((M i*d:Nat):Rat)*trial i=(d:Rat) := by
    rw [Rat.natCast_mul]
    calc _ = (trial i*((M i:Nat):Rat))*(d:Rat) := by grind only
         _ = _ := by rw [reciprocal,Rat.one_mul]
  have convergence := binomial_to_poisson (meanNat d) (fun i => M i*d) trial unit (by
    intro e he
    let eps:=e/((d:Rat)+1)
    have dp : 0<(d:Rat)+1 := by have:=Rat.natCast_nonneg (a:=d); grind only
    have ep : 0<eps := (Rat.lt_div_iff dp).2 (by grind only)
    have eq : eps*((d:Rat)+1)=e := Rat.div_mul_cancel (Rat.ne_of_gt dp)
    obtain ⟨D,hD⟩ := inv_tends_zero eps ep
    refine ⟨D,fun i hi => ?_⟩
    rw [exactMean]
    have small : trial i≤eps := hD (i+1) (by omega)
    have z:=Rat.mul_le_mul_of_nonneg_left small (Rat.natCast_nonneg (a:=d))
    grind -zetaDelta only) (by
    intro e he; refine ⟨0,fun i _ => ?_⟩
    rw [exactMean]; change Close e (d:Rat) d; constructor <;> grind only)
  let x:=1/((4^d:Nat):Rat)
  have hx : Unit x := by
    rw [show x=((1:Rat)/4)^d from (quarter_power d).symm]
    refine ⟨Rat.pow_nonneg (by decide +kernel),?_⟩
    have z:=power_order (x:=((1:Rat)/4)) (y:=1) (by decide +kernel) (by decide +kernel) d
    have one (k : Nat) : (1:Rat)^k=1 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    simpa only [one] using z
  refine ⟨hx,?_⟩
  intro e he
  obtain ⟨D,hD⟩ := convergence e he
  refine ⟨D,fun i hi => ?_⟩
  have c := (hD i hi (fun j => j=0)).1
  rw [prob_zero] at c
  let m := 2^i
  have size : M i=m*2 := Nat.pow_succ ..
  have mp : ((M i:Nat):Rat)=(m:Rat)*2 := by exact_mod_cast size
  have h := reciprocal i
  rw [mp] at h
  have middle := linear_power (unit i).1 (unit i).2 m
  have mid {a b f : Rat} (ha : a*(b*2)=1) (hb : 1-b*a≤f) : (1:Rat)/2≤f := by
    have hh := Rat.div_mul_cancel (a:=(1:Rat)) (b:=2) (by decide)
    grind only
  have half := mid h middle
  have q := power_order (x:=(1:Rat)/2) (by decide +kernel) half 2
  have fourth : (1:Rat)/4≤(1-trial i)^(M i) := by
    rw [size,mul_pow]; exact (show ((1:Rat)/2)^2=(1:Rat)/4 by decide +kernel) ▸ q
  have rate := power_order (by decide +kernel : (0:Rat)≤1/4) fourth d
  rw [quarter_power,←mul_pow] at rate
  change x≤(lawName (meanNat d) (fun j => j=0)).val i+e
  exact Rat.le_trans rate c

/-- The literal exp(−d) failure estimate in the paper for the two graphs
at the tower of their prescribed leading height. -/
theorem leading_fills_exponential (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃D, ∀d, D≤d → ∃h, IsLeadingHeight p d h ∧ ∀g : GridKind,
      Le (probability p _ (fun s => ¬fillEvent (g.adj d (tower h)) s)) (expNeg d) := by
  obtain ⟨D,test⟩ := leading_fills p pos small
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨h,cut,g⟩ := test d hd
  obtain ⟨unit,le⟩ := fourth_le_exponential d
  refine ⟨h,cut,fun k => le_trans ?_ le⟩
  let x := probability p _ (fun s => ¬fillEvent (k.adj d (tower h)) s)
  have b : AtMost x (1/((4^d:Nat):Rat)) := g k
  change Le x (ofRat _ unit)
  have bridge (v : UnitReal) (bv : AtMost v (1/((4^d:Nat):Rat))) : Le v (ofRat _ unit) := by
    induction v using Quotient.inductionOn with | _ y => exact bv
  exact bridge x b

end Bootstrap.FineCrossing
