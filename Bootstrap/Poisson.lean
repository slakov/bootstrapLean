import Bootstrap.ProductPolynomial
import Bootstrap.Binomial

/-! A uniform Poisson approximation for count events by comparing two
binomial experiments after splitting trials into a common finer grid. -/
namespace Bootstrap.Poisson
open ProductPolynomial Bernoulli

def step (p : Rat) (f : Nat → Rat) (x : Nat) := blend p (f x) (f (x+1))

def walk (p : Rat) : Nat → (Nat → Rat) → Nat → Rat
  | 0,f => f
  | n+1,f => step p (walk p n f)

private theorem walk_unit {p : Rat} (hp : Unit p) (f : Nat → Rat) (hf : ∀x, Unit (f x)) (n x : Nat) :
    Unit (walk p n f x) := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact blend_unit hp (ih x) (ih (x+1))

private theorem step_close {p e : Rat} (hp : Unit p) (f g : Nat → Rat)
    (h : ∀x, Close e (f x) (g x)) (x : Nat) : Close e (step p f x) (step p g x) := by
  have q : 0≤1-p := by have := hp.2; grind
  obtain ⟨a,b⟩ := h x
  obtain ⟨c,d⟩ := h (x+1)
  have ha := Rat.mul_le_mul_of_nonneg_left a q
  have hb := Rat.mul_le_mul_of_nonneg_left b q
  have hc := Rat.mul_le_mul_of_nonneg_left c hp.1
  have hd := Rat.mul_le_mul_of_nonneg_left d hp.1
  unfold Close step blend
  constructor <;> grind

private theorem param_step {p q e : Rat} (ep : 0≤e) (dist : Close e p q)
    (f : Nat → Rat) (hf : ∀x, Unit (f x)) (x : Nat) : Close e (step p f x) (step q f x) := by
  obtain ⟨a,b⟩ := dist
  obtain ⟨c,d⟩ := hf x
  obtain ⟨c',d'⟩ := hf (x+1)
  have delta : f (x+1)-f x ≤ 1 := by grind
  have neg : f x-f (x+1) ≤ 1 := by grind
  have bounds {p q : Rat} (a : p≤q+e) (b : q≤p+e) : step p f x ≤ step q f x + e := by
    by_cases ord : f x ≤ f (x+1)
    · have plus : 0 ≤ f (x+1)-f x := by grind
      have A := Rat.mul_le_mul_of_nonneg_right a plus
      have B := Rat.mul_le_mul_of_nonneg_left delta ep
      dsimp only [step,blend]; grind
    · have plus : 0 ≤ f x-f (x+1) := by grind
      have A := Rat.mul_le_mul_of_nonneg_right b plus
      have B := Rat.mul_le_mul_of_nonneg_left neg ep
      dsimp only [step,blend]; grind
  exact ⟨bounds a b,bounds b a⟩

private theorem close_triangle {a b e f g : Rat} (h : Close a e f) (k : Close b f g) :
    Close (a+b) e g := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := k
  constructor <;> grind

private theorem parameter {p q e : Rat} (hp : Unit p) (hq : Unit q) (dist : Close e p q)
    (f : Nat → Rat) (hf : ∀x, Unit (f x)) (n x : Nat) :
    Close ((n:Rat)*e) (walk p n f x) (walk q n f x) := by
  induction n generalizing x with
  | zero => dsimp [walk,Close]; grind
  | succ n ih =>
    have ep : 0≤e := by obtain ⟨a,b⟩ := dist; grind
    have a := step_close hp _ _ ih x
    have b := param_step ep dist _ (walk_unit hq f hf n) x
    simpa only [walk,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul] using close_triangle a b

private theorem drift {p : Rat} (hp : Unit p) (f : Nat → Rat) (hf : ∀x, Unit (f x)) (n x : Nat) :
    Close ((n:Rat)*p) (walk p n f x) (f x) := by
  have zero (n x : Nat) : walk 0 n f x=f x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp [walk,step,blend,ih]; grind
  have h := parameter hp (show Unit 0 by constructor <;> decide)
    (show Close p p 0 by have := hp.1; constructor <;> grind) f hf n x
  rwa [zero] at h

private theorem expansion {q : Rat} (hq : Unit q) (f : Nat → Rat) (hf : ∀x, Unit (f x)) (i x : Nat) :
    Close ((i:Rat)*i*(q*q)) (walk q i f x) (step ((i:Rat)*q) f x) := by
  induction i generalizing x with
  | zero => dsimp [walk,step,blend,Close]; grind
  | succ i ih =>
    have ⟨a,b⟩ := ih x
    obtain ⟨x₁,x₂⟩ := drift hq f hf i x
    obtain ⟨y₁,y₂⟩ := drift hq f hf i (x+1)
    have A := Rat.mul_le_mul_of_nonneg_left x₁ hq.1
    have B := Rat.mul_le_mul_of_nonneg_left x₂ hq.1
    have C := Rat.mul_le_mul_of_nonneg_left y₁ hq.1
    have D := Rat.mul_le_mul_of_nonneg_left y₂ hq.1
    have Q := Rat.mul_nonneg hq.1 hq.1
    simp only [step,blend] at a b
    unfold Close
    simp only [walk,step,blend,Rat.natCast_add,Rat.natCast_ofNat]
    constructor <;> grind

private theorem walk_add (p : Rat) (i j : Nat) (f : Nat → Rat) :
    walk p (i+j) f=walk p i (walk p j f) := by
  induction i with
  | zero => simp [walk]
  | succ i ih => simp [Nat.succ_add,walk,ih]

private theorem refine_trials {p q : Rat} (hp : Unit p) (hq : Unit q) (L : Nat)
    (split : (L:Rat)*q=p) (f : Nat → Rat) (hf : ∀x, Unit (f x)) (N x : Nat) :
    Close ((N:Rat)*(p*p)) (walk p N f x) (walk q (N*L) f x) := by
  induction N generalizing x with
  | zero => simp only [Nat.zero_mul,walk,Close]; grind
  | succ N ih =>
    have h := step_close hp _ _ ih x
    have ⟨a,b⟩ := expansion hq (walk q (N*L) f) (walk_unit hq f hf _) L x
    have eq : (L:Rat)*L*(q*q)=p*p := by rw [←split]; grind
    rw [eq,split] at a b
    have h' := close_triangle h (show Close (p*p) _ (walk q L (walk q (N*L) f) x) from ⟨b,a⟩)
    simpa only [Nat.succ_mul,Nat.add_comm (N*L) L,walk_add,walk,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul] using h'

open Classical in
noncomputable def prob (n : Nat) (p : Rat) (E : Nat → Prop) :=
  eval p n (fun s => E (ones n s))

open Classical in
private theorem experiment (n : Nat) (p : Rat) (E : Nat → Prop) (x : Nat) :
    eval p n (fun s => E (x+ones n s)) = walk p n (fun v => if E v then 1 else 0) x := by
  induction n generalizing x with
  | zero => simp [eval,walk,ones]
  | succ n ih =>
    simp only [eval,walk,step,ones,prepend,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
    congr 1
    · exact ih x
    · simpa only [Nat.add_assoc] using ih (x+1)

private theorem fraction_unit {p : Rat} (hp : Unit p) {n : Nat} (hn : 0<n) :
    Unit (p/(n:Rat)) := by
  have pos : (0:Rat)<n := by exact_mod_cast hn
  have one : (1:Rat)≤n := by exact_mod_cast hn
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=(n:Rat)) _ pos
  · simpa only [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt pos)] using hp.1
  · simpa only [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt pos)] using Rat.le_trans hp.2 one

private theorem swap_close {e x y : Rat} (h : Close e x y) : Close e y x := ⟨h.2,h.1⟩

/-- The two binomial laws differ by at most the sum of their squared
trial-probability budgets and the absolute difference of their means.
The bound holds simultaneously for all subsets of the count space. -/
theorem binomial_close (N M : Nat) (p q e : Rat) (E : Nat → Prop) (hp : Unit p) (hq : Unit q)
    (mean : Close e ((N:Rat)*p) ((M:Rat)*q)) :
    Close ((N:Rat)*p*p+(M:Rat)*q*q+e) (prob N p E) (prob M q E) := by
  classical
  let f (x : Nat) : Rat := if E x then 1 else 0
  have hf (x : Nat) : Unit (f x) := by dsimp only [f]; split <;> constructor <;> decide
  have exp (k : Nat) (r : Rat) : prob k r E=walk r k f 0 := by simpa only [Nat.zero_add,prob,f] using experiment k r E 0
  rw [exp,exp]
  obtain ⟨left,right⟩ := mean
  have finish {A B z Z : Rat} (h : Close A z Z) (hle : A≤B) : Close B z Z := by
    obtain ⟨c,d⟩ := h
    constructor <;> grind
  by_cases nz : N=0
  · subst N
    simp only [walk,Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add] at *
    exact finish (swap_close (drift hq f hf M 0)) (by
      have h := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=M)) hq.1) hq.1; grind)
  by_cases mz : M=0
  · subst M
    simp only [walk,Rat.natCast_ofNat,Rat.zero_mul,Rat.zero_add,Rat.add_zero] at *
    exact finish (drift hp f hf N 0) (by
      have h := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N)) hp.1) hp.1; grind)
  have npos : (0:Rat)<N := by exact_mod_cast (Nat.zero_lt_of_ne_zero nz)
  have mpos : (0:Rat)<M := by exact_mod_cast (Nat.zero_lt_of_ne_zero mz)
  let r := p/(M:Rat)
  let s := q/(N:Rat)
  have rU : Unit r := fraction_unit hp (Nat.zero_lt_of_ne_zero mz)
  have sU : Unit s := fraction_unit hq (Nat.zero_lt_of_ne_zero nz)
  have er : (M:Rat)*r=p := by dsimp [r]; rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt mpos)
  have es : (N:Rat)*s=q := by dsimp [s]; rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt npos)
  have Tpos := Rat.mul_pos npos mpos
  let T := (N:Rat)*M
  have Tnz : T≠0 := Rat.ne_of_gt Tpos
  have budget := Rat.div_mul_cancel (a:=e) Tnz
  have pT : r*T=(N:Rat)*p := by dsimp only [T]; rw [←er]; grind
  have qT : s*T=(M:Rat)*q := by dsimp only [T]; rw [←es]; grind
  have cheap : Close (e/T) r s := by
    constructor <;> apply Rat.le_of_mul_le_mul_right (c:=T) _ Tpos <;>
      rw [Rat.add_mul,budget,pT,qT] <;> assumption
  have h₁ := refine_trials hp rU M er f hf N 0
  have h₂ := parameter rU sU cheap f hf (N*M) 0
  have h₃ := swap_close (refine_trials hq sU N es f hf M 0)
  rw [Nat.mul_comm M N] at h₃
  have all := close_triangle (close_triangle h₁ h₂) h₃
  apply finish all
  rw [Rat.natCast_mul]
  change (N:Rat)*(p*p)+T*(e/T)+(M:Rat)*(q*q) ≤ _
  have eq : T*(e/T)=e := by rw [Rat.mul_comm]; exact budget
  rw [eq]; grind

/-- A nonnegative real mean, represented by bounded rational approximations.
Every nonnegative finite mean admits such a bound. -/
structure Mean where
  val : Nat → Rat
  bound : Nat
  range : ∀ i, 0≤val i ∧ val i≤(bound:Rat)
  cauchy : ∀ e : Rat, 0<e → ∃ N, ∀ i j, N≤i → N≤j → Close e (val i) (val j)

def eulerSize (μ : Mean) (i : Nat) := μ.bound+2^i

def eulerP (μ : Mean) (i : Nat) := μ.val i / (eulerSize μ i : Rat)

private theorem size_pos (μ : Mean) (i : Nat) : (0:Rat)<eulerSize μ i := by
  have h := Nat.two_pow_pos i
  exact_mod_cast (show 0<eulerSize μ i by dsimp [eulerSize]; omega)

theorem euler_mean (μ : Mean) (i : Nat) : (eulerSize μ i:Rat)*eulerP μ i=μ.val i := by
  rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt (size_pos μ i))

theorem euler_unit (μ : Mean) (i : Nat) : Unit (eulerP μ i) := by
  have h := μ.range i
  have hm : (μ.bound:Rat)≤(eulerSize μ i:Rat) := by exact_mod_cast (Nat.le_add_right μ.bound (2^i))
  have pos := size_pos μ i
  constructor <;> apply Rat.le_of_mul_le_mul_left (c:=(eulerSize μ i:Rat)) _ pos
  · rw [euler_mean,Rat.mul_zero]; exact h.1
  · rw [euler_mean,Rat.mul_one]; exact Rat.le_trans h.2 hm

private theorem large_dyadic (B : Nat) (e : Rat) (he : 0<e) :
    ∃ D, ∀ i, D≤i → (B:Rat) ≤ ((2^i:Nat):Rat)*e := by
  have ed : (0:Rat)<(e.den:Rat) := by exact_mod_cast Nat.zero_lt_of_ne_zero e.den_nz
  have nn := Rat.num_nonneg.mpr (Rat.le_of_lt he)
  have en : 0<e.num := by
    have ne : e.num≠0 := fun h => Rat.ne_of_gt he (Rat.num_eq_zero.mp h)
    omega
  have split : (e.num:Rat)/(e.den:Rat)=e := by
    simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den e
  have exactE : e*(e.den:Rat)=(e.num:Rat) := (congrArg (fun z => z*(e.den:Rat)) split).symm.trans (Rat.div_mul_cancel (Rat.ne_of_gt ed))
  refine ⟨B*e.den,?_⟩
  intro i hi
  have z : B*e.den ≤ 2^i := Nat.le_trans hi (Nat.le_of_lt Nat.lt_two_pow_self)
  have z' : (B:Rat)*(e.den:Rat) ≤ ((2^i:Nat):Rat) := by exact_mod_cast z
  have lower : (1:Rat)≤(e.num:Rat) := by exact_mod_cast en
  have right := Rat.mul_le_mul_of_nonneg_left lower (Rat.natCast_nonneg (a:=2^i))
  apply Rat.le_of_mul_le_mul_right (c:=(e.den:Rat)) _ ed
  rw [Rat.mul_assoc,exactE]
  exact Rat.le_trans z' (by simpa only [Rat.mul_one] using right)

theorem euler_rare (μ : Mean) (e : Rat) (he : 0<e) :
    ∃ N, ∀ i, N≤i → (eulerSize μ i:Rat)*eulerP μ i*eulerP μ i≤e := by
  obtain ⟨D,large⟩ := large_dyadic (μ.bound*μ.bound) e he
  refine ⟨D,?_⟩
  intro i hi
  have z := large i hi
  have hm : ((2^i:Nat):Rat)≤(eulerSize μ i:Rat) := by exact_mod_cast (Nat.le_add_left (2^i) μ.bound)
  have r := μ.range i
  have upper := Rat.mul_le_mul_of_nonneg_right r.2 r.1
  have upper' := Rat.mul_le_mul_of_nonneg_left r.2 (Rat.natCast_nonneg (a:=μ.bound))
  have risk := Rat.le_trans (Rat.le_trans upper upper') (by simpa only [Rat.natCast_mul] using z)
  have big := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt he)
  apply Rat.le_of_mul_le_mul_right (c:=(eulerSize μ i:Rat)) _ (size_pos μ i)
  rw [euler_mean,Rat.mul_assoc,Rat.mul_comm (eulerP μ i),euler_mean,Rat.mul_comm e]
  exact Rat.le_trans risk big

private theorem budget_third {e : Rat} (he : 0<e) : 0<e/3 ∧ e/3+e/3+e/3=e := by
  have eq := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  exact ⟨(Rat.lt_div_iff (by decide)).2 (by simpa using he),by grind⟩

private theorem add_error {e x y z a b : Rat} (ea : x≤e/3) (eb : y≤e/3)
    (ec : z≤e/3) (he : 0<e) (c : Close (x+y+z) a b) : Close e a b := by
  have exactE := (budget_third he).2
  obtain ⟨h₁,h₂⟩ := c
  constructor <;> grind

theorem euler_cauchy (μ : Mean) (e : Rat) (he : 0<e) :
    ∃ N, ∀ i j, N≤i → N≤j → ∀ E, Close e
      (prob (eulerSize μ i) (eulerP μ i) E) (prob (eulerSize μ j) (eulerP μ j) E) := by
  have third := (budget_third he).1
  obtain ⟨L,l⟩ := μ.cauchy _ third
  obtain ⟨B,b⟩ := euler_rare μ _ third
  refine ⟨max L B,?_⟩
  intro i j hi hj E
  have agree := l i j (by omega) (by omega)
  have r := binomial_close (eulerSize μ i) (eulerSize μ j) _ _ (e/3) E (euler_unit μ i) (euler_unit μ j)
    (by simpa only [euler_mean] using agree)
  exact add_error (b i (by omega)) (b j (by omega)) Rat.le_refl he r

/-- Euler's construction of Poisson event probabilities on the completed
unit interval. It works for every count event, with a uniform Cauchy rate. -/
noncomputable def lawName (μ : Mean) (E : Nat → Prop) : Name where
  val i := prob (eulerSize μ i) (eulerP μ i) E
  unit i := eval_unit (euler_unit μ i) _
  cauchy e he := by
    obtain ⟨N,h⟩ := euler_cauchy μ e he
    exact ⟨N,fun i j hi hj => h i j hi hj E⟩

noncomputable def law (μ : Mean) (E : Nat → Prop) : UnitReal := Quotient.mk _ (lawName μ E)

/-- Any sequence of binomial laws whose squared trial-probability budget
vanishes and whose means approach the parameter converges to the Poisson
law uniformly over count events. -/
theorem binomial_to_poisson (μ : Mean) (N : Nat → Nat) (p : Nat → Rat)
    (unit : ∀i, Unit (p i))
    (rare : ∀ e : Rat, 0<e → ∃ D, ∀ i, D≤i → (N i:Rat)*p i*p i≤e)
    (mean : ∀ e : Rat, 0<e → ∃ D, ∀ i, D≤i → Close e ((N i:Rat)*p i) (μ.val i)) :
    ∀ e : Rat, 0<e → ∃ D, ∀ i, D≤i → ∀ E, Close e (prob (N i) (p i) E) ((lawName μ E).val i) := by
  intro e he
  have third := (budget_third he).1
  obtain ⟨A,hA⟩ := rare _ third
  obtain ⟨B,hB⟩ := mean _ third
  obtain ⟨C,hC⟩ := euler_rare μ _ third
  refine ⟨A+B+C,?_⟩
  intro i hi E
  exact add_error (hA i (by omega)) (hC i (by omega)) Rat.le_refl he
    (binomial_close (N i) (eulerSize μ i) _ _ _ E (unit i) (euler_unit μ i) (by simpa only [euler_mean] using hB i (by omega)))

/-- The zero-count probability is exactly the Euler representative
`(1-u/M)^M` of `exp(-u)`. -/
theorem prob_zero (n : Nat) (p : Rat) : prob n p (fun j => j=0)=(1-p)^n := by
  have all (n x : Nat) : walk p n (fun v => @ite Rat (v=0) (Classical.propDecidable _) 1 0) x =
      if x=0 then (1-p)^n else 0 := by
    induction n generalizing x with
    | zero => simp [walk]
    | succ n ih =>
      simp only [walk,step,blend,ih,Nat.succ_ne_zero,if_false,Rat.mul_zero,Rat.add_zero]
      by_cases h : x=0 <;> simp [h,Rat.pow_succ,Rat.mul_comm]
  have exp := experiment n p (fun j => j=0) 0
  simp only [Nat.zero_add] at exp
  change prob n p (fun j => j=0)=_ at exp
  rw [exp]
  simpa using all n 0

theorem law_zero (μ : Mean) (i : Nat) : (lawName μ (fun j => j=0)).val i =
    (1-μ.val i/(eulerSize μ i:Rat))^(eulerSize μ i) := prob_zero _ _

/-- The binomial mass at a specified count. -/
noncomputable def mass (n : Nat) (p : Rat) (k : Nat) := prob n p (fun j => j=k)

private theorem mass_succ (n k : Nat) (p : Rat) :
    mass (n+1) p (k+1) = (1-p)*mass n p (k+1)+p*mass n p k := by
  simp only [mass,prob,eval,blend,ones,prepend,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,
    ite_false,ite_true,Nat.zero_add,Nat.add_comm 1 _,Nat.add_right_cancel_iff]

private theorem mass_succ_zero (n : Nat) (p : Rat) : mass (n+1) p 0=(1-p)*mass n p 0 := by
  simp only [mass,prob_zero,Rat.pow_succ]; grind

private theorem mass_start (p : Rat) (k : Nat) : mass 0 p k=if k=0 then 1 else 0 := by
  by_cases h : k=0 <;> simp [mass,prob,eval,ones,h,eq_comm]

/-- The adjacent-coefficient recurrence holds for every count, including
those beyond the number of trials. Subtraction here is rational. -/
theorem mass_rec (n k : Nat) (p : Rat) :
    ((k:Rat)+1)*(1-p)*mass n p (k+1) = ((n:Rat)-k)*p*mass n p k := by
  induction n generalizing k with
  | zero =>
    rw [mass_start,mass_start]; by_cases h : k=0 <;> simp [h] <;> grind
  | succ n ih =>
    cases k with
    | zero =>
      rw [mass_succ,mass_succ_zero]
      have h := congrArg (fun v : Rat => (1-p)*v) (ih 0)
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
      grind
    | succ k =>
      rw [mass_succ,mass_succ]
      have h := congrArg (fun v : Rat => (1-p)*v) (ih (k+1))
      have h' := congrArg (fun v : Rat => p*v) (ih k)
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
      grind

private theorem euler_p_rare (μ : Mean) (e : Rat) (he : 0<e) :
    ∃ D, ∀i, D≤i → eulerP μ i≤e := by
  obtain ⟨D,h⟩ := large_dyadic μ.bound e he
  refine ⟨D,?_⟩
  intro i hi
  have hsize : ((2^i:Nat):Rat)≤(eulerSize μ i:Rat) := by exact_mod_cast Nat.le_add_left (2^i) μ.bound
  have small := Rat.le_trans (Rat.le_trans (μ.range i).2 (h i hi)) (Rat.mul_le_mul_of_nonneg_right hsize (Rat.le_of_lt he))
  apply Rat.le_of_mul_le_mul_left (c:=(eulerSize μ i:Rat)) _ (size_pos μ i)
  rwa [euler_mean]

private theorem coefficient_step (μ : Mean) (k : Nat) (e : Rat) (he : 0<e) :
    ∃ D, ∀i, D≤i → Close e
      (((k:Rat)+1)*(lawName μ (fun j => j=k+1)).val i)
      (μ.val i*(lawName μ (fun j => j=k)).val i) := by
  let c : Rat := (k:Rat)+1
  have pos : 0<c := by dsimp only [c]; have := Rat.natCast_nonneg (a:=k); grind
  have hsmall : 0<e/c := (Rat.lt_div_iff pos).mpr (by simpa using he)
  obtain ⟨D,hD⟩ := euler_p_rare μ _ hsmall
  refine ⟨D,?_⟩
  intro i hi
  let A := mass (eulerSize μ i) (eulerP μ i) (k+1)
  let B := mass (eulerSize μ i) (eulerP μ i) k
  let p := eulerP μ i
  have hA : Unit A := (lawName μ (fun j => j=k+1)).unit i
  have hB : Unit B := (lawName μ (fun j => j=k)).unit i
  have pp := (euler_unit μ i).1
  have factor : (eulerSize μ i:Rat)*p=μ.val i := euler_mean μ i
  have recurrence := mass_rec (eulerSize μ i) k p
  change c*(1-p)*A=((eulerSize μ i:Rat)-(k:Rat))*p*B at recurrence
  have sp := Rat.mul_le_mul_of_nonneg_right (hD i hi) (Rat.le_of_lt pos)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at sp
  have right := Rat.mul_le_mul_of_nonneg_left hA.2 (Rat.le_of_lt pos)
  have left := Rat.mul_le_mul_of_nonneg_left hB.2 (Rat.natCast_nonneg (a:=k))
  have bpos := Rat.mul_nonneg hB.1 (Rat.natCast_nonneg (a:=k))
  have apos := Rat.mul_nonneg hA.1 (Rat.le_of_lt pos)
  have hi' : c*A-(k:Rat)*B≤c := by grind
  have lo' : (k:Rat)*B-c*A≤c := by dsimp [c] at *; grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right hi' pp
  have h₂ := Rat.mul_le_mul_of_nonneg_right lo' pp
  have id : c*A-μ.val i*B=(c*A-(k:Rat)*B)*p := by rw [←factor]; grind
  change c*A ≤ μ.val i*B+e ∧ μ.val i*B ≤ c*A+e
  change p*c≤e at sp
  change (c*A-(k:Rat)*B)*p≤c*p at h₁
  change ((k:Rat)*B-c*A)*p≤c*p at h₂
  constructor <;> grind

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

private theorem close_mult {e x y c : Rat} (hn : 0≤c) (h : Close e x y) :
    Close (c*e) (c*x) (c*y) := by
  obtain ⟨a,b⟩ := h
  have h₁ := Rat.mul_le_mul_of_nonneg_left a hn
  have h₂ := Rat.mul_le_mul_of_nonneg_left b hn
  constructor <;> grind

/-- In completed-real equality, the mass at k is the familiar
`u^k exp(-u)/k!`. The display clears the factorial and uses the exact
Euler representative for the exponential, so also covers means exceeding one. -/
theorem poisson_mass_formula (μ : Mean) (k : Nat) :
    ∀ e : Rat, 0<e → ∃ D, ∀i, D≤i → Close e
      ((factorial k:Rat)*(lawName μ (fun j => j=k)).val i)
      ((μ.val i)^k*(1-μ.val i/(eulerSize μ i:Rat))^(eulerSize μ i)) := by
  induction k with
  | zero =>
    intro e he
    refine ⟨0,fun i _ => ?_⟩
    rw [law_zero]
    dsimp [factorial,Close]; grind
  | succ k ih =>
    intro e he
    let c := (factorial k:Rat)
    let B := (μ.bound:Rat)
    let w := c+B+1
    have nn : 0≤c := Rat.natCast_nonneg
    have Bn : 0≤B := Rat.natCast_nonneg
    have wp : 0<w := by dsimp only [w]; grind
    let t := e/w
    have tp : 0<t := (Rat.lt_div_iff wp).mpr (by simpa using he)
    have we : t*w=e := Rat.div_mul_cancel (Rat.ne_of_gt wp)
    obtain ⟨A,st⟩ := coefficient_step μ k t tp
    obtain ⟨L,low⟩ := ih t tp
    refine ⟨max A L,?_⟩
    intro i hi
    have rr := close_mult nn (st i (by omega))
    have ss := close_mult (μ.range i).1 (low i (by omega))
    have mid : c*(μ.val i*(lawName μ (fun j=>j=k)).val i)=μ.val i*(c*(lawName μ (fun j=>j=k)).val i) := by grind
    rw [mid] at rr
    obtain ⟨h₁,h₂⟩ := close_triangle rr ss
    have bound := Rat.mul_le_mul_of_nonneg_right (μ.range i).2 (Rat.le_of_lt tp)
    have cap : c*t+μ.val i*t≤e := by change μ.val i*t≤B*t at bound; dsimp only [w] at we; grind
    simp only [factorial,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]
    dsimp only [c] at h₁ h₂ cap
    constructor <;> grind

end Bootstrap.Poisson
