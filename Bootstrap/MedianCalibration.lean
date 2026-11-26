import Bootstrap.EndpointReal
import Bootstrap.EndpointExpansion

/-! Calibrate edge intensities on the integer box and bracket the actual
dyadic critical probability at those calibrations. -/
namespace Bootstrap.MedianCalibration
open EndpointFilling EndpointMedian CornerEdges Poisson ProductPolynomial Bernoulli LogLikelihood

def intensity (d : Nat) (p : Rat) := (edgeTotal d:Rat)*(1-p)^(d+1)

private theorem powers (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]; grind

def fraction (j N : Nat) := (j:Rat)/(N:Rat)

private theorem div_consequence {a b c : Rat} (pos : 0<b) (h : c*b=a) : a/b=c := by
  have hh := (Rat.div_mul_cancel (a:=a) (Rat.ne_of_gt pos)).trans h.symm
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) pos)
    (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) pos)

private theorem one_power (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]

private theorem at_grid (N j n : Nat) (pos : 0<N) :
    (fraction j N)^n*((N^n:Nat):Rat)=((j^n:Nat):Rat) := by
  have H : fraction j N*(N:Rat)=(j:Rat) := Rat.div_mul_cancel (by exact_mod_cast (Nat.ne_of_gt pos))
  simpa only [Rat.natCast_pow,powers] using congrArg (fun x : Rat => x^n) H

private theorem adjacent_grid (N j n : Nat) (pos : 0<N) (inside : j+1≤N) :
    (fraction (j+1) N)^(n+1) ≤ (fraction j N)^(n+1)+((n+1:Nat):Rat)/(N:Rat) := by
  have bound := pow_increment j N inside n
  have hr : (((j+1)^(n+1):Nat):Rat) ≤ ((j^(n+1):Nat):Rat) + ((n+1:Nat):Rat)*((N^n:Nat):Rat) := by
    exact_mod_cast bound
  have den : 0<((N^(n+1):Nat):Rat) := by exact_mod_cast (Nat.pow_pos (n:=n+1) pos)
  apply Rat.le_of_mul_le_mul_right (c:=((N^(n+1):Nat):Rat)) _ den
  rw [at_grid _ _ _ pos,Rat.add_mul,at_grid _ _ _ pos]
  have fac := Rat.div_mul_cancel (a:=((n+1:Nat):Rat)) (by exact_mod_cast (Nat.ne_of_gt pos) : (N:Rat)≠0)
  have eq : (((n+1:Nat):Rat)/(N:Rat))*((N^(n+1):Nat):Rat)=((n+1:Nat):Rat)*((N^n:Nat):Rat) := by
    rw [Nat.pow_succ,Rat.natCast_mul]; grind
  rwa [eq]

private theorem calibrated {r : Rat} (rp : 0<r) (rhi : r≤2) (d : Nat) (hd : 0<d) :
    ∃j N : Nat, j≤N ∧ 0<N ∧ r≤(edgeTotal d:Rat)*(fraction j N)^(d+1) ∧
      (edgeTotal d:Rat)*(fraction j N)^(d+1) ≤ r+1/((d+1:Nat):Rat) := by
  let u := d+1
  let W := edgeTotal d
  let N := W*u*u
  have wp : 0<W := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have w2 : 2≤W := Nat.le_trans (by omega : 2≤d+1) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have up : 0<u := by dsimp [u]; omega
  have np : 0<N := Nat.mul_pos (Nat.mul_pos wp up) up
  let P j := r≤(W:Rat)*(fraction j N)^u
  have reached : P N := by
    have eq : (N:Rat)/(N:Rat) = 1 := div_consequence (by exact_mod_cast np) (Rat.one_mul _)
    dsimp only [P,fraction]
    rw [eq,one_power,Rat.mul_one]
    exact Rat.le_trans rhi (by exact_mod_cast w2)
  obtain ⟨j,jN,yes,before⟩ := minimal P N reached
  have jp : 0<j := by
    by_cases j0 : j=0
    · have e0 : fraction j N=0 := by dsimp only [fraction]; rw [j0]; exact div_consequence (by exact_mod_cast np) (Rat.zero_mul _)
      change r≤(W:Rat)*(fraction j N)^(d+1) at yes
      rw [e0,Rat.pow_succ,Rat.mul_zero,Rat.mul_zero] at yes
      exact (Rat.not_le.mpr rp yes).elim
    · omega
  let l := j-1
  have lj : l+1=j := by dsimp [l]; omega
  have below := Rat.not_le.mp (before l (by omega))
  have rise := adjacent_grid N l d np (by omega)
  rw [lj] at rise
  have step := Rat.mul_le_mul_of_nonneg_left rise (Rat.natCast_nonneg (a:=W))
  refine ⟨j,N,jN,np,yes,?_⟩
  have part : (W:Rat)*((u:Rat)/(N:Rat))=1/(u:Rat) := by
    have np' : (N:Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt np)
    have up' : (u:Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt up)
    have f := Rat.div_mul_cancel (a:=(u:Rat)) np'
    have e := Rat.div_mul_cancel (a:=1) up'
    have nr : (N:Rat)=(W:Rat)*u*u := by dsimp only [N]; simp only [Rat.natCast_mul]
    have compare : ((W:Rat)*((u:Rat)/(N:Rat)))*(N:Rat)=(1/(u:Rat))*(N:Rat) := by grind
    have pos : 0<(N:Rat) := by exact_mod_cast np
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [compare]; exact Rat.le_refl) pos)
      (Rat.le_of_mul_le_mul_right (by rw [compare]; exact Rat.le_refl) pos)
  change (W:Rat)*(fraction j N)^u≤(W:Rat)*((fraction l N)^u+(u:Rat)/(N:Rat)) at step
  change (W:Rat)*(fraction l N)^u<r at below
  change (W:Rat)*(fraction j N)^u≤r+1/(u:Rat)
  grind

private theorem mean_at (j N d : Nat) (pos : 0<N) (bound : j≤N) :
    intensity d (density (N-j) j) = (edgeTotal d:Rat)*(fraction j N)^(d+1) := by
  have eqN : N-j+j=N := Nat.sub_add_cancel bound
  have cast : (((N-j:Nat):Rat)+(j:Rat))=(N:Rat) := by exact_mod_cast eqN
  have npos : 0<(N:Rat) := by exact_mod_cast pos
  have A := Rat.div_mul_cancel (a:=((N-j:Nat):Rat)) (Rat.ne_of_gt npos)
  have B := Rat.div_mul_cancel (a:=(j:Rat)) (Rat.ne_of_gt npos)
  have eq : 1-density (N-j) j = fraction j N := by
    dsimp only [density,fraction]; rw [eqN]
    have hh : (1-((N-j:Nat):Rat)/(N:Rat))*(N:Rat)=((j:Rat)/(N:Rat))*(N:Rat) := by grind
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) npos)
      (Rat.le_of_mul_le_mul_right (by rw [hh]; exact Rat.le_refl) npos)
  simp only [intensity,eq]

theorem calibration (r : Rat) (rp : 0<r) (rhi : r≤2) :
    ∃a b : Nat → Nat, (∀d,0<a d+b d) ∧ ∀d,0<d →
      r≤intensity d (density (a d) (b d)) ∧ intensity d (density (a d) (b d))≤r+1/((d+1:Nat):Rat) := by
  classical
  have ex (d : Nat) : ∃j N, j≤N ∧ 0<N ∧ (0<d → r≤(edgeTotal d:Rat)*(fraction j N)^(d+1) ∧
      (edgeTotal d:Rat)*(fraction j N)^(d+1)≤r+1/((d+1:Nat):Rat)) := by
    by_cases h : 0<d
    · obtain ⟨j,N,b,p,y,z⟩ := calibrated rp rhi d h
      exact ⟨j,N,b,p,fun _ => ⟨y,z⟩⟩
    · exact ⟨0,1,by decide,by decide,fun pos => (h pos).elim⟩
  let j d := Classical.choose (ex d)
  let N d := Classical.choose (Classical.choose_spec (ex d))
  have facts d := Classical.choose_spec (Classical.choose_spec (ex d))
  refine ⟨fun d => N d-j d,j,fun d => by rw [Nat.sub_add_cancel (facts d).1]; exact (facts d).2.1,?_⟩
  intro d hd
  rw [mean_at (j d) (N d) d (facts d).2.1 (facts d).1]
  exact (facts d).2.2 hd

def scale (d : Nat) := 4*(d+1)
def mesh (d : Nat) := 2^(scale d)
noncomputable def seed (d : Nat) := lowerDyadicIndex (boxAdj (d:=d+1) (n:=d+1)) (scale d)
noncomputable def health (d : Nat) := mesh d-seed d

private def constMean (r : Rat) (rp : 0<r) (hi : r≤2) : Mean :=
  ⟨fun _ => r,2,fun _ => ⟨Rat.le_of_lt rp,hi⟩,fun e he => ⟨0,fun _ _ _ _ => by constructor <;> grind⟩⟩

private theorem small_inv {e : Rat} (he : 0<e) : ∃D,∀d,D≤d → 1/((d+1:Nat):Rat)≤e := by
  obtain ⟨C,_,hr⟩ := reciprocal e he
  refine ⟨C,?_⟩
  intro d hd
  have pos : 0<((d+1:Nat):Rat) := by exact_mod_cast Nat.zero_lt_succ d
  apply Rat.le_of_mul_le_mul_right (c:=((d+1:Nat):Rat)) _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm e]
  exact Rat.le_trans hr (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast (show C≤d+1 by omega)) (Rat.le_of_lt he))

private theorem classify {K : Nat} (pos : 0<K) {r z f : Rat} (small : r*(8*((K:Rat)+1))=1)
    (close : Close r f z) :
    ((K:Rat)+1<2*(K:Rat)*z → 1/2≤f) ∧ (2*((K:Rat)+1)*z<(K:Rat) → f<1/2) := by
  have kp : (0:Rat)<K := by exact_mod_cast pos
  have plus : (0:Rat)<(K:Rat)+1 := by grind
  have rp : 0<r := by
    by_cases h : 0<r
    · exact h
    · have a := Rat.mul_le_mul_of_nonneg_right (Rat.not_lt.mp h) (by grind : 0≤8*((K:Rat)+1))
      grind
  have half : (1/2:Rat)*2=1 := Rat.div_mul_cancel (by decide)
  obtain ⟨a,b⟩ := close
  constructor
  · intro yes
    have one := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt kp)
    have hh := congrArg (fun x : Rat => x*(K:Rat)) half
    apply Rat.le_of_mul_le_mul_right (c:=(K:Rat)*2) _ (Rat.mul_pos kp (by decide)); grind
  · intro yes
    have one := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt plus)
    have hh := congrArg (fun x : Rat => x*((K:Rat)+1)) half
    apply (Rat.mul_lt_mul_right (c:=((K:Rat)+1)*2) (Rat.mul_pos plus (by decide))).mp
    grind

private theorem calibrated_test (r : Rat) (rp : 0<r) (rhi : r≤2) (J K : Nat) (jp : 0<J) (kp : 0<K) :
    ∃ a b : Nat → Nat, (∀d,0<a d+b d) ∧ ∃D,∀d,D≤d →
      (r≤intensity d (density (a d) (b d)) ∧ intensity d (density (a d) (b d))≤r+1/((d+1:Nat):Rat)) ∧
      (r+(2/(K:Rat)+1/(J:Rat))<meshLog J 2 → AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) (a d) (b d)) ∧
      (meshLog J 2+(2/(K:Rat)+1/(J:Rat))<r → ¬AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) (a d) (b d)) := by
  obtain ⟨a,b,mass,cal⟩ := calibration r rp rhi
  let n (d : Nat) := max 2 (d+1)
  let μ := constMean r rp rhi
  have conv : MeanConverges n a b μ := by
    intro e he
    obtain ⟨D,small⟩ := small_inv he
    refine ⟨D+1,?_⟩
    intro d hd
    have i := cal d (by omega)
    have tight := small d (by omega)
    have eq : n d=d+1 := Nat.max_eq_right (by omega)
    rw [eq,expected_rat _ _ _ _ (mass d)]
    change Close e (intensity d (density (a d) (b d))) r
    obtain ⟨lo,hi⟩ := i
    constructor <;> grind
  let eps : Rat := 1/(8*((K:Rat)+1))
  have pos : (0:Rat)<8*((K:Rat)+1) := by
    have h : (0:Rat)<K := by exact_mod_cast kp
    grind
  have ep : 0<eps := (Rat.lt_div_iff pos).2 (by simp; decide)
  have eqe : eps*(8*((K:Rat)+1))=1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  obtain ⟨D,test⟩ := printed_endpoint n a b (fun _ => Nat.le_max_left ..) mass μ
    (show PositiveMean μ from ⟨r,rp,0,fun _ _ => Rat.le_refl⟩) conv
    (Or.inl ⟨1,fun _ h => Nat.max_eq_right (by omega)⟩) eps ep
  obtain ⟨H,pg⟩ := poisson_zero_gap μ J K jp kp
  refine ⟨a,b,mass,D+H+1,?_⟩
  intro d hd
  have cut := pg d (by omega) rhi
  have law := (test d (by omega)).2
  rw [←Poisson.law_zero] at law
  rw [show n d=d+1 from Nat.max_eq_right (by omega)] at law
  let f := eval (density (a d) (b d)) (sites (d+1) (d+1)).length (fillEvent boxAdj)
  let z := (lawName μ (fun j => j=0)).val d
  have ⟨yes,no⟩ := classify kp eqe (show Close eps f z from law)
  have iff := RealCritical.half_iff_rat (boxAdj (d:=d+1) (n:=d+1)) (a d) (b d) (mass d)
  exact ⟨cal d (by omega),fun h => iff.mpr (yes (cut.1 h)),fun h half => Rat.not_le.mpr (no (cut.2 h)) (iff.mp half)⟩

private theorem bracket (d : Nat) : seed d<mesh d ∧
    ¬AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) (seed d) (health d) ∧
    AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) (seed d+1) (mesh d-(seed d+1)) :=
  dyadic_bracket _ (by omega) (by omega) _

theorem mass_positive (d : Nat) : 0<seed d+health d := by
  have := (bracket d).1
  dsimp [health]; omega

private theorem intensity_antitone {p q : Rat} (_pu : ProductPolynomial.Unit p) (qu : ProductPolynomial.Unit q)
    (h : p≤q) (d : Nat) : intensity d q≤intensity d p := by
  have pos : 0≤1-q := by have := qu.2; grind
  have ord : 1-q≤1-p := by grind
  have power (n : Nat) : 0≤(1-q)^n ∧ (1-q)^n≤(1-p)^n := by
    induction n with
    | zero => simp; decide
    | succ n ih =>
      simp only [Rat.pow_succ]
      exact ⟨Rat.mul_nonneg ih.1 pos,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left ord ih.1)
        (Rat.mul_le_mul_of_nonneg_right ih.2 (by grind))⟩
  exact Rat.mul_le_mul_of_nonneg_left (power _).2 Rat.natCast_nonneg

private theorem intensity_order {a b u v d : Nat} (mass : 0<a+b) (mass' : 0<u+v)
    (no : ¬AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) a b)
    (yes : AtLeastHalf (boxAdj (d:=d+1) (n:=d+1)) u v) :
    intensity d (density u v) ≤ intensity d (density a b) := by
  apply intensity_antitone (RealCritical.rat_unit _ _ mass) (RealCritical.rat_unit _ _ mass')
  by_cases le : density a b≤density u v
  · exact le
  · have h := Rat.le_of_lt (Rat.not_le.mp le)
    have he := eval_density_mono (RealCritical.rat_unit _ _ mass') (RealCritical.rat_unit _ _ mass)
      h _ (fillEvent_increasing (boxAdj (d:=d+1) (n:=d+1)))
    exact (no ((RealCritical.half_iff_rat _ _ _ mass).2
      (Rat.le_trans ((RealCritical.half_iff_rat _ _ _ mass').1 yes) he))).elim

private theorem dyadic_step (d : Nat) :
    intensity d (density (seed d) (health d)) ≤
      intensity d (density (seed d+1) (mesh d-(seed d+1)))+1/((d+1:Nat):Rat) := by
  let W := edgeTotal d
  let n := d+1
  let N := mesh d
  let j := N-(seed d+1)
  have h := (bracket d).1
  have jj : j+1=health d := by dsimp [health,j,N]; omega
  have hn : 0<N := Nat.two_pow_pos _
  have cap : j+1≤N := by dsimp [j,N]; omega
  have room : W*n*n≤N := by
    have n2 : n≤2^d := Nat.lt_two_pow_self
    calc
      _ = (n*n*n)*2^d := by dsimp only [W,edgeTotal,n]; ac_rfl
      _ ≤ (2^d*2^d*2^d)*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul n2 n2) n2)
      _ = 2^(d+d+d+d) := by rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [scale]; omega)
  have same : N-(j+1)=seed d ∧ N-j=seed d+1 := by dsimp [j,N] at *; omega
  have a := mean_at (j+1) N d hn cap
  rw [same.1,jj] at a
  have b := mean_at j N d hn (by omega)
  rw [same.2] at b
  have delta := Rat.mul_le_mul_of_nonneg_left (adjacent_grid N j d hn cap) (Rat.natCast_nonneg (a:=W))
  have npos : (0:Rat)<n := by exact_mod_cast Nat.zero_lt_succ d
  have pN : (0:Rat)<N := by exact_mod_cast hn
  have r := Rat.div_mul_cancel (a:=(n:Rat)) (Rat.ne_of_gt pN)
  have t := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt npos)
  have rm : (W:Rat)*n*n ≤ (N:Rat) := by exact_mod_cast room
  have tiny : (W:Rat)*((n:Rat)/N) ≤ 1/(n:Rat) := by
    apply Rat.le_of_mul_le_mul_right (c:=(N:Rat)*(n:Rat)) _ (Rat.mul_pos pN npos)
    have left : ((W:Rat)*((n:Rat)/N))*((N:Rat)*n)=(W:Rat)*n*n := by
      calc _ = (W:Rat)*(((n:Rat)/N)*N)*n := by grind only
           _ = _ := by rw [r]
    have right : (1/(n:Rat))*((N:Rat)*n)=(N:Rat) := by
      calc _ = ((1/(n:Rat))*n)*N := by grind only
           _ = _ := by rw [t,Rat.one_mul]
    rwa [left,right]
  rw [a, b]
  rw [jj] at delta
  change (W:Rat)*(fraction (health d) N)^n≤(W:Rat)*((fraction j N)^n+(n:Rat)/N) at delta
  change (W:Rat)*(fraction (health d) N)^n≤(W:Rat)*(fraction j N)^n+1/(n:Rat)
  grind

private theorem mesh_radius (j : Nat) (hj : 16≤j) : 0<1/((j+1:Nat):Rat) ∧ 16*(1/((j+1:Nat):Rat))≤1 := by
  have pos : (0:Rat)<((j+1:Nat):Rat) := by exact_mod_cast Nat.zero_lt_succ j
  have hp : (0:Rat)<1/((j+1:Nat):Rat) := (Rat.lt_div_iff pos).2 (by simp; decide)
  have eq := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pos)
  have h : (16:Rat)≤((j+1:Nat):Rat) := by exact_mod_cast (show 16≤j+1 by omega)
  have sc := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hp)
  exact ⟨hp,by grind⟩

private theorem classify_parameters (L z : Rat) (bounds : 1/2≤L ∧ L≤1)
    (pos : 0<z) (small : 16*z≤1) :
    0<L-4*z ∧ L-4*z≤2 ∧ 0<L+4*z ∧ L+4*z≤2 := by
  have eq := Rat.div_mul_cancel (a:=1) (b:=2) (by decide)
  obtain ⟨lo,hi⟩ := bounds
  constructor <;> repeat' first | apply And.intro
  all_goals grind

/-- The actual dyadic lower approximations to the critical point of `[n]^n`
have edge intensity converging to ln 2. The adjacent upper dyadic cut
differs in intensity by at most 1/n. -/
theorem median_mean : MeanConverges (fun d => d+1) seed health logTwoMean := by
  intro e he
  let t := e/16
  have tp : 0<t := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  have te : t*16=e := Rat.div_mul_cancel (by decide)
  obtain ⟨B,small⟩ := small_inv tp
  obtain ⟨D,cauchy⟩ := logTwoMean.cauchy t tp
  let j := B+D+16
  let J := j+1
  let z := 1/(J:Rat)
  let L := meshLog J 2
  have jpos : 0<J := by dsimp [J]; omega
  have rads := mesh_radius j (by dsimp [j]; omega)
  obtain ⟨lp,lb,rp,rb⟩ := classify_parameters L z (log_two_range jpos) rads.1 rads.2
  obtain ⟨a,b,mass,A,low⟩ := calibrated_test (L-4*z) lp lb J J jpos jpos
  obtain ⟨u,v,uv,U,high⟩ := calibrated_test (L+4*z) rp rb J J jpos jpos
  refine ⟨A+U+j+1,?_⟩
  intro d hd
  have ⟨l,pass,_⟩ := low d (by omega)
  have ⟨r,_,fail⟩ := high d (by omega)
  have frac : 2/(J:Rat)=2*z := by
    have pos : (0:Rat)<J := by exact_mod_cast jpos
    have one := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pos)
    apply div_consequence pos
    change (2*(1/(J:Rat)))*(J:Rat)=2
    grind
  have on := pass (by change (L-4*z)+(2/(J:Rat)+z)<L; rw [frac]; have := rads.1; change 0<z at this; grind only)
  have off := fail (by change L+(2/(J:Rat)+z)<L+4*z; rw [frac]; have := rads.1; change 0<z at this; grind only)
  have cut := bracket d
  let x := intensity d (density (seed d) (health d))
  let y := intensity d (density (seed d+1) (mesh d-(seed d+1)))
  have hLo : intensity d (density (a d) (b d))≤x :=
    intensity_order (mass_positive d) (mass d) cut.2.1 on
  have upperMass : 0<seed d+1+(mesh d-(seed d+1)) := by omega
  have hHi : y≤intensity d (density (u d) (v d)) :=
    intensity_order (uv d) upperMass off cut.2.2
  have step : x≤y+1/((d+1:Nat):Rat) := dyadic_step d
  have anchor := cauchy d j (by dsimp [j] at hd; omega) (by dsimp [j]; omega)
  change Close t (logTwoMean.val d) L at anchor
  have ztiny : z≤t := small j (by dsimp [j]; omega)
  have dtiny := small d (by dsimp [j] at hd; omega)
  rw [expected_rat _ _ _ _ (mass_positive d)]
  change Close e x (logTwoMean.val d)
  have low' := Rat.le_trans l.1 hLo
  have high' := Rat.le_trans hHi r.2
  obtain ⟨h₁,h₂⟩ := anchor
  constructor <;> grind only

end Bootstrap.MedianCalibration
