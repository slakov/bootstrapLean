import Bootstrap.RealAspect
import Bootstrap.Binomial
import Bootstrap.LogScale

/-! An exact integer threshold for X ≥ Np+z at arbitrary real p and z.
The shift is recorded as z/N in the real unit interval. -/
namespace Bootstrap.RealBinomial
open RealCritical ProductPolynomial RealLinear Bernoulli

noncomputable def lower (p : UnitReal) (i : Nat) := Dyadic.lower (realIntervals p) i
noncomputable def upper (p : UnitReal) (i : Nat) := Dyadic.upper (realIntervals p) i
noncomputable def dyadicName (p : UnitReal) := Dyadic.endpointName (realIntervals p) false

theorem dyadic_rep (p : UnitReal) : Quotient.mk _ (dyadicName p)=p := by
  induction p using Quotient.inductionOn with | _ p =>
  let x : UnitReal := Quotient.mk _ p
  let I := realIntervals x
  apply Quotient.sound
  intro e he
  have hp : 0<e/3 := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  have split := Rat.div_mul_cancel (a:=e) (b:=3) (by decide)
  obtain ⟨j,hj⟩ := inv_tends_zero _ hp
  obtain ⟨lo,hi⟩ := real_brackets x j
  change NameLE (constant (Dyadic.lower I j) _) p at lo
  change NameLE p (constant (Dyadic.upper I j) _) at hi
  obtain ⟨L,hL⟩ := lo _ hp
  obtain ⟨H,hH⟩ := hi _ hp
  refine ⟨j+L+H,fun i hi => ?_⟩
  have low := hL i (by omega)
  have high := hH i (by omega)
  change Dyadic.lower I j≤p.val i+e/3 at low
  change p.val i≤Dyadic.upper I j+e/3 at high
  have nested := Dyadic.nested I (show j≤i by omega)
  have width := (Dyadic.bounds I j).2.2.2
  have ord := (Dyadic.bounds I i).2.1
  have w := hj j (Nat.le_refl _)
  change Close e (Dyadic.lower I i) (p.val i)
  unfold Close; constructor <;> grind -zetaDelta only

/-- Sample values use the canonical dyadic name and represent the actual
completed-real law of the count event. -/
theorem tail_name (p : UnitReal) (N r : Nat) :
    Quotient.mk _ (eventName (dyadicName p) N (fun s => r≤ones N s)) =
      probability p N (fun s => r≤ones N s) := congrArg (fun q => probability q N _) (dyadic_rep p)

/-- The closed comparison Np+z≤r, using lower endpoints for p and z/N. -/
def Under (p shift : UnitReal) (N r : Nat) : Prop :=
  ∀j, (lower p j+lower shift j)*(N:Rat)≤(r:Rat)

open Classical in
noncomputable def threshold (p shift : UnitReal) (N : Nat) : Nat :=
  leastThrough (Under p shift N) (2*N)

theorem threshold_iff (p u : UnitReal) (N k : Nat) :
    threshold p u N≤k ↔ Under p u N k := by
  classical
  let P := Under p u N
  let r := threshold p u N
  have ub : P (2*N) := by
    intro j
    have p₁ := (dyadicName p).unit j
    have u₁ := (dyadicName u).unit j
    change Unit (lower p j) at p₁
    change Unit (lower u j) at u₁
    have mul := Rat.mul_le_mul_of_nonneg_right (show lower p j+lower u j≤2 by
      obtain ⟨_,a⟩ := p₁; obtain ⟨_,b⟩ := u₁; grind only) (Rat.natCast_nonneg (a:=N))
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using mul
  have spec := leastThrough_spec P (2*N)
  change r≤2*N ∧ ∀k,k≤2*N → P k → P r ∧ r≤k at spec
  have rann := (spec.2 _ (Nat.le_refl _) ub).1
  constructor
  · intro h j
    exact Rat.le_trans (rann j) (by exact_mod_cast h)
  · intro h
    by_cases kfit : k≤2*N
    · exact (spec.2 k kfit h).2
    · exact Nat.le_trans spec.1 (by omega)

/-- Eventually the ceiling at rational mesh points is the very same
integer as the true real ceiling. This covers equality at an integer. -/
theorem eventual_ceiling (p u : UnitReal) (N : Nat) : ∃J,∀ j, J≤j →
    let r:=threshold p u N
    (lower p j+lower u j)*(N:Rat)≤(r:Rat) ∧
      (r:Rat)≤(lower p j+lower u j)*N+1 := by
  let r := threshold p u N
  have top := (threshold_iff p u N r).1 (Nat.le_refl _)
  by_cases hz : r=0
  · refine ⟨0,fun j _ => ⟨top j,?_⟩⟩
    have h₁ := ((dyadicName p).unit j).1
    have h₂ := ((dyadicName u).unit j).1
    change 0≤lower p j at h₁
    change 0≤lower u j at h₂
    have nn := Rat.mul_nonneg (show 0≤lower p j+lower u j by grind only) (Rat.natCast_nonneg (a:=N))
    change (r:Rat)≤_
    rw [hz]; grind only
  · have no : ¬Under p u N (r-1) := fun z => by
      have h := (threshold_iff p u N (r-1)).2 z
      change r≤r-1 at h; omega
    have hit : ∃i, ((r-1:Nat):Rat)<(lower p i+lower u i)*N := by
      apply Classical.byContradiction
      intro none; apply no
      intro i; exact Rat.not_lt.mp (fun bad => none ⟨i,bad⟩)
    obtain ⟨i,hit⟩ := hit
    refine ⟨i,fun j hj => ⟨top j,?_⟩⟩
    have pp := (Dyadic.nested (realIntervals p) hj).1
    have uu := (Dyadic.nested (realIntervals u) hj).1
    have ordered := Rat.mul_le_mul_of_nonneg_right (show lower p i+lower u i≤lower p j+lower u j by
      change lower p i≤lower p j at pp; change lower u i≤lower u j at uu; grind only) (Rat.natCast_nonneg (a:=N))
    have cast : ((r-1:Nat):Rat)+1=(r:Rat) := by exact_mod_cast (show r-1+1=r by omega)
    change (r:Rat)≤_; grind -zetaDelta only

/-- The lower bound BN≤z², expressed against all rational upper bounds on z. -/
def LowerSize (N B : Nat) (u : UnitReal) : Prop :=
  ∀x : Rat, (∀i, lower u i*N≤x) → (B:Rat)*N≤x^2

/-- The upper bound z²≤C N L, expressed at all lower approximations to z. -/
def UpperSize (N C : Nat) (u : UnitReal) : Prop :=
  ∀i, (lower u i*N)^2 ≤ (C:Rat)*N*LogScale.logFloor N

theorem upper_shift (p u : UnitReal) (N j : Nat) (r : Nat) (cut : Under p u N r) :
    ∀i, lower u i*N≤(r:Rat)-(N:Rat)*lower p j := by
  intro i
  let k:=max i j
  have pp := (Dyadic.nested (realIntervals p) (show j≤k from Nat.le_max_right ..)).1
  have uu := (Dyadic.nested (realIntervals u) (show i≤k from Nat.le_max_left ..)).1
  change lower p j≤lower p k at pp
  change lower u i≤lower u k at uu
  have comb:=Rat.mul_le_mul_of_nonneg_right (show lower p j+lower u i≤lower p k+lower u k by grind only) (Rat.natCast_nonneg (a:=N))
  have h:=cut k
  grind -zetaDelta only

end Bootstrap.RealBinomial

namespace Bootstrap.RealBinomial
open RealCritical ProductPolynomial RealLinear Bernoulli

/-- A compact range of Bernoulli probabilities. Enlarging H allows
both dyadic endpoints at every sufficiently fine precision. -/
def Band (H : Nat) (p : UnitReal) : Prop :=
  ∃J,∀j, J≤j → 1≤(H:Rat)*lower p j ∧ 1≤(H:Rat)*(1-lower p j)

noncomputable def meshShift (p u : UnitReal) (N r j : Nat) : Rat :=
  if upper u j*N≤(r:Rat)-(N:Rat)*lower p j then upper u j*N else (r:Rat)-(N:Rat)*lower p j

private theorem mesh_shift_spec (p u : UnitReal) (N r j : Nat) (cut : Under p u N r) :
    (∀i, lower u i*N ≤ meshShift p u N r j) ∧
      meshShift p u N r j≤upper u j*N ∧ meshShift p u N r j≤(r:Rat)-(N:Rat)*lower p j := by
  let I:=realIntervals u
  have l := upper_shift p u N j r cut
  refine ⟨fun i => ?_,?_,?_⟩
  · have il := (Dyadic.nested I (show i≤max i j from Nat.le_max_left ..)).1
    have jr := (Dyadic.nested I (show j≤max i j from Nat.le_max_right ..)).2
    have mid := (Dyadic.bounds I (max i j)).2.1
    have ord : lower u i≤upper u j := Rat.le_trans il (Rat.le_trans mid jr)
    have small:=Rat.mul_le_mul_of_nonneg_right ord (Rat.natCast_nonneg (a:=N))
    have other:=l i
    unfold meshShift; split <;> assumption
  · unfold meshShift; split <;> grind
  · unfold meshShift; split <;> grind

private theorem fit_leading {H C N : Nat} (hp : 0<H) (hN : 2*H≤N)
    (range : 4*C*H^2*LogScale.logFloor N≤N) (p u : UnitReal) (band : Band H p) (cap : UpperSize N C u) :
    Under p u N (N-1) := by
  obtain ⟨J,hJ⟩:=band
  intro j
  let k:=max j J
  let q:=lower p k
  let z:=lower u k*N
  let h : Rat:=H
  let n : Rat:=N
  have hpos : 0<h := Rat.natCast_pos.mpr hp
  have npos : 0<n := Rat.natCast_pos.mpr (by omega)
  have hn : 2*h≤n := by dsimp only [h,n]; exact_mod_cast hN
  have room : 4*(C:Rat)*h^2*(LogScale.logFloor N:Rat)≤n := by dsimp only [h,n]; exact_mod_cast range
  have cap' := cap k
  change z^2≤(C:Rat)*n*(LogScale.logFloor N) at cap'
  have pos := ((dyadicName u).unit k).1
  change 0≤lower u k at pos
  have zz := Rat.mul_nonneg pos (Rat.le_of_lt npos)
  change 0≤z at zz
  have hh := Rat.pow_nonneg (Rat.le_of_lt hpos) (n:=2)
  have shifted := Rat.mul_le_mul_of_nonneg_left cap' (show 0≤4*h^2 by grind only)
  have cmp := Rat.mul_le_mul_of_nonneg_right room (Rat.le_of_lt npos)
  have square : (2*h*z)^2≤n^2 := by grind -zetaDelta only
  have lin : 2*h*z≤n := by
    apply Rat.not_lt.mp; intro gt
    have a:=Rat.mul_lt_mul_of_pos_right gt npos
    have b:=Rat.mul_lt_mul_of_pos_left gt (show 0<2*h*z by grind -zetaDelta only)
    grind -zetaDelta only
  have inside := (hJ k (Nat.le_max_right ..)).2
  change 1≤h*(1-q) at inside
  have product := Rat.mul_le_mul_of_nonneg_right inside (Rat.le_of_lt npos)
  have ne : ((N-1:Nat):Rat)+1=n := by dsimp only [n]; exact_mod_cast (show N-1+1=N by omega)
  have target : q*n+z≤((N-1:Nat):Rat) := by
    apply Rat.le_of_mul_le_mul_right (c:=2*h) _ (by grind only)
    rw [show ((N-1:Nat):Rat)=n-1 by grind only]
    grind -zetaDelta only
  have pm := (Dyadic.nested (realIntervals p) (Nat.le_max_left j J)).1
  have um := (Dyadic.nested (realIntervals u) (Nat.le_max_left j J)).1
  change lower p j≤q at pm
  change lower u j≤lower u k at um
  have sum := Rat.mul_le_mul_of_nonneg_right (show lower p j+lower u j≤q+lower u k by grind only) (Rat.le_of_lt npos)
  change (lower p j+lower u j)*n≤_
  have ez : lower u k*n=z := rfl
  rw [Rat.add_mul q,ez] at sum
  exact Rat.le_trans sum target

end Bootstrap.RealBinomial

namespace Bootstrap.RealBinomial
open RealCritical ProductPolynomial RealLinear Bernoulli

private theorem law_weights {q : Rat} (hp : Unit q) {H : Nat}
    (lo : 1≤(H:Rat)*q) (hi : 1≤(H:Rat)*(1-q)) :
    ∃a b : Nat, 0<a ∧ 0<b ∧ a+b≤H*a ∧ a+b≤H*b ∧ (a:Rat)/((a+b:Nat):Rat)=q := by
  obtain ⟨a,b,mass,eq⟩ := weights_of_rat hp.1 hp.2
  let S : Rat := ((a+b:Nat):Rat)
  have sp : 0<S := Rat.natCast_pos.mpr mass
  have peq : q*S=(a:Rat) := eq ▸ Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have sc : S=(a:Rat)+b := Rat.natCast_add a b
  have beq : (1-q)*S=(b:Rat) := by
    rw [show (1-q)*S=S-q*S by grind only,peq,sc]; grind only
  have al := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt sp)
  have bl := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt sp)
  rw [Rat.one_mul,Rat.mul_assoc,peq] at al
  rw [Rat.one_mul,Rat.mul_assoc,beq] at bl
  have ac : a+b≤H*a := by dsimp only [S] at al; exact_mod_cast al
  have bc : a+b≤H*b := by dsimp only [S] at bl; exact_mod_cast bl
  exact ⟨a,b,by by_cases h : a=0 <;> simp_all <;> omega,by by_cases h : b=0 <;> simp_all <;> omega,ac,bc,eq⟩

private theorem cleared {a b r t N B C : Nat} {q w : Rat}
    (sum : r+t=N) (mass : 0<a+b) (law : (a:Rat)/((a+b:Nat):Rat)=q)
    (drift : w=(r:Rat)-(N:Rat)*q) (wn : 0≤w)
    (lo : (B:Rat)*N≤w^2) (hi : w^2≤(C:Rat)*N*LogScale.logFloor N) :
    a*t≤b*r ∧ B*((a+b)^2*N)≤(b*r-a*t)^2 ∧ (b*r-a*t)^2≤C*((a+b)^2*N*LogScale.logFloor N) ∧
      w=((b*r-a*t:Nat):Rat)/((a+b:Nat):Rat) := by
  let s:Rat:=((a+b:Nat):Rat)
  have sp : 0<s := Rat.natCast_pos.mpr mass
  have peq : q*s=(a:Rat) := law ▸ Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have ss : s=(a:Rat)+b := Rat.natCast_add a b
  have ns : (N:Rat)=(r:Rat)+t := by exact_mod_cast sum.symm
  have ew : w*s=(b:Rat)*r-(a:Rat)*t := by
    rw [drift,show ((r:Rat)-(N:Rat)*q)*s=(r:Rat)*s-N*(q*s) by grind only,peq,ss,ns]; grind only
  have nn:= Rat.mul_nonneg wn (Rat.le_of_lt sp)
  rw [ew] at nn
  have order : a*t≤b*r := by exact_mod_cast (show (a:Rat)*t≤(b:Rat)*r by grind only)
  have g : ((b*r-a*t:Nat):Rat)+(a:Rat)*t=(b:Rat)*r := by exact_mod_cast Nat.sub_add_cancel order
  have eg : w*s=((b*r-a*t:Nat):Rat) := by grind -zetaDelta only
  have sq : w^2*s^2=((b*r-a*t:Nat):Rat)^2 := by rw [←eg]; grind only
  have nonneg := Rat.pow_nonneg (Rat.le_of_lt sp) (n:=2)
  have ll := Rat.mul_le_mul_of_nonneg_right lo nonneg
  have uu := Rat.mul_le_mul_of_nonneg_right hi nonneg
  rw [sq] at ll uu
  have lower : (B:Rat)*(s^2*N)≤((b*r-a*t:Nat):Rat)^2 := by grind -zetaDelta only
  have upper : ((b*r-a*t:Nat):Rat)^2≤(C:Rat)*(s^2*N*LogScale.logFloor N) := by grind -zetaDelta only
  refine ⟨order,?_,?_,?_⟩
  · dsimp only [s] at lower; exact_mod_cast lower
  · dsimp only [s] at upper; exact_mod_cast upper
  · change w=((b*r-a*t:Nat):Rat)/s
    rw [←eg,Rat.mul_div_cancel (Rat.ne_of_gt sp)]

private theorem add_unit_bound {z w n c l : Rat} (zp : 0≤z) (wp : 0≤w)
    (bound : z^2≤c*n*l) (size : 1≤n*l) (up : w≤z+1) (cpos : 0≤c*n*l) :
    w^2≤(4*(c+1))*n*l := by
  have p := Rat.mul_le_mul_of_nonneg_right up wp
  have q := Rat.mul_le_mul_of_nonneg_left up (show 0≤z+1 by grind only)
  have square : 0≤(z-1)*(z-1) := by
    by_cases sign : 0≤z-1
    · exact Rat.mul_nonneg sign sign
    · have y : 0≤1-z := by grind only
      have s:=Rat.mul_nonneg y y
      grind only
  grind only

/-- Every real tail in the moderate window has a single, stable integer
threshold. All sufficiently fine dyadic laws obey the uniform integer tail
hypotheses, and their real-shift approximations round by at most one. -/
theorem prepare (H C B : Nat) (hp : 0<H) : ∃D,∀N, D≤N → ∀p u : UnitReal,
    Band H p → LowerSize N B u → UpperSize N C u →
    let r:=threshold p u N
    let t:=N-r
    0<r ∧ 0<t ∧ r+t=N ∧ ∃J,∀j,J≤j →
      let q:=lower p j
      let z:=meshShift p u N r j
      let w:=(r:Rat)-(N:Rat)*q
      ∃ a b : Nat, 0<a ∧ 0<b ∧ a+b≤H*a ∧ a+b≤H*b ∧ (a:Rat)/((a+b:Nat):Rat)=q ∧
        a*t≤b*r ∧ B*((a+b)^2*N)≤(b*r-a*t)^2 ∧ (b*r-a*t)^2≤(4*(C+1))*((a+b)^2*N*LogScale.logFloor N) ∧
        0≤z ∧ (B:Rat)*N≤z^2 ∧ z≤w ∧ w≤z+1 ∧ w=((b*r-a*t:Nat):Rat)/((a+b:Nat):Rat) := by
  obtain ⟨T,hT⟩ := LogScale.sublinear (4*C*H^2)
  obtain ⟨L,hL⟩ := LogScale.diverges 1
  refine ⟨T+L+2*H+1,fun N hN p u band low cap => ?_⟩
  let r:=threshold p u N
  let t:=N-r
  have fit := (threshold_iff p u N (N-1)).2 (fit_leading hp (by omega) (hT N (by omega)) p u band cap)
  change r≤N-1 at fit
  have sum : r+t=N := by dsimp only [t]; omega
  have np : 0<N := by omega
  have np' := Rat.natCast_pos.mpr np
  have hj := (threshold_iff p u N r).1 (Nat.le_refl _)
  obtain ⟨I,com⟩ := band
  have rp : 0<r := by
    have qpos := (com I (Nat.le_refl _)).1
    have hn := Rat.natCast_nonneg (a:=H)
    have q : 0<lower p I := Rat.lt_of_mul_lt_mul_left (c:=(H:Rat)) (by rw [Rat.mul_zero]; grind only) hn
    have u0 := ((dyadicName u).unit I).1
    change 0≤lower u I at u0
    have pos := Rat.mul_pos (show 0<lower p I+lower u I by grind only) np'
    have h:=hj I
    exact_mod_cast (show (0:Rat)<(r:Rat) by grind only)
  obtain ⟨F,f⟩ := eventual_ceiling p u N
  refine ⟨rp,by change 0<N-r; omega,sum,max I F,fun j jj => ?_⟩
  let q:=lower p j
  let x:=lower u j*N
  let z:=meshShift p u N r j
  let w:=(r:Rat)-(N:Rat)*q
  obtain ⟨a,b,ap,bp,ac,bc,law⟩ := law_weights ((dyadicName p).unit j) (com j (by omega)).1 (com j (by omega)).2
  change (a:Rat)/((a+b:Nat):Rat)=q at law
  have bounds := mesh_shift_spec p u N r j hj
  have xu := ((dyadicName u).unit j).1
  change 0≤lower u j at xu
  have xn : 0≤x := Rat.mul_nonneg xu (Rat.le_of_lt np')
  have xz : x≤z := bounds.1 j
  have zn := Rat.le_trans xn xz
  have zw : z≤w := bounds.2.2
  have wn := Rat.le_trans zn zw
  have ce := (f j (by omega)).2
  change (r:Rat)≤(q+lower u j)*(N:Rat)+1 at ce
  have wx : w≤x+1 := by dsimp only [w,x]; grind -zetaDelta only
  have wz : w≤z+1 := by grind -zetaDelta only
  have zz : (B:Rat)*N≤z^2 := low z bounds.1
  have wl : (B:Rat)*N≤w^2 := low w (upper_shift p u N j r hj)
  have nn : 1≤N*LogScale.logFloor N := Nat.mul_pos np (hL N (by omega))
  have size : (1:Rat)≤(N:Rat)*LogScale.logFloor N := by exact_mod_cast nn
  have hv := cap j
  change x^2≤(C:Rat)*N*LogScale.logFloor N at hv
  have cn := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.le_of_lt np')) (Rat.natCast_nonneg (a:=LogScale.logFloor N))
  have wu := add_unit_bound xn wn hv size wx cn
  have upper : w^2≤((4*(C+1):Nat):Rat)*N*LogScale.logFloor N := by simpa only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] using wu
  obtain ⟨order,ll,uu,rr⟩ := cleared sum (show 0<a+b by omega) law (show w=(r:Rat)-(N:Rat)*q from rfl) wn wl upper
  exact ⟨a,b,ap,bp,ac,bc,law,order,ll,uu,zn,zz,zw,wz,rr⟩

end Bootstrap.RealBinomial

namespace Bootstrap.RealBinomial
open RealCritical ProductPolynomial RealLinear Bernoulli

/-- The real-valued threshold event is exactly the event tested by the
finite binomial law, including integer endpoints. -/
theorem real_tail_name (p u : UnitReal) (N : Nat) :
    Quotient.mk _ (eventName (dyadicName p) N (fun s => threshold p u N ≤ ones N s)) =
      probability p N (fun s => Under p u N (ones N s)) := by
  rw [tail_name]
  have eq : (fun s => threshold p u N ≤ ones N s)=(fun s => Under p u N (ones N s)) :=
    funext (fun s => propext (threshold_iff p u N (ones N s)))
  rw [eq]

/-- The rounding-compatible approximants to the real deviation z lie
between its own dyadic endpoints. Their error from its lower name is
at most N/2^j, independent of the Bernoulli density. -/
theorem meshShift_enclosure (p u : UnitReal) (N j : Nat) :
    let z:=meshShift p u N (threshold p u N) j
    lower u j*N≤z ∧ z≤upper u j*N ∧
      Close ((1/((2^j:Nat):Rat))*(N:Rat)) z (lower u j*N) := by
  let r:=threshold p u N
  obtain ⟨all,hi,_⟩ := mesh_shift_spec p u N r j ((threshold_iff p u N r).1 (Nat.le_refl _))
  let z:=meshShift p u N r j
  have lo : lower u j*N≤z := all j
  have wid := (Dyadic.bounds (realIntervals u) j).2.2.2
  change upper u j-lower u j=1/((2^j:Nat):Rat) at wid
  have pos : (0:Rat)<1/((2^j:Nat):Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr (Nat.two_pow_pos _))).2 (by grind)
  have ep := Rat.mul_nonneg (Rat.le_of_lt pos) (Rat.natCast_nonneg (a:=N))
  have eq : upper u j*N-lower u j*N=(1/((2^j:Nat):Rat))*(N:Rat) := by rw [←wid]; grind only
  refine ⟨lo,hi,?_,?_⟩ <;> change _≤_ <;> grind -zetaDelta only

/-- Every fixed density with 0<p<1 lies in one of the compact bands
used by the uniform binomial estimates. -/
theorem interior_band (p : UnitReal) (positive : Above p 0) (interior : Below p 1) :
    ∃ H, 0<H ∧ Band H p := by
  let name:=dyadicName p
  have rep : Quotient.mk _ name=p := dyadic_rep p
  obtain ⟨l,lp,I,lo⟩ := above_rep name 0 (rep.symm ▸ positive)
  obtain ⟨v,_,vp,J,hi⟩ := below_rep (rep.symm ▸ interior : Below (Quotient.mk _ name) 1)
  let e:=if l≤1-v then l else 1-v
  have ep : 0<e := by dsimp [e]; split <;> grind only
  have el : e≤l := by dsimp [e]; split <;> grind
  have eu : e≤1-v := by dsimp [e]; split <;> grind
  obtain ⟨k,inv⟩ := inv_tends_zero e ep
  let H:=2^k
  have hp:=Nat.two_pow_pos k
  have h:=Rat.mul_le_mul_of_nonneg_right (inv k (Nat.le_refl _)) (Rat.natCast_nonneg (a:=H))
  have cancel : (1/((2^k:Nat):Rat))*(H:Rat)=1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))
  rw [cancel] at h
  refine ⟨H,hp,max I J,fun j hj => ?_⟩
  have low:=lo j (by omega); have high:=hi j (by omega)
  change l≤lower p j at low
  change lower p j≤v at high
  have lowerBound := Rat.mul_le_mul_of_nonneg_right (show e≤lower p j by grind only) (Rat.natCast_nonneg (a:=H))
  have upper := Rat.mul_le_mul_of_nonneg_right (show e≤1-lower p j by grind only) (Rat.natCast_nonneg (a:=H))
  constructor <;> grind -zetaDelta only

end Bootstrap.RealBinomial
