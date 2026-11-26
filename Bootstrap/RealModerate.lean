import Bootstrap.ModerateCut
import Bootstrap.RealBinomial
import Bootstrap.EndpointExpansion

/-! The binomial estimate in Section 4.1 at arbitrary real Bernoulli
parameters and real deviations. The exact integer count-event threshold
stays fixed as the two input reals are approximated. -/
namespace Bootstrap.RealModerate
open ProductPolynomial Bernoulli RealBinomial LogLikelihood ModerateCut
open LateInfections.Real

noncomputable def tiltedTail (q z : Rat) (r t : Nat) : Rat :=
  2*(z*tail q r t*tilt q r t)^2

private theorem log_ratio {P U M : Nat} {x : Rat} (up : 0<U) (pp : 0<P) (mp : 0<M)
    (rep : x*(U:Rat)=(P:Rat)) :
    Close (1/(M:Rat)) (EndpointMedian.logRat M x) (meshLog M P-meshLog M U) := by
  have xp : 0<x := Rat.lt_of_mul_lt_mul_left (c:=(U:Rat)) (by rw [Rat.mul_zero,Rat.mul_comm,rep]; exact Rat.natCast_pos.mpr pp) Rat.natCast_nonneg
  have nn := Rat.num_nonneg.mpr (Rat.le_of_lt xp)
  have nz : x.num≠0 := fun bad=>Rat.ne_of_gt xp (Rat.num_eq_zero.mp bad)
  have np : 0<x.num.toNat := by omega
  have dp : 0<x.den := Nat.zero_lt_of_ne_zero x.den_nz
  have cast : (x.num.toNat:Rat)=(x.num:Rat) := by exact_mod_cast Int.toNat_of_nonneg nn
  have ratio : (x.num.toNat:Rat)/(x.den:Rat)=x := by rw [cast]; simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den x
  have eq := (congrArg (fun r : Rat => r*(x.den:Rat)) ratio).symm.trans (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr dp)))
  have cross : x.num.toNat*U=P*x.den := by
    have e : (x.num.toNat:Rat)*U=(P:Rat)*x.den := by rw [←eq,←rep]; grind only
    exact_mod_cast e
  have a:=log_mul M x.num.toNat U mp np up
  have b:=log_mul M P x.den mp pp dp
  rw [cross] at a
  have a₁:=Rat.le_trans a.1 b.2; have a₂:=Rat.le_trans b.1 a.2
  unfold Close EndpointMedian.logRat; constructor <;> grind only

private theorem prefactor {I : Nat} {z w L : Rat} (hh : 0≤z) (le : z≤w)
    (Kbound : (I:Rat)*w≤((I+1:Nat):Rat)*z) :
    2*(z*L)^2≤2*(w*L)^2 ∧
      (I:Rat)^2*(2*(w*L)^2)≤((I+1:Nat):Rat)^2*(2*(z*L)^2) := by
  have ww : 0≤w := Rat.le_trans hh le
  have l₁ := Rat.mul_le_mul_of_nonneg_right le hh
  have l₂ := Rat.mul_le_mul_of_nonneg_left le ww
  have square : 0≤L*L := by
    by_cases a : 0≤L
    · exact Rat.mul_nonneg a a
    · have n : 0≤ -L := by grind only
      have s:=Rat.mul_nonneg n n; grind only
  have l₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans l₁ l₂) square
  have a₁ := Rat.mul_le_mul_of_nonneg_right Kbound (Rat.mul_nonneg (Rat.natCast_nonneg (a:=I)) ww)
  have a₂ := Rat.mul_le_mul_of_nonneg_left Kbound (Rat.mul_nonneg (Rat.natCast_nonneg (a:=I+1)) hh)
  have a₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans a₁ a₂) square
  constructor <;> grind only

private theorem move_pi {I K : Nat} {V W Z : Rat} (ik : I=8*K+8) (kp : 0<K) (vp : 0≤V)
    (zp : 0≤Z) (small : Z≤W) (large : (I:Rat)^2*W≤((I+1:Nat):Rat)^2*Z)
    (old : wallisBelow ((I:Rat)*V) (((I+1:Nat):Rat)*W) ∧ ¬wallisBelow (((I+1:Nat):Rat)*V) ((I:Rat)*W)) :
    wallisBelow ((K:Rat)*V) (((K+1:Nat):Rat)*Z) ∧ ¬wallisBelow (((K+1:Nat):Rat)*V) ((K:Rat)*Z) := by
  have ip : 0<I := by omega
  have ipr := Rat.natCast_pos.mpr ip
  have kpr := Rat.natCast_pos.mpr kp
  have slack : (K:Rat)*((I+1:Nat):Rat)^3≤((K+1:Nat):Rat)*(I:Rat)^3 := by
    exact_mod_cast (show K*(I+1)^3≤(K+1)*I^3 by rw [ik]; grind only)
  have gap : (K:Rat)*((I+1:Nat):Rat)≤((K+1:Nat):Rat)*(I:Rat) := by
    exact_mod_cast (show K*(I+1)≤(K+1)*I by rw [ik]; grind only)
  constructor
  · obtain ⟨m,test⟩:=old.1
    refine ⟨m,?_⟩
    let a : Rat := (Wallis.lower m).den
    let b : Rat := (Wallis.lower m).num
    change (I:Rat)*V*a<((I+1:Nat):Rat)*W*b at test
    change (K:Rat)*V*a<((K+1:Nat):Rat)*Z*b
    have bp : 0≤b := Rat.natCast_nonneg
    have scale := Rat.mul_lt_mul_of_pos_left test (Rat.mul_pos kpr (Rat.pow_pos (n:=2) ipr))
    have trans := Rat.mul_le_mul_of_nonneg_right large (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt kpr) (Rat.natCast_nonneg (a:=I+1))) bp)
    have pay := Rat.mul_le_mul_of_nonneg_right slack (Rat.mul_nonneg zp bp)
    apply Rat.lt_of_mul_lt_mul_left (c:=(I:Rat)^3) _ (Rat.pow_nonneg (Rat.le_of_lt ipr)); grind -zetaDelta only
  · rintro ⟨m,test⟩
    apply old.2
    refine ⟨m,?_⟩
    let a : Rat := (Wallis.lower m).den
    let b : Rat := (Wallis.lower m).num
    change ((K+1:Nat):Rat)*V*a<(K:Rat)*Z*b at test
    change ((I+1:Nat):Rat)*V*a<(I:Rat)*W*b
    have ap : 0≤a := Rat.natCast_nonneg
    have bp : 0≤b := Rat.natCast_nonneg
    have den := Rat.mul_le_mul_of_nonneg_right gap (Rat.mul_nonneg vp ap)
    have cmp := Rat.mul_lt_mul_of_pos_left test ipr
    have num := Rat.mul_le_mul_of_nonneg_right small (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt kpr) (Rat.le_of_lt ipr)) bp)
    apply Rat.lt_of_mul_lt_mul_left (c:=(K:Rat)) _ (Rat.le_of_lt kpr); grind -zetaDelta only

private theorem rounded_exp {w z V : Rat} {I : Nat} (vp : 0<V) (zp : 0≤z) (zw : z≤w)
    (disc : (I:Rat)*(w^2-z^2)≤2*V) :
    z^2/(2*V)≤w^2/(2*V) ∧ (I:Rat)*(w^2/(2*V)-z^2/(2*V))≤1 := by
  have vpos := Rat.mul_pos (by decide : (0:Rat)<2) vp
  have we := Rat.div_mul_cancel (a:=w^2) (Rat.ne_of_gt vpos)
  have ze := Rat.div_mul_cancel (a:=z^2) (Rat.ne_of_gt vpos)
  have x := Rat.mul_le_mul_of_nonneg_right zw zp
  have y := Rat.mul_le_mul_of_nonneg_left zw (Rat.le_trans zp zw)
  constructor
  · apply Rat.le_of_mul_le_mul_right (c:=2*V) _ vpos
    rw [we,ze]; grind only
  · apply Rat.le_of_mul_le_mul_right (c:=2*V) _ vpos
    rw [show (I:Rat)*(w^2/(2*V)-z^2/(2*V))*(2*V)=(I:Rat)*(w^2/(2*V)*(2*V)-z^2/(2*V)*(2*V)) by grind only,we,ze,Rat.one_mul]
    exact disc

private theorem mesh_one {I M : Nat} (le : I≤M) (mp : 0<M) :
    (I:Rat)*(1/(M:Rat))≤1 := by
  have hp:=Rat.natCast_pos.mpr mp
  have h:=Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt hp)
  apply Rat.le_of_mul_le_mul_right (c:=(M:Rat)) _ hp
  rw [Rat.mul_assoc,h,Rat.mul_one,Rat.one_mul]; exact_mod_cast le

noncomputable def tailName (p u : UnitReal) (N : Nat) : Name :=
  eventName (dyadicName p) N (fun s => threshold p u N≤ones N s)

/-- The tail in both estimates is the probability of the real comparison
X≥Np+z, including the case in which Np+z is an integer. -/
theorem tail_probability (p u : UnitReal) (N : Nat) :
    Quotient.mk _ (tailName p u N)=probability p N (fun s => Under p u N (ones N s)) :=
  real_tail_name p u N

/-- Twice the square of z times the actual tail probability times the
likelihood tilt, at a dyadic approximation of p and z/N. -/
noncomputable def scaledTail (p u : UnitReal) (N j : Nat) : Rat :=
  let r:=threshold p u N
  2*(meshShift p u N r j*(tailName p u N).val j*tilt (lower p j) r (N-r))^2

private theorem scaled_eq (p u : UnitReal) (N j : Nat) (r t : Nat) (defr : r=threshold p u N)
    (deft : t=N-r) (sum : r+t=N) :
    scaledTail p u N j=tiltedTail (lower p j) (meshShift p u N r j) r t := by
  unfold scaledTail tiltedTail tail tailName
  dsimp only
  rw [←defr,←deft,sum,eventName_val]; rfl

private theorem tilt_log (a b r t M : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) (mp : 0<M) :
    let N:=r+t; let S:=a+b; let q:Rat:=(a:Rat)/S
    Close (1/(M:Rat)) (EndpointMedian.logRat M (tilt q r t))
      (meshLog M ((r*S)^r*(t*S)^t)-meshLog M ((N*a)^r*(N*b)^t)) := by
  intro N S q
  have np : 0<N := by dsimp only [N]; omega
  have sp : 0<S := by dsimp only [S]; omega
  exact log_ratio (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos np ha)) (Nat.pow_pos (Nat.mul_pos np hb)))
    (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hr sp)) (Nat.pow_pos (Nat.mul_pos ht sp))) mp (normalized a b r t ha hb hr ht above).2.2.2.2

private theorem transfer_log {K I M : Nat} {C A W Z : Rat} (ik : I=8*K+8) (kp : 0<K)
    (mp : 0<M) (mesh : I≤M) (ac : Close (1/(M:Rat)) C A)
    (lo : (I:Rat)*(A-W)≤1) (hi : (I:Rat)*(W-A)≤1)
    (ord : Z≤W) (discount : (I:Rat)*(W-Z)≤1) :
    (K:Rat)*(C-Z)≤1 ∧ (K:Rat)*(Z-C)≤1 := by
  have err := mesh_one mesh mp
  have non := Rat.natCast_nonneg (a:=I)
  have δ₁:=Rat.mul_le_mul_of_nonneg_left ac.1 non
  have δ₂:=Rat.mul_le_mul_of_nonneg_left ac.2 non
  have order:=Rat.mul_le_mul_of_nonneg_left ord non
  have g₁ : (I:Rat)*(C-Z)≤3 := by grind only
  have g₂ : (I:Rat)*(Z-C)≤3 := by grind only
  have ratio : 3*(K:Rat)≤(I:Rat) := by exact_mod_cast (show 3*K≤I by omega)
  have small {x : Rat} (h : (I:Rat)*x≤3) : (K:Rat)*x≤1 := by
    by_cases pos : 0≤x
    · have b:=Rat.mul_le_mul_of_nonneg_right ratio pos; grind only
    · have b:=Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp pos)) (Rat.natCast_nonneg (a:=K)); grind only
  exact ⟨small g₁,small g₂⟩

private theorem zsquare (x : Rat) : 0≤2*x^2 := by
  by_cases h : 0≤x
  · have s:=Rat.mul_nonneg h h; grind only
  · have neg : 0≤ -x := by grind only
    have s:=Rat.mul_nonneg neg neg; grind only

/-- Sharp binomial moderate deviations for arbitrary real p and z/N.
When z²/N tends to infinity, z·Pr[X≥Np+z] times the tilt divided by
sqrt(V) tends to 1/sqrt(2π). The logarithm of the same tilt differs
from z²/(2V) by o(1). All constants are uniform on the specified band. -/
theorem sharp (H C K : Nat) (hH : 0<H) (hK : 0<K) :
    ∃ D B, ∀ N, D≤N → ∀p u : UnitReal, Band H p → LowerSize N B u → UpperSize N C u →
    let r:=threshold p u N; let t:=N-r
    ∃j₀, ∀j, j₀≤j →
      let q:=lower p j; let z:=meshShift p u N r j; let V:=variance q r t
      (wallisBelow ((K:Rat)*V) (((K+1:Nat):Rat)*scaledTail p u N j) ∧
        ¬wallisBelow (((K+1:Nat):Rat)*V) ((K:Rat)*scaledTail p u N j)) ∧
      ∀ M, B*(2*N+1)≤M →
        let l:=EndpointMedian.logRat M (tilt q r t); let g:=z^2/(2*V)
        (K:Rat)*(l-g)≤1 ∧ (K:Rat)*(g-l)≤1 := by
  let I:=8*K+8
  have ip : 0<I := by dsimp only [I]; omega
  let C' := 4*(C+1)
  obtain ⟨D₁,B₁,raw⟩:=ModerateAsymptotic.sharp H C' I hH ip
  obtain ⟨D₂,rounds⟩:=ModerateAsymptotic.rounding H C' I hH ip
  let B := B₁+I+1
  obtain ⟨D₃,prep⟩:=prepare H C B hH
  refine ⟨D₁+D₂+D₃+1,B,fun N hN p u band cond cap=>?_⟩
  let r:=threshold p u N
  let t:=N-r
  obtain ⟨rp,tp,sum,j₀,hj⟩:=prep N (by omega) p u band cond cap
  change 0<r at rp; change 0<t at tp; change r+t=N at sum
  refine ⟨j₀,fun j hi=>?_⟩
  let q:=lower p j
  let z:=meshShift p u N r j
  let V:=variance q r t
  let w:=excess q r t
  obtain ⟨a,b,ap,bp,compactA,compactB,frac,above,large,upper,zp,zN,zw,wz,_⟩:=hj j hi
  change (a:Rat)/((a+b:Nat):Rat)=q at frac
  change a*t≤b*r at above
  change B*((a+b)^2*N)≤(b*r-a*t)^2 at large
  change (b*r-a*t)^2≤C'*((a+b)^2*N*LogScale.logFloor N) at upper
  change 0≤z at zp
  change (B:Rat)*N≤z^2 at zN
  change z≤(r:Rat)-(N:Rat)*q at zw
  change (r:Rat)-(N:Rat)*q≤z+1 at wz
  rw [←sum] at large upper zN zw wz
  change z≤w at zw; change w≤z+1 at wz
  let den:=((r+t)*a*b)*(a^r*b^t*(r+t)^(r+t))^2
  let num:=2*((b*r-a*t)*binomialTailWeight a b (r+t) r*(r^r*t^t))^2
  have shrunk:=Nat.le_trans (Nat.mul_le_mul_right ((a+b)^2*(r+t)) (show B₁≤B by dsimp only [B]; omega)) large
  obtain ⟨cut,exp⟩:=raw a b r t (by omega) ap bp compactA compactB above shrunk upper
  have nrm:=normalized a b r t ap bp rp tp above
  dsimp only at nrm
  rw [frac] at nrm
  obtain ⟨vp,ve,we,ge,_⟩:=nrm
  change 0<V at vp
  change V=_ at ve; change w=_ at we
  change w^2/(2*V)=_ at ge
  have nle : (1:Rat)≤(B:Rat) := by exact_mod_cast (show 1≤B by dsimp only [B]; omega)
  have bN:=Rat.mul_le_mul_of_nonneg_right nle (Rat.natCast_nonneg (a:=r+t))
  have nZ : ((r+t:Nat):Rat)≤z^2 := Rat.le_trans (by simpa only [Rat.one_mul] using bN) zN
  have rnd:=rounds a b r t (by omega) ap bp compactA compactB above upper z zp nZ (by rwa [←we]) (by rwa [←we])
  rw [←we,←ve] at rnd
  have normTr:=rounded_exp vp zp zw rnd.1
  have compare:=prefactor (L:=tail q r t*tilt q r t) zp zw rnd.2
  change _ ∧ _ at compare
  have masses : tiltedTail q z r t≤numerator q r t ∧
      (I:Rat)^2*numerator q r t≤((I+1:Nat):Rat)^2*tiltedTail q z r t := by
    simpa only [tiltedTail,numerator,w,Rat.mul_assoc] using compare
  have lower := (pi_iff a b r t I (I+1) ap bp rp tp above).mp cut.1
  have high := fun c => cut.2 ((pi_iff a b r t (I+1) I ap bp rp tp above).mpr c)
  rw [frac] at lower high
  have real := move_pi (K:=K) (I:=I) rfl hK (Rat.le_of_lt vp)
    (zsquare (z*tail q r t*tilt q r t)) masses.1 masses.2 ⟨lower,high⟩
  have link := scaled_eq p u N j r t rfl rfl sum
  change wallisBelow ((K:Rat)*V) (((K+1:Nat):Rat)*tiltedTail q z r t) ∧ ¬wallisBelow (((K+1:Nat):Rat)*V) ((K:Rat)*tiltedTail q z r t) at real
  change scaledTail p u N j=tiltedTail q z r t at link
  rw [←link] at real
  refine ⟨real,fun M mesh=>?_⟩
  have im : I≤M := Nat.le_trans (show I≤B by dsimp only [B]; omega)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<2*N+1)) mesh)
  have mp : 0<M := by omega
  have fin := exp M (by rw [sum]; exact Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp only [B]; omega)) mesh)
  have rat := tilt_log a b r t M ap bp rp tp above mp
  dsimp only at rat
  rw [frac] at rat
  rw [←ge] at fin
  exact transfer_log rfl hK mp im rat fin.1 fin.2 normTr.1 normTr.2

/-- Two-sided comparability from z=√N through z=O(√(N ln N)), with
the shift at its original real value and the actual binomial tail event.
The constants do not depend on the parameters or the dyadic resolutions. -/
theorem comparable (H C : Nat) (hH : 0<H) :
    ∃ D, ∀ N, D≤N → ∀p u : UnitReal, Band H p → LowerSize N 1 u → UpperSize N C u →
    let r:=threshold p u N; let t:=N-r
    ∃j₀, ∀j, j₀≤j →
      let q:=lower p j; let z:=meshShift p u N r j; let V:=variance q r t
      (V≤128*scaledTail p u N j ∧ scaledTail p u N j≤2*V) ∧
      ∀ M, 2*N+1≤M →
        let l:=EndpointMedian.logRat M (tilt q r t); let g:=z^2/(2*V)
        Close 4 l g := by
  let C':=4*(C+1)
  obtain ⟨D₁,raw⟩:=ModerateAsymptotic.comparable H C' hH
  obtain ⟨D₂,rounds⟩:=ModerateAsymptotic.rounding H C' 1 hH (by decide)
  obtain ⟨D₃,prep⟩:=prepare H C 1 hH
  refine ⟨D₁+D₂+D₃+1,fun N hN p u band cond cap=>?_⟩
  let r:=threshold p u N
  let t:=N-r
  obtain ⟨rp,tp,sum,j₀,hj⟩:=prep N (by omega) p u band cond cap
  change 0<r at rp; change 0<t at tp; change r+t=N at sum
  refine ⟨j₀,fun j hi=>?_⟩
  let q:=lower p j
  let z:=meshShift p u N r j
  let V:=variance q r t
  let w:=excess q r t
  obtain ⟨a,b,ap,bp,compactA,compactB,frac,above,large,upper,zp,zN,zw,wz,_⟩:=hj j hi
  change (a:Rat)/((a+b:Nat):Rat)=q at frac
  change a*t≤b*r at above
  change 1*((a+b)^2*N)≤(b*r-a*t)^2 at large
  change (b*r-a*t)^2≤C'*((a+b)^2*N*LogScale.logFloor N) at upper
  change 0≤z at zp
  change (1:Rat)*N≤z^2 at zN
  change z≤(r:Rat)-(N:Rat)*q at zw
  change (r:Rat)-(N:Rat)*q≤z+1 at wz
  rw [←sum] at large upper zN zw wz
  rw [Nat.one_mul] at large
  rw [Rat.one_mul] at zN
  change z≤w at zw; change w≤z+1 at wz
  obtain ⟨cut,exp⟩:=raw a b r t (by omega) ap bp compactA compactB above large upper
  have nrm:=normalized a b r t ap bp rp tp above
  dsimp only at nrm; rw [frac] at nrm
  obtain ⟨vp,ve,we,ge,_⟩:=nrm
  change 0<V at vp; change V=_ at ve; change w=_ at we; change w^2/(2*V)=_ at ge
  have rnd:=rounds a b r t (by omega) ap bp compactA compactB above upper z zp zN (by rwa [←we]) (by rwa [←we])
  rw [←we,←ve] at rnd
  have normTr:=rounded_exp vp zp zw rnd.1
  have Pf:=prefactor (I:=1) (L:=tail q r t*tilt q r t) zp zw rnd.2
  have cmp₁ : tiltedTail q z r t≤numerator q r t := by simpa only [tiltedTail,numerator,w,Rat.mul_assoc] using Pf.1
  have cmp₂ : numerator q r t≤4*tiltedTail q z r t := by
    have id : (((1+1:Nat):Rat))^2=4 := by decide +kernel
    have c:=Pf.2; rw [id] at c
    change (1:Rat)^2*_≤4*_ at c
    simpa only [tiltedTail,numerator,w,Rat.mul_assoc,show (1:Rat)^2=1 by decide +kernel,Rat.one_mul] using c
  have low:=(le_iff a b r t 1 32 ap bp rp tp above).mp (by simpa only [Nat.one_mul] using cut.1)
  have upp:=(ge_iff a b r t 2 1 ap bp rp tp above).mp (by simpa only [Nat.one_mul] using cut.2)
  rw [frac] at low upp
  change (1:Rat)*V≤32*numerator q r t at low; change (1:Rat)*numerator q r t≤2*V at upp
  have link := scaled_eq p u N j r t rfl rfl sum
  change scaledTail p u N j=tiltedTail q z r t at link
  have comparison : V≤128*scaledTail p u N j ∧ scaledTail p u N j≤2*V := by
    rw [link]; constructor <;> grind -zetaDelta only
  refine ⟨comparison,fun M mesh=>?_⟩
  have mp : 0<M := by omega
  have fin:=exp M (by rwa [sum])
  have rat:=tilt_log a b r t M ap bp rp tp above mp
  dsimp only at rat; rw [frac] at rat
  rw [←ge] at fin
  have one := mesh_one (I:=1) (M:=M) (by omega) mp
  let l:=EndpointMedian.logRat M (tilt q r t)
  let g:=z^2/(2*V)
  let g₀:=w^2/(2*V)
  let A:=meshLog M ((r*(a+b))^r*(t*(a+b))^t)-meshLog M (((r+t)*a)^r*((r+t)*b)^t)
  change l≤A+1/(M:Rat) ∧ A≤l+1/(M:Rat) at rat
  change A≤g₀+2 ∧ g₀≤A+2 at fin
  change g≤g₀ ∧ (1:Rat)*(g₀-g)≤1 at normTr
  change Close 4 l g
  unfold Close; constructor <;> grind -zetaDelta only

end Bootstrap.RealModerate
