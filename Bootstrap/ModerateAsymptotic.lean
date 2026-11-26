import Bootstrap.MillsRatio
import Bootstrap.StirlingShape
import Bootstrap.FineLowerBalance

/-! Sharp moderate binomial deviations, with the Gaussian factor identified
by its convergent rational logarithms. Squaring removes irrational roots. -/
namespace Bootstrap.ModerateAsymptotic
open Bernoulli MillsRatio Wallis LogLikelihood

/-- Move a two-sided comparison through a multiplicative perturbation.
The generous internal precision handles three successive relative errors. -/
private theorem move_cut {K I A B X Y : Nat} (hK : 0<K) (scale : I=8*K+8)
    (bp : 0<B) (yp : 0<Y)
    (lo : I^2*(A*Y)≤(I+1)^2*(X*B)) (hi : I*(X*B)≤(I+1)*(A*Y))
    (cut : BelowPi (I*B) ((I+1)*A) ∧ ¬BelowPi ((I+1)*B) (I*A)) :
    BelowPi (K*Y) ((K+1)*X) ∧ ¬BelowPi ((K+1)*Y) (K*X) := by
  have ip : 0<I := by omega
  have slack : K*(I+1)^3≤(K+1)*I^3 := by rw [scale]; grind only
  have slack₂ : K*(I+1)^2≤(K+1)*I^2 := by rw [scale]; grind only
  constructor
  · obtain ⟨m,h⟩:=cut.1
    refine ⟨m,?_⟩
    let v:=(lower m).num
    let w:=(lower m).den
    change (I*B)*w<((I+1)*A)*v at h
    change (K*Y)*w<((K+1)*X)*v
    apply (Nat.mul_lt_mul_right (Nat.mul_pos bp (Nat.pow_pos ip (n:=3)))).mp
    calc
      _ = ((I*B)*w)*(K*Y*I^2) := by rw [Nat.pow_succ I 2]; ac_rfl
      _ < (((I+1)*A)*v)*(K*Y*I^2) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.mul_pos hK yp) (Nat.pow_pos ip))
      _ = (K*(I+1)*v)*(I^2*(A*Y)) := by ac_rfl
      _ ≤ (K*(I+1)*v)*((I+1)^2*(X*B)) := Nat.mul_le_mul_left _ lo
      _ = (K*(I+1)^3)*(v*X*B) := by rw [Nat.pow_succ (I+1) 2]; ac_rfl
      _ ≤ ((K+1)*I^3)*(v*X*B) := Nat.mul_le_mul_right _ slack
      _ = _ := by ac_rfl
  · rintro ⟨m,h⟩
    apply cut.2
    refine ⟨m,?_⟩
    let v:=(lower m).num
    let w:=(lower m).den
    change ((K+1)*Y)*w<(K*X)*v at h
    change ((I+1)*B)*w<(I*A)*v
    apply (Nat.mul_lt_mul_right (Nat.mul_pos (Nat.succ_pos K) yp)).mp
    have base : K*(I+1)^2≤(K+1)*I^2:=slack₂
    apply (Nat.mul_lt_mul_right ip).mp
    calc
      _ = (((K+1)*Y)*w)*((I+1)*B*I) := by ac_rfl
      _ < ((K*X)*v)*((I+1)*B*I) :=
        Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (Nat.mul_pos (by omega) bp) ip)
      _ = (K*(I+1)*v)*(I*(X*B)) := by ac_rfl
      _ ≤ (K*(I+1)*v)*((I+1)*(A*Y)) := Nat.mul_le_mul_left _ hi
      _ = (K*(I+1)^2)*(v*A*Y) := by rw [Nat.pow_two]; ac_rfl
      _ ≤ ((K+1)*I^2)*(v*A*Y) := Nat.mul_le_mul_right _ base
      _ = _ := by rw [Nat.pow_two]; ac_rfl

/-- All quantities except the tilted mean mass are elementary integers.
The lower and upper comparisons are uniform throughout the moderate
range once the two displayed error tests hold. -/
private theorem change_law {a b r t I : Nat} (above : a*t<b*r)
    (slope : I*(b*r-a*t)≤a*t) (prec : I*((a+b)*(a*t))≤(b*r-a*t)^2) :
    let N:=r+t; let W:=N^N; let P:=pointMass r t N r
    let A:=2*(r*t*P^2); let B:=N*W^2
    let G:=b*r-a*t; let T:=binomialTailWeight a b N r
    let X:=2*(G*T*(r^r*t^t))^2
    let Y:=N*a*b*(a^r*b^t*W)^2
    I^2*(A*Y)≤(I+1)^2*(X*B) ∧ I*(X*B)≤(I+1)*(A*Y) := by
  intro N W P A B G T X Y
  let L:=r^r*t^t
  let U:=a^r*b^t
  let F:=pointMass a b N r
  have tilt : F*L=P*U := by dsimp only [F,L,P,U,N]; simp only [pointMass_formula,Nat.add_sub_cancel_left]; ac_rfl
  have raw:=MillsRatio.relative a b r t I above prec
  change G*T≤b*r*F ∧ I*(b*r*F)≤(I+1)*(G*T) at raw
  have lo : I*(b*r*P*U)≤(I+1)*(G*T*L) := by
    calc _ = I*((b*r)*F)*L := by rw [show b*r*P*U=(b*r)*(P*U) by ac_rfl,←tilt]; ac_rfl
         _ ≤ ((I+1)*(G*T))*L := Nat.mul_le_mul_right _ raw.2
         _ = _ := by ac_rfl
  have hi : G*T*L≤b*r*P*U := Nat.le_trans (Nat.mul_le_mul_right _ raw.1)
    (Nat.le_of_eq (by rw [show b*r*F*L=(b*r)*(F*L) by ac_rfl,tilt]; ac_rfl))
  have atle : a*t ≤ b*r := Nat.le_of_lt above
  have dr : b*r=G+a*t := (Nat.sub_add_cancel atle).symm
  change I*G≤a*t at slope
  have top : I*(b*r)≤(I+1)*(a*t) := by
    rw [dr,Nat.mul_add,Nat.add_mul I 1,Nat.one_mul]; omega
  have psq:=Nat.pow_le_pow_left lo 2
  have qsq:=Nat.pow_le_pow_left hi 2
  rw [Nat.mul_pow I,Nat.mul_pow (I+1)] at psq
  let D:=2*N*W^2
  have prod : A*Y=D*((a*t)*(b*r)*(P*U)^2) := by
    dsimp only [A,Y,D,U]; simp only [Nat.mul_pow]; ac_rfl
  have prod' : X*B=D*(G*T*L)^2 := by dsimp only [X,B,D,L]; ac_rfl
  rw [prod,prod']
  constructor
  · calc
      _ = D*(I^2*((a*t)*(b*r)*(P*U)^2)) := by ac_rfl
      _ ≤ D*(I^2*((b*r)*(b*r)*(P*U)^2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ atle)))
      _ = D*(I^2*(b*r*P*U)^2) := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ D*((I+1)^2*(G*T*L)^2) := Nat.mul_le_mul_left _ psq
      _ = _ := by ac_rfl
  · calc
      _ = D*(I*(G*T*L)^2) := by ac_rfl
      _ ≤ D*(I*(b*r*P*U)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ qsq)
      _ = D*((I*(b*r))*((b*r)*(P*U)^2)) := by simp only [Nat.pow_two]; ac_rfl
      _ ≤ D*(((I+1)*(a*t))*((b*r)*(P*U)^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ top)
      _ = _ := by ac_rfl


/-- Uniform scalar estimates in the range w² ≤ C N log N.
Here w=G/(a+b), r is the integer threshold and N=r+t. -/
private theorem moderate_window (H C I R : Nat) (hH : 0<H) (hI : 0<I) :
    ∃ D, ∀ a b r t, D≤r+t → 0<a → 0<b → a+b≤H*a → a+b≤H*b →
      let N:=r+t; let G:=b*r-a*t; let S:=a+b
      a*t≤b*r → G^2≤C*(S^2*N*LogScale.logFloor N) →
      R≤r ∧ R≤t ∧ I*G≤a*t ∧ G≤N*a ∧ 2*G≤N*b ∧
      (I:Rat)*(3*(N:Rat)*(((G:Rat)/((N*a:Nat):Rat))^3+((G:Rat)/((N*b:Nat):Rat))^3))≤1 := by
  let W:=2*(C+1)*H
  let B:=96*W^3*I+2*H*I*W+2*W+1
  obtain ⟨D,window⟩:=FineLowerBalance.square_window B
  refine ⟨D+2*H*R+1,?_⟩
  intro a b r t hd ha hb za zb N G S above upper
  let u:=FineLower.shiftScale N
  let l:=LogScale.logFloor N
  have np : 0<N := by dsimp only [N]; omega
  have sp : 0<S := by dsimp only [S]; omega
  obtain ⟨lp,_,big,sq,ds,_⟩:=window N (by dsimp only [N]; omega)
  change B*l≤u at big
  change u^2*l≤4*N at sq
  change N≤16*(u^2*l) at ds
  have bu : B≤u:=Nat.le_trans (Nat.le_mul_of_pos_right _ lp) big
  have up : 0<u := by dsimp only [B] at bu; omega
  have ge : G+a*t=b*r:=Nat.sub_add_cancel above
  have gscale : G*u≤(2*(C+1))*(S*N) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [Nat.mul_pow G]
    calc
      _ ≤ (C*(S^2*N*l))*u^2 := Nat.mul_le_mul_right _ upper
      _ = (C*(S^2*N))*(u^2*l) := by ac_rfl
      _ ≤ (C*(S^2*N))*(4*N) := Nat.mul_le_mul_left _ sq
      _ ≤ _ := by grind only
  have shift (v : Nat) (law : S≤H*v) : G*u≤W*(N*v) := by
    calc _ ≤ _ := gscale
         _ ≤ (2*(C+1))*((H*v)*N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ law)
         _ = _ := by dsimp only [W]; ac_rfl
  have shrink (v : Nat) (law : S≤H*v) : 2*G≤N*v := by
    apply (Nat.mul_le_mul_right_iff up).mp
    calc _ = 2*(G*u) := by ac_rfl
         _ ≤ 2*(W*(N*v)) := Nat.mul_le_mul_left _ (shift v law)
         _ = (N*v)*(2*W) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp only [B] at bu; omega)
  have gsmall:=shrink b zb
  have sr : N*a+G=S*r := by dsimp only [N,S] at *; grind only
  have st : S*t+G=N*b := by dsimp only [N,S] at *; grind only
  have rr : N≤H*r := by
    apply (Nat.mul_le_mul_left_iff ha).mp
    calc _ ≤ S*r := by rw [←sr,Nat.mul_comm a N]; omega
         _ ≤ (H*a)*r := Nat.mul_le_mul_right _ za
         _ = _ := by ac_rfl
  have tt : N≤(2*H)*t := by
    apply (Nat.mul_le_mul_left_iff hb).mp
    calc _ ≤ 2*(S*t) := by rw [Nat.mul_comm b N]; omega
         _ ≤ 2*((H*b)*t) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ zb)
         _ = _ := by ac_rfl
  have cut : 2*H*R≤N := by dsimp only [N]; omega
  have rr' : R≤r := (Nat.mul_le_mul_left_iff hH).mp (Nat.le_trans (Nat.le_trans
    (Nat.mul_le_mul_right _ (by omega : H≤2*H)) cut) rr)
  have tt' : R≤t := (Nat.mul_le_mul_left_iff (by omega : 0<2*H)).mp (Nat.le_trans cut tt)
  have slope : I*G≤a*t := by
    apply (Nat.mul_le_mul_right_iff up).mp
    calc
      _ = I*(G*u) := by ac_rfl
      _ ≤ I*(W*(N*a)) := Nat.mul_le_mul_left _ (shift a za)
      _ = (I*W*a)*N := by ac_rfl
      _ ≤ (I*W*a)*((2*H)*t) := Nat.mul_le_mul_left _ tt
      _ = (a*t)*(2*H*I*W) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp only [B] at bu; omega)
  refine ⟨rr',tt',slope,Nat.le_trans (by omega : G≤2*G) (shrink a za),gsmall,?_⟩
  have nr : I*N≤8*(u*u)*(2*I*l) := by
    calc _ ≤ I*(16*(u^2*l)) := Nat.mul_le_mul_left _ ds
         _ = _ := by grind only
  have room : 48*W^3*(2*I*l)≤u := by
    apply Nat.le_trans _ big
    calc _ = (96*W^3*I)*l := by grind only
         _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [B]; omega)
  have herr:=cubic_budget (I*N) (N*a) (N*b) G u (2*I*l) W up (Nat.mul_pos np ha)
    (Nat.mul_pos np hb) nr (shift a za) (shift b zb) room
  simp only [Rat.natCast_mul] at herr ⊢
  grind only


private theorem relative_log {x y c f : Rat} {k i : Nat} (kp : 0<k) (ik : 2*k≤i)
    (lo : y-(c+f)≤x) (hi : x≤y+(c+f)) (cb : (i:Rat)*c≤1) (fb : (i:Rat)*f≤1) :
    (k:Rat)*(x-y)≤1 ∧ (k:Rat)*(y-x)≤1 := by
  have kpos : (0:Rat)<k:=by exact_mod_cast kp
  have id : 2*(k:Rat)≤i:=by exact_mod_cast ik
  have max : (k:Rat)*(c+f)≤1 := by
    by_cases nn : 0≤c+f
    · have scale:=Rat.mul_le_mul_of_nonneg_right id nn
      grind only
    · have neg:=Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp nn)) (Rat.le_of_lt kpos)
      grind only
  have h₁:=Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt kpos)
  have h₂:=Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt kpos)
  constructor <;> grind only

set_option maxHeartbeats 600000 in
/-- Dividing the tail probability by sqrt(V)/w and multiplying by the
positive tilt makes the squared ratio tend to 1/(2π). The second conclusion
identifies the logarithm of this tilt with w²/(2V), to arbitrary accuracy.
All estimates are uniform in p over the specified compact interval. -/
theorem sharp
    (H C K : Nat) (hH : 0<H) (hK : 0<K) :
    ∃ D J, ∀ a b r t, D≤r+t → 0<a → 0<b → a+b≤H*a → a+b≤H*b →
      let N:=r+t; let G:=b*r-a*t; let S:=a+b
      a*t≤b*r → J*(S^2*N)≤G^2 → G^2≤C*(S^2*N*LogScale.logFloor N) →
      let T:=binomialTailWeight a b N r
      let num:=2*(G*T*(r^r*t^t))^2
      let den:=N*a*b*(a^r*b^t*N^N)^2
      (BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi ((K+1)*den) (K*num)) ∧
      ∀ M, J*(2*N+1)≤M →
        let logTilt:=meshLog M ((r*S)^r*(t*S)^t)-meshLog M ((N*a)^r*(N*b)^t)
        let gaussian:=(G:Rat)^2/(2*(N:Rat)*a*b)
        (K:Rat)*(logTilt-gaussian)≤1 ∧ (K:Rat)*(gaussian-logTilt)≤1 := by
  let I:=8*K+8
  have ip : 0<I := by dsimp [I]; omega
  obtain ⟨R,wall⟩:=StirlingShape.mode_wallis I ip
  obtain ⟨D,scalar⟩:=moderate_window H C I (R+1) hH ip
  refine ⟨D+1,I,?_⟩
  intro a b r t hd ha hb za zb N G S above lower upper T num den
  have np : 0<N := by dsimp only [N]; omega
  have sp : 0<S:=by dsimp only [S]; omega
  obtain ⟨rr,tt,slope,ga,gb,cubic⟩:=scalar a b r t (by omega) ha hb za zb above upper
  have hr : 0<r := by omega
  have ht : 0<t := by omega
  have posg : 0<G^2 := Nat.lt_of_lt_of_le (Nat.mul_pos ip (Nat.mul_pos (Nat.pow_pos sp) np)) lower
  have drift : a*t<b*r := by
    by_cases eq : a*t=b*r
    · dsimp only [G] at posg; rw [eq,Nat.sub_self] at posg; contradiction
    · omega
  have precision : I*((a+b)*(a*t))≤G^2 := by
    apply Nat.le_trans _ lower
    apply Nat.mul_le_mul_left
    change S*(a*t)≤S^2*N
    have atle:=Nat.mul_le_mul (show a≤S by dsimp only [S]; omega) (show t≤N by dsimp only [N]; omega)
    exact Nat.le_trans (Nat.mul_le_mul_left S atle) (Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl))
  obtain ⟨l,h⟩:=change_law drift slope precision
  have out:=move_cut (X:=num) (Y:=den) hK (Eq.refl I) (Nat.mul_pos np (Nat.pow_pos (Nat.pow_pos np)))
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos np ha) hb)
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb)) (Nat.pow_pos np))))
    l h (wall r t (by omega) (by omega))
  refine ⟨out,?_⟩
  intro M mesh l q
  have Mpos : 0<M := Nat.lt_of_lt_of_le (Nat.mul_pos ip (by omega)) mesh
  have result:=gaussian_mesh M a b r t Mpos ha hb hr ht above ga gb
  let cc:=3*(N:Rat)*(((G:Rat)/((N*a:Nat):Rat))^3+((G:Rat)/((N*b:Nat):Rat))^3)
  let fin:=(2*(N:Rat)+1)*(1/(M:Rat))
  change q-(cc+fin)≤l ∧ l≤q+(cc+fin) at result
  change (I:Rat)*cc≤1 at cubic
  have mc : (I:Rat)*(2*(N:Rat)+1)≤(M:Rat) := by exact_mod_cast mesh
  have mpos : (0:Rat)<M := by exact_mod_cast Mpos
  have δpos : (0:Rat)<1/(M:Rat):=(Rat.lt_div_iff mpos).mpr (by grind)
  have de:=Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt mpos)
  have ef:=Rat.mul_le_mul_of_nonneg_right mc (Rat.le_of_lt δpos)
  have cap : (I:Rat)*fin≤1 := by dsimp only [fin]; grind only
  have doubled : (2*K:Nat) ≤ I := by dsimp only [I]; omega
  exact relative_log hK doubled result.1 result.2 cubic cap


private theorem rough_mode {A B : Nat}
    (cut : BelowPi B (2*A) ∧ ¬BelowPi (2*B) A) : B≤8*A ∧ A≤B := by
  have hb:=(central_wallis_enclosure 1 (by decide) B (2*A)).2 cut.1
  change B*4<2*A*16 at hb
  constructor
  · omega
  · apply Nat.le_of_not_gt
    intro h
    apply cut.2
    refine ⟨0,?_⟩
    change 2*B*1<A*2
    omega

/-- The two-sided comparability estimate in Eq. (bin) starts at w=√N.
The integer bracket below bounds the square of the normalized, tilted
tail between 1/64 and 1. The logarithm of the tilt has the same uniform
Gaussian expansion, to within a fixed additive constant. -/
theorem comparable (H C : Nat) (hH : 0<H) :
    ∃ D, ∀ a b r t, D≤r+t → 0<a → 0<b → a+b≤H*a → a+b≤H*b →
      let N:=r+t; let G:=b*r-a*t; let S:=a+b
      a*t≤b*r → S^2*N≤G^2 → G^2≤C*(S^2*N*LogScale.logFloor N) →
      let T:=binomialTailWeight a b N r
      let num:=2*(G*T*(r^r*t^t))^2
      let den:=N*a*b*(a^r*b^t*N^N)^2
      (den≤32*num ∧ num≤2*den) ∧
      ∀ M, 2*N+1≤M →
        let logTilt:=meshLog M ((r*S)^r*(t*S)^t)-meshLog M ((N*a)^r*(N*b)^t)
        let gaussian:=(G:Rat)^2/(2*(N:Rat)*a*b)
        logTilt≤gaussian+2 ∧ gaussian≤logTilt+2 := by
  obtain ⟨R,wall⟩:=StirlingShape.mode_wallis 1 (by decide)
  obtain ⟨D,prep⟩:=moderate_window H C 1 (R+1) hH (by decide)
  refine ⟨D+1,?_⟩
  intro a b r t hd ha hb za zb N G S above minG maxG T X Y
  have np : 0<N := by dsimp only [N]; omega
  have sp : 0<S := by dsimp only [S]; omega
  obtain ⟨rr,tt,slope,ga,gb,cube⟩:=prep a b r t (by omega) ha hb za zb above maxG
  have hr : 0<r := by omega
  have ht : 0<t := by omega
  have gp : 0<G^2 := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos sp) np) minG
  have drift : a*t<b*r := by
    by_cases eq : a*t=b*r
    · dsimp only [G] at gp; rw [eq,Nat.sub_self] at gp; contradiction
    · omega
  have prec : 1*((a+b)*(a*t))≤G^2 := by
    rw [Nat.one_mul]
    apply Nat.le_trans _ minG
    have al:=Nat.mul_le_mul (show a≤S by dsimp only [S]; omega) (show t≤N by dsimp only [N]; omega)
    exact Nat.le_trans (Nat.mul_le_mul_left S al) (Nat.le_of_eq (by rw [Nat.pow_two]; ac_rfl))
  let A:=2*(r*t*(pointMass r t N r)^2)
  let B:=N*(N^N)^2
  obtain ⟨lo,hi⟩:=change_law drift slope prec
  change 1^2*(A*Y)≤(1+1)^2*(X*B) at lo
  change 1*(X*B)≤(1+1)*(A*Y) at hi
  have wall':=wall r t (by omega) (by omega)
  change BelowPi (1*B) ((1+1)*A) ∧ ¬BelowPi ((1+1)*B) (1*A) at wall'
  obtain ⟨left,right⟩:=rough_mode (by simpa only [Nat.one_mul] using wall')
  have bp : 0<B:=Nat.mul_pos np (Nat.pow_pos (Nat.pow_pos np))
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (Nat.mul_le_mul_right_iff bp).mp
    calc _ = B*Y := Nat.mul_comm ..
         _ ≤ (8*A)*Y := Nat.mul_le_mul_right _ left
         _ = 8*(1^2*(A*Y)) := by simp only [Nat.one_pow,Nat.one_mul]; ac_rfl
         _ ≤ 8*((1+1)^2*(X*B)) := Nat.mul_le_mul_left _ lo
         _ = _ := by rw [show 32=8*(1+1)^2 by decide]; ac_rfl
  · apply (Nat.mul_le_mul_right_iff bp).mp
    calc _ = 1*(X*B) := (Nat.one_mul _).symm
         _ ≤ (1+1)*(A*Y) := hi
         _ ≤ (1+1)*(B*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ right)
         _ = _ := by ac_rfl
  · intro M mesh l q
    have mp : 0<M := by omega
    have raw:=gaussian_mesh M a b r t mp ha hb hr ht above ga gb
    let cc:=3*(N:Rat)*(((G:Rat)/((N*a:Nat):Rat))^3+((G:Rat)/((N*b:Nat):Rat))^3)
    let fin:=(2*(N:Rat)+1)*(1/(M:Rat))
    change q-(cc+fin)≤l ∧ l≤q+(cc+fin) at raw
    change (1:Rat)*cc≤1 at cube
    have mc : 2*(N:Rat)+1≤(M:Rat) := by exact_mod_cast mesh
    have mpos : (0:Rat)<M:=by exact_mod_cast mp
    have δpos : (0:Rat)<1/(M:Rat):=(Rat.lt_div_iff mpos).mpr (by grind)
    have de:=Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt mpos)
    have ef:=Rat.mul_le_mul_of_nonneg_right mc (Rat.le_of_lt δpos)
    have bound : fin≤1 := by dsimp only [fin]; grind only
    have both : l≤q+2 ∧ q≤l+2 := by
      clear hd ha hb za zb above minG maxG gp ga gb slope rr tt drift prec lo hi wall' left right
      constructor <;> grind only
    exact both


private theorem round_error {w z V : Rat} {K : Nat}
    (wn : 0≤z) (lo : z≤w) (hi : w≤z+1) (rate : (K:Rat)*w≤V) (far : (K:Rat)≤z) :
    (K:Rat)*(w^2-z^2)≤2*V ∧ (K:Rat)*w≤((K+1:Nat):Rat)*z := by
  have wp : 0≤w:=Rat.le_trans wn lo
  have dk : w-z≤1:=by grind only
  have sum : 0≤w+z:=by grind only
  have dif:=Rat.mul_le_mul_of_nonneg_right dk sum
  have kn : (0:Rat)≤K:=Rat.natCast_nonneg
  have step:=Rat.mul_le_mul_of_nonneg_left (show w^2-z^2≤2*w by grind only) kn
  have rel:=Rat.mul_le_mul_of_nonneg_left hi kn
  simp only [Rat.natCast_add,Rat.natCast_ofNat]
  constructor <;> grind only

/-- Replacing w=r−Np by the unrounded deviation z (where r=ceil(Np+z))
has vanishing effect both on the Gaussian exponent and on the tail prefactor. -/
theorem rounding (H C K : Nat) (hH : 0<H) (hK : 0<K) :
    ∃ D, ∀ a b r t, D≤r+t → 0<a → 0<b → a+b≤H*a → a+b≤H*b →
      let N:=r+t; let S:=a+b; let G:=b*r-a*t
      a*t≤b*r → G^2≤C*(S^2*N*LogScale.logFloor N) →
      let w:=(G:Rat)/(S:Rat); let V:=((N*a*b:Nat):Rat)/(S:Rat)^2
      ∀ z : Rat, 0≤z → (N:Rat)≤z^2 → z≤w → w≤z+1 →
        (K:Rat)*(w^2-z^2)≤2*V ∧ (K:Rat)*w≤((K+1:Nat):Rat)*z := by
  let I:=K*H
  obtain ⟨D,prep⟩:=moderate_window H C I 1 hH (Nat.mul_pos hK hH)
  refine ⟨D+K^2+1,?_⟩
  intro a b r t hd ha hb za zb N S G ab upper w V z zp zn lo hi
  have sp : 0<S := by dsimp only [S]; omega
  have srp : (0:Rat)<S := Rat.natCast_pos.mpr sp
  have sqpos : (0:Rat)<(S:Rat)^2:=Rat.pow_pos srp
  apply round_error zp lo hi
  · have slope:=(prep a b r t (by omega) ha hb za zb ab upper).2.2.1
    have scal : K*G*S≤N*a*b := by
      calc _ ≤ K*G*(H*b) := Nat.mul_le_mul_left _ zb
           _ = (I*G)*b := by dsimp only [I]; ac_rfl
           _ ≤ (a*t)*b := Nat.mul_le_mul_right _ slope
           _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm N a]; exact Nat.mul_le_mul_left _ (by dsimp only [N]; omega))
    have spec:=Rat.div_mul_cancel (a:=(G:Rat)) (Rat.ne_of_gt srp)
    have vspec:=Rat.div_mul_cancel (a:=((N*a*b:Nat):Rat)) (Rat.ne_of_gt sqpos)
    have nat : (K:Rat)*G*S≤((N*a*b:Nat):Rat) := by exact_mod_cast scal
    apply Rat.le_of_mul_le_mul_right (c:=(S:Rat)^2) _ sqpos
    change w*(S:Rat)=(G:Rat) at spec
    change V*(S:Rat)^2=((N*a*b:Nat):Rat) at vspec
    calc _ = (K:Rat)*(w*S)*S := by grind only
         _ ≤ _ := by rw [spec,vspec]; exact nat
  · have kn : (0:Rat)≤K:=Rat.natCast_nonneg
    have ks : (K:Rat)^2 ≤ (N:Rat) := by exact_mod_cast (show K^2≤N by dsimp [N]; omega)
    apply Rat.not_lt.mp
    intro less
    have eq : z^2<(K:Rat)^2 := by
      have ap : 0<z+(K:Rat) := by have:=Rat.natCast_pos.mpr hK; grind only
      have dif:=Rat.mul_lt_mul_of_pos_right less ap
      grind only
    exact Rat.not_lt.mpr (Rat.le_trans ks zn) eq

end Bootstrap.ModerateAsymptotic
