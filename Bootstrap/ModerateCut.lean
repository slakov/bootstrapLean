import Bootstrap.RealLate
import Bootstrap.ModerateAsymptotic

/-! Normalization of the Wallis cuts for moderate binomial deviations.
The likelihood ratio uses the empirical Bernoulli parameter r/(r+t). -/
namespace Bootstrap.ModerateCut
open Bernoulli ProductPolynomial Wallis LateInfections.Real

def variance (q : Rat) (r t : Nat) : Rat := ((r+t:Nat):Rat)*q*(1-q)
def excess (q : Rat) (r t : Nat) : Rat := r-((r+t:Nat):Rat)*q
noncomputable def tail (q : Rat) (r t : Nat) : Rat :=
  eval q (r+t) (fun s => r≤ones (r+t) s)

def tilt (q : Rat) (r t : Nat) : Rat :=
  let N : Rat := ((r+t:Nat):Rat)
  (((r:Rat)/N)^r*((t:Rat)/N)^t)/(q^r*(1-q)^t)

noncomputable def numerator (q : Rat) (r t : Nat) : Rat :=
  2*(excess q r t*tail q r t*tilt q r t)^2

private theorem product_pow (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,Rat.pow_succ x,Rat.pow_succ y,ih]; grind only

private theorem parts {x y : Rat} {A B m r t : Nat} (left : (m:Rat)*x=(A:Rat))
    (right : (m:Rat)*y=(B:Rat)) :
    (x^r*y^t)*(m:Rat)^(r+t)=((A^r*B^t:Nat):Rat) := by
  have mPow : (m:Rat)^(r+t)=(m:Rat)^r*(m:Rat)^t := by
    rw [←Rat.natCast_pow,Nat.pow_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow]
  rw [mPow,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,←left,←right,
    product_pow (m:Rat) x,product_pow (m:Rat) y]; grind only

private theorem shared_scale (a b r t : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) :
    let N := r+t
    let q := (a:Rat)/((a+b:Nat):Rat)
    ∃ f : Rat, 0<f ∧ f*variance q r t=((N*a*b*(a^r*b^t*N^N)^2:Nat):Rat) ∧
      f*numerator q r t=((2*((b*r-a*t)*binomialTailWeight a b N r*(r^r*t^t))^2:Nat):Rat) := by
  let N := r+t
  let S := a+b
  let q := (a:Rat)/(S:Rat)
  let Z : Rat := (S:Rat)^N
  let W : Rat := (N:Rat)^N
  let B : Rat := ((a^r*b^t:Nat):Rat)
  let D := B*W
  let G : Rat := ((b*r-a*t:Nat):Rat)
  let A : Rat := ((r^r*t^t:Nat):Rat)
  let U := q^r*(1-q)^t
  let V := ((r:Rat)/N)^r*((t:Rat)/N)^t
  have sp : 0<(S:Rat) := Rat.natCast_pos.mpr (by dsimp [S]; omega)
  have np : 0<(N:Rat) := Rat.natCast_pos.mpr (by dsimp [N]; omega)
  have se : (S:Rat)=(a:Rat)+b := Rat.natCast_add ..
  have ne : (N:Rat)=(r:Rat)+t := Rat.natCast_add ..
  have sq : (S:Rat)*q=(a:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have sc : (S:Rat)*(1-q)=(b:Rat) := by grind only
  have qp : 0<q := by
    apply Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) _ (Rat.le_of_lt sp)
    rw [Rat.mul_zero,sq]; exact Rat.natCast_pos.mpr ha
  have qc : 0<1-q := by
    apply Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) _ (Rat.le_of_lt sp)
    rw [Rat.mul_zero,sc]; exact Rat.natCast_pos.mpr hb
  have up : 0<U := Rat.mul_pos (Rat.pow_pos qp) (Rat.pow_pos qc)
  have den : U*Z=B := parts sq sc
  have vn (z : Nat) : (N:Rat)*((z:Rat)/N)=(z:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt np)
  have num : V*W=A := parts (vn r) (vn t)
  have tv : tilt q r t*U=V := Rat.div_mul_cancel (Rat.ne_of_gt up)
  have mass : Z*tail q r t=(binomialTailWeight a b N r:Rat) := eval_eq_weight a b N (by omega) _
  have posB : 0<B := Rat.natCast_pos.mpr (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb))
  have posD := Rat.mul_pos posB (Rat.pow_pos (n:=N) np)
  have ge : G+(a:Rat)*t=(b:Rat)*r := by dsimp only [G]; exact_mod_cast Nat.sub_add_cancel above
  have ez : (S:Rat)*excess q r t=G := by
    unfold excess; change (S:Rat)*((r:Rat)-(N:Rat)*q)=G
    rw [show (S:Rat)*((r:Rat)-(N:Rat)*q)=(S:Rat)*r-(N:Rat)*((S:Rat)*q) by grind only,sq,ne,se]
    grind only
  have var : ((S:Rat)*(S:Rat))*variance q r t=((N*a*b:Nat):Rat) := by
    unfold variance
    change ((S:Rat)*(S:Rat))*((N:Rat)*q*(1-q))=_
    rw [show ((S:Rat)*(S:Rat))*((N:Rat)*q*(1-q))=(N:Rat)*((S:Rat)*q)*((S:Rat)*(1-q)) by grind only,sq,sc]
    simp only [Rat.natCast_mul]
  have drep : D=((a^r*b^t*N^N:Nat):Rat) := by dsimp only [D,B,W]; rw [Rat.natCast_mul _ (N^N),Rat.natCast_pow]
  let f := ((S:Rat)*D)^2
  refine ⟨f,Rat.pow_pos (Rat.mul_pos sp posD),?_,?_⟩
  · change ((S:Rat)*D)^2*variance q r t=_
    rw [show ((S:Rat)*D)^2*variance q r t=(((S:Rat)*(S:Rat))*variance q r t)*D^2 by rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; grind only,
      var,drep,Rat.natCast_mul _ (_^2),Rat.natCast_pow]
  · have coef : ((S:Rat)*D)*(excess q r t*tail q r t*tilt q r t)=G*(binomialTailWeight a b N r:Rat)*A := by
      rw [show D=(U*Z)*W by rw [den]]
      rw [show ((S:Rat)*(U*Z*W))*(excess q r t*tail q r t*tilt q r t)=
        ((S:Rat)*excess q r t)*(Z*tail q r t)*((tilt q r t*U)*W) by grind only,ez,mass,tv,num]
    change ((S:Rat)*D)^2*(2*(excess q r t*tail q r t*tilt q r t)^2)=_
    rw [show ((S:Rat)*D)^2*(2*(excess q r t*tail q r t*tilt q r t)^2)=
      2*(((S:Rat)*D)*(excess q r t*tail q r t*tilt q r t))^2 by rw [product_pow]; grind only,coef]
    dsimp only [G,A,N]
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]

/-- Clearing the common strictly positive denominator preserves each cut
in the rational construction of π. -/
theorem pi_iff (a b r t K J : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) :
    let N := r+t
    let q := (a:Rat)/((a+b:Nat):Rat)
    BelowPi (K*(N*a*b*(a^r*b^t*N^N)^2)) (J*(2*((b*r-a*t)*binomialTailWeight a b N r*(r^r*t^t))^2)) ↔
      wallisBelow ((K:Rat)*variance q r t) ((J:Rat)*numerator q r t) := by
  obtain ⟨f,pos,de,nu⟩ := shared_scale a b r t ha hb hr ht above
  dsimp only
  constructor <;> rintro ⟨m,cut⟩ <;> refine ⟨m,?_⟩
  · have h : (K:Rat)*(( (r+t)*a*b*(a^r*b^t*(r+t)^(r+t))^2:Nat):Rat)*((lower m).den:Rat) <
        (J:Rat)*((2*((b*r-a*t)*binomialTailWeight a b (r+t) r*(r^r*t^t))^2:Nat):Rat)*((lower m).num:Rat) := by exact_mod_cast cut
    rw [←de,←nu] at h
    apply Rat.lt_of_mul_lt_mul_left (c:=f) _ (Rat.le_of_lt pos)
    grind only
  · have h := Rat.mul_lt_mul_of_pos_left cut pos
    have cmp : (K:Rat)*(f*variance ((a:Rat)/((a+b:Nat):Rat)) r t)*((lower m).den:Rat) <
        (J:Rat)*(f*numerator ((a:Rat)/((a+b:Nat):Rat)) r t)*((lower m).num:Rat) := by grind only
    rw [de,nu] at cmp
    exact_mod_cast cmp

theorem le_iff (a b r t K J : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) :
    let N := r+t
    let q := (a:Rat)/((a+b:Nat):Rat)
    K*(N*a*b*(a^r*b^t*N^N)^2)≤J*(2*((b*r-a*t)*binomialTailWeight a b N r*(r^r*t^t))^2) ↔
      (K:Rat)*variance q r t≤(J:Rat)*numerator q r t := by
  obtain ⟨f,pos,de,nu⟩ := shared_scale a b r t ha hb hr ht above
  dsimp only
  constructor
  · intro cut
    have h : (K:Rat)*(( (r+t)*a*b*(a^r*b^t*(r+t)^(r+t))^2:Nat):Rat)≤
        (J:Rat)*((2*((b*r-a*t)*binomialTailWeight a b (r+t) r*(r^r*t^t))^2:Nat):Rat) := by exact_mod_cast cut
    rw [←de,←nu] at h
    apply Rat.le_of_mul_le_mul_right (c:=f) _ pos
    grind only
  · intro cut
    have h := Rat.mul_le_mul_of_nonneg_left cut (Rat.le_of_lt pos)
    have cmp : (K:Rat)*(f*variance ((a:Rat)/((a+b:Nat):Rat)) r t)≤
        (J:Rat)*(f*numerator ((a:Rat)/((a+b:Nat):Rat)) r t) := by grind only
    rw [de,nu] at cmp
    exact_mod_cast cmp

theorem ge_iff (a b r t K J : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) :
    let N := r+t
    let q := (a:Rat)/((a+b:Nat):Rat)
    J*(2*((b*r-a*t)*binomialTailWeight a b N r*(r^r*t^t))^2)≤K*(N*a*b*(a^r*b^t*N^N)^2) ↔
      (J:Rat)*numerator q r t≤(K:Rat)*variance q r t := by
  obtain ⟨f,pos,de,nu⟩ := shared_scale a b r t ha hb hr ht above
  dsimp only
  constructor
  · intro cut
    have h : (J:Rat)*((2*((b*r-a*t)*binomialTailWeight a b (r+t) r*(r^r*t^t))^2:Nat):Rat)≤
        (K:Rat)*(( (r+t)*a*b*(a^r*b^t*(r+t)^(r+t))^2:Nat):Rat) := by exact_mod_cast cut
    rw [←de,←nu] at h
    apply Rat.le_of_mul_le_mul_right (c:=f) _ pos
    grind only
  · intro cut
    have h := Rat.mul_le_mul_of_nonneg_left cut (Rat.le_of_lt pos)
    have cmp : (J:Rat)*(f*numerator ((a:Rat)/((a+b:Nat):Rat)) r t)≤
        (K:Rat)*(f*variance ((a:Rat)/((a+b:Nat):Rat)) r t) := by grind only
    rw [de,nu] at cmp
    exact_mod_cast cmp

theorem normalized (a b r t : Nat) (ha : 0<a) (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (above : a*t≤b*r) :
    let N:=r+t; let S:=a+b; let q:Rat:=(a:Rat)/S
    let G:=b*r-a*t
    let V:=variance q r t
    let w:=excess q r t
    0<V ∧ V=((N*a*b:Nat):Rat)/(S:Rat)^2 ∧ w=(G:Rat)/S ∧
    w^2/(2*V)=(G:Rat)^2/(2*(N:Rat)*a*b) ∧
      tilt q r t*(((N*a)^r*(N*b)^t:Nat):Rat)=(((r*S)^r*(t*S)^t:Nat):Rat) := by
  intro N S q G V w
  have sp:=Rat.natCast_pos.mpr (show 0<S by dsimp [S]; omega)
  have np:=Rat.natCast_pos.mpr (show 0<N by dsimp [N]; omega)
  have ss : 0<(S:Rat)^2:=Rat.pow_pos sp
  have spn := Rat.ne_of_gt sp
  have sq : (S:Rat)*q=(a:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel spn
  have qe : (S:Rat)*(1-q)=(b:Rat) := by
    have s : (S:Rat)=(a:Rat)+b := Rat.natCast_add ..; grind only
  have vp : 0<V := by
    have pp : 0<q := Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) (by rw [Rat.mul_zero,sq]; exact Rat.natCast_pos.mpr ha) (Rat.le_of_lt sp)
    have hp : 0<1-q := Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) (by rw [Rat.mul_zero,qe]; exact Rat.natCast_pos.mpr hb) (Rat.le_of_lt sp)
    exact Rat.mul_pos (Rat.mul_pos np pp) hp
  have vert : V*(S:Rat)^2=((N*a*b:Nat):Rat) := by
    change ((N:Rat)*q*(1-q))*(S:Rat)^2=_
    rw [show ((N:Rat)*q*(1-q))*(S:Rat)^2=(N:Rat)*((S:Rat)*q)*((S:Rat)*(1-q)) by grind only,sq,qe]
    simp only [Rat.natCast_mul]
  have ve : V=((N*a*b:Nat):Rat)/(S:Rat)^2 := by
    rw [←vert]; exact (Rat.mul_div_cancel (Rat.ne_of_gt ss)).symm
  have we : w*(S:Rat)=(G:Rat) := by
    have gap : (G:Rat)+(a:Rat)*t=(b:Rat)*r := by dsimp only [G]; exact_mod_cast Nat.sub_add_cancel above
    have s : (S:Rat)=(a:Rat)+b := Rat.natCast_add ..
    have n : (N:Rat)=(r:Rat)+t := Rat.natCast_add ..
    change ((r:Rat)-(N:Rat)*q)*(S:Rat)=_
    rw [show ((r:Rat)-(N:Rat)*q)*(S:Rat)=(r:Rat)*S-(N:Rat)*((S:Rat)*q) by grind only,sq,s,n]; grind only
  have we' : w=(G:Rat)/S := by simpa only [Rat.mul_div_cancel spn] using congrArg (fun z : Rat=>z/S) we
  have v2 := Rat.mul_pos (by decide : (0:Rat)<2) vp
  have ap:=Rat.natCast_pos.mpr ha
  have bp:=Rat.natCast_pos.mpr hb
  have pos := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<2) np) ap) bp
  have gauss : w^2/(2*V)=(G:Rat)^2/(2*(N:Rat)*a*b) := by
    have g₁:=Rat.div_mul_cancel (a:=w^2) (Rat.ne_of_gt v2)
    have g₂:=Rat.div_mul_cancel (a:=(G:Rat)^2) (Rat.ne_of_gt pos)
    have mul : w^2/(2*V)*(2*(N:Rat)*a*b)=(G:Rat)^2 := by
      rw [show 2*(N:Rat)*a*b=(2*V)*(S:Rat)^2 by rw [Rat.mul_assoc 2 V,vert,Rat.natCast_mul,Rat.natCast_mul]; grind only,
        ←Rat.mul_assoc,g₁,←product_pow,we]
    exact (Rat.le_antisymm (Rat.le_of_mul_le_mul_right (c:=2*(N:Rat)*a*b) (by rw [mul,g₂]; exact Rat.le_refl) pos)
      (Rat.le_of_mul_le_mul_right (c:=2*(N:Rat)*a*b) (by rw [mul,g₂]; exact Rat.le_refl) pos))
  refine ⟨vp,ve,we',gauss,?_⟩
  have raw (n : Nat) : (N:Rat)*((n:Rat)/N)=(n:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt np)
  have p₁:=parts (r:=r) (t:=t) sq qe
  have p₂:=parts (r:=r) (t:=t) (raw r) (raw t)
  let u:=q^r*(1-q)^t
  let v:=((r:Rat)/N)^r*((t:Rat)/N)^t
  change u*(S:Rat)^N=((a^r*b^t:Nat):Rat) at p₁
  change v*(N:Rat)^N=((r^r*t^t:Nat):Rat) at p₂
  have up : 0<u := by
    have p : 0<q := Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) (by rw [Rat.mul_zero,sq]; exact ap) (Rat.le_of_lt sp)
    have h : 0<1-q := Rat.lt_of_mul_lt_mul_left (c:=(S:Rat)) (by rw [Rat.mul_zero,qe]; exact bp) (Rat.le_of_lt sp)
    exact Rat.mul_pos (Rat.pow_pos p) (Rat.pow_pos h)
  have tu : tilt q r t*u=v := Rat.div_mul_cancel (Rat.ne_of_gt up)
  have left : (N*a)^r*(N*b)^t=(a^r*b^t)*N^N := by dsimp only [N]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add]; ac_rfl
  have right : (r*S)^r*(t*S)^t=(r^r*t^t)*S^N := by dsimp only [N]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add]; ac_rfl
  rw [left,right,Rat.natCast_mul _ (N^N),Rat.natCast_mul _ (S^N),Rat.natCast_pow,Rat.natCast_pow,←p₁,←p₂,←tu]; grind only

end Bootstrap.ModerateCut
