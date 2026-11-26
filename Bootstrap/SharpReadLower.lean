import Bootstrap.SharpRead
import Bootstrap.LogLikelihood
import Bootstrap.ProductPolynomial

/-! Eq. (read), lower tail, for every positive relative shortfall less
than one. Fine rational approximations to the tilt remove the integer
kth root. Natural logarithms are reciprocal-integral Riemann sums. -/
namespace Bootstrap.Bernoulli
open LogScale LogLikelihood

private theorem real_tilt_step {l k r P W M t v T U : Nat} (rl : r≤l) (vp : 0<v)
    (br : U*t^k≤T*v^k)
    (raw : l^l*((P*(t^r*v^(l-r)))^k*W^l)≤W^k*(t^k*M+v^k*(l*W-M))^l) :
    (P^k*(t^k)^r)*(U*(l*W))^l ≤ W^k*(v^k)^r*(T*M+U*(l*W-M))^l := by
  let V := v^k
  let B := T*M+U*(l*W-M)
  have bound : U*(t^k*M+V*(l*W-M)) ≤ V*B := by
    change U*(t^k*M+V*(l*W-M))≤V*(T*M+U*(l*W-M))
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc U (t^k)]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_right M br) (Nat.le_of_eq (by dsimp only [V]; ac_rfl)))
      (Nat.le_of_eq (by ac_rfl))
  have split : V^l=V^r*V^(l-r) := by rw [←Nat.pow_add,Nat.add_sub_of_le rl]
  apply Nat.le_of_mul_le_mul_right (c:=V^(l-r)) _ (Nat.pow_pos (Nat.pow_pos vp))
  calc
    _ = U^l*(l^l*((P*(t^r*v^(l-r)))^k*W^l)) := by
      rw [Nat.mul_pow U,Nat.mul_pow l W,Nat.mul_pow P,Nat.mul_pow (t^r),swap_powers t r k,swap_powers v (l-r) k]
      dsimp only [V]; ac_rfl
    _ ≤ U^l*(W^k*(t^k*M+V*(l*W-M))^l) := Nat.mul_le_mul_left _ raw
    _ = W^k*(U*(t^k*M+V*(l*W-M)))^l := by rw [Nat.mul_pow U]; ac_rfl
    _ ≤ W^k*(V*B)^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound l)
    _ = _ := by rw [Nat.mul_pow V,split]; dsimp only [V,B]; ac_rfl

/-- Scalar removal of tilt rounding for any normalized finite product law. -/
theorem lower_from_tilts (l k r T U P W M : Nat) (hk : 0<k) (rl : r≤l)
    (tp : 0<T) (tu : T≤U)
    (tilts : ∀ t u, t≤u → l^l*((P*(t^r*u^(l-r)))^k*W^l)≤W^k*(t^k*M+u^k*(l*W-M))^l) :
    (P^k*T^r)*(U*(l*W))^l ≤ W^k*U^r*(T*M+U*(l*W-M))^l := by
  apply remove_rounding (m:=k*r)
  intro j jp
  let z := max k j
  let v := U*z
  let B := T*M+U*(l*W-M)
  have up : 0<U := by omega
  have zp : 0<z := Nat.lt_of_lt_of_le jp (Nat.le_max_right ..)
  have vp : 0<v := Nat.mul_pos up zp
  have uPow : U≤U^k := by simpa using Nat.pow_le_pow_right up hk
  have zStart : U*z^k≤T*v^k := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ uPow)
    rw [←Nat.mul_pow U z]
    simpa only [v] using Nat.le_mul_of_pos_left (v^k) tp
  have start := Nat.le_trans (Nat.mul_le_mul_left U (Nat.pow_le_pow_left (Nat.le_max_left k j) k)) zStart
  obtain ⟨t,_,br,hi⟩ := bracket_root k U (T*v^k) hk up start
  have zt : z≤t := by
    apply Classical.byContradiction; intro bad
    have step := Nat.mul_le_mul_left U (Nat.pow_le_pow_left (show t+1≤z by omega) k)
    omega
  have tv : t≤v := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hk)).mp
    (Nat.le_of_mul_le_mul_left (Nat.le_trans br (Nat.mul_le_mul_right _ tu)) up)
  have low := real_tilt_step (l:=l) (k:=k) (r:=r) (P:=P) (W:=W) (M:=M) rl vp br
    (tilts t v tv)
  have high := Nat.pow_le_pow_left (Nat.le_of_lt hi) r
  refine ⟨t,Nat.le_trans (Nat.le_max_right ..) zt,?_⟩
  apply Nat.le_of_mul_le_mul_right (c:=(v^k)^r) _ (Nat.pow_pos (Nat.pow_pos vp))
  calc
    _ = ((P^k*(t^k)^r)*(U*(l*W))^l)*(T*v^k)^r := by rw [Nat.mul_pow T,Nat.pow_mul]; ac_rfl
    _ ≤ (W^k*(v^k)^r*B^l)*(U*(t+1)^k)^r := Nat.mul_le_mul low high
    _ = _ := by rw [Nat.mul_pow U ((t+1)^k) r,Nat.pow_mul (t+1) k r]; dsimp only [B]; ac_rfl

/-- With T/U=1−η, the lower Finner bound at the unrounded tilt gives
Pr[Z≤r]^k (T/U)^r ≤ (1−(1−T/U)μ/l)^l. -/
theorem read_k_lower_finite (a b n l k r T U : Nat) (hk : 0<k) (rl : r≤l)
    (tp : 0<T) (tu : T≤U) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k) :
    let P := weight a b n (fun s => successes I s≤r)
    let W := (a+b)^n
    let M := meanNumerator a b I
    (P^k*T^r)*(U*(l*W))^l ≤ W^k*U^r*(T*M+U*(l*W-M))^l := by
  exact lower_from_tilts _ _ _ _ _ _ _ _ hk rl tp tu (fun t u tv=>
    read_k_lower_mean a b n l k t u r hk tv rl mask I dep read)

private theorem harmonic_bounds {x : Nat} (xp : 0<x) (j : Nat) :
    let y := x+j
    (y:Rat)-x≤(y:Rat)*(harmonic y-harmonic x) ∧
      2*(x:Rat)*y*(harmonic y-harmonic x)≤(y:Rat)*y-(x:Rat)*x := by
  induction j with
  | zero => simp; grind
  | succ j ih =>
    let y := x+j
    have yp : 0<(y:Rat) := Rat.natCast_pos.mpr (by dsimp [y]; omega)
    have next := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (show 0<(y:Rat)+1 by grind))
    let v := harmonic y-harmonic x
    have vpos : 0≤v := by have h := harmonic_mono (Nat.le_add_right x j); dsimp only [v,y]; grind
    change (y:Rat)-x≤(y:Rat)*v ∧ 2*(x:Rat)*y*v≤(y:Rat)*y-(x:Rat)*x at ih
    have mul := Rat.mul_le_mul_of_nonneg_right ih.2 (show 0≤(y:Rat)+1 by grind)
    have d : 0≤(y:Rat)-x := by
      have e : (x:Rat)≤(y:Rat) := by exact_mod_cast Nat.le_add_right x j
      grind
    have sq := Rat.mul_nonneg d d
    change (((y+1:Nat):Rat))-(x:Rat)≤_ ∧ _≤_
    rw [show x+(j+1)=y+1 by rfl]
    simp only [harmonic,Rat.natCast_add,Rat.natCast_ofNat]
    change ((y:Rat)+1)-x≤((y:Rat)+1)*_ ∧ _≤_
    have del : harmonic y+1/((y:Rat)+1)-harmonic x=v+1/((y:Rat)+1) := by dsimp only [v]; grind
    rw [del]
    constructor
    · grind
    · apply Rat.le_of_mul_le_mul_right (c:=(y:Rat)) _ yp
      have aeq : 2*(x:Rat)*((y:Rat)+1)*(v+1/((y:Rat)+1))*y =
          (2*(x:Rat)*y*v)*((y:Rat)+1)+2*(x:Rat)*y := by
        have eq := congrArg (fun z : Rat => 2*(x:Rat)*y*z) next
        dsimp only at eq; grind only
      have beq : (((y:Rat)+1)*((y:Rat)+1)-(x:Rat)*x)*y =
          ((y:Rat)*y-(x:Rat)*x)*((y:Rat)+1)+2*(x:Rat)*y+(((y:Rat)-x)*((y:Rat)-x)+y) := by grind only
      rw [aeq,beq]
      have combine {a b c x y : Rat} (ab : a≤b) (x0 : 0≤x) (y0 : 0<y) : a+c≤b+c+(x+y) := by grind
      exact combine mul sq yp

/-- Rectangular lower sum and trapezoidal upper estimate for the integral
of 1/z on [x,y]. The upper inequality 2xy log(y/x) ≤ y²−x² is what
gives the exact coefficient 1/2, for any size of the relative shortfall. -/
theorem mesh_trapezoid (J x y : Nat) (jp : 0<J) (xp : 0<x) (xy : x≤y) :
    let v := meshLog J y-meshLog J x
    (y:Rat)-x≤(y:Rat)*v ∧ 2*(x:Rat)*y*v≤(y:Rat)*y-(x:Rat)*x := by
  have less := Nat.mul_le_mul_left J xy
  have b := harmonic_bounds (Nat.mul_pos jp xp) (J*y-J*x)
  rw [Nat.add_sub_of_le less] at b
  simp only [Rat.natCast_mul] at b
  let v := harmonic (J*y)-harmonic (J*x)
  have pr := Rat.natCast_pos.mpr jp
  have he : meshLog J y-meshLog J x=v := by unfold meshLog; dsimp only [v]; grind
  dsimp only
  rw [he]
  change (J:Rat)*y-(J:Rat)*x ≤ ((J:Rat)*y)*v ∧
    2*((J:Rat)*x)*((J:Rat)*y)*v ≤ ((J:Rat)*y)*((J:Rat)*y)-((J:Rat)*x)*((J:Rat)*x) at b
  constructor
  · apply Rat.le_of_mul_le_mul_right (c:=(J:Rat)) _ pr; grind
  · apply Rat.le_of_mul_le_mul_right (c:=(J:Rat)*J) _ (Rat.mul_pos pr pr); grind

private theorem log_three (J x y z e f g : Nat) (jp : 0<J) (xp : 0<x) (yp : 0<y) (zp : 0<z) :
    let S := (e:Rat)*meshLog J x+(f:Rat)*meshLog J y+(g:Rat)*meshLog J z
    S≤meshLog J (x^e*y^f*z^g) ∧
      meshLog J (x^e*y^f*z^g)≤S+((e:Rat)+f+g+2)*(1/(J:Rat)) := by
  have a := log_pair J x y e f jp xp yp
  have b := log_pow J z g jp zp
  have c := log_mul J (x^e*y^f) (z^g) jp (Nat.mul_pos (Nat.pow_pos xp) (Nat.pow_pos yp)) (Nat.pow_pos zp)
  dsimp only at *; grind

theorem finite_tilt_log {P W A B T U k r l J : Nat} (jp : 0<J) (pp : 0<P) (wp : 0<W)
    (ap : 0<A) (bp : 0<B) (tp : 0<T) (up : 0<U)
    (est : P^k*T^r*A^l≤W^k*U^r*B^l) :
    (l:Rat)*(meshLog J A-meshLog J B)-(r:Rat)*(meshLog J U-meshLog J T) ≤
      (k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat)) := by
  have low := (log_three J P T A k r l jp pp tp ap).1
  have h := (log_three J W U B k r l jp wp up bp).2
  have cmp : meshLog J (P^k*T^r*A^l)≤meshLog J (W^k*U^r*B^l) :=
    by unfold meshLog; have e := harmonic_mono (Nat.mul_le_mul_left J est); grind
  grind

private theorem scalar_gaussian {v μ x y r l F : Rat}
    (μp : 0≤μ) (yp : 0≤y) (cut : r≤v*μ)
    (lower : μ*(1-v)≤l*x) (upper : 2*v*y≤1-v*v)
    (test : l*x-r*y≤F) : μ*(1-v)*(1-v)≤2*F := by
  have subtract := Rat.mul_le_mul_of_nonneg_right cut yp
  have discount := Rat.mul_le_mul_of_nonneg_right upper μp
  grind

/-- Logarithmic Gaussian estimate implied by a normalized finite-tilt inequality. -/
theorem lower_gaussian_from_finite (l k r T U P W M : Nat) (wp : 0<W) (lp : 0<l)
    (tp : 0<T) (tu : T≤U) (bound : M≤l*W) (cut : r*U*W≤T*M)
    (test : P^k*T^r*(U*(l*W))^l≤W^k*U^r*(T*M+U*(l*W-M))^l) :
    let μ := (M:Rat)/(W:Rat)
    let η := 1-(T:Rat)/U
    P=0 ∨ ∀ J : Nat, 0<J →
      let F := (k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))
      μ*η*η ≤ 2*F ∧ μ*η-(r:Rat)*(meshLog J U-meshLog J T)≤F := by
  intro μ η
  by_cases zero : P=0
  · exact Or.inl zero
  right
  intro J jp
  let A := U*(l*W)
  let B := T*M+U*(l*W-M)
  let v := (T:Rat)/U
  have pp := Nat.zero_lt_of_ne_zero zero
  have up : 0<U := by omega
  have ap : 0<A := Nat.mul_pos up (Nat.mul_pos lp wp)
  have sum := Nat.sub_add_cancel bound
  have price : B≤A := by
    change T*M+U*(l*W-M)≤U*(l*W)
    calc _ ≤ U*M+U*(l*W-M) := Nat.add_le_add_right (Nat.mul_le_mul_right M tu) _
         _ = U*(l*W) := by rw [Nat.add_comm,←Nat.mul_add,sum]
  have bp : 0<B := by
    have h : T*(l*W)≤B := by
      calc _ = T*(l*W-M)+T*M := by rw [←Nat.mul_add,sum]
           _ ≤ U*(l*W-M)+T*M := Nat.add_le_add_right (Nat.mul_le_mul_right _ tu) _
           _ = _ := Nat.add_comm _ _
    exact Nat.lt_of_lt_of_le (Nat.mul_pos tp (Nat.mul_pos lp wp)) h
  change P^k*T^r*A^l≤W^k*U^r*B^l at test
  have mgf  := finite_tilt_log jp pp wp ap bp tp up test
  let x := meshLog J A-meshLog J B
  let y := meshLog J U-meshLog J T
  have xe := (mesh_trapezoid J B A jp bp price).1
  change (A:Rat)-B≤(A:Rat)*x at xe
  have yt := (mesh_trapezoid J T U jp tp tu).2
  change 2*(T:Rat)*U*y≤(U:Rat)*U-(T:Rat)*T at yt
  have yp : 0≤y := by
    have le := harmonic_mono (Nat.mul_le_mul_left J tu); dsimp only [y,meshLog]; grind
  have ur := Rat.natCast_pos.mpr up
  have wr := Rat.natCast_pos.mpr wp
  have me : μ*(W:Rat)=(M:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wr)
  have ve : v*(U:Rat)=(T:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt ur)
  have μp : 0≤μ := by apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)) _ wr; rw [me,Rat.zero_mul]; exact Rat.natCast_nonneg
  have ue := Rat.mul_pos ur wr
  have cutR : (r:Rat)≤v*μ := by
    apply Rat.le_of_mul_le_mul_right (c:=(U:Rat)*W) _ ue
    have eq : v*μ*((U:Rat)*W)=(v*U)*(μ*W) := by grind only
    rw [eq,ve,me]
    have h : (r:Rat)*U*W≤(T:Rat)*M := by exact_mod_cast cut
    simpa only [Rat.mul_assoc] using h
  have upper : 2*v*y≤1-v*v := by
    apply Rat.le_of_mul_le_mul_right (c:=(U:Rat)*U) _ (Rat.mul_pos ur ur)
    have eq₁ : (2*v*y)*((U:Rat)*U)=2*(v*U)*U*y := by grind only
    have eq₂ : (1-v*v)*((U:Rat)*U)=(U:Rat)*U-(v*U)*(v*U) := by grind only
    rw [eq₁,eq₂,ve]; exact yt
  have lower : μ*(1-v)≤(l:Rat)*x := by
    have ab : (A:Rat)=(U:Rat)*(l:Rat)*W := by dsimp only [A]; simp only [Rat.natCast_mul,Rat.mul_assoc]
    have sub : ((l*W-M:Nat):Rat)+(M:Rat)=(l:Rat)*W := by exact_mod_cast sum
    have main : (A:Rat)-(B:Rat)=(U:Rat)*M-(T:Rat)*M := by
      change (A:Rat)-((T*M+U*(l*W-M):Nat):Rat)=_
      rw [ab]; simp only [Rat.natCast_add,Rat.natCast_mul]
      have mul := congrArg (fun z : Rat => (U:Rat)*z) sub
      dsimp only at mul; grind only
    apply Rat.le_of_mul_le_mul_right (c:=(U:Rat)*W) _ ue
    have left : μ*(1-v)*((U:Rat)*W)=(U:Rat)*(μ*W)-(v*U)*(μ*W) := by grind only
    have right : ((l:Rat)*x)*((U:Rat)*W)=(A:Rat)*x := by rw [ab]; grind only
    rw [left,right,me,ve,←main]
    exact xe
  exact ⟨scalar_gaussian μp yp cutR lower upper mgf,by
    change μ*(1-v)-(r:Rat)*y≤_; change (l:Rat)*x-(r:Rat)*y≤_ at mgf; grind⟩

private theorem lower_core (a b n l k r T U : Nat) (mass : 0<a+b) (lp : 0<l) (hk : 0<k)
    (rl : r≤l) (tp : 0<T) (tu : T≤U) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (cut : r*U*(a+b)^n≤T*meanNumerator a b I) :
    let P := weight a b n (fun s => successes I s≤r)
    let W := (a+b)^n
    let μ := (meanNumerator a b I:Rat)/(W:Rat)
    let η := 1-(T:Rat)/U
    P=0 ∨ ∀ J : Nat, 0<J →
      let F := (k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))
      μ*η*η ≤ 2*F ∧ μ*η-(r:Rat)*(meshLog J U-meshLog J T)≤F := by
  exact lower_gaussian_from_finite l k r T U _ _ _ (Nat.pow_pos mass) lp tp tu
    (meanNumerator_le_uniform a b n l _ I (fun _=>weight_le_total ..)) cut
    (read_k_lower_finite a b n l k r T U hk rl tp tu mask I dep read)

/-- The lower inequality in Eq. (read) at every rational relative
shortfall. The logarithmic mesh error vanishes for fixed inputs. -/
theorem read_k_lower_gaussian (a b n l k r T U : Nat) (mass : 0<a+b) (lp : 0<l) (hk : 0<k)
    (rl : r≤l) (tp : 0<T) (tu : T≤U) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (cut : r*U*(a+b)^n≤T*meanNumerator a b I) :
    let P := weight a b n (fun s => successes I s≤r)
    let W := (a+b)^n
    let μ := (meanNumerator a b I:Rat)/(W:Rat)
    let η := 1-(T:Rat)/U
    P=0 ∨ ∀ J : Nat, 0<J → μ*η*η ≤ 2*((k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))) := by
  rcases lower_core a b n l k r T U mass lp hk rl tp tu mask I dep read cut with z|result
  · exact Or.inl z
  · exact Or.inr (fun J jp => (result J jp).1)

/-- Gaussian estimate with optimized threshold, depending only on the finite tilt bounds. -/
theorem lower_gap_from_finite (l k r P W M : Nat) (wp : 0<W) (lp : 0<l) (bound : M≤l*W) (cut : r*W≤M)
    (finite : ∀ T U, 0<T → T≤U → (P^k*T^r)*(U*(l*W))^l≤W^k*U^r*(T*M+U*(l*W-M))^l) :
    let μ := (M:Rat)/(W:Rat)
    P=0 ∨ ∀ J : Nat, 0<J → (μ-r)*(μ-r)≤2*μ*((k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))) := by
  intro μ
  by_cases zero : P=0
  · exact Or.inl zero
  right; intro J jp
  let F := (k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))
  have wr := Rat.natCast_pos.mpr wp
  have μe : μ*(W:Rat)=(M:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wr)
  have μp : 0≤μ := by apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)) _ wr; rw [μe,Rat.zero_mul]; exact Rat.natCast_nonneg
  by_cases rz : r=0
  · have h := (lower_gaussian_from_finite l k r 1 2 P W M wp lp (by decide) (by decide) bound (by simp [rz]) (finite 1 2 (by decide) (by decide))).resolve_left zero
    have base := (h J jp).2
    change μ*(1-(1:Rat)/2)-(r:Rat)*(meshLog J 2-meshLog J 1)≤F at base
    have hzero : (r:Rat)=0 := by exact_mod_cast rz
    change (μ-r)*(μ-r)≤2*μ*F
    rw [hzero] at base ⊢
    have eq : (1-(1:Rat)/2)*2=1 := by decide +kernel
    have near : μ≤2*F := by
      have z := Rat.mul_le_mul_of_nonneg_right base (by decide : (0:Rat)≤2)
      change (μ*(1-1/2)-0*_)*2≤F*2 at z
      rw [Rat.zero_mul,show μ*(1-1/2)-0=μ*(1-1/2) by grind only,Rat.mul_assoc,eq,Rat.mul_one] at z
      simpa only [Rat.mul_comm F] using z
    have mul := Rat.mul_le_mul_of_nonneg_left near μp
    change (μ-0)*(μ-0)≤2*μ*F
    grind
  · have rp : 0<r := Nat.zero_lt_of_ne_zero rz
    have tp := Nat.mul_pos rp wp
    have mp : 0<M := Nat.lt_of_lt_of_le tp cut
    have budget : r*M*W ≤ (r*W)*M := Nat.le_of_eq (by ac_rfl)
    have raw := (lower_gaussian_from_finite l k r (r*W) M P W M wp lp tp cut bound budget (finite (r*W) M tp cut)).resolve_left zero
    let f := ((r*W:Nat):Rat)/(M:Rat)
    have got := (raw J jp).1
    change μ*(1-f)*(1-f)≤2*F at got
    have eq : f*(M:Rat)=((r*W:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr mp))
    rw [Rat.natCast_mul] at eq
    have fr : μ*f=(r:Rat) := by
      have e : (μ*f)*(W:Rat)=f*(μ*W) := by grind only
      rw [μe,eq] at e
      simpa only [Rat.mul_div_cancel (Rat.ne_of_gt wr)] using congrArg (fun z : Rat => z/(W:Rat)) e
    have lift := Rat.mul_le_mul_of_nonneg_left got μp
    change (μ-r)*(μ-r)≤2*μ*F
    rw [←fr]
    grind

/-- The optimal threshold-gap formulation removes the relative shortfall
parameter entirely. For every real η with r≤(1−η)μ, one has
η²μ≤(μ−r)²/μ. The right endpoint r=0 is included. -/
theorem read_k_lower_optimal_gap (a b n l k r : Nat) (mass : 0<a+b) (lp : 0<l) (hk : 0<k)
    (rl : r≤l) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (cut : r*(a+b)^n≤meanNumerator a b I) :
    let P := weight a b n (fun s => successes I s≤r)
    let W := (a+b)^n
    let μ := (meanNumerator a b I:Rat)/(W:Rat)
    P=0 ∨ ∀ J : Nat, 0<J → (μ-r)*(μ-r) ≤ 2*μ*((k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat))) := by
  exact lower_gap_from_finite l k r _ _ _ (Nat.pow_pos mass) lp
    (meanNumerator_le_uniform a b n l _ I (fun _=>weight_le_total ..)) cut
    (fun T U tp tu=>read_k_lower_finite a b n l k r T U hk rl tp tu mask I dep read)

theorem read_fine_mesh (C : Nat) (e : Rat) (ep : 0<e) : ∃ D : Nat, ∀ J : Nat, D≤J → 0<J ∧ (C:Rat)*(1/(J:Rat))≤e := by
  have positive := Rat.num_nonneg.mpr (Rat.le_of_lt ep)
  have nz : e.num≠0 := fun bad => Rat.ne_of_gt ep (Rat.num_eq_zero.mp bad)
  have n : (1:Rat)≤(e.num:Rat) := by exact_mod_cast (show (1:Int)≤e.num by omega)
  have ratio : (e.num:Rat)/(e.den:Rat)=e := by
    simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den e
  have dn : (e.den:Rat)≠0 := by exact_mod_cast e.den_nz
  have eq := (congrArg (fun x => x*(e.den:Rat)) ratio).symm.trans (Rat.div_mul_cancel dn)
  refine ⟨C*e.den+1,fun J hj => ⟨by omega,?_⟩⟩
  have jp := Rat.natCast_pos.mpr (show 0<J by omega)
  have fit : (C:Rat)*e.den≤(J:Rat) := by exact_mod_cast (show C*e.den≤J by omega)
  have large := Rat.mul_le_mul_of_nonneg_left fit (Rat.le_of_lt ep)
  have pay := Rat.mul_le_mul_of_nonneg_left n (Rat.natCast_nonneg (a:=C))
  have iv := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt jp)
  apply Rat.le_of_mul_le_mul_right (c:=(J:Rat)) _ jp
  rw [Rat.mul_assoc,iv,Rat.mul_one]
  rw [←eq] at pay; grind

/-- The literal lower read-k inequality for a Cauchy-real relative
shortfall η. The cutoff hypothesis says r≤(1−η)μ in the closed real
order. The conclusion says either the tail has probability zero or
η²μ≤2k log(1/Pr[Z≤r]) in that same order. It covers the endpoints
η=0 and η=1 and permits every independent refinement of both meshes. -/
theorem read_k_lower_real (a b n l k r : Nat) (mass : 0<a+b) (lp : 0<l) (hk : 0<k)
    (rl : r≤l) (mask : Fin l → Bits n) (I : Fin l → Bits n → Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (η : ProductPolynomial.Name) :
    let P := weight a b n (fun s => successes I s≤r)
    let W := (a+b)^n
    let μ := (meanNumerator a b I:Rat)/(W:Rat)
    (∀e : Rat, 0<e → ∃ N,∀i,N≤i → (r:Rat)≤(1-η.val i)*μ+e) →
      P=0 ∨ ∀e : Rat, 0<e → ∃D, ∀i J,D≤i → D≤J →
        μ*η.val i*η.val i ≤ 2*(k:Rat)*(meshLog J W-meshLog J P)+e := by
  intro P W μ cutoff
  by_cases zero : P=0
  · exact Or.inl zero
  right
  let M := meanNumerator a b I
  have wp : 0<W := Nat.pow_pos mass
  have wr := Rat.natCast_pos.mpr wp
  have μeq : μ*(W:Rat)=(M:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wr)
  have μp : 0≤μ := by apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)) _ wr; rw [μeq,Rat.zero_mul]; exact Rat.natCast_nonneg
  have rr : (r:Rat)≤μ := by
    apply Classical.byContradiction; intro bad
    have pos : 0<((r:Rat)-μ)/2 := (Rat.lt_div_iff (by decide)).mpr (by grind)
    obtain ⟨N,bnd⟩ := cutoff _ pos
    have b := bnd N (Nat.le_refl _)
    have non := Rat.mul_nonneg (η.unit N).1 μp
    have split := Rat.div_mul_cancel (a:=(r:Rat)-μ) (b:=2) (by decide)
    grind
  have clear := Rat.mul_le_mul_of_nonneg_right rr (Rat.le_of_lt wr)
  rw [μeq] at clear
  have native : r*W≤M := by exact_mod_cast clear
  have ext := (read_k_lower_optimal_gap a b n l k r mass lp hk rl mask I dep read native).resolve_left zero
  intro e ep
  let δ := e/4
  have pos : 0<δ := (Rat.lt_div_iff (by decide)).mpr (by simpa using ep)
  have split : δ*4=e := Rat.div_mul_cancel (by decide)
  obtain ⟨A,cut⟩ := cutoff δ pos
  obtain ⟨B,mesh⟩ := read_fine_mesh (k+r+l+2) δ pos
  refine ⟨A+B,fun i J hi hj => ?_⟩
  obtain ⟨jp,small⟩ := mesh J (by omega)
  have h := cut i (by omega)
  have scale := ext J jp
  let F := (k:Rat)*(meshLog J W-meshLog J P)
  let R := ((k:Rat)+r+l+2)*(1/(J:Rat))
  change (μ-r)*(μ-r)≤2*μ*(F+R) at scale
  have er : R≤δ := by dsimp only [R]; simpa only [Rat.natCast_add,Rat.natCast_ofNat] using small
  by_cases μ0 : μ=0
  · have weightBound : P≤W := weight_le_total ..
    have compare := harmonic_mono (Nat.mul_le_mul_left J weightBound)
    have ln : 0≤meshLog J W-meshLog J P := by unfold meshLog; grind
    have non := Rat.mul_nonneg (show (0:Rat)≤2*k by have v := Rat.natCast_nonneg (a:=k); grind) ln
    rw [μ0,Rat.zero_mul,Rat.zero_mul]; grind
  · have μpos : 0<μ := by grind
    let x := μ*η.val i
    let y := μ-r
    have xp : 0≤x := Rat.mul_nonneg μp (η.unit i).1
    have yp : 0≤y := by dsimp only [y]; grind
    have xμ : x≤μ := by have b := Rat.mul_le_mul_of_nonneg_left (η.unit i).2 μp; simpa only [Rat.mul_one] using b
    have yμ : y≤μ := by have b := Rat.natCast_nonneg (a:=r); dsimp only [y]; grind
    have delta : x-y≤δ := by dsimp only [x,y]; grind
    have mult := Rat.mul_le_mul_of_nonneg_right delta (show 0≤x+y by grind)
    have maxerr := Rat.mul_le_mul_of_nonneg_left (show x+y≤2*μ by grind) (Rat.le_of_lt pos)
    change y*y≤2*μ*(F+R) at scale
    have cap : x*x≤μ*(2*(F+R)+2*δ) := by grind
    have exactSq : μ*η.val i*η.val i≤2*(F+R)+2*δ := by
      apply Rat.le_of_mul_le_mul_right (c:=μ) _ μpos
      change x*η.val i*μ≤_
      rw [Rat.mul_assoc,Rat.mul_comm (η.val i) μ]; simpa only [Rat.mul_comm μ (2*(F+R)+2*δ)] using cap
    change μ*η.val i*η.val i≤2*(k:Rat)*(meshLog J W-meshLog J P)+e
    dsimp only [F] at exactSq
    grind

end Bootstrap.Bernoulli
