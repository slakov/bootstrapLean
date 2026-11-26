import Bootstrap.EndpointMedian

/-! The sharp scalar expansion on the diagonal from convergence of the
edge-line intensity to ln 2. -/
namespace Bootstrap.EndpointMedian
open Bernoulli ProductPolynomial LogLikelihood EndpointFilling

/-- The mesh approximation of ln x for positive rational x. -/
def logRat (M : Nat) (x : Rat) := meshLog M x.num.toNat - meshLog M x.den

/-- The constant is retained by evaluating both logarithms on successively
finer meshes. This is ln d − ln(2 ln 2), up to an error tending to zero. -/
def diagonalCenter (d : Nat) := meshLog (d*d) d - logRat (d*d) (2*meshLog d 2)

private theorem rep {x : Rat} (xp : 0<x) :
    0<x.num.toNat ∧ (x:Rat)*(x.den:Rat)=(x.num.toNat:Rat) := by
  have nn := Rat.num_nonneg.mpr (Rat.le_of_lt xp)
  have nz : x.num≠0 := fun h => Rat.ne_of_gt xp (Rat.num_eq_zero.mp h)
  have eq : (x.num.toNat:Rat)=(x.num:Rat) := by exact_mod_cast Int.toNat_of_nonneg nn
  have rat : (x.num.toNat:Rat)/(x.den:Rat)=x := by
    rw [eq]; simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den x
  have h := Rat.div_mul_cancel (a:=(x.num.toNat:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.zero_lt_of_ne_zero x.den_nz)))
  rw [rat] at h
  exact ⟨by omega,h⟩

private theorem mesh_slope {M x y : Nat} {e : Rat} (hM : 0<M) (hy : 0<y)
    (ep : 0≤e) (fit : (x:Rat)≤(y:Rat)+e*(y:Rat)) :
    meshLog M x ≤ meshLog M y + e := by
  have mp := Rat.natCast_pos.mpr hM
  have yp := Rat.natCast_pos.mpr hy
  have vp := Rat.natCast_pos.mpr (Nat.mul_pos hM hy)
  by_cases hxy : x≤y
  · have h := LogScale.harmonic_mono (Nat.mul_le_mul_left M hxy)
    unfold meshLog; grind
  · let t := M*x-M*y
    have eq : M*y+t=M*x := Nat.add_sub_of_le (Nat.mul_le_mul_left M (by omega))
    have inc := harmonic_slope (M*y) t (Nat.mul_pos hM hy)
    rw [eq] at inc
    have eq' : (M:Rat)*(y:Rat)+(t:Rat)=(M:Rat)*(x:Rat) := by exact_mod_cast eq
    have ratio := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt vp)
    have bound := Rat.mul_le_mul_of_nonneg_left fit (Rat.le_of_lt mp)
    have pos : 0<1/((M*y:Nat):Rat) := (Rat.lt_div_iff vp).mpr (by grind)
    have cap : (t:Rat)≤e*((M*y:Nat):Rat) := by rw [Rat.natCast_mul]; grind
    have small := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt pos)
    have id : e*((M*y:Nat):Rat)*(1/((M*y:Nat):Rat))=e := by
      rw [Rat.mul_assoc,Rat.mul_comm ((M*y:Nat):Rat),ratio,Rat.mul_one]
    rw [id] at small; unfold meshLog; grind

/-- A uniform Lipschitz bound for Riemann logarithms on [1/2,∞).
The two inputs may have arbitrarily different rational denominators. -/
theorem ratios_close {M u v c e : Nat} {x y ε : Rat}
    (hM : 0<M) (hu : 0<u) (hv : 0<v) (hc : 0<c) (he : 0<e) (ep : 0≤ε)
    (px : x*(v:Rat)=(u:Rat)) (py : y*(e:Rat)=(c:Rat)) (near : Close ε x y)
    (xlo : 1≤2*x) (ylo : 1≤2*y) :
    Close (2*ε+2*(1/(M:Rat))) (meshLog M u-meshLog M v) (meshLog M c-meshLog M e) := by
  have vx := Rat.natCast_pos.mpr hv
  have ey := Rat.natCast_pos.mpr he
  have nonneg := Rat.le_of_lt (Rat.mul_pos vx ey)
  have ee := near.1; have ff := near.2
  have ey' := Rat.mul_le_mul_of_nonneg_left ylo ep
  have ex' := Rat.mul_le_mul_of_nonneg_left xlo ep
  have uc : x≤y+2*ε*y := by grind
  have cu : y≤x+2*ε*x := by grind
  have fwd := Rat.mul_le_mul_of_nonneg_right uc nonneg
  have rev := Rat.mul_le_mul_of_nonneg_right cu nonneg
  have rhs : x*((v:Rat)*e)=((u*e:Nat):Rat) := by rw [←Rat.mul_assoc,px,Rat.natCast_mul]
  have lhs : y*((v:Rat)*e)=((c*v:Nat):Rat) := by rw [Rat.mul_comm (v:Rat),←Rat.mul_assoc,py,Rat.natCast_mul]
  have forward := mesh_slope (M:=M) (x:=u*e) (y:=c*v) (e:=2*ε) hM (Nat.mul_pos hc hv) (by grind) (by
    rw [←rhs,←lhs]; grind)
  have reverse := mesh_slope (M:=M) (x:=c*v) (y:=u*e) (e:=2*ε) hM (Nat.mul_pos hu he) (by grind) (by
    rw [←rhs,←lhs]; grind)
  have aa := log_mul M u e hM hu he
  have bb := log_mul M c v hM hc hv
  have ii : 0<1/(M:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr hM)).mpr (by grind)
  unfold Close; grind

private theorem log_floor_cap (d : Nat) (hd : 0<d) : LogScale.logFloor d≤d.log2+2 := by
  have upper := LogScale.harmonic_mono (Nat.le_of_lt (Nat.lt_log2_self (n:=d)))
  have hh := (LogScale.two_bounds (d.log2+1)).2
  have lo := (LogScale.floor_range d).1
  have cap : (LogScale.logFloor d:Rat)≤(d.log2:Rat)+2 := by rw [Rat.natCast_add] at hh; grind
  exact_mod_cast cap

private theorem polynomial_log_budget (K : Nat) : ∃ D, ∀ d, D≤d →
    K*(LogScale.logFloor d+7)^2 ≤ d := by
  obtain ⟨S,hS⟩ := Bootstrap.eventual_poly_le_two_pow (100*K) 2
  refine ⟨2^S,?_⟩
  intro d hd
  have pos : 0<d := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have lo := log_floor_cap d pos
  have scale : LogScale.logFloor d+7≤10*(d.log2+1) := by omega
  have rr := hS d.log2 ((Nat.le_log2 (by omega)).mpr hd)
  calc _ ≤ K*(10*(d.log2+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
       _ = (100*K)*(d.log2+1)^2 := by rw [Nat.mul_pow,show 10^2=100 by decide]; ac_rfl
       _ ≤ _ := Nat.le_trans rr (Nat.log2_self_le (by omega))

private theorem density_localized {d a b : Nat} (hd : 5≤d) (mass : 0<a+b)
    (lo : intensityBottom d a b ≤ 2*intensityTop d b) (hi : intensityTop d b≤4*intensityBottom d a b) :
    0<b ∧ b≤a ∧ 2*(a-b)≤a+b := by
  have B : 0<intensityBottom d a b := Nat.pow_pos mass
  have bp : 0<b := by
    by_cases hb : b=0
    · subst b; simp [intensityTop,Nat.zero_pow (by omega : 0<d)] at lo; omega
    · omega
  have half : b≤a := by
    by_cases yes : b≤a
    · exact yes
    · have pow := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (by omega : a+b≤2*b) d)
      have small := Nat.le_of_mul_le_mul_right (Nat.le_trans pow hi) B
      omega
  refine ⟨bp,half,?_⟩
  by_cases ok : 2*(a-b)≤a+b
  · exact ok
  · have base : 2*(2*b)≤a+b := by omega
    have too := Nat.le_trans (Nat.pow_le_pow_left base d) lo
    rw [Nat.mul_pow] at too
    change 2^d*(2*b)^d≤2*(d*(2*b)^d) at too; rw [←Nat.mul_assoc] at too
    have h := Nat.le_of_mul_le_mul_right too (Nat.pow_pos (Nat.mul_pos (by decide) bp))
    have sq := Absorb.square_le_two_pow d (by omega)
    have gt := Nat.mul_lt_mul_of_pos_right (by omega : 2<d) (by omega : 0<d)
    omega

private theorem scaled_square {d z B : Rat} (dp : 0<d) (zp : 0≤z) (big : d*z≤B) :
    (d*z)*(d*z)≤B*B := by
  have p := Rat.mul_nonneg (Rat.le_of_lt dp) zp
  have f := Rat.mul_le_mul_of_nonneg_right big p
  have g := Rat.mul_le_mul_of_nonneg_left big (Rat.le_trans p big)
  grind

/-- Finite inversion with an error ε after scaling the critical density
offset by 2d. The mean is compared to ln 2 on its Riemann mesh. -/
theorem finite_expansion {d a b : Nat} {ε : Rat} (hd : 5≤d) (mass : 0<a+b)
    (ep : 0<ε) (e1 : ε≤1)
    (poly : 32*((LogScale.logFloor d:Rat)+7)^2 ≤ ε*(d:Rat))
    (close : Close (ε/32)
      (((intensityTop d b:Nat):Rat)/((intensityBottom d a b:Nat):Rat)) (2*meshLog d 2)) :
    Close ε ((d:Rat)*excess a b) (diagonalCenter d) := by
  let U := intensityTop d b
  let V := intensityBottom d a b
  let M := d*d
  let z := excess a b
  let t := 2*meshLog d 2
  let x := (U:Rat)/(V:Rat)
  let f := logIntensity M d a b
  let l := meshLog M d
  have dp : (0:Rat)<d := Rat.natCast_pos.mpr (by omega)
  have dp5 : (5:Rat)≤d := by exact_mod_cast hd
  have mp : 0<M := Nat.mul_pos (by omega) (by omega)
  have den : 0<V := Nat.pow_pos mass
  have vp := Rat.natCast_pos.mpr den
  have ux : x*(V:Rat)=(U:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt vp)
  have bounds := log_two_range (M:=d) (by omega)
  have tt : 1≤t ∧ t≤2 := by dsimp [t]; have h := Rat.div_mul_cancel (a:=1) (b:=2) (by decide); grind
  have div := Rat.div_mul_cancel (a:=ε) (b:=32) (by decide)
  change Close (ε/32) x t at close
  have xl : 1≤2*x := by unfold Close at close; grind
  have xh : x≤4 := by unfold Close at close; grind
  have loc := density_localized hd mass (by
    have h := Rat.mul_le_mul_of_nonneg_right xl (Rat.le_of_lt vp)
    have hh : (V:Rat)≤2*(U:Rat) := by grind
    exact_mod_cast hh) (by
    have h := Rat.mul_le_mul_of_nonneg_right xh (Rat.le_of_lt vp)
    rw [ux] at h; exact_mod_cast h)
  have up : 0<U := Nat.mul_pos (by omega) (Nat.pow_pos (Nat.mul_pos (by decide) loc.1))
  have tp : 0<t := by grind
  have rp := rep tp
  have td : 0<t.den := Nat.zero_lt_of_ne_zero t.den_nz
  have cmp := ratios_close mp up den rp.1 td (ε:=ε/32) (by grind) ux rp.2 close xl (by grind)
  change Close (2*(ε/32)+2*(1/(M:Rat))) f (logRat M t) at cmp
  have lgp : 0≤logRat M t := by
    have p := Rat.mul_le_mul_of_nonneg_right tt.1 (Rat.le_of_lt (Rat.natCast_pos.mpr td))
    have eq := rp.2
    have ht : t.den≤t.num.toNat := by
      have hh : (t.den:Rat)≤(t.num.toNat:Rat) := by grind
      exact_mod_cast hh
    have order := LogScale.harmonic_mono (Nat.mul_le_mul_left M ht)
    unfold logRat meshLog; grind
  have ld := mesh_floor_bounds M d mp (by omega)
  let B := (LogScale.logFloor d:Rat)+7
  have bp : (7:Rat)≤B := by dsimp [B]; have h := Rat.natCast_nonneg (a:=LogScale.logFloor d); grind
  have b1 : (1:Rat)≤B^2 := by
    have mul := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)≤B by grind) (show 0≤B by grind)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; grind
  change 32*B^2 ≤ ε*(d:Rat) at poly
  have pm := Rat.natCast_pos.mpr mp
  have im := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pm)
  have mm : (M:Rat)=(d:Rat)*d := Rat.natCast_mul ..
  have ip : 0<1/(M:Rat) := (Rat.lt_div_iff pm).mpr (by grind)
  have mesh_cost : (2*(d:Rat)+1)*(1/(M:Rat))≤ε/8 := by
    have e8 := Rat.div_mul_cancel (a:=ε) (b:=8) (by decide)
    apply Rat.not_lt.mp; intro bad
    have h := Rat.mul_lt_mul_of_pos_right bad pm
    have r : ((2*(d:Rat)+1)*(1/(M:Rat)))*(M:Rat)=2*(d:Rat)+1 := by grind
    rw [r,mm] at h
    have slope := Rat.mul_le_mul_of_nonneg_right (show (32:Rat)≤ε*d by grind) (Rat.le_of_lt dp)
    have scaled := Rat.mul_lt_mul_of_pos_right h (by decide : (0:Rat)<8)
    have eq : ε/8*((d:Rat)*d)*8=(ε*(d:Rat))*(d:Rat) := by rw [←e8]; grind
    rw [eq] at scaled; grind
  have msmall : 2*(1/(M:Rat))≤ε/8 := by
    have h := Rat.mul_le_mul_of_nonneg_right (show (2:Rat)≤2*d+1 by grind) (Rat.le_of_lt ip); grind
  have dc := diagonal_log_bound (M:=M) mp (by omega : 0<d) loc.1 loc.2.1 loc.2.2
  change (d:Rat)*z-_ ≤ l-f ∧ l-f≤(d:Rat)*z+(d:Rat)*(z^2/2+2*z^3)+_ at dc
  have e8 := Rat.div_mul_cancel (a:=ε) (b:=8) (by decide)
  have zz : 0≤z := Rat.not_lt.mp (fun h => by
    have h' := (Rat.div_lt_iff (Rat.natCast_pos.mpr mass)).mp h
    have := Rat.natCast_nonneg (a:=a-b); grind)
  have zone : z≤1 := Rat.not_lt.mp (fun h => by
    have h' := (Rat.lt_div_iff (Rat.natCast_pos.mpr mass)).mp h
    have cap : (((a-b:Nat):Rat))≤((a+b:Nat):Rat) := by exact_mod_cast (by omega : a-b≤a+b)
    grind)
  have top : (d:Rat)*z≤B := by
    have lu := ld.2
    dsimp only [B,l] at *; unfold Close at cmp; grind
  have sq := scaled_square dp zz top
  have z2 : 0≤z^2 := Rat.pow_nonneg zz
  have cube := Rat.mul_le_mul_of_nonneg_left zone z2
  have err := Rat.div_mul_cancel (a:=z^2) (b:=2) (by decide)
  have expr : z^2/2+2*z^3≤3*z^2 := by rw [Rat.pow_succ z 2]; grind
  have term := Rat.mul_le_mul_of_nonneg_left expr (Rat.le_of_lt dp)
  have rem : (d:Rat)*(z^2/2+2*z^3)≤ε/8 := by
    apply Rat.not_lt.mp; intro bad
    have h := Rat.mul_lt_mul_of_pos_right bad dp
    have h' := Rat.mul_le_mul_of_nonneg_right term (Rat.le_of_lt dp)
    have shrink := Rat.mul_lt_mul_of_pos_right h (by decide : (0:Rat)<8)
    have re : ε/8*(d:Rat)*8=ε*(d:Rat) := by rw [←e8]; grind
    rw [re] at shrink
    have right : (d:Rat)*(3*z^2)*d=3*((d:Rat)*z*((d:Rat)*z)) := by simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; grind
    rw [right] at h'
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at poly b1
    grind
  change Close ε ((d:Rat)*z) (l-logRat M t)
  unfold Close at *; grind

/-- On the diagonal, convergence of the mean number of empty lines to ln 2
implies the full density expansion, including its constant term. The index
`i` corresponds to dimension and side length `i+1`. -/
theorem diagonal_expansion (a b : Nat → Nat) (mass : ∀ i, 0<a i+b i)
    (mean : MeanConverges (fun i => i+1) a b logTwoMean) :
    ∀ ε : Rat, 0<ε → ∃ D, ∀ i, D≤i →
      let d : Nat := i+1
      let p := (a i:Rat)/((a i+b i:Nat):Rat)
      Close ε ((d:Rat)*(2*p-1)) (diagonalCenter d) := by
  intro ε ep
  let η := if ε≤1 then ε else (1:Rat)
  have ep' : 0<η ∧ η≤1 ∧ η≤ε := by unfold η; split <;> grind
  have e32 := Rat.div_mul_cancel (a:=η) (b:=32) (by decide)
  have ok : 0<η/32 := (Rat.lt_div_iff (by decide : (0:Rat)<32)).mpr (by grind)
  obtain ⟨j,hj⟩ := RealCritical.inv_tends_zero (η/32) ok
  let K := 2^j
  have kp : 0<(K:Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have inv := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt kp)
  have half := hj j (Nat.le_refl _)
  change 1/(K:Rat)≤η/32 at half
  have quota : 32≤η*(K:Rat) := by
    have h := Rat.mul_le_mul_of_nonneg_right half (Rat.le_of_lt kp)
    rw [inv] at h
    have h' := Rat.mul_le_mul_of_nonneg_right h (by decide : (0:Rat)≤32)
    have eq : η/32*(K:Rat)*32=η*(K:Rat) := by rw [←e32]; grind
    rw [eq] at h'; grind
  obtain ⟨S,hS⟩ := polynomial_log_budget K
  have e64 := Rat.div_mul_cancel (a:=η) (b:=64) (by decide)
  obtain ⟨T,hT⟩ := mean (η/64) ((Rat.lt_div_iff (by decide : (0:Rat)<64)).mpr (by grind))
  refine ⟨S+T+5,?_⟩
  intro i hi d p
  let V := intensityBottom d (a i) (b i)
  let U := intensityTop d (b i)
  have W : 0<V := Nat.pow_pos (mass i)
  have vp := Rat.natCast_pos.mpr W
  let m := ((CornerEdges.edgeTotal i:Nat):Rat)*((b i^d:Nat):Rat)/(V:Rat)
  have closeMean := hT i (by omega)
  change Close (η/64) m (meshLog d 2) at closeMean
  have repr : (U:Rat)/(V:Rat)=2*m := by
    have pp : U=2*(CornerEdges.edgeTotal i*(b i)^d) := by
      dsimp only [U,d,intensityTop,CornerEdges.edgeTotal]
      rw [Nat.mul_pow,Nat.pow_succ 2]; ac_rfl
    dsimp only [m]; rw [pp]
    simp only [Rat.natCast_mul,Rat.div_def]; grind
  have close : Close (η/32) ((U:Rat)/(V:Rat)) (2*meshLog d 2) := by
    rw [repr]; unfold Close at *; grind
  have polynomial : 32*((LogScale.logFloor d:Rat)+7)^2 ≤ η*(d:Rat) := by
    have bound : (K:Rat)*((LogScale.logFloor d:Rat)+7)^2≤(d:Rat) := by
      exact_mod_cast hS d (by dsimp only [d]; omega)
    have B : (0:Rat)≤((LogScale.logFloor d:Rat)+7)^2 :=
      Rat.pow_nonneg (by have := Rat.natCast_nonneg (a:=LogScale.logFloor d); grind)
    have left := Rat.mul_le_mul_of_nonneg_right quota B
    have right := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt ep'.1)
    grind
  have d5 : 5≤d := by dsimp only [d]; omega
  have result := finite_expansion d5 (mass i) ep'.1 ep'.2.1 polynomial close
  have bounds := log_two_range (M:=d) (by omega)
  have lower := Rat.div_mul_cancel (a:=1) (b:=2) (by decide)
  have ratio := Rat.div_mul_cancel (a:=(U:Rat)) (Rat.ne_of_gt vp)
  have xh : (U:Rat)/(V:Rat)≤4 := by unfold Close at close; grind
  have xl : 1≤2*((U:Rat)/(V:Rat)) := by unfold Close at close; grind
  have loc := density_localized d5 (mass i) (by
    have h := Rat.mul_le_mul_of_nonneg_right xl (Rat.le_of_lt vp)
    have h' : (V:Rat)≤2*(U:Rat) := by grind
    exact_mod_cast h') (by
    have h := Rat.mul_le_mul_of_nonneg_right xh (Rat.le_of_lt vp)
    rw [ratio] at h; exact_mod_cast h)
  rw [excess_eq_density loc.2.1 (mass i)] at result
  change Close η ((d:Rat)*(2*p-1)) (diagonalCenter d) at result
  unfold Close at *; grind

end Bootstrap.EndpointMedian
