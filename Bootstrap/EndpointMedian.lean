import Bootstrap.LogLikelihood
import Bootstrap.Poisson
import Bootstrap.EndpointFilling
import Bootstrap.RealCritical

/-! The logarithmic inversion of the empty-edge-line intensity at n=d.
Riemann sums are used throughout so that the additive constant in the
median expansion is retained. -/
namespace Bootstrap.EndpointMedian
open LogLikelihood ProductPolynomial

/-- Twice the mean number of empty corner lines is exactly
`d(2b)^d/(a+b)^d` at healthy density `q=b/(a+b)`. -/
def intensityTop (d b : Nat) := d*(2*b)^d
def intensityBottom (d a b : Nat) := (a+b)^d

/-- The mesh natural logarithm of twice the edge intensity. -/
def logIntensity (M d a b : Nat) := meshLog M (intensityTop d b) - meshLog M (intensityBottom d a b)

def excess (a b : Nat) := (((a-b:Nat):Rat)/((a+b:Nat):Rat))

private theorem mul_power (x y : Rat) (n : Nat) : (x*y)^n = x^n*y^n := by
  induction n with
  | zero => simp only [Rat.pow_zero,Rat.one_mul]
  | succ n ih => simp only [Rat.pow_succ,ih]; grind

theorem twice_intensity {d a b : Nat} (hd : 0<d) (hab : 0<a+b) :
    ((intensityTop d b:Nat):Rat)/((intensityBottom d a b:Nat):Rat) =
      2*((d*2^(d-1):Nat):Rat)*((b:Rat)/((a+b:Nat):Rat))^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  let v := ((a+b:Nat):Rat)
  have hv : v≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr hab)
  have h := Rat.div_mul_cancel (a:=(b:Rat)) hv
  have pw := congrArg (fun z : Rat => z^(k+1)) h
  change ((b:Rat)/v*v)^(k+1)=(b:Rat)^(k+1) at pw
  simp only [mul_power] at pw
  have den : v^(k+1)≠0 := Rat.ne_of_gt (Rat.pow_pos (Rat.natCast_pos.mpr hab))
  dsimp only [intensityTop,intensityBottom]
  simp only [Rat.natCast_mul,Rat.natCast_pow,Nat.add_one_sub_one]
  have eql := Rat.div_mul_cancel (a:=((k+1:Nat):Rat)*((2:Rat)*(b:Rat))^(k+1)) den
  rw [mul_power, Rat.pow_succ (2:Rat)] at eql
  have eq : (((k+1:Nat):Rat)*((2:Rat)*(b:Rat))^(k+1)/v^(k+1))*v^(k+1) =
      (2*(((k+1:Nat):Rat)*(2:Rat)^k)*((b:Rat)/v)^(k+1))*v^(k+1) := by
    rw [Rat.div_mul_cancel den,mul_power,Rat.pow_succ (2:Rat)]; grind
  simpa only [Rat.mul_div_cancel den] using congrArg (fun z : Rat => z/v^(k+1)) eq

theorem excess_eq_density {a b : Nat} (high : b≤a) (pos : 0<a+b) :
    excess a b = 2*((a:Rat)/((a+b:Nat):Rat))-1 := by
  let V := ((a+b:Nat):Rat)
  let p := (a:Rat)/V
  have hp := Rat.div_mul_cancel (a:=(a:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
  have he := Rat.div_mul_cancel (a:=(((a-b:Nat):Rat))) (Rat.ne_of_gt (Rat.natCast_pos.mpr pos))
  have aa : ((a-b:Nat):Rat)+(b:Rat)=(a:Rat) := by exact_mod_cast Nat.sub_add_cancel high
  change p*V=(a:Rat) at hp
  change excess a b*V=((a-b:Nat):Rat) at he
  have vs : V=(a:Rat)+b := Rat.natCast_add .. 
  have out : excess a b*V=(2*p-1)*V := by grind
  have vn : V≠0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
  simpa only [Rat.mul_div_cancel vn] using congrArg (fun z : Rat => z/V) out

/-- If `z=2p−1`, |log d−log(2μ)−dz| is bounded by
`d z²/2 + 2 d z³ + (2d+1)/M`. No asymptotic or distributional hypotheses. -/
theorem diagonal_log_bound {M d a b : Nat} (hM : 0<M) (hd : 0<d) (hb : 0<b)
    (high : b≤a) (close : 2*(a-b)≤a+b) :
    let z := excess a b
    let X := meshLog M d-logIntensity M d a b
    let ε := (2*(d:Rat)+1)*(1/(M:Rat))
    (d:Rat)*z-ε ≤ X ∧ X ≤ (d:Rat)*z+(d:Rat)*(z^2/2+2*z^3)+ε := by
  let v := a+b
  have hv : 0<v := by dsimp [v]; omega
  have hbb : 0<2*b := by omega
  have field := mesh_minus M v (a-b) hM hv close
  have align : v-(a-b)=2*b := by dsimp [v]; omega
  simp only [align] at field
  let z := excess a b
  let Y := meshLog M v - meshLog M (2*b)
  change z+z^2/2-1/(M:Rat) ≤ Y ∧ Y ≤ z+z^2/2+2*z^3 at field
  have top₁ := log_mul M d ((2*b)^d) hM hd (Nat.pow_pos hbb)
  have top₂ := log_pow M (2*b) d hM hbb
  have bot := log_pow M v d hM hv
  have zp : 0≤z^2 := by
    apply Rat.pow_nonneg
    apply Rat.not_lt.mp
    intro neg
    have h := (Rat.div_lt_iff (Rat.natCast_pos.mpr hv)).mp neg
    have : (0:Rat) ≤ ((a-b:Nat):Rat) := Rat.natCast_nonneg
    grind
  have halfp : 0≤z^2/2 := Rat.not_lt.mp (fun h => by
    have := (Rat.div_lt_iff (by decide : (0:Rat)<2)).mp h; grind)
  have inv : 0<1/(M:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr hM)).mpr (by grind)
  have nonneg : (0:Rat)≤d := Rat.natCast_nonneg
  have low := Rat.mul_le_mul_of_nonneg_left field.1 nonneg
  have high' := Rat.mul_le_mul_of_nonneg_left field.2 nonneg
  have zz := Rat.mul_le_mul_of_nonneg_left halfp nonneg
  have err := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt inv) nonneg
  dsimp only [logIntensity,intensityTop,intensityBottom]
  dsimp only [v,Y] at *; change _ ≤ _ ∧ _ ≤ _
  grind

theorem harmonic_slope (y t : Nat) (hy : 0<y) :
    LogScale.harmonic (y+t)-LogScale.harmonic y ≤ (t:Rat)*(1/(y:Rat)) := by
  induction t with
  | zero => simp; grind
  | succ t ih =>
    have small : 1/(((y+t+1:Nat):Rat)) ≤ 1/(y:Rat) :=
      LogScale.reciprocal_antitone (Rat.natCast_pos.mpr hy) (by exact_mod_cast (show y≤y+t+1 by omega))
    simp only [Rat.natCast_add] at small
    change LogScale.harmonic (y+t+1)-_ ≤ _
    simp only [LogScale.harmonic,Rat.natCast_add]; grind

/-- The logarithm of 1+1/K is bounded by 1/K on every mesh. -/
theorem log_increment (M K : Nat) (hM : 0<M) (hK : 0<K) :
    meshLog M (K+1)-meshLog M K ≤ 1/(K:Rat) := by
  have inc := harmonic_slope (M*K) M (Nat.mul_pos hM hK)
  have ik := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr hK))
  have rest := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos hM hK)))
  unfold meshLog
  rw [Nat.mul_succ]
  have eq : (M:Rat)*(1/((M*K:Nat):Rat)) = 1/(K:Rat) := by
    have both : ((M:Rat)*(1/((M*K:Nat):Rat)))*(K:Rat) = (1/(K:Rat))*(K:Rat) := by
      rw [ik]; rw [Rat.natCast_mul] at rest ⊢; grind
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hK))] using
      congrArg (fun z : Rat => z/(K:Rat)) both
  grind

/-- Inversion of the exponential near 1/2 with a strict rational margin.
The conclusion provides a gap persisting under convergence in probability. -/
theorem half_from_log {M K u v : Nat} (hM : 0<M) (hK : 0<K) (hu : 0<u) (hv : 0<v) :
    let score := meshLog M v-meshLog M u
    let err := 1/(K:Rat)+2*(1/(M:Rat))
    (score+err < meshLog M 2 → (v*(K+1)) < 2*(u*K)) ∧
    (meshLog M 2+err < score → 2*(u*(K+1)) < v*K) := by
  have inc := log_increment M K hM hK
  have l₁ := log_mul M v (K+1) hM hv (by omega)
  have l₂ := log_mul M u K hM hu hK
  have l₃ := log_mul M 2 (u*K) hM (by decide) (Nat.mul_pos hu hK)
  have l₄ := log_mul M 2 (u*(K+1)) hM (by decide) (Nat.mul_pos hu (by omega))
  have l₅ := log_mul M u (K+1) hM hu (by omega)
  have l₆ := log_mul M v K hM hv hK
  have pos : 0<1/(M:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr hM)).mpr (by grind)
  dsimp only
  constructor <;> intro gap <;> apply LogLikelihood.compare (M:=M) <;> grind

/-- The finite Euler approximation for a rational Poisson mean `c/e`.
Its negative logarithm differs from c/e by O(1/N+N/M) on each fixed
bounded interval of means. -/
theorem euler_log {N c e M : Nat} (hN : 0<N) (he : 0<e) (hM : 0<M)
    (small : 2*c ≤ N*e) :
    let x := N*e
    let y := x-c
    let z := (c:Rat)/((N*e:Nat):Rat)
    let μ := (c:Rat)/(e:Rat)
    let score := meshLog M (x^N)-meshLog M (y^N)
    μ-2*(N:Rat)*(1/(M:Rat)) ≤ score ∧
    score ≤ μ+(N:Rat)*(z^2/2+2*z^3)+(N:Rat)*(1/(M:Rat)) := by
  dsimp only
  have xp := Nat.mul_pos hN he
  have yp : 0<N*e-c := by omega
  have src := mesh_minus M (N*e) c hM xp small
  have px := log_pow M (N*e) N hM xp
  have py := log_pow M (N*e-c) N hM yp
  let z := (c:Rat)/((N*e:Nat):Rat)
  have h := Rat.div_mul_cancel (a:=(c:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr xp))
  have h' := Rat.div_mul_cancel (a:=(c:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr he))
  have id : (N:Rat)*z=(c:Rat)/(e:Rat) := by
    have eq : ((N:Rat)*z)*(e:Rat)=((c:Rat)/(e:Rat))*(e:Rat) := by
      rw [h']; change z*((N*e:Nat):Rat)=(c:Rat) at h; rw [Rat.natCast_mul] at h; grind
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr he))] using congrArg (fun u : Rat => u/(e:Rat)) eq
  change z+z^2/2-1/(M:Rat) ≤ _ ∧ _ ≤ z+z^2/2+2*z^3 at src
  have nz : 0≤z := Rat.not_lt.mp (fun h => by
    have neg := (Rat.div_lt_iff (Rat.natCast_pos.mpr xp)).mp h
    have := Rat.natCast_nonneg (a:=c); grind)
  have extra : 0≤z^2/2 := Rat.not_lt.mp (fun h => by
    have neg := (Rat.div_lt_iff (by decide : (0:Rat)<2)).mp h; have := Rat.pow_nonneg nz (n:=2); grind)
  have npos : (0:Rat)≤N := Rat.natCast_nonneg
  have low := Rat.mul_le_mul_of_nonneg_left src.1 npos
  have high := Rat.mul_le_mul_of_nonneg_left src.2 npos
  have ext := Rat.mul_le_mul_of_nonneg_left extra npos
  change _ ≤ _ ∧ _ ≤ _+(N:Rat)*(z^2/2+2*z^3)+_
  grind

private theorem euler_precision {N c e : Nat} (hN : 4≤N) (he : 0<e) (hmean : c≤2*e) :
    let x := N*e
    let μ := (c:Rat)/(e:Rat)
    let score := meshLog (N*N) (x^N)-meshLog (N*N) ((x-c)^N)
    (score-μ)*(N:Rat)≤12 ∧ (μ-score)*(N:Rat)≤2 := by
  let M := N*N
  let z := (c:Rat)/((N*e:Nat):Rat)
  let μ := (c:Rat)/(e:Rat)
  have npos : (0:Rat)<N := Rat.natCast_pos.mpr (by omega)
  have epos := Rat.natCast_pos.mpr he
  have nm : 2*c≤N*e := Nat.le_trans (Nat.mul_le_mul_left 2 hmean)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right e hN)
  have mp : 0<M := Nat.mul_pos (by omega) (by omega)
  have h := euler_log (M:=M) (by omega : 0<N) he mp nm
  let score := meshLog M ((N*e)^N)-meshLog M ((N*e-c)^N)
  change μ-2*(N:Rat)*(1/(M:Rat))≤score ∧ score≤μ+(N:Rat)*(z^2/2+2*z^3)+(N:Rat)*(1/(M:Rat)) at h
  have eqm := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr mp))
  have meq : (M:Rat)=(N:Rat)*N := Rat.natCast_mul ..
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos (by omega : 0<N) he)
  have idz := Rat.div_mul_cancel (a:=(c:Rat)) (Rat.ne_of_gt pos)
  change z*((N*e:Nat):Rat)=(c:Rat) at idz
  rw [Rat.natCast_mul] at idz
  have idμ := Rat.div_mul_cancel (a:=(c:Rat)) (Rat.ne_of_gt epos)
  change μ*(e:Rat)=(c:Rat) at idμ
  have ne := Rat.ne_of_gt epos
  have id : (N:Rat)*z=μ := by
    have h : ((N:Rat)*z)*(e:Rat)=μ*(e:Rat) := by grind
    simpa only [Rat.mul_div_cancel ne] using congrArg (fun y : Rat => y/(e:Rat)) h
  have cz : (0:Rat)≤c := Rat.natCast_nonneg
  have cp : (c:Rat)≤2*(e:Rat) := by exact_mod_cast hmean
  have nfour : (4:Rat)≤N := by exact_mod_cast hN
  have μp : 0≤μ := Rat.not_lt.mp (fun h => by have := Rat.mul_lt_mul_of_pos_right h epos; grind)
  have μh : μ≤2 := Rat.not_lt.mp (fun h => by have := Rat.mul_lt_mul_of_pos_right h epos; grind)
  have pz : 0≤z := Rat.not_lt.mp (fun h => by have := Rat.mul_lt_mul_of_pos_left h npos; grind)
  have hz : z≤1 := Rat.not_lt.mp (fun h => by have := Rat.mul_lt_mul_of_pos_left h npos; grind)
  have sq : μ*μ≤4 := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right μh μp
    have h₂ := Rat.mul_le_mul_of_nonneg_left μh (by decide : (0:Rat)≤2); grind
  have sqp := Rat.mul_nonneg μp μp
  have cube := Rat.mul_le_mul_of_nonneg_left hz sqp
  have zz := Rat.div_mul_cancel (a:=z^2) (b:=2) (by decide)
  have nn := Rat.le_of_lt npos
  have h₁ := Rat.mul_le_mul_of_nonneg_right h.1 nn
  have h₂ := Rat.mul_le_mul_of_nonneg_right h.2 nn
  have zp : z*z*(((N:Rat)*N)) = μ*μ := by rw [←id]; grind
  have zzp : ((N:Rat)*N)*(z^2/2)=μ*μ/2 := by
    have q := Rat.div_mul_cancel (a:=μ*μ) (b:=2) (by decide)
    have p := congrArg (fun u : Rat => ((N:Rat)*N)*u) zz
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at p; grind
  have cp' : ((N:Rat)*N)*(z^3)=μ*μ*z := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]; rw [←id]; grind
  have q := Rat.div_mul_cancel (a:=μ*μ) (b:=2) (by decide)
  change (score-μ)*(N:Rat)≤12 ∧ (μ-score)*(N:Rat)≤2
  rw [meq] at eqm
  have dis : ((N:Rat)*(z^2/2+2*z^3))*(N:Rat)=μ*μ/2+2*(μ*μ*z) := by rw [←zzp,←cp']; grind
  have norm : ((N:Rat)*(1/(M:Rat)))*(N:Rat)=1 := by rw [meq]; grind
  grind

/-- Strictly bracketing ln 2 in a single fixed mesh gives a fixed strict
gap from a half for every large Euler experiment. The constants are
explicit and uniform for means in [0,2]. -/
theorem euler_half_gap {N c e J K : Nat} (hN : 4≤N) (he : 0<e) (bound : c≤2*e)
    (hJ : 0<J) (hK : 0<K) (large : 16*K≤N) (mesh : J≤N*N) :
    let X := N*e
    let U := (X-c)^N
    let V := X^N
    let μ := (c:Rat)/(e:Rat)
    let tol := 2/(K:Rat)+1/(J:Rat)
    (μ+tol<meshLog J 2 → V*(K+1)<2*(U*K)) ∧
    (meshLog J 2+tol<μ → 2*(U*(K+1))<V*K) := by
  let M := N*N
  let U := (N*e-c)^N
  let V := (N*e)^N
  let μ := (c:Rat)/(e:Rat)
  let S := meshLog M V-meshLog M U
  have np : 0<N := by omega
  have mp : 0<M := Nat.mul_pos np np
  have kp := Rat.natCast_pos.mpr hK
  have nr := Rat.natCast_pos.mpr np
  have mr := Rat.natCast_pos.mpr mp
  have hcast : 16*(K:Rat)≤N := by exact_mod_cast large
  have n4 : (4:Rat)≤N := by exact_mod_cast hN
  have pK : 0<1/(K:Rat) := (Rat.lt_div_iff kp).mpr (by grind)
  have pM : 0<1/(M:Rat) := (Rat.lt_div_iff mr).mpr (by grind)
  have iK := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt kp)
  have iM := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt mr)
  have iN := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt nr)
  have mk : (M:Rat)=(N:Rat)*N := Rat.natCast_mul ..
  have mag := Rat.mul_le_mul_of_nonneg_right hcast (Rat.le_of_lt pK)
  have prec := euler_precision hN he bound
  change (S-μ)*(N:Rat)≤12 ∧ (μ-S)*(N:Rat)≤2 at prec
  have small : (1/(M:Rat))*(N:Rat)≤1 := by
    have hnN : (N:Rat)≤(M:Rat) := by exact_mod_cast (show N≤M by simpa using Nat.mul_le_mul_left N np)
    have := Rat.mul_le_mul_of_nonneg_left hnN (Rat.le_of_lt pM); grind
  have d₂ := Rat.div_mul_cancel (a:=2) (Rat.ne_of_gt kp)
  have exact₂ : 2/(K:Rat)=2*(1/(K:Rat)) := by
    have hh : (2/(K:Rat))*(K:Rat)=(2*(1/(K:Rat)))*(K:Rat) := by grind
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt kp)] using congrArg (fun y : Rat => y/(K:Rat)) hh
  have errs (x : Rat) (hx : x*(N:Rat)≤12) : x+2*(1/(M:Rat))≤1/(K:Rat) := by
    apply Rat.not_lt.mp; intro bad
    have := Rat.mul_lt_mul_of_pos_right bad nr
    grind
  have lerr := errs (S-μ) prec.1
  have herr := errs (μ-S) (by have := prec.2; grind)
  have l := LogScale.mesh_cauchy (d:=2) (m:=J) (by decide) hJ (by exact mesh : J≤M) (Nat.le_refl J)
  have hJ' : 0<1/(J:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr hJ)).mpr (by grind)
  have ll : meshLog M 2≤meshLog J 2+1/(J:Rat) ∧ meshLog J 2≤meshLog M 2+1/(J:Rat) := by
    simpa only [meshLog,LogScale.meshLower,Nat.one_mul,Nat.mul_comm 2] using l
  have nm : 2*c≤N*e := Nat.le_trans (Nat.mul_le_mul_left 2 bound)
    (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right e hN)
  have xp := Nat.mul_pos np he
  have bounds := half_from_log (M:=M) (K:=K) (u:=U) (v:=V) mp hK
    (Nat.pow_pos (by omega : 0<N*e-c)) (Nat.pow_pos xp)
  change (_→V*(K+1)<2*(U*K)) ∧ (_→2*(U*(K+1))<V*K)
  exact ⟨fun h => bounds.1 (by change S+_ < _; grind),fun h => bounds.2 (by change _ < S; grind)⟩

/-- Calibrates the actual Poisson zero-event Cauchy name uniformly for
means below two. A strict margin from ln 2 gives a positive rational
margin from probability one half on the same side. -/
theorem poisson_zero_gap (μ : Poisson.Mean) (J K : Nat) (hJ : 0<J) (hK : 0<K) :
    ∃ D, ∀ i, D≤i → μ.val i≤2 →
      let tol := 2/(K:Rat)+1/(J:Rat)
      let z := (Poisson.lawName μ (fun j => j=0)).val i
      (μ.val i+tol<meshLog J 2 → (K:Rat)+1 < (2*(K:Rat))*z) ∧
      (meshLog J 2+tol<μ.val i → 2*((K:Rat)+1)*z < (K:Rat)) := by
  refine ⟨4+16*K+J,?_⟩
  intro i hi bounded
  let N := Poisson.eulerSize μ i
  have ib : i≤N := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_add_left _ _)
  have np : 0<N := by omega
  let p := μ.val i
  let c := p.num.toNat
  let e := p.den
  have ep : 0<e := Nat.zero_lt_of_ne_zero p.den_nz
  have repr : (c:Rat)/(e:Rat)=p := by
    have num : (c:Rat)=(p.num:Rat) := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (μ.range i).1)
    rw [num]; simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den p
  have pos := Rat.natCast_pos.mpr ep
  have aux := Rat.div_mul_cancel (a:=(c:Rat)) (Rat.ne_of_gt pos)
  rw [repr] at aux
  have raw := Rat.mul_le_mul_of_nonneg_right bounded (Rat.le_of_lt pos)
  change p*(e:Rat)≤2*(e:Rat) at raw
  rw [aux] at raw
  have cap : c≤2*e := by exact_mod_cast raw
  have large : J≤N*N := Nat.le_trans (by omega : J≤N) (by simpa using Nat.mul_le_mul_left N np)
  have bounds := euler_half_gap (c:=c) (e:=e) (J:=J) (K:=K) (N:=N) (by omega) ep cap hJ hK (by omega) large
  let x := N*e
  let y := x-c
  let z := 1-p/(N:Rat)
  have xp : 0<x := Nat.mul_pos np ep
  have cx : c≤x := Nat.le_trans cap (Nat.mul_le_mul_right e (by omega))
  have nr := Rat.natCast_pos.mpr np
  have pfrac := Rat.div_mul_cancel (a:=p) (Rat.ne_of_gt nr)
  have yy : (y:Rat)+(c:Rat)=(x:Rat) := by exact_mod_cast Nat.sub_add_cancel cx
  have xx : (x:Rat)=(N:Rat)*(e:Rat) := Rat.natCast_mul ..
  have yz : z*(x:Rat)=(y:Rat) := by dsimp only [z]; grind
  have exp := congrArg (fun v : Rat => v^N) yz
  change (z*(x:Rat))^N=(y:Rat)^N at exp
  rw [mul_power] at exp
  have pw := Rat.pow_pos (n:=N) (Rat.natCast_pos.mpr xp)
  dsimp only; rw [Poisson.law_zero]
  change (_ → (K:Rat)+1 < 2*(K:Rat)*z^N) ∧ (_ → 2*((K:Rat)+1)*z^N < (K:Rat))
  constructor
  · intro low
    have out := bounds.1 (by simpa only [repr,p] using low)
    have cast : (x:Rat)^N*((K:Rat)+1) < 2*((y:Rat)^N*(K:Rat)) := by exact_mod_cast out
    apply (Rat.mul_lt_mul_right pw).mp
    rw [←exp] at cast; grind
  · intro high
    have out := bounds.2 (by simpa only [repr,p] using high)
    have cast : 2*((y:Rat)^N*((K:Rat)+1)) < (x:Rat)^N*(K:Rat) := by exact_mod_cast out
    apply (Rat.mul_lt_mul_right pw).mp
    rw [←exp] at cast; grind

theorem log_two_range {M : Nat} (hM : 0<M) :
    (1:Rat)/2 ≤ meshLog M 2 ∧ meshLog M 2≤1 := by
  have lo := (LogScale.grid_enclosure (d:=2) (by decide) hM).1
  have hi := LogScale.common_refinement (d:=2) (r:=M) (s:=1) (by decide) hM (by decide)
  have hlow : LogScale.lowerSum 2=(1:Rat)/2 := by decide +kernel
  have hhigh : LogScale.meshUpper 1 2 1=(1:Rat) := by decide +kernel
  rw [hlow] at lo; rw [hhigh] at hi
  simpa only [meshLog,LogScale.meshLower,Nat.one_mul,Nat.mul_comm 2] using And.intro lo hi

/-- The mean ln 2, concretely represented by dyadically refinable
right-endpoint sums of the reciprocal on [1,2]. -/
def logTwoMean : Poisson.Mean where
  val i := meshLog (i+1) 2
  bound := 1
  range i := by
    have h := log_two_range (M:=i+1) (by omega)
    have : (0:Rat)≤1/2 := by decide +kernel
    exact ⟨Rat.le_trans this h.1,h.2⟩
  cauchy ε hε := by
    obtain ⟨j,small⟩ := RealCritical.inv_tends_zero ε hε
    refine ⟨2^j,?_⟩
    intro r s hr hs
    have h := LogScale.mesh_cauchy (d:=2) (m:=2^j) (by decide) (Nat.two_pow_pos _)
      (show 2^j≤r+1 by omega) (show 2^j≤s+1 by omega)
    have hh : Close (1/((2^j:Nat):Rat)) (meshLog (r+1) 2) (meshLog (s+1) 2) := by
      simpa only [Close,meshLog,LogScale.meshLower,Nat.one_mul,Nat.mul_comm 2] using h
    have t := small j (Nat.le_refl _)
    unfold Close at *; grind

theorem log_two_positive : EndpointFilling.PositiveMean logTwoMean :=
  ⟨1/2,by decide +kernel,0,fun d _ => (log_two_range (M:=d+1) (by omega)).1⟩

end Bootstrap.EndpointMedian
