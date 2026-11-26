import Bootstrap.LogScale

/-! Harmonic quadrature for logarithms of integer likelihood ratios.
Refining the mesh controls products and powers to arbitrary precision. -/
namespace Bootstrap.LogLikelihood
open LogScale

/-- Right Riemann sum for the natural logarithm of `x` on a mesh of
width `1/M`. -/
def meshLog (M x : Nat) : Rat := harmonic (M*x)-harmonic M

/-- Comparing a Riemann sum with its refinement introduces at most
the difference between its endpoint integrand values. -/
theorem refinement (s u v : Nat) (hs : 0<s) (hu : 0<u) (h : u≤v) :
    harmonic v - harmonic u ≤ harmonic (s*v)-harmonic (s*u) ∧
    harmonic (s*v)-harmonic (s*u) ≤ harmonic v - harmonic u + 1/(u:Rat)-1/(v:Rat) := by
  have basic := refine_grid hu h hs
  have actual := mesh_width hu h hs
  have initial := mesh_width hu h (by decide : 0<1)
  have rel := reciprocal_antitone (x:=((u*s:Nat):Rat)) (y:=((v*s:Nat):Rat))
    (Rat.natCast_pos.mpr (Nat.mul_pos hu hs)) (by exact_mod_cast Nat.mul_le_mul_right s h)
  simp only [meshLower,meshUpper,Nat.mul_one] at basic actual initial
  rw [Nat.mul_comm s v,Nat.mul_comm s u]
  grind

/-- Addition of logarithms, uniformly in the sizes of the two factors. -/
theorem log_mul (M x y : Nat) (hM : 0<M) (hx : 0<x) (hy : 0<y) :
    meshLog M x + meshLog M y ≤ meshLog M (x*y) ∧
    meshLog M (x*y) ≤ meshLog M x + meshLog M y + 1/(M:Rat) := by
  have lo : M ≤ M*x := by simpa using Nat.mul_le_mul_left M hx
  have h := refinement y M (M*x) hy hM lo
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos hM hx)
  have inv : 0<1/((M*x:Nat):Rat) := (Rat.lt_div_iff pos).2 (by grind)
  rw [show y*(M*x) = M*(x*y) by ac_rfl, Nat.mul_comm y M] at h
  dsimp only [meshLog]; grind

theorem log_pow (M x n : Nat) (hM : 0<M) (hx : 0<x) :
    (n:Rat)*meshLog M x ≤ meshLog M (x^n) ∧
    meshLog M (x^n) ≤ (n:Rat)*meshLog M x + (n:Rat)*(1/(M:Rat)) := by
  induction n with
  | zero => simp [meshLog]; grind
  | succ n ih =>
    have h := log_mul M (x^n) x hM (Nat.pow_pos hx) hx
    rw [Nat.pow_succ]
    simp only [Rat.natCast_add]; grind

/-- Expansion of the logarithm of a two-factor likelihood numerator. -/
theorem log_pair (M x y r t : Nat) (hM : 0<M) (hx : 0<x) (hy : 0<y) :
    let l := (r:Rat)*meshLog M x+(t:Rat)*meshLog M y
    l ≤ meshLog M (x^r*y^t) ∧ meshLog M (x^r*y^t) ≤ l+((r:Rat)+t+1)*(1/(M:Rat)) := by
  have xr := log_pow M x r hM hx
  have yt := log_pow M y t hM hy
  have prod := log_mul M (x^r) (y^t) hM (Nat.pow_pos hx) (Nat.pow_pos hy)
  dsimp; grind

private theorem reciprocal_plus (x v y u : Rat) (hy : 0≤y)
    (hv : x*v=1) (hu : (x+y)*u=1) (pu : 0≤u) (pv : 0≤v) :
    v-y*v^2 ≤ u ∧ u ≤ v-y*v^2+y^2*v^3 := by
  have t : u=v-y*v*u := by grind
  have pos := Rat.mul_nonneg (Rat.mul_nonneg hy pv) pu
  have le : u≤v := by grind
  have yp := Rat.mul_nonneg (Rat.mul_nonneg hy pv) (Rat.mul_nonneg hy pv)
  have exp : u=v-y*v^2+(y*v)*(y*v)*u := by grind
  have h := Rat.mul_le_mul_of_nonneg_left le yp
  have hp := Rat.mul_nonneg yp pu
  grind

private theorem reciprocal_minus (x v y u : Rat) (hy : 0≤y) (small : 2*y≤x)
    (hv : x*v=1) (hu : (x-y)*u=1) (pu : 0≤u) (pv : 0≤v) :
    v+y*v^2 ≤ u ∧ u≤v+y*v^2+2*y^2*v^3 := by
  have le : u≤2*v := by
    have h := Rat.mul_le_mul_of_nonneg_right small (Rat.mul_nonneg pu pv)
    have left : 2*y*(u*v)=2*(u-v) := by grind
    have right : x*(u*v)=u := by grind
    rw [left,right] at h
    grind
  have yp := Rat.mul_nonneg (Rat.mul_nonneg hy pv) (Rat.mul_nonneg hy pv)
  have exp : u=v+y*v^2+(y*v)*(y*v)*u := by grind
  have h := Rat.mul_le_mul_of_nonneg_left le yp
  have hp := Rat.mul_nonneg yp pu
  grind

/-- Second-order expansion of the right Riemann sum on an increasing
interval. The cubic remainder bound holds for every interval length. -/
theorem increment_plus (B j : Nat) (hB : 0<B) :
    let v := 1/(B:Rat)
    let z := (j:Rat)*v
    let mid := z-z^2/2-(j:Rat)*v^2/2
    mid ≤ harmonic (B+j)-harmonic B ∧ harmonic (B+j)-harmonic B ≤ mid+z^3 := by
  let v := 1/(B:Rat)
  have bp := Rat.natCast_pos.mpr hB
  have hv : (B:Rat)*v=1 := by have := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt bp); grind
  have pv : 0<v := (Rat.lt_div_iff bp).mpr (by grind)
  let mid (i : Nat) := (i:Rat)*v-((i:Rat)*v)^2/2-(i:Rat)*v^2/2
  change mid j ≤ harmonic (B+j)-harmonic B ∧ harmonic (B+j)-harmonic B ≤ mid j+((j:Rat)*v)^3
  induction j with
  | zero => simp [mid]; grind
  | succ i ih =>
    let y := (i:Rat)+1
    let u := 1/((B:Rat)+y)
    have ni : 0≤(i:Rat) := Rat.natCast_nonneg
    have py : 0≤y := by dsimp [y]; grind
    have pby : 0<(B:Rat)+y := by grind
    have hu : ((B:Rat)+y)*u=1 := by have := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pby); grind
    have pu : 0<u := (Rat.lt_div_iff pby).mpr (by grind)
    have step := reciprocal_plus _ _ _ _ py hv hu (Rat.le_of_lt pu) (Rat.le_of_lt pv)
    have diff : mid (i+1)=mid i+(v-y*v^2) := by dsimp only [mid,y]; simp only [Rat.natCast_add]; grind
    have incr : ((i:Rat)*v)^3+y^2*v^3 ≤ (((i:Rat)+1)*v)^3 := by
      have iv := Rat.mul_nonneg ni (Rat.le_of_lt pv)
      have v3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt pv) (Rat.le_of_lt pv)) (Rat.le_of_lt pv)
      have p := Rat.mul_nonneg (Rat.mul_nonneg ni ni) v3
      have q := Rat.mul_nonneg ni v3
      dsimp only [y]; grind
    have sum : harmonic (B+(i+1))=harmonic (B+i)+u := by
      rw [←Nat.add_assoc]; simp only [harmonic,Rat.natCast_add]; dsimp only [u,y]; grind
    rw [sum,diff]; simp only [Rat.natCast_add]; grind

/-- On a decreasing interval stopping before half the starting value,
the second-order estimate has at most twice the cubic remainder. -/
theorem increment_minus (B j : Nat) (hB : 0<B) (small : 2*j≤B) :
    let v := 1/(B:Rat)
    let z := (j:Rat)*v
    let mid := z+z^2/2-(j:Rat)*v^2/2
    mid ≤ harmonic B-harmonic (B-j) ∧ harmonic B-harmonic (B-j) ≤ mid+2*z^3 := by
  let v := 1/(B:Rat)
  have bp := Rat.natCast_pos.mpr hB
  have hv : (B:Rat)*v=1 := by have := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt bp); grind
  have pv : 0<v := (Rat.lt_div_iff bp).mpr (by grind)
  let mid (i : Nat) := (i:Rat)*v+((i:Rat)*v)^2/2-(i:Rat)*v^2/2
  change mid j ≤ harmonic B-harmonic (B-j) ∧ harmonic B-harmonic (B-j) ≤ mid j+2*((j:Rat)*v)^3
  induction j with
  | zero => simp [mid]; grind
  | succ i ih =>
    have prev := ih (by omega)
    let y := (i:Rat)
    let u := 1/((B:Rat)-y)
    have ni : 0≤y := Rat.natCast_nonneg
    have sm : 2*y≤B := by dsimp only [y]; exact_mod_cast (by omega : 2*i≤B)
    have pby : 0<(B:Rat)-y := by grind
    have hu : ((B:Rat)-y)*u=1 := by have := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt pby); grind
    have pu : 0<u := (Rat.lt_div_iff pby).mpr (by grind)
    have step := reciprocal_minus _ _ _ _ ni sm hv hu (Rat.le_of_lt pu) (Rat.le_of_lt pv)
    have diff : mid (i+1)=mid i+(v+y*v^2) := by dsimp only [mid,y]; simp only [Rat.natCast_add]; grind
    have incr : 2*(y*v)^3+2*y^2*v^3 ≤ 2*((y+1)*v)^3 := by
      have v3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt pv) (Rat.le_of_lt pv)) (Rat.le_of_lt pv)
      have p := Rat.mul_nonneg (Rat.mul_nonneg ni ni) v3
      have q := Rat.mul_nonneg ni v3
      grind
    have eq : B-(i+1)+1=B-i := by omega
    have cc : ((B-(i+1):Nat):Rat)+1=(B:Rat)-y := by
      have h : B-(i+1)+1+i=B := by omega
      have cast : ((B-(i+1):Nat):Rat)+1+i=B := by exact_mod_cast h
      dsimp only [y]; grind
    have sum : harmonic (B-i)=harmonic (B-(i+1))+u := by
      conv => lhs; rw [←eq,harmonic]
      rw [cc]
    rw [sum] at prev; rw [diff]; simp only [Rat.natCast_add]; dsimp only [y] at *; grind

private theorem scale_frac {M A G : Nat} (hM : 0<M) (hA : 0<A) (small : G≤A) :
    let v := 1/((M*A:Nat):Rat)
    let z := (G:Rat)/(A:Rat)
    ((M*G:Nat):Rat)*v=z ∧ 0≤v ∧ 0≤z ∧ z≤1 ∧ 0≤((M*G:Nat):Rat)*v^2/2 ∧
      ((M*G:Nat):Rat)*v^2/2 ≤ 1/(M:Rat) := by
  intro v z
  have mp := Rat.natCast_pos.mpr hM
  have ap := Rat.natCast_pos.mpr hA
  have prod := Rat.natCast_pos.mpr (Nat.mul_pos hM hA)
  have vz := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt prod)
  have zz := Rat.div_mul_cancel (a:=(G:Rat)) (Rat.ne_of_gt ap)
  have pos : 0<v := (Rat.lt_div_iff prod).2 (by grind)
  have nonneg : 0≤z := Rat.not_lt.mp (fun neg => by
    have := (Rat.div_lt_iff ap).1 neg
    have h := Rat.natCast_nonneg (a:=G); grind)
  have one : z≤1 := Rat.not_lt.mp (fun high => by
    have te := (Rat.lt_div_iff ap).1 high
    have cmp : (G:Rat)≤A := by exact_mod_cast small
    grind)
  have eql : ((M*G:Nat):Rat)*v=z := by
    change v*((M*A:Nat):Rat)=1 at vz
    change z*(A:Rat)=G at zz
    simp only [Rat.natCast_mul] at vz ⊢
    grind
  have vle := reciprocal_antitone (x:=(M:Rat)) (y:=((M*A:Nat):Rat)) mp
    (by exact_mod_cast (by simpa using Nat.mul_le_mul_left M hA : M≤M*A))
  have mul := Rat.mul_le_mul_of_nonneg_right one (Rat.le_of_lt pos)
  have pos2 := Rat.mul_nonneg nonneg (Rat.le_of_lt pos)
  have idem : ((M*G:Nat):Rat)*v^2=z*v := by grind
  change v≤1/(M:Rat) at vle
  refine ⟨eql,Rat.le_of_lt pos,nonneg,one,?_,?_⟩
  · apply Rat.not_lt.mp; intro neg
    have h := (Rat.div_lt_iff (by decide : (0:Rat)<2)).1 neg
    rw [idem] at h; grind
  · apply Rat.not_lt.mp; intro high
    have h := (Rat.lt_div_iff (by decide : (0:Rat)<2)).1 high
    rw [idem] at h; grind

/-- The mesh logarithm of `1+G/A` has the usual second-order expansion,
with the mesh and cubic errors kept separate. -/
theorem mesh_plus (M A G : Nat) (hM : 0<M) (hA : 0<A) (small : G≤A) :
    let z := (G:Rat)/(A:Rat)
    let D := meshLog M (A+G)-meshLog M A
    z-z^2/2-1/(M:Rat) ≤ D ∧ D ≤ z-z^2/2+z^3 := by
  intro z D
  obtain ⟨eq,_,_,_,lo,hi⟩ := scale_frac hM hA small
  have est := increment_plus (M*A) (M*G) (Nat.mul_pos hM hA)
  dsimp only at est
  rw [eq] at est; dsimp only [D,meshLog,z]; rw [Nat.mul_add]; grind

theorem mesh_minus (M X G : Nat) (hM : 0<M) (hX : 0<X) (small : 2*G≤X) :
    let z := (G:Rat)/(X:Rat)
    let D := meshLog M X-meshLog M (X-G)
    z+z^2/2-1/(M:Rat) ≤ D ∧ D ≤ z+z^2/2+2*z^3 := by
  intro z D
  obtain ⟨eq,_,_,_,lo,hi⟩ := scale_frac hM hX (by omega : G≤X)
  have fit : 2*(M*G)≤M*X := Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_left M small)
  have est := increment_minus (M*X) (M*G) (Nat.mul_pos hM hX) fit
  dsimp only at est
  rw [eq] at est; dsimp only [D,meshLog,z]; rw [Nat.mul_sub]; grind

/-- Mesh logarithms of products identify integer order. -/
theorem compare {M x y : Nat} (less : meshLog M x < meshLog M y) : x<y := by
  apply Nat.lt_of_not_ge
  intro h
  have mono := harmonic_mono (Nat.mul_le_mul_left M h)
  dsimp only [meshLog] at less; grind

/-- Logarithm of the likelihood ratio for increasing the two outcomes'
weights by opposite integer shifts. The main term is written in the two
relative shifts and all cubic errors are explicit. -/
theorem likelihood_mesh (M A X G r t : Nat) (hM : 0<M) (hA : 0<A) (hX : 0<X)
    (gp : G≤A) (gm : 2*G≤X) :
    let u := (G:Rat)/(A:Rat)
    let v := (G:Rat)/(X:Rat)
    let core := (r:Rat)*(u-u^2/2)-(t:Rat)*(v+v^2/2)
    let lhs := meshLog M ((A+G)^r*(X-G)^t)-meshLog M (A^r*X^t)
    let err := (2*((r:Rat)+t)+1)*(1/(M:Rat))
    core-2*(t:Rat)*v^3-err ≤ lhs ∧ lhs ≤ core+(r:Rat)*u^3+err := by
  intro u v core lhs err
  let p := meshLog M (A+G)-meshLog M A
  let q := meshLog M X-meshLog M (X-G)
  have left := mesh_plus M A G hM hA gp
  have right := mesh_minus M X G hM hX gm
  have pn : 0≤(r:Rat) := Rat.natCast_nonneg
  have tn : 0≤(t:Rat) := Rat.natCast_nonneg
  have mp := Rat.natCast_pos.mpr hM
  have pos : 0<1/(M:Rat) := (Rat.lt_div_iff mp).mpr (by grind)
  have rp := Rat.mul_le_mul_of_nonneg_left left.1 pn
  have rq := Rat.mul_le_mul_of_nonneg_left left.2 pn
  have tp := Rat.mul_le_mul_of_nonneg_left right.1 tn
  have tq := Rat.mul_le_mul_of_nonneg_left right.2 tn
  have top := log_pair M (A+G) (X-G) r t hM (by omega) (by omega)
  have bot := log_pair M A X r t hM hA hX
  have rpPos := Rat.mul_nonneg pn (Rat.le_of_lt pos)
  have tpPos := Rat.mul_nonneg tn (Rat.le_of_lt pos)
  dsimp only [lhs,core,err,u,v]; grind

private theorem cancel {x y z : Rat} (h : z≠0) (e : x*z=y*z) : x=y := by
  simpa only [Rat.mul_div_cancel h] using congrArg (fun q => q/z) e

private theorem quadratic_identity (a b r t G : Rat) (ap : 0<a) (bp : 0<b)
    (rp : 0<r) (tp : 0<t) (gap : G=b*r-a*t) :
    let N := r+t
    let Z := a+b
    let u := G/(N*a)
    let v := G/(N*b)
    let Q := G^2/(2*N*a*b)
    r*(u-u^2/2)-t*(v+v^2/2)=Q+(G/Z)*(v^2-u^2)/2 := by
  intro N Z u v Q
  have np : 0<N := by dsimp [N]; grind
  have zp : 0<Z := by dsimp [Z]; grind
  have un := Rat.div_mul_cancel (a:=G) (Rat.ne_of_gt (Rat.mul_pos np ap))
  have vn := Rat.div_mul_cancel (a:=G) (Rat.ne_of_gt (Rat.mul_pos np bp))
  have gn := Rat.div_mul_cancel (a:=G) (Rat.ne_of_gt zp)
  have pp : 0<2*N*a*b := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) np) ap) bp
  have qn := Rat.div_mul_cancel (a:=G^2) (Rat.ne_of_gt pp)
  change u*(N*a)=G at un
  change v*(N*b)=G at vn
  change Q*(2*N*a*b)=G^2 at qn
  let f := G/Z
  change f*Z=G at gn
  have e1 : r*Z=N*a+G := by dsimp [N,Z]; grind
  have e2 : t*Z=N*b-G := by dsimp [N,Z]; grind
  have hQ : (u+v)*f=2*Q := by
    have common : (u+v)*f*(N*a*b*Z)=2*Q*(N*a*b*Z) := by grind
    have nonzero : N*a*b*Z≠0 := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos np ap) bp) zp)
    exact cancel nonzero common
  have first : r*u-t*v=(u+v)*f := by
    have mul : (r*u-t*v)*Z=((u+v)*f)*Z := by grind
    exact cancel (Rat.ne_of_gt zp) mul
  have second : r*u^2+t*v^2=(u+v)*f+f*(u^2-v^2) := by
    have mul : (r*u^2+t*v^2)*Z=((u+v)*f+f*(u^2-v^2))*Z := by grind
    exact cancel (Rat.ne_of_gt zp) mul
  grind

private theorem frac_nonneg {g a : Rat} (hg : 0≤g) (ha : 0<a) : 0≤g/a :=
  Rat.not_lt.mp (fun bad => by have := (Rat.div_lt_iff ha).1 bad; grind)

private theorem cubic_terms (r t u v f : Rat) (rp : 0<r) (tp : 0<t)
    (u0 : 0≤u) (v0 : 0≤v) (f0 : 0≤f) (fu : f≤(r+t)*u) (fv : f≤(r+t)*v) :
    2*t*v^3-f*(v^2-u^2)/2≤3*(r+t)*(u^3+v^3) ∧
    f*(v^2-u^2)/2+r*u^3≤3*(r+t)*(u^3+v^3) := by
  have u2 := Rat.mul_nonneg u0 u0
  have v2 := Rat.mul_nonneg v0 v0
  have hu := Rat.mul_le_mul_of_nonneg_right fu u2
  have hv := Rat.mul_le_mul_of_nonneg_right fv v2
  have u3 := Rat.mul_nonneg u2 u0
  have v3 := Rat.mul_nonneg v2 v0
  have pu := Rat.mul_nonneg f0 u2
  have pv := Rat.mul_nonneg f0 v2
  have ru := Rat.mul_nonneg (Rat.le_of_lt rp) u3
  have tu := Rat.mul_nonneg (Rat.le_of_lt tp) u3
  have rv := Rat.mul_nonneg (Rat.le_of_lt rp) v3
  have tv := Rat.mul_nonneg (Rat.le_of_lt tp) v3
  have hh := Rat.div_mul_cancel (a:=f*(v^2-u^2)) (by decide : (2:Rat)≠0)
  grind

private theorem cubic_control (a b r t G : Rat) (ap : 0<a) (bp : 0<b)
    (rp : 0<r) (tp : 0<t) (gp : 0≤G) :
    let N := r+t
    let Z := a+b
    let u := G/(N*a)
    let v := G/(N*b)
    let shift := (G/Z)*(v^2-u^2)/2
    let error := 3*N*(u^3+v^3)
    2*t*v^3-shift ≤ error ∧ shift+r*u^3 ≤ error := by
  intro N Z u v dif err
  have np : 0<N := by dsimp [N]; grind
  have zp : 0<Z := by dsimp [Z]; grind
  have u0 : 0≤u := frac_nonneg gp (Rat.mul_pos np ap)
  have v0 : 0≤v := frac_nonneg gp (Rat.mul_pos np bp)
  let f := G/Z
  have f0 : 0≤f := frac_nonneg gp zp
  have un : u*(N*a)=G := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos np ap))
  have vn : v*(N*b)=G := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos np bp))
  have fn : f*Z=G := Rat.div_mul_cancel (Rat.ne_of_gt zp)
  have fu : f≤N*u := Rat.not_lt.mp (fun bad => by
    have h := Rat.mul_lt_mul_of_pos_right bad ap
    have z := Rat.mul_le_mul_of_nonneg_left (by dsimp [Z]; grind : a≤Z) f0
    grind)
  have fv : f≤N*v := Rat.not_lt.mp (fun bad => by
    have h := Rat.mul_lt_mul_of_pos_right bad bp
    have z := Rat.mul_le_mul_of_nonneg_left (by dsimp [Z]; grind : b≤Z) f0
    grind)
  exact cubic_terms r t u v f rp tp u0 v0 f0 fu fv

/-- Uniform quadratic expansion of the log likelihood of a binomial
outcome. The quadratic term is precisely `(r-Np)^2/(2Np(1-p))`.
Choosing a finer harmonic mesh removes the last term in the error. -/
theorem gaussian_mesh (M a b r t : Nat) (hM : 0<M) (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (ht : 0<t) (above : a*t≤b*r) :
    let N := r+t
    let G := b*r-a*t
    let A := N*a
    let X := N*b
    let u := (G:Rat)/(A:Rat)
    let v := (G:Rat)/(X:Rat)
    let Q := (G:Rat)^2/(2*(N:Rat)*a*b)
    let err := 3*(N:Rat)*(u^3+v^3)+(2*(N:Rat)+1)*(1/(M:Rat))
    let lhs := meshLog M ((r*(a+b))^r*(t*(a+b))^t) - meshLog M (A^r*X^t)
    G≤A → 2*G≤X → Q-err≤lhs ∧ lhs≤Q+err := by
  intro N G A X u v Q err lhs gp gm
  have hA : 0<A := Nat.mul_pos (by dsimp [N]; omega) ha
  have hX : 0<X := Nat.mul_pos (by dsimp [N]; omega) hb
  have eq₁ : A+G=r*(a+b) := by dsimp [A,N,G]; grind
  have eq₂ : X-G=t*(a+b) := by dsimp [X,N,G]; grind
  have ag := Rat.natCast_pos.mpr ha
  have bg := Rat.natCast_pos.mpr hb
  have rg := Rat.natCast_pos.mpr hr
  have tg := Rat.natCast_pos.mpr ht
  have gg := Rat.natCast_nonneg (a:=G)
  have zc : (G:Rat)=(b:Rat)*r-(a:Rat)*t := by
    have eq : G+a*t=b*r := Nat.sub_add_cancel above
    have cast : (G:Rat)+(a:Rat)*t=(b:Rat)*r := by exact_mod_cast eq
    grind
  have q := quadratic_identity a b r t G ag bg rg tg zc
  have c := cubic_control a b r t G ag bg rg tg gg
  have l := likelihood_mesh M A X G r t hM hA hX gp gm
  rw [eq₁,eq₂] at l
  dsimp only [u,v,Q,err,lhs,N,A,X] at *
  simp only [Rat.natCast_mul,Rat.natCast_add] at l ⊢
  grind

/-- Any finer mesh differs from the integer logarithm used for the
compensated threshold by at most one. -/
theorem mesh_floor_bounds (M d : Nat) (hM : 0<M) (hd : 0<d) :
    (logFloor d:Rat)-1 ≤ meshLog M d ∧ meshLog M d ≤ (logFloor d:Rat)+1 := by
  have core := floor_range d
  have log1 : harmonic 1=1 := by decide +kernel
  have low := (grid_enclosure hd hM).1
  have high := common_refinement (d:=d) (r:=M) (s:=1) hd hM (by decide)
  have w := mesh_width (l:=1) (n:=d) (r:=1) (by decide) hd (by decide)
  have dp := Rat.natCast_pos.mpr hd
  have ip : 0 < 1/(d:Rat) := (Rat.lt_div_iff dp).2 (by grind)
  simp only [meshLower,meshUpper,Nat.one_mul,Nat.mul_one] at high low w
  dsimp only [lowerSum] at low
  dsimp only [meshLog]; rw [Nat.mul_comm M d]; grind

/-- A Gaussian exponent of at least half the logarithm of `d`, up to a
fixed additive margin, makes the likelihood ratio at most `1/sqrt(d)`.
Both sides of the conclusion are integers. -/
theorem likelihood_upper_decay (d a b r t : Nat) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (hr : 0<r) (ht : 0<t) (above : a*t≤b*r) :
    let N := r+t
    let G := b*r-a*t
    let A := N*a
    let X := N*b
    let u := (G:Rat)/(A:Rat)
    let v := (G:Rat)/(X:Rat)
    let Q := (G:Rat)^2/(2*(N:Rat)*a*b)
    G≤A → 2*G≤X → 3*(N:Rat)*(u^3+v^3)≤1 →
      (logFloor d:Rat)+8≤2*Q →
    d*(N^N*(a^r*b^t))^2 ≤ ((r^r*t^t)*(a+b)^N)^2 := by
  intro N G A X u v Q gp gm small strong
  let M := 2*N+2
  have hM : 0<M := by dsimp [M]; omega
  let U := (r*(a+b))^r*(t*(a+b))^t
  let V := A^r*X^t
  have hN : 0<N := by dsimp [N]; omega
  have hZ : 0<a+b := by omega
  have hU : 0<U := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hr hZ)) (Nat.pow_pos (Nat.mul_pos ht hZ))
  have hV : 0<V := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hN ha)) (Nat.pow_pos (Nat.mul_pos hN hb))
  have expansion := (gaussian_mesh M a b r t hM ha hb hr ht above gp gm).1
  change Q-(3*(N:Rat)*(u^3+v^3)+(2*(N:Rat)+1)*(1/(M:Rat))) ≤ meshLog M U-meshLog M V at expansion
  have mp := Rat.natCast_pos.mpr hM
  have invpos : 0<1/(M:Rat) := (Rat.lt_div_iff mp).mpr (by grind)
  have cost := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt mp)
  have scale : (M:Rat)=2*(N:Rat)+2 := by dsimp [M]; simp
  have invsmall := reciprocal_antitone (x:=1) (y:=(M:Rat)) (by decide) (by
    exact_mod_cast hM)
  have mult := (log_mul M d (V^2) hM hd (Nat.pow_pos hV)).2
  have sqU := (log_mul M U U hM hU hU).1
  have sqV := (log_mul M V V hM hV hV).2
  rw [← Nat.pow_two] at sqU sqV
  have ld := (mesh_floor_bounds M d hM hd).2
  have analytic : meshLog M (d*V^2)<meshLog M (U^2) := by
    have er : (2*(N:Rat)+1)*(1/(M:Rat))≤1 := by grind
    have lerr : 1/(M:Rat)≤1 := by simpa only [show (1:Rat)/1=1 by decide +kernel] using invsmall
    grind
  have ep := Nat.le_of_lt (compare analytic)
  have num : U=(r^r*t^t)*(a+b)^N := by
    dsimp [U,N]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add]; ac_rfl
  have den : V=N^N*(a^r*b^t) := by
    dsimp only [A,X,V]; rw [Nat.mul_pow,Nat.mul_pow]; change _=(r+t)^(r+t)*(a^r*b^t)
    rw [Nat.pow_add (r+t)]; dsimp only [N]; ac_rfl
  simpa only [num,den] using ep

/-- Uniform cubic error control at the compensated scale. Typically `U`
is the square-root window, `L` the integer logarithm and `W` a constant
depending only on the compact range of densities. -/
theorem cubic_budget (N A X G U L W : Nat) (hu : 0<U) (ha : 0<A) (hx : 0<X)
    (size : N≤8*(U*U)*L) (pos : G*U≤W*A) (neg : G*U≤W*X)
    (room : 48*W^3*L≤U) :
    3*(N:Rat)*(((G:Rat)/(A:Rat))^3+((G:Rat)/(X:Rat))^3) ≤ 1 := by
  have fit (B : Nat) (hp : 0<B) (cmp : G*U≤W*B) :
      (((G:Rat)/(B:Rat))*(U:Rat))^3 ≤ (W:Rat)^3 := by
    have bp := Rat.natCast_pos.mpr hp
    have eq := Rat.div_mul_cancel (a:=(G:Rat)) (Rat.ne_of_gt bp)
    have c : (G:Rat)*U ≤ (W:Rat)*B := by exact_mod_cast cmp
    have r : ((G:Rat)/B)*U ≤ W := Rat.not_lt.mp (fun high => by
      have h := Rat.mul_lt_mul_of_pos_right high bp
      rw [show ((G:Rat)/B)*U*B=((G:Rat)/B*B)*U by grind,eq] at h
      exact Rat.not_lt.mpr c h)
    have nn := Rat.mul_nonneg (frac_nonneg (Rat.natCast_nonneg (a:=G)) bp) (Rat.natCast_nonneg (a:=U))
    have w0 : 0≤(W:Rat) := Rat.natCast_nonneg
    have m2 := Rat.mul_le_mul_of_nonneg_right r nn
    have m2' := Rat.mul_le_mul_of_nonneg_left r w0
    have sq := Rat.le_trans m2 m2'
    have cu := Rat.mul_le_mul_of_nonneg_right sq nn
    have ct := Rat.mul_le_mul_of_nonneg_left r (Rat.mul_nonneg w0 w0)
    grind
  have ea := fit A ha pos
  have ex := fit X hx neg
  have nsmall : 6*N*W^3≤U^3 := by
    calc _ ≤ 6*(8*(U*U)*L)*W^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 size)
         _ = (48*W^3*L)*(U*U) := by rw [show (48:Nat)=6*8 by decide]; ac_rfl
         _ ≤ U*(U*U) := Nat.mul_le_mul_right _ room
         _ = _ := by simp [Nat.pow_succ,Nat.mul_assoc]
  have nn : 0≤3*(N:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have c₁ := Rat.mul_le_mul_of_nonneg_left ea nn
  have c₂ := Rat.mul_le_mul_of_nonneg_left ex nn
  have numer : 6*(N:Rat)*(W:Rat)^3≤(U:Rat)^3 := by exact_mod_cast nsmall
  have up := Rat.natCast_pos.mpr hu
  have up3 : 0<(U:Rat)*(U:Rat)*(U:Rat) := Rat.mul_pos (Rat.mul_pos up up) up
  apply Rat.not_lt.mp; intro bad
  have gt := Rat.mul_lt_mul_of_pos_right bad up3
  grind

end Bootstrap.LogLikelihood
