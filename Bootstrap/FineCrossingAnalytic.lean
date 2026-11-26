import Bootstrap.FineCrossing
import Bootstrap.RefinedAnalytic

/-! The inverse height expansion in the analytic coordinates of
Corollary 4.2, evaluated at arbitrarily fine rational precisions. -/
namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear RefinedCritical

private theorem normalize {a b d h C : Nat} (mass : 0<a+b) (ab : a≤b) (hu : 1≤unit d)
    (lo : (b-a)*d≤b*h+correction a b d (L d)+C*(a+b)*unit d)
    (hi : b*h+correction a b d (L d)≤(b-a)*d+C*(a+b)*unit d) :
    let q := (a:Rat)/((a+b:Nat):Rat)
    Close (((C+1:Nat):Rat)*unit d+1) (deficit d h q) (rootRat (q*d*(L d))) := by
  let q := (a:Rat)/((a+b:Nat):Rat)
  let t := rootRat (q*d*(L d))
  let e := ((C+1:Nat):Rat)*unit d+1
  obtain ⟨ltst,utst⟩ := integer_tests (d:=d) (h:=h) (c:=C+1) mass ab
  have mp : 0<(a+b)*unit d := Nat.mul_pos mass hu
  have add : (C+1)*(a+b)*unit d=C*(a+b)*unit d+(a+b)*unit d := by grind
  have l : ¬ e≤deficit d h q-t := by
    intro h; have z := ltst h; rw [add] at z; omega
  have u : ¬ deficit d h q-t≤ -e := by
    intro bad
    have ne : deficit d h q-t ≤ -(((C+1:Nat):Rat)*unit d)-1 := by dsimp only [e] at bad; grind
    have z := utst ne; rw [add] at z; omega
  change Close e (deficit d h q) t
  unfold Close; grind

private theorem compact_mesh (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃J,∀ j, J≤j → 2*aspectIndex p j≤2^j := by
  obtain ⟨_,J,_,h⟩ := compact p pos small
  exact ⟨J,fun j hj => by have hh := (h j hj).2.1; omega⟩

/-- The signed mean deficit at the actual crossing has the Gaussian
square-root correction with a uniform error at every dyadic precision. -/
theorem normalized_height (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃ C D : Nat, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (torusAdj (d:=d) (n:=n)) p) f ∧
      ∀ j, d≤j →
        let q := Dyadic.lower (realIntervals p) j
        Close ((C:Rat)*unit d) (deficit d (height f) q) (rootRat (q*d*(L d))) := by
  obtain ⟨D,C,h⟩ := real_height p pos small
  obtain ⟨J,hJ⟩ := compact_mesh p pos small
  obtain ⟨T,hT⟩ := unit_dominates 1 0
  refine ⟨C+2,D+J+T,fun d hd => ?_⟩
  obtain ⟨f,hf,all⟩ := h d (by omega)
  refine ⟨f,hf,fun j hj => ?_⟩
  let a := aspectIndex p j
  let m := 2^j
  let b := m-a
  have half : 2*a≤m := hJ j (by omega)
  have ml : a+b=m := by dsimp only [b]; omega
  have mp : 0<m := Nat.two_pow_pos _
  have hu : 1≤unit d := by simpa only [Nat.pow_zero,Nat.one_mul] using hT d (by omega)
  have z := all j hj
  change (b-a)*d≤b*height f+correction a b d (L d)+C*m*unit d ∧
    b*height f+correction a b d (L d)≤(b-a)*d+C*m*unit d at z
  have h := normalize (h:=height f) (a:=a) (b:=b) (C:=C) (by omega) (by dsimp only [b]; omega) hu
    (by rw [ml]; exact z.1) (by rw [ml]; exact z.2)
  let q := Dyadic.lower (realIntervals p) j
  change Close _ (deficit _ _ ((a:Rat)/((a+b:Nat):Rat))) _ at h
  rw [ml] at h
  change Close (((C+1:Nat):Rat)*unit d+1) (deficit d (height f) q) (rootRat (q*d*(L d))) at h
  have ur : (1:Rat)≤(unit d:Rat) := by exact_mod_cast hu
  change Close (((C+2:Nat):Rat)*unit d) (deficit d (height f) q) (rootRat (q*d*(L d)))
  unfold Close at *
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
  grind

theorem quarter_height_expansion : ∃D C, ∀d, D≤d → ∃f,
    IsFirstSide (fun n => AtLeastHalf (torusAdj (d:=d) (n:=n)) 1 3) f ∧
    2*d≤3*height f+2*root (d*L d)+C*unit d ∧
    3*height f+2*root (d*L d)≤2*d+C*unit d := by
  obtain ⟨D,C,h⟩ := rational_height 1 3 (by decide) (by decide)
  obtain ⟨T,hT⟩ := unit_dominates 1 0
  refine ⟨D+T,C+1,fun d hd => ?_⟩
  obtain ⟨f,hf,low,hi,_⟩ := h d (by omega)
  obtain ⟨r,s⟩ := quarter_correction d (L d)
  have hu : 1≤unit d := by simpa only [Nat.pow_zero,Nat.one_mul] using hT d (by omega)
  change 2*d≤_ at low
  change _≤2*d+_ at hi
  have expand : (C+1)*unit d=C*unit d+unit d := Nat.succ_mul ..
  exact ⟨f,hf,by omega,by omega⟩

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear RefinedCritical

/-- The two terms in the expansion of H(f_p(d)), with independent
precisions for the real density, the integral for ln d, and the square root. -/
def inverseCenter (q : Rat) (d M k : Nat) : Rat :=
  ((1-2*q)*(d:Rat)-sqrtAt (q*d*LogLikelihood.meshLog M d) k)/(1-q)

/-- Every real density strictly between zero and one half obeys the
inverse formula. The estimate holds at every logarithm and square-root
mesh, and all dyadic density precisions j≥d. -/
theorem analytic_height (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃ C D : Nat, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (torusAdj (d:=d) (n:=n)) p) f ∧
      ∀ j M k, d≤j → 0<M → 0<k →
        Close ((C:Rat)*unit d) (height f) (inverseCenter (Dyadic.lower (realIntervals p) j) d M k) := by
  obtain ⟨C,D,old⟩ := normalized_height p pos small
  obtain ⟨J,comp⟩ := compact_mesh p pos small
  obtain ⟨T,hT⟩ := unit_dominates 1 0
  obtain ⟨B,hB⟩ := LogScale.diverges 2
  refine ⟨2*(C+5),D+J+T+B+1,fun d hd => ?_⟩
  obtain ⟨f,hf,loc⟩ := old d (by omega)
  refine ⟨f,hf,fun j M k hj hm hk => ?_⟩
  let I := realIntervals p
  let q := Dyadic.lower I j
  let U : Rat := unit d
  let H : Rat := height f
  let s := sqrtAt (q*d*LogLikelihood.meshLog M d) k
  let r := rootRat (q*d*(L d))
  let z := inverseCenter q d M k
  let W := (C:Rat)*U+5*U
  have mp : (0:Rat)<((2^j:Nat):Rat) := by exact_mod_cast Nat.two_pow_pos j
  have ratio : q*((2^j:Nat):Rat)=(I.index j:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt mp)
  have half : 2*q≤1 := by
    have h := comp j (by omega)
    change 2*I.index j≤2^j at h
    have cast : 2*(I.index j:Rat)≤((2^j:Nat):Rat) := by exact_mod_cast h
    apply Rat.le_of_mul_le_mul_right (c:=((2^j:Nat):Rat)) _ mp
    rw [Rat.mul_assoc,ratio,Rat.one_mul]; exact cast
  have unitq := Dyadic.bounds I j
  have hu : 1≤unit d := by simpa only [Nat.pow_zero,Nat.one_mul] using hT d (by omega)
  have approx := root_proximity (d:=d) (M:=M) (k:=k) (p:=q)
    ⟨unitq.1,Rat.le_trans unitq.2.1 unitq.2.2.1⟩ (by omega) hm hk (hB _ (by omega)) hu
  have base := loc j hj
  change Close ((C:Rat)*U) (deficit d H q) r at base
  change Close (5*U) r s at approx
  have wpos : 0<1-q := by grind
  have Wpos : 0≤W := by
    have cp := Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=unit d))
    have up := Rat.natCast_nonneg (a:=unit d)
    dsimp only [W,U] at *; grind
  have slack := Rat.mul_le_mul_of_nonneg_left (show 1≤2*(1-q) by grind) Wpos
  have zz : z*(1-q)=(1-2*q)*d-s := Rat.div_mul_cancel (Rat.ne_of_gt wpos)
  have scale : ((2*(C+5):Nat):Rat)*U=2*W := by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    dsimp only [W]; grind
  change Close (((2*(C+5):Nat):Rat)*U) H z
  rw [scale]; unfold Close at *
  unfold deficit at base
  constructor <;> apply Rat.le_of_mul_le_mul_right (c:=1-q) _ wpos <;> rw [Rat.add_mul] <;> grind

end Bootstrap.FineCrossing

namespace Bootstrap.FineCrossing
open Bernoulli ProductPolynomial RealCritical FineScale FineInversion RealLinear RefinedCritical

/-- The integer width used in the inverse estimate has square at most
2d/ln d, uniformly over the reciprocal-integral meshes. -/
theorem inverse_radius_bound {d M C : Nat} (hd : 0<d) (hm : 0<M)
    (hl : 1≤L d) (hu : 1≤unit d) :
    (((C:Rat)*unit d)*((C:Rat)*unit d))*LogLikelihood.meshLog M d ≤ 2*(C:Rat)*C*d := by
  let U : Rat := unit d
  let l : Rat := L d
  let y := LogLikelihood.meshLog M d
  have u := (unit_window d hl hu).1
  have ul : U*U*l≤(d:Rat) := by
    dsimp only [U,l]; exact_mod_cast (show unit d*unit d*L d≤d by simpa only [Nat.pow_two] using u)
  have lo : 1≤l := by dsimp only [l]; exact_mod_cast hl
  have up := (LogLikelihood.mesh_floor_bounds M d hm hd).2
  change y≤l+1 at up
  have us := Rat.mul_nonneg (Rat.natCast_nonneg (a:=unit d)) (Rat.natCast_nonneg (a:=unit d))
  change 0≤U*U at us
  have step := Rat.mul_le_mul_of_nonneg_left (show y≤2*l by grind) us
  have cpos := Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=C))
  have fin := Rat.mul_le_mul_of_nonneg_left (show U*U*y≤2*d by grind) cpos
  change ((C:Rat)*U)*((C:Rat)*U)*y≤_
  grind

/-- Squared form of the O_p(sqrt(d/ln d)) error, at the same crossing
side and at every positive mesh for the analytic quantities. -/
theorem analytic_height_squared (p : UnitReal) (pos : Above p 0) (small : Below p (1/2)) :
    ∃ C D : Nat, ∀d, D≤d → ∃f, IsFirstSide (fun n => HalfFills (torusAdj (d:=d) (n:=n)) p) f ∧
      ∀ j M k, d≤j → 0<M → 0<k →
        let e := (height f:Rat)-inverseCenter (Dyadic.lower (realIntervals p) j) d M k
        e*e*LogLikelihood.meshLog M d≤(C:Rat)*d := by
  obtain ⟨C,D,base⟩ := analytic_height p pos small
  obtain ⟨T,hT⟩ := unit_dominates 1 0
  obtain ⟨B,hB⟩ := LogScale.diverges 2
  refine ⟨2*C*C,D+T+B+1,fun d hd => ?_⟩
  obtain ⟨f,hf,h⟩ := base d (by omega)
  refine ⟨f,hf,fun j M k hj hm hk => ?_⟩
  let E := (C:Rat)*unit d
  let e := (height f:Rat)-inverseCenter (Dyadic.lower (realIntervals p) j) d M k
  let y := LogLikelihood.meshLog M d
  have close := h j M k hj hm hk
  change Close E _ _ at close
  have nonneg : 0≤(E-e)*(E+e) := Rat.mul_nonneg
    (by dsimp only [e]; obtain ⟨x,z⟩ := close; grind)
    (by dsimp only [e]; obtain ⟨x,z⟩ := close; grind)
  have hu : 1≤unit d := by simpa only [Nat.pow_zero,Nat.one_mul] using hT d (by omega)
  have hl : 2≤L d := hB _ (by omega)
  have lo : (1:Rat)≤(L d:Rat) := by exact_mod_cast (show 1≤L d by omega)
  have ln := (LogLikelihood.mesh_floor_bounds M d hm (by omega)).1
  have yp : 0≤y := by change (L d:Rat)-1≤y at ln; grind
  have err := Rat.mul_le_mul_of_nonneg_right (show e*e≤E*E by grind) yp
  have bound := inverse_radius_bound (C:=C) (d:=d) (by omega) hm (by omega) hu
  change E*E*y≤2*(C:Rat)*C*d at bound
  change e*e*y≤((2*C*C:Nat):Rat)*d
  simp only [Rat.natCast_mul,Rat.natCast_ofNat]
  exact Rat.le_trans err bound

end Bootstrap.FineCrossing
