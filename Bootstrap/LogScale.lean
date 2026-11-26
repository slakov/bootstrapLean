import Bootstrap.BoxDensity

/-! A rational approximation to the natural logarithm on integer arguments.
The left and right unit-mesh sums for the integral of 1/x enclose the
logarithm between H(d)-1 and H(d)-1/d. Their difference is less than one.
Rounding H(d) down therefore retains the leading coefficient when the
logarithm enters under the square root in Section 4. -/
namespace Bootstrap.LogScale

def harmonic : Nat → Rat
  | 0 => 0
  | n+1 => harmonic n + 1/(n+1 : Rat)

def logFloor (d : Nat) := (harmonic d).floor.toNat

theorem reciprocal_antitone {x y : Rat} (px : 0<x) (xy : x≤y) : 1/y≤1/x := by
  have py : 0<y := by grind
  have h := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt py)
  have pos : 0<1/y := (Rat.lt_div_iff py).mpr (by grind)
  have bound := Rat.mul_le_mul_of_nonneg_left xy (Rat.le_of_lt pos)
  by_cases fail : 1/x<1/y
  · have bad := (Rat.div_lt_iff px).mp fail
    grind
  · exact Rat.not_lt.mp fail

theorem harmonic_mono {d e : Nat} (h : d≤e) : harmonic d ≤ harmonic e := by
  induction e generalizing d with
  | zero =>
    have he : d=0 := by omega
    subst d; exact Rat.le_refl
  | succ e ih =>
    by_cases eq : d=e+1
    · subst d; exact Rat.le_refl
    · have hh := ih (d:=d) (by omega)
      have hp : 0<(e:Rat)+1 := by have := Rat.natCast_nonneg (a:=e); grind
      have add : 0<1/((e:Rat)+1) := (Rat.lt_div_iff hp).mpr (by grind)
      simp only [harmonic]; grind

private theorem interval (n u : Nat) (hn : 0<n) (hu : u≤n) :
    harmonic n+(u:Rat)*(1/((n:Rat)+(n:Rat))) ≤ harmonic (n+u) ∧
    harmonic (n+u) ≤ harmonic n+(u:Rat)*(1/(n:Rat)) := by
  have p : 0<(n:Rat) := Rat.natCast_pos.mpr hn
  induction u with
  | zero => simp; grind
  | succ u ih =>
    obtain ⟨hl,hr⟩ := ih (by omega)
    have up : (0:Rat) ≤ u := Rat.natCast_nonneg
    have hx : 0 < (n:Rat)+(u:Rat)+1 := by grind
    have un : (u:Rat)+1 ≤ n := by exact_mod_cast hu
    have termL := reciprocal_antitone hx (show (n:Rat)+u+1≤n+n by grind)
    have termR := reciprocal_antitone p (show (n:Rat)≤n+u+1 by grind)
    change _ ≤ harmonic (n+u+1) ∧ harmonic (n+u+1) ≤ _
    simp only [harmonic,Rat.natCast_add]
    grind

theorem two_bounds (j : Nat) :
    (j:Rat)+1 ≤ 2*harmonic (2^j) ∧ harmonic (2^j) ≤ (j:Rat)+1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    let n := 2^j
    have hp : 0<n := Nat.two_pow_pos _
    obtain ⟨lo,hi⟩ := interval n n hp (Nat.le_refl _)
    have cast : 0<(n:Rat) := Rat.natCast_pos.mpr hp
    have eq := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt cast)
    have eq₂ := Rat.div_mul_cancel (a:=1) (b:=(n:Rat)+n) (by grind)
    have val : (2:Nat)^(j+1)=n+n := by rw [Nat.pow_succ,Nat.mul_two]
    rw [val]; simp only [Rat.natCast_add]
    change (j:Rat)+1≤2*harmonic n ∧ harmonic n≤(j:Rat)+1 at ih
    grind

private theorem h_nonneg (d : Nat) : 0≤harmonic d := harmonic_mono (Nat.zero_le d)

theorem floor_range (d : Nat) :
    (logFloor d : Rat) ≤ harmonic d ∧ harmonic d < (logFloor d : Rat)+1 := by
  have pos : 0≤(harmonic d).floor := Rat.le_floor_iff.mpr (by simpa using h_nonneg d)
  have he := Int.toNat_of_nonneg pos
  dsimp only [logFloor]
  have eq : (((harmonic d).floor.toNat:Nat):Rat) = ((harmonic d).floor:Rat) := by exact_mod_cast he
  rw [eq]
  exact ⟨Rat.floor_le _,by simpa using Rat.lt_floor_add_one (harmonic d)⟩

/-- The exact right and left rectangle sums for the unit grid on [1,d].
Each summand is respectively the smaller and the larger endpoint value
of 1/x, whose monotonicity gives the integral enclosure. -/
def lowerSum (d : Nat) := harmonic d-1

def upperSum (d : Nat) := harmonic d-1/(d:Rat)

theorem integral_band {d : Nat} (hd : 0<d) :
    (logFloor d:Rat)-1 ≤ lowerSum d ∧ upperSum d ≤ (logFloor d:Rat)+1 ∧
    lowerSum d ≤ upperSum d ∧ upperSum d < lowerSum d+1 := by
  have hl := floor_range d
  have dp := Rat.natCast_pos.mpr hd
  have e : 1/(d:Rat) ≤ 1 := by
    have one : (1:Rat)≤d := by exact_mod_cast hd
    simpa only [show (1:Rat)/1=1 by decide +kernel] using reciprocal_antitone (by decide : (0:Rat)<1) one
  have p : 0<1/(d:Rat) := (Rat.lt_div_iff dp).mpr (by grind)
  unfold upperSum lowerSum
  grind

theorem diverges (M : Nat) : ∃ D, ∀ d, D≤d → M≤logFloor d := by
  refine ⟨2^(2*M),?_⟩
  intro d hd
  have hh := (two_bounds (2*M)).1
  have hm := harmonic_mono hd
  have hf := (floor_range d).2
  have bound : (M:Rat) < (logFloor d:Rat)+1 := by simp only [Rat.natCast_mul] at hh; grind
  have : M < logFloor d+1 := by exact_mod_cast bound
  omega

theorem sublinear (M : Nat) : ∃ D, ∀ d, D≤d → M*logFloor d≤d := by
  obtain ⟨S,poly⟩ := Bootstrap.eventual_poly_le_two_pow (2*M) 1
  refine ⟨2^S,?_⟩
  intro d hd
  have nonzero : d≠0 := by have := Nat.two_pow_pos S; omega
  let j := d.log2
  have cut := Nat.le_of_lt (Nat.lt_log2_self (n:=d))
  have hm := harmonic_mono cut
  have bound := (two_bounds (j+1)).2
  have hf := (floor_range d).1
  have cmp : (logFloor d:Rat) ≤ (j:Rat)+2 := by
    change harmonic d ≤ harmonic (2^(j+1)) at hm
    simp only [Rat.natCast_add] at bound
    grind
  have size : logFloor d ≤ j+2 := by exact_mod_cast cmp
  have h := poly j ((Nat.le_log2 nonzero).mpr hd)
  rw [Nat.pow_one] at h
  calc _ ≤ M*(j+2) := Nat.mul_le_mul_left _ size
       _ ≤ (2*M)*(j+1) := by simp only [Nat.mul_add,Nat.mul_one]; grind
       _ ≤ 2^j := h
       _ ≤ _ := Nat.log2_self_le nonzero

/-- The lower sum for an equal mesh of length `1/r` on [l,n].
The r appearing when evaluating 1/x cancels the width of the mesh. -/
def meshLower (l n r : Nat) := harmonic (n*r)-harmonic (l*r)

/-- The upper sum uses the left endpoints of the same partition. -/
def meshUpper (l n r : Nat) := harmonic (n*r-1)-harmonic (l*r-1)

private theorem one_block {n r : Nat} (hn : 0<n) (hr : 0<r) :
    1/((n:Rat)+1) ≤ harmonic ((n+1)*r)-harmonic (n*r) ∧
    harmonic ((n+1)*r-1)-harmonic (n*r-1) ≤ 1/(n:Rat) := by
  let x := n*r
  let y := (n+1)*r
  have xp : 0<x := Nat.mul_pos hn hr
  have yp : 0<y := Nat.mul_pos (by omega) hr
  have er : x+r=y := (Nat.succ_mul n r).symm
  have yr : 0<(y:Rat) := Rat.natCast_pos.mpr yp
  have xr : 0<(x:Rat) := Rat.natCast_pos.mpr xp
  have np : 0<(n:Rat) := Rat.natCast_pos.mpr hn
  have nr : (y:Rat) = ((n:Rat)+1)*(r:Rat) := by dsimp [y]; simp
  have xr' : (x:Rat) = (n:Rat)*(r:Rat) := Rat.natCast_mul .. 
  have step (u : Nat) (hu : u≤r) :
      harmonic x+(u:Rat)*(1/(y:Rat))≤harmonic (x+u) ∧
      harmonic ((x-1)+u)≤harmonic (x-1)+(u:Rat)*(1/(x:Rat)) := by
    induction u with
    | zero => simp; grind
    | succ u ih =>
      obtain ⟨hl,hh⟩ := ih (by omega)
      have e₁ : 0<((x+u+1:Nat):Rat) := Rat.natCast_pos.mpr (by omega)
      have p₁ := reciprocal_antitone e₁ (show ((x+u+1:Nat):Rat)≤y by exact_mod_cast (show x+u+1≤y by omega))
      have p₂ := reciprocal_antitone xr (show (x:Rat)≤((x-1+u+1:Nat):Rat) by exact_mod_cast (show x≤x-1+u+1 by omega))
      change _≤harmonic (x+u+1) ∧ harmonic (x-1+u+1)≤_
      simp only [harmonic,Rat.natCast_add] at p₁ p₂ ⊢
      grind
  have ⟨hl,hh⟩ := step r (Nat.le_refl _)
  rw [er] at hl
  rw [show x-1+r=y-1 by omega] at hh
  have yn := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt yr)
  have xn := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt xr)
  have py : 0<(n:Rat)+1 := by grind
  have ln := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt py)
  have rn := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt np)
  change 1/((n:Rat)+1)≤harmonic y-harmonic x ∧ harmonic (y-1)-harmonic (x-1)≤1/(n:Rat)
  have low : (r:Rat)*(1/(y:Rat))=1/((n:Rat)+1) := by
    have e : ((r:Rat)*(1/(y:Rat)))*((n:Rat)+1) = (1/((n:Rat)+1))*((n:Rat)+1) := by
      rw [ln]; rw [nr] at yn; rw [nr]; grind
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt py)] using congrArg (fun z : Rat => z/((n:Rat)+1)) e
  have high : (r:Rat)*(1/(x:Rat))=1/(n:Rat) := by
    have e : ((r:Rat)*(1/(x:Rat)))*(n:Rat) = (1/(n:Rat))*(n:Rat) := by
      rw [rn]; rw [xr'] at xn; rw [xr']; grind
    simpa only [Rat.mul_div_cancel (Rat.ne_of_gt np)] using congrArg (fun z : Rat => z/(n:Rat)) e
  grind

/-- Every refinement improves the lower and upper sums. -/
theorem refine_grid {l n r : Nat} (hl : 0<l) (ln : l≤n) (hr : 0<r) :
    harmonic n-harmonic l ≤ meshLower l n r ∧ meshUpper l n r≤harmonic (n-1)-harmonic (l-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : l=n+1
    · subst l; unfold meshLower meshUpper; grind
    · have hn : l≤n := by omega
      have ⟨low,high⟩ := ih hn
      have local' := one_block (by omega : 0<n) hr
      dsimp only [meshLower,meshUpper] at low high ⊢
      have ee : harmonic n=harmonic (n-1)+1/(n:Rat) := by
        have eq : n-1+1=n := by omega
        have h := (show harmonic (n-1+1) = harmonic (n-1)+1/((n-1:Nat)+1:Rat) from rfl)
        have he : ((n-1:Nat):Rat)+1=(n:Rat) := by exact_mod_cast eq
        rwa [eq,he] at h
      simp only [harmonic,Nat.add_one_sub_one]
      grind

theorem mesh_width {l n r : Nat} (hl : 0<l) (ln : l≤n) (hr : 0<r) :
    meshUpper l n r-meshLower l n r = 1/((l*r:Nat):Rat)-1/((n*r:Nat):Rat) := by
  have step (x : Nat) (hx : 0<x) : harmonic (x-1) + 1/(x:Rat) = harmonic x := by
    cases x with
    | zero => omega
    | succ x => simp only [Nat.add_one_sub_one,harmonic,Rat.natCast_add]; rfl
  have h₁ := step (l*r) (Nat.mul_pos hl hr)
  have h₂ := step (n*r) (Nat.mul_pos (by omega) hr)
  unfold meshUpper meshLower; grind

theorem grid_enclosure {d r : Nat} (hd : 0<d) (hr : 0<r) :
    lowerSum d ≤ meshLower 1 d r ∧ meshUpper 1 d r ≤ upperSum d := by
  have rr := refine_grid (l:=1) (n:=d) (by decide) hd hr
  have eh : harmonic 1=1 := by decide +kernel
  have e0 : harmonic (1-1)=0 := rfl
  have step : harmonic (d-1)=harmonic d-1/(d:Rat) := by
    cases d with
    | zero => omega
    | succ d => simp only [Nat.add_one_sub_one,harmonic,Rat.natCast_add]; grind
  unfold lowerSum upperSum; rw [eh,e0,step] at rr; grind

/-- Any lower sum is below any upper sum, even on unrelated meshes. The
proof compares both with their common multiplicative refinement. -/
theorem common_refinement {d r s : Nat} (hd : 0<d) (hr : 0<r) (hs : 0<s) :
    meshLower 1 d r ≤ meshUpper 1 d s := by
  have rr : r≤d*r := by simpa using Nat.mul_le_mul_right r hd
  have ss : s≤d*s := by simpa using Nat.mul_le_mul_right s hd
  have lo := (refine_grid (l:=r) (n:=d*r) hr rr hs).1
  have hi := (refine_grid (l:=s) (n:=d*s) hs ss hr).2
  have md := mesh_width (l:=r) (n:=d*r) hr rr hs
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos hr hs)
  have ord : ((r*s:Nat):Rat)≤(((d*r)*s:Nat):Rat) := by exact_mod_cast Nat.mul_le_mul_right s rr
  have cap := reciprocal_antitone pos ord
  simp only [meshLower,meshUpper,Nat.one_mul] at lo hi md ⊢
  rw [Nat.mul_right_comm d s r,Nat.mul_comm s r] at hi
  grind

/-- Convergence modulus for the Riemann sums defining the natural logarithm
of an integer, expressed without an ambient real-number library. -/
theorem mesh_cauchy {d m r s : Nat} (hd : 0<d) (hm : 0<m) (hr : m≤r) (hs : m≤s) :
    meshLower 1 d r ≤ meshLower 1 d s+1/(m:Rat) ∧
    meshLower 1 d s ≤ meshLower 1 d r+1/(m:Rat) := by
  have bound (u v : Nat) (hu : m≤u) (hv : m≤v) :
      meshLower 1 d u ≤ meshLower 1 d v+1/(m:Rat) := by
    have vp : 0<v := by omega
    have h := common_refinement hd (r:=u) (by omega) vp
    have diff := mesh_width (l:=1) (n:=d) (by decide) hd vp
    have p := Rat.natCast_pos.mpr (Nat.mul_pos hd vp)
    have positive : 0<1/((d*v:Nat):Rat) := (Rat.lt_div_iff p).mpr (by grind)
    have cheap := reciprocal_antitone (Rat.natCast_pos.mpr hm) (show (m:Rat)≤v by exact_mod_cast hv)
    simp only [Nat.one_mul] at diff; grind
  exact ⟨bound r s hr hs,bound s r hs hr⟩

end Bootstrap.LogScale
