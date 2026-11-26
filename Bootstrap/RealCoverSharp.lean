import Bootstrap.RealCover
import Bootstrap.RealGrowth
import Bootstrap.Poisson

/-! Proposition 2.4 at its printed natural-exponential rate. The
possibly irrational K is represented by its lower rational cut.
Dyadic conversion retains a full unit at the final half-exponent. -/
namespace Bootstrap.RealCoverSharp
open ProductPolynomial Bernoulli Multiscale Cover.Periodic Backward Witness
open NaturalGrowth RealGrowth

/-- The closed test j/r≤K on an arbitrary finite nonnegative real K. -/
def rateLE (K : Poisson.Mean) (j r : Nat) : Prop :=
  0<r ∧ ∀ e : Rat, 0<e → ∃ N, ∀ i, N≤i → (j:Rat)≤(r:Rat)*(K.val i+e)

private def major (K : Poisson.Mean) (k : Nat) : Prop :=
  ∀ j r, rateLE K j r → ∀ m, 0<m → (num m)^j≤2^(k*r)*(den m)^j

private noncomputable def upper (K : Poisson.Mean) (d : Nat) : Nat := by
  classical
  exact leastThrough (major K) (2*2^d)

private theorem spec (K : Poisson.Mean) (d : Nat)
    (cap : ∀ j r, rateLE K j r → j≤r*2^d) :
    upper K d≤2*2^d ∧ major K (upper K d) ∧ ∀ k, k<upper K d → ¬major K k := by
  classical
  have final : major K (2*2^d) := by
    intro j r ok m hm
    have base:=Nat.le_trans (euler_cap m hm) (Nat.mul_le_mul_right _ (by decide : 3≤4))
    calc
      _ ≤ (4*den m)^j := Nat.pow_le_pow_left base j
      _ ≤ _ := by
        rw [Nat.mul_pow,show (4:Nat)=2^2 by decide,←Nat.pow_mul]
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.mul_le_mul_left _ (cap j r ok))
          (Nat.le_of_eq (by ac_rfl)))
  have ls:=leastThrough_spec (major K) (2*2^d)
  exact ⟨ls.1,(ls.2 _ (Nat.le_refl _) final).1,fun k less valid=>
    Nat.not_lt_of_ge (ls.2 _ (Nat.le_trans (Nat.le_of_lt less) ls.1) valid).2 less⟩

private theorem dyadic_super (K : Nat→Poisson.Mean)
    (super : ∀ z, ∃ D, ∀ d, D≤d → rateLE (K d) (z*(d*d)) 1)
    (cap : ∃ D, ∀ d, D≤d → ∀ j r, rateLE (K d) j r → j≤r*2^d) :
    ∀ z, ∃ D, ∀ d, D≤d → z*(d*d)≤upper (K d) d-1 := by
  obtain ⟨D,h⟩:=cap
  intro z
  obtain ⟨S,big⟩:=super (z+1)
  refine ⟨D+S+1,?_⟩
  intro d hd
  have mark:=(spec (K d) d (h d (by omega))).2.1 _ 1 (big d (by omega)) 1 (by decide)
  simp only [num,den,Nat.pow_one,Nat.one_pow,Nat.mul_one] at mark
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp mark
  rw [Nat.add_mul,Nat.one_mul] at ex
  have dd : 0<d*d:=Nat.mul_pos (by omega) (by omega)
  omega

private theorem dyadic_target {j r e v m A B k : Nat} (hv : 0<v) (hb : 0<B) (hm : 0<m)
    (bound : (num m)^j≤2^(k*r)*(den m)^j) (ex : k*r≤e*v)
    (target : B^v*(den m)^j≤A^v*(num m)^j) :
    (1:Rat)/((2^e:Nat):Rat)≤(A:Rat)/B := by
  have dp : 0<(den m)^j := Nat.pow_pos (Nat.pow_pos hm)
  have cap : B≤A*2^e := by
    apply (Nat.pow_le_pow_iff_left (by omega : v≠0)).mp
    apply (Nat.mul_le_mul_right_iff dp).mp
    calc _ ≤ _ := target
         _ ≤ A^v*(2^(k*r)*(den m)^j) := Nat.mul_le_mul_left _ bound
         _ ≤ A^v*(2^(e*v)*(den m)^j) :=
           Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ex))
         _ = _ := by rw [Nat.mul_pow,Nat.pow_mul]; ac_rfl
  apply (RealCritical.ratio_mono (by exact_mod_cast Nat.two_pow_pos e) (by exact_mod_cast hb)).mpr
  rw [Rat.one_mul]
  exact_mod_cast cap

private theorem weaken {p : UnitReal} {a b : Rat} (ha : AtMost p a) (le : a≤b) : AtMost p b := by
  induction p using Quotient.inductionOn with
  | _ q =>
    intro e he
    obtain ⟨D,w⟩:=ha e he
    exact ⟨D,fun i hi=>Rat.le_trans (w i hi) (Rat.add_le_add_right.mpr le)⟩

/-- P≤exp(-j/r) is `RealBound P r j`. The conclusion compares the site
probability to any rational upper bound u for its unforced barrier probability
plus (d+1) exp(-K/2), using all rational upper bounds on the exponential.
The filling estimate has the absolute constant c=1/128. -/
theorem nonpercolation (A h : Nat) (hh : 0<h) (K : Nat→Poisson.Mean)
    (super : ∀ z, ∃ D, ∀ d, D≤d → rateLE (K d) (z*(d*d)) 1)
    (cap : ∃ D, ∀ d, D≤d → ∀ j r, rateLE (K d) j r → j≤r*2^d) :
    ∃ D, ∀ d, D≤d → ∀ n H g, 3≤n → H≤d → n≤iterTower H (d^A) → ∀ p : UnitReal,
      (∀ i, i≤H → ∀ (x : Site d n) (v : Profile d n i), ProfileProper v → ∀ j r,
        rateLE (K d) j r → RealBound (probability p _ (fun s=>marks neighbours
          (fun z=>seedSet s z ∨ ProfileInside v z) d h g h x)) r (2*j)) →
      (∀ x : Site d n, AtMost (probability p _ (fun s=>barrier neighbours (seedSet s) d h g h x)) (3/4)) →
      (∀ j r, rateLE (K d) j r → RealBound (probability p _ (fillEvent (torusAdj (d:=d) (n:=n)))) (128*r) j) ∧
      ∀ (x : Site d n) (u : Rat), AtMost (probability p _
          (fun s=>barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)) u →
        ∀ j r, rateLE (K d) j r → ∀ m X Y, 0<m → 0<Y →
          Y^(2*r)*(den m)^j≤X^(2*r)*(num m)^j →
          AtMost (probability p _ (newlyInfected torusAdj x)) (u+((d+1:Nat):Rat)*((X:Rat)/Y)) := by
  let k d:=upper (K d) d-1
  have gg:=dyadic_super K super cap
  obtain ⟨D,run⟩:=RealCover.superquadratic_nonpercolation A h hh k gg
  obtain ⟨B,w⟩:=cap
  obtain ⟨S,large⟩:=gg 128
  refine ⟨D+B+S+1,?_⟩
  intro d hd n H g hn Hle side p prof empty
  obtain ⟨kc,top,smaller⟩:=spec (K d) d (w d (by omega))
  have dpos : 0<d*d:=Nat.mul_pos (by omega) (by omega)
  have kl : 128≤k d:=Nat.le_trans (Nat.le_mul_of_pos_right _ dpos) (large d (by omega))
  have id : k d+1=upper (K d) d:=by dsimp only [k] at *; omega
  have missing:=smaller (k d) (by omega)
  have below : ∃ j r, rateLE (K d) j r ∧ ∃ m, 0<m ∧ 2^((k d)*r)*(den m)^j<(num m)^j := by
    apply Classical.byContradiction
    intro no
    exact missing (fun j r h m mp=>Nat.le_of_not_gt (fun neg=>no ⟨j,r,h,m,mp,neg⟩))
  obtain ⟨v,l,valid,m₀,mp,over⟩:=below
  have localBd (i : Nat) (hi : i≤H) (x : Site d n) (P : Profile d n i) (proper : ProfileProper P) :
      AtMost (probability p _ (fun s=>marks neighbours (fun z=>seedSet s z ∨ ProfileInside P z) d h g h x))
        (1/((2^(2*k d):Nat):Rat)) := by
    apply prof i hi x P proper v l valid m₀ 1 (2^(2*k d)) mp (Nat.two_pow_pos _)
    rw [Nat.one_pow,Nat.one_mul]
    have slope:=Nat.pow_le_pow_left (Nat.le_of_lt over) 2
    simpa only [Nat.mul_pow,←Nat.pow_mul,show (k d*l)*2=2*k d*l by ac_rfl,
      Nat.mul_comm v 2] using slope
  obtain ⟨global,site⟩:=run d (by omega) n H g hn Hle side (by dsimp only [k]; omega) p localBd empty
  rw [←id] at top
  constructor
  · intro j r valid m X Y hm hy target
    have rp:=valid.1
    apply weaken global
    apply dyadic_target (Nat.mul_pos (by decide) rp) hy hm (top j r valid m hm) _ target
    have pp : k d+1≤(k d/32)*128 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ pp) (Nat.le_of_eq (by ac_rfl))
  · intro x u base j r valid m X Y hm hy target
    have rp:=valid.1
    have bound:=dyadic_target (e:=(k d+2)/2) (Nat.mul_pos (by decide) rp) hy hm (top j r valid m hm)
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k d+1≤((k d+2)/2)*2)) (Nat.le_of_eq (by ac_rfl))) target
    have src:=site x u base
    apply weaken src
    apply Rat.add_le_add_left.mpr
    have nonneg : (0:Rat)≤(X:Rat)/Y :=
      Rat.le_of_mul_le_mul_right (c:=(Y:Rat)) (by
        rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hy)),Rat.zero_mul]; exact Rat.natCast_nonneg)
        (Rat.natCast_pos.mpr hy)
    have hp : (H:Rat)+1≤(d:Rat)+1 := by exact_mod_cast (show H+1≤d+1 by omega)
    have mul:=Rat.mul_le_mul_of_nonneg_left bound (Rat.natCast_nonneg (a:=H+1))
    have larger:=Rat.mul_le_mul_of_nonneg_right hp nonneg
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at mul ⊢
    apply Rat.le_trans _ larger
    simpa only [Rat.div_def,Rat.one_mul] using mul

end Bootstrap.RealCoverSharp
