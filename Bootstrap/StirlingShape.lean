import Bootstrap.Poisson
import Bootstrap.LogLikelihood
import Bootstrap.Wallis

/-! A uniform Stirling estimate from the trapezoidal error of the logarithm.
The unknown additive constant cancels against the symmetric central binomial
mass; Wallis' product then identifies the absolute normalization. -/
namespace Bootstrap.StirlingShape
open LogLikelihood LogScale Bernoulli Faces Wallis Poisson

private theorem factorial_pos (n : Nat) : 0<factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem factorial_choose (r t : Nat) :
    choose (r+t) r*(factorial r*factorial t)=factorial (r+t) := by
  induction r with
  | zero => cases t <;> simp [choose,factorial]
  | succ r ih =>
    have q:=choose_raise (r+t) r (by omega)
    rw [Nat.succ_add,show factorial (r+1)=(r+1)*factorial r by rfl,
      show factorial (r+t+1)=(r+t+1)*factorial (r+t) by rfl]
    calc _ = (choose (r+t+1) (r+1)*(r+1))*(factorial r*factorial t) := by ac_rfl
         _ = (r+t+1)*(choose (r+t) r*(factorial r*factorial t)) := by rw [q]; ac_rfl
         _ = _ := by rw [ih]

private theorem choose_pos (r t : Nat) : 0<choose (r+t) r := by
  have eq:=factorial_choose r t
  have pos:=factorial_pos (r+t)
  by_cases hz : choose (r+t) r=0
  · rw [hz,Nat.zero_mul] at eq; omega
  · omega

/-- Twice the logarithm of n! minus its first-order and half-log terms. -/
def shape (M n : Nat) : Rat :=
  2*meshLog M (factorial n)-(2*(n:Rat)+1)*meshLog M n+2*(n:Rat)

private theorem step {M n : Nat} (hM : 0<M) (hn : 0<n) :
    let e:=6*(1/(n:Rat)-1/((n+1:Nat):Rat))+(2*(n:Rat)+3)*(1/(M:Rat))
    shape M (n+1) ≤ shape M n+e ∧ shape M n ≤ shape M (n+1)+e := by
  let x:Rat:=n
  let z:Rat:=1/x
  let v:Rat:=1/(x+1)
  let δ:Rat:=1/(M:Rat)
  let D:=meshLog M (n+1)-meshLog M n
  have xp : 0<x := by dsimp [x]; exact_mod_cast hn
  have xone : 1≤x := by dsimp [x]; exact_mod_cast hn
  have zp : 0<z := (Rat.lt_div_iff xp).mpr (by grind)
  have vp : 0<v := (Rat.lt_div_iff (show 0<x+1 by grind)).mpr (by grind)
  have mp : (0:Rat)<M:=by exact_mod_cast hM
  have dp : 0<δ := (Rat.lt_div_iff mp).mpr (by grind)
  have zspec : z*x=1 := Rat.div_mul_cancel (Rat.ne_of_gt xp)
  have vspec : v*(x+1)=1 := Rat.div_mul_cancel (by grind)
  have zu : z≤1 := Rat.le_of_mul_le_mul_right (c:=x) (by grind only) xp
  have z2 := Rat.mul_le_mul_of_nonneg_left zu (Rat.le_of_lt zp)
  have z3 := Rat.mul_le_mul_of_nonneg_left z2 (Rat.le_of_lt zp)
  have dpos : 0≤z-v := by
    have h:=reciprocal_antitone xp (by grind : x≤x+1)
    change 1/x-1/(x+1)≥0; grind
  have z2x : z^2*x=z := by
    calc _ = z*(z*x) := by grind only
         _ = _ := by rw [zspec,Rat.mul_one]
  have z3x : z^3*x=z^2 := by
    calc _ = z^2*(z*x) := by grind only
         _ = _ := by rw [zspec,Rat.mul_one]
  have tel : z^2≤2*(z-v) := by
    apply Rat.le_of_mul_le_mul_right (c:=x+1) _ (by grind)
    calc
      _ = z+z^2 := by rw [Rat.mul_add,z2x,Rat.mul_one]
      _ ≤ 2*z := by grind only
      _ = 2*(z-v)*(x+1) := by grind only
  have est:=mesh_plus M n 1 hM hn hn
  change z-z^2/2-δ ≤ D ∧ D≤z-z^2/2+z^3 at est
  have low := Rat.mul_le_mul_of_nonneg_left est.1 (by grind : 0≤2*x+1)
  have hi := Rat.mul_le_mul_of_nonneg_left est.2 (by grind : 0≤2*x+1)
  have half:=Rat.div_mul_cancel (a:=z^2) (b:=2) (by decide)
  have half' := congrArg (·*x) half
  have bas : (2*x+1)*(z-z^2/2)=2-z^2/2 := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=2) _ (by decide) <;> grind only
  have cub : (2*x+1)*z^3≤3*z^2 := by
    calc _ = 2*z^2+z^3 := by grind only
         _ ≤ _ := by grind only
  have nzsq:=Rat.mul_nonneg (Rat.le_of_lt zp) (Rat.le_of_lt zp)
  have lpow : (2*x+1)*D ≤ 2+6*(z-v) := by rw [Rat.mul_add,bas] at hi; grind only
  have rpow : 2 ≤ (2*x+1)*D+6*(z-v)+(2*x+1)*δ := by
    have ee : (2*x+1)*(z-z^2/2-δ)=(2-z^2/2)-(2*x+1)*δ := by grind only
    rw [ee] at low; grind only
  have fac:=log_mul M (n+1) (factorial n) hM (by omega) (factorial_pos n)
  have eq : shape M (n+1)-shape M n =
      2*(meshLog M ((n+1)*factorial n)-meshLog M (n+1)-meshLog M (factorial n))+
      2-(2*x+1)*D := by
    dsimp only [shape,factorial,D,x]; simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind only
  dsimp only
  rw [Rat.natCast_add,Rat.natCast_ofNat]
  change shape M (n+1)≤shape M n+(6*(z-v)+(2*x+3)*δ) ∧
    shape M n≤shape M (n+1)+(6*(z-v)+(2*x+3)*δ)
  have nn:=Rat.mul_nonneg (Rat.le_of_lt xp) (Rat.le_of_lt dp)
  change _ ∧ meshLog M ((n+1)*factorial n)≤meshLog M (n+1)+meshLog M (factorial n)+δ at fac
  constructor <;> grind only

/-- Telescoping gives a Cauchy bound O(1/n), with explicit finite mesh error. -/
theorem cauchy {M n m : Nat} (hM : 0<M) (hn : 0<n) (le : n≤m) :
    let e:=6/(n:Rat)+(2*(m:Rat)+3)^2*(1/(M:Rat))
    shape M m≤shape M n+e ∧ shape M n≤shape M m+e := by
  let δ:Rat:=1/(M:Rat)
  let e (i : Nat):=6*(1/(n:Rat)-1/(i:Rat))+(2*(i:Rat)+3)^2*δ
  have mp : (0:Rat)<M:=by exact_mod_cast hM
  have dp : 0<δ:=(Rat.lt_div_iff mp).mpr (by grind)
  have run (m : Nat) (le : n≤m) :
      shape M m≤shape M n+e m ∧ shape M n≤shape M m+e m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : n≤m
      · have prev:=ih hm
        have loc:=step hM (by omega : 0<m)
        have pos : (0:Rat)≤m:=Rat.natCast_nonneg
        have plus := Rat.mul_nonneg pos (Rat.le_of_lt dp)
        unfold e at *; simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
        dsimp only [δ] at *
        grind
      · have eq : n=m+1 := by omega
        rw [←eq]
        have pn : 0≤(2*(n:Rat)+3)^2 := Rat.pow_nonneg (by have:=Rat.natCast_nonneg (a:=n); grind)
        have pos:=Rat.mul_nonneg pn (Rat.le_of_lt dp)
        dsimp only [e]; grind
  have both:=run m le
  have iv : 0<1/(m:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr (by omega))).mpr (by grind)
  have pn:=Rat.div_mul_cancel (a:=(1:Rat)) (b:=(n:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr hn))
  have sx:=Rat.div_mul_cancel (a:=(6:Rat)) (b:=(n:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr hn))
  have six : (6:Rat)/(n:Rat)=6*(1/(n:Rat)) := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=(n:Rat)) _ (Rat.natCast_pos.mpr hn) <;> grind only
  dsimp only [e,δ] at both
  dsimp only
  rw [six]
  have ee : 6*(1/(n:Rat)-1/(m:Rat))≤6*(1/(n:Rat)) := by grind only
  exact ⟨Rat.le_trans both.1 (Rat.add_le_add_left.mpr (Rat.add_le_add_right.mpr ee)),
    Rat.le_trans both.2 (Rat.add_le_add_left.mpr (Rat.add_le_add_right.mpr ee))⟩

end Bootstrap.StirlingShape
