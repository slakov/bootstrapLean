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

namespace Bootstrap.StirlingShape
open LogLikelihood LogScale Bernoulli Faces Wallis Poisson ProductPolynomial

def modeTop (r t : Nat) := (r+t)*((r+t)^(r+t))^2
noncomputable def modeBottom (r t : Nat) := r*t*(pointMass r t (r+t) r)^2

private theorem mode_pos {r t : Nat} (hr : 0<r) (ht : 0<t) :
    0<modeTop r t ∧ 0<modeBottom r t := by
  have cp := choose_pos r t
  unfold modeTop modeBottom
  rw [pointMass_formula,Nat.add_sub_cancel_left]
  have npos : 0<r+t := by omega
  exact ⟨Nat.mul_pos npos (Nat.pow_pos (Nat.pow_pos npos)),
    Nat.mul_pos (Nat.mul_pos hr ht) (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos cp (Nat.pow_pos hr)) (Nat.pow_pos ht)))⟩

private theorem addthree {a b c x y e : Rat} (h : b+c≤x ∧ x≤b+c+e) (j : a+x≤y ∧ y≤a+x+e) :
      a+b+c≤y ∧ y≤a+b+c+2*e := by constructor <;> grind only

private theorem top_error {n a w x y v : Rat}
    (h₁ : n*a≤w ∧ w≤n*a+n*v) (h₂ : 2*w≤x ∧ x≤2*w+2*v)
    (h₃ : a+x≤y ∧ y≤a+x+v) :
    (2*n+1)*a≤y ∧ y≤(2*n+1)*a+(2*n+3)*v := by constructor <;> grind only

private theorem atom_error {r t a b c x y w z v : Rat}
    (h₁ : r*a≤x ∧ x≤r*a+r*v) (h₂ : t*b≤y ∧ y≤t*b+t*v)
    (h₃ : c+x≤w ∧ w≤c+x+v) (h₄ : w+y≤z ∧ z≤w+y+v) :
    c+r*a+t*b≤z ∧ z≤c+r*a+t*b+(r+t+2)*v := by constructor <;> grind only

private theorem bottom_error {r t a b c p x w z v : Rat}
    (h₁ : a+b≤x ∧ x≤a+b+v) (h₂ : 2*p≤w ∧ w≤2*p+2*v)
    (h₃ : x+w≤z ∧ z≤x+w+v) (h₄ : c+r*a+t*b≤p ∧ p≤c+r*a+t*b+(r+t+2)*v) :
    (2*r+1)*a+(2*t+1)*b+2*c≤z ∧ z≤(2*r+1)*a+(2*t+1)*b+2*c+(2*(r+t)+8)*v := by constructor <;> grind only

private theorem quotient_error {r t n z a b c x y w A B v : Rat} (vpos : 0≤v) (nn : 0≤n*v)
    (eq : n=r+t) (f : c+x+y≤w ∧ w≤c+x+y+2*v)
    (top : (2*n+1)*z≤A ∧ A≤(2*n+1)*z+(2*n+3)*v)
    (bot : (2*r+1)*a+(2*t+1)*b+2*c≤B ∧ B≤(2*r+1)*a+(2*t+1)*b+2*c+(2*(r+t)+8)*v) :
    Close (20*(n+2)*v) (A-B)
      ((2*x-(2*r+1)*a+2*r)+(2*y-(2*t+1)*b+2*t)-(2*w-(2*n+1)*z+2*n)) := by
  subst n
  unfold Close
  constructor <;> grind only

set_option maxHeartbeats 1200000 in
/-- The squared reciprocal of the tilted mode, divided by its
variance, has a logarithm given by three Stirling remainders. -/
private theorem shape_of_mode {r t : Nat} (hr : 0<r) (ht : 0<t) :
    ∃ c : Rat, ∀ M : Nat, 0<M →
      Close (c*(1/(M:Rat))) (meshLog M (modeTop r t)-meshLog M (modeBottom r t))
        (shape M r+shape M t-shape M (r+t)) := by
  let N := r+t
  let B := choose N r
  let W := N^N
  let P := pointMass r t N r
  let fr := factorial r
  let ft := factorial t
  let fn := factorial N
  have hn : 0<N := by dsimp only [N]; omega
  have hb : 0<B := choose_pos r t
  have hw : 0<W := Nat.pow_pos hn
  have peq : P=(B*r^r)*t^t := by simp only [P,B,N,pointMass_formula,Nat.add_sub_cancel_left]
  have hbr := Nat.mul_pos hb (Nat.pow_pos hr (n:=r))
  have hp : 0<P := peq ▸ Nat.mul_pos hbr (Nat.pow_pos ht)
  have feq : B*(fr*ft)=fn := factorial_choose r t
  refine ⟨20*((N:Rat)+2),fun M hm => ?_⟩
  let v := 1/(M:Rat)
  let l := meshLog M
  have vp : 0<v := (Rat.lt_div_iff (Rat.natCast_pos.mpr hm)).2 (by grind)
  have mul (x y : Nat) (hx : 0<x) (hy : 0<y) :
      l x+l y≤l (x*y) ∧ l (x*y)≤l x+l y+v := log_mul M x y hm hx hy
  have pow (x k : Nat) (hx : 0<x) :
      (k:Rat)*l x≤l (x^k) ∧ l (x^k)≤(k:Rat)*l x+(k:Rat)*v := log_pow M x k hm hx
  have f₁ := mul fr ft (factorial_pos _) (factorial_pos _)
  have f₂ := mul B (fr*ft) hb (Nat.mul_pos (factorial_pos _) (factorial_pos _))
  rw [feq] at f₂
  have f := addthree f₁ f₂
  have t₁ := pow N N hn
  change _ ≤ l W ∧ l W ≤ _ at t₁
  have t₂ := pow W 2 hw
  have t₃ := mul N (W^2) hn (Nat.pow_pos hw)
  change _ ≤ l (modeTop r t) ∧ l (modeTop r t) ≤ _ at t₃
  have top : (2*(N:Rat)+1)*l N ≤ l (modeTop r t) ∧
      l (modeTop r t) ≤ (2*(N:Rat)+1)*l N+(2*(N:Rat)+3)*v := by
    simp only [Rat.natCast_ofNat] at t₂
    exact top_error t₁ t₂ t₃
  have p₁ := pow r r hr
  have p₂ := pow t t ht
  have p₃ := mul B (r^r) hb (Nat.pow_pos hr)
  have p₄ := mul (B*r^r) (t^t) hbr (Nat.pow_pos ht)
  rw [←peq] at p₄
  have p : l B+(r:Rat)*l r+(t:Rat)*l t≤l P ∧
      l P≤l B+(r:Rat)*l r+(t:Rat)*l t+((r:Rat)+t+2)*v := atom_error p₁ p₂ p₃ p₄
  have b₁ := mul r t hr ht
  have b₂ := pow P 2 hp
  have b₃ := mul (r*t) (P^2) (Nat.mul_pos hr ht) (Nat.pow_pos hp)
  change _ ≤ l (modeBottom r t) ∧ l (modeBottom r t)≤ _ at b₃
  have bot :
      (2*(r:Rat)+1)*l r+(2*(t:Rat)+1)*l t+2*l B≤l (modeBottom r t) ∧
      l (modeBottom r t)≤(2*(r:Rat)+1)*l r+(2*(t:Rat)+1)*l t+2*l B+(2*((r:Rat)+t)+8)*v := by
    simp only [Rat.natCast_ofNat] at b₂
    exact bottom_error b₁ b₂ b₃ p
  have ncast : (N:Rat)=(r:Rat)+t := Rat.natCast_add r t
  have npos := Rat.mul_nonneg (Rat.le_of_lt (Rat.natCast_pos.mpr hn)) (Rat.le_of_lt vp)
  change Close (20*((N:Rat)+2)*v) (l _-l _)
    ((2*l fr-(2*(r:Rat)+1)*l r+2*r)+(2*l ft-(2*(t:Rat)+1)*l t+2*t)-
      (2*l fn-(2*(N:Rat)+1)*l N+2*N))
  exact quotient_error (Rat.le_of_lt vp) npos ncast f top bot

end Bootstrap.StirlingShape

namespace Bootstrap.StirlingShape
open LogLikelihood LogScale Bernoulli Faces Wallis Poisson ProductPolynomial

private noncomputable def score (M r t : Nat) := meshLog M (modeTop r t)-meshLog M (modeBottom r t)

private theorem combine_shape {a b r t n s ss ea eb er et en es c : Rat}
    (A : Close ea a (r+t-n)) (B : Close eb b (s+s-ss))
    (R : r≤s+(c+er) ∧ s≤r+(c+er)) (T : t≤s+(c+et) ∧ s≤t+(c+et))
    (N : n≤s+(c+en) ∧ s≤n+(c+en)) (S : ss≤s+(c+es) ∧ s≤ss+(c+es)) :
    Close (4*c+(ea+eb+er+et+en+es)) a b := by
  unfold Close at *
  constructor <;> grind only

private theorem common_shape {r t s : Nat} (hs : 0<s) (sr : s≤r) (st : s≤t) :
    ∃ c : Rat, ∀ M : Nat, 0<M → Close (24/(s:Rat)+c*(1/(M:Rat))) (score M r t) (score M s s) := by
  obtain ⟨c,hc⟩ := shape_of_mode (Nat.lt_of_lt_of_le hs sr) (Nat.lt_of_lt_of_le hs st)
  obtain ⟨b,hb⟩ := shape_of_mode hs hs
  let Z (n : Nat) := (2*(n:Rat)+3)^2
  refine ⟨c+b+Z r+Z t+Z (r+t)+Z (s+s),fun M hm => ?_⟩
  have rr := cauchy hm hs sr
  have tt := cauchy hm hs st
  have nn := cauchy hm hs (show s≤r+t by omega)
  have ss := cauchy hm hs (show s≤s+s by omega)
  have rScore := hc M hm
  have sScore := hb M hm
  have six := Rat.div_mul_cancel (a:=6) (Rat.ne_of_gt (Rat.natCast_pos.mpr hs))
  have total := Rat.div_mul_cancel (a:=24) (Rat.ne_of_gt (Rat.natCast_pos.mpr hs))
  have eq : 24/(s:Rat)=4*(6/(s:Rat)) := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=(s:Rat)) _ (Rat.natCast_pos.mpr hs) <;> grind -zetaDelta only
  dsimp only at rr tt nn ss
  change Close (24/(s:Rat)+_ ) (meshLog M _-meshLog M _) (meshLog M _-meshLog M _)
  dsimp only [Z]
  rw [eq]
  simp only [Rat.add_mul]
  exact combine_shape rScore sScore rr tt nn ss

private theorem small_mesh (c e : Rat) (he : 0<e) :
    ∃ M : Nat, 0<M ∧ c*(1/(M:Rat))<e := by
  let x:=c/e
  let M:=x.floor.toNat+1
  have mp : 0<M := by dsimp [M]; omega
  have liftInt : x.floor ≤ (x.floor.toNat:Int) := by omega
  have liftRat : (x.floor:Rat) ≤ (x.floor.toNat:Rat) := by exact_mod_cast liftInt
  have large := Rat.lt_floor_add_one x
  have xl : x<(M:Rat) := by dsimp only [M]; simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind
  have larger := Rat.mul_lt_mul_of_pos_right xl he
  have eq : x*e=c := Rat.div_mul_cancel (Rat.ne_of_gt he)
  have inv := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr mp))
  refine ⟨M,mp,?_⟩
  apply (Rat.mul_lt_mul_right (c:=(M:Rat)) (Rat.natCast_pos.mpr mp)).1
  rw [Rat.mul_assoc,inv,Rat.mul_one,Rat.mul_comm e]
  rwa [eq] at larger

private theorem harmonic_lower (n k : Nat) (hn : 0<n) :
    (k:Rat)*(1/((n+k:Nat):Rat)) ≤ harmonic (n+k)-harmonic n := by
  induction k with
  | zero => simp; grind
  | succ k ih =>
    rw [←Nat.add_assoc n k 1]
    have pos : 0<n+k := by omega
    have small := reciprocal_antitone (Rat.natCast_pos.mpr pos)
      (by exact_mod_cast (show n+k≤n+(k+1) by omega) : ((n+k:Nat):Rat)≤((n+(k+1):Nat):Rat))
    have mul := Rat.mul_le_mul_of_nonneg_left small (Rat.natCast_nonneg (a:=k))
    rw [harmonic]
    rw [←Nat.add_assoc n k 1] at mul
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at *
    grind -zetaDelta only

private theorem increment_lower {M K : Nat} (hm : 0<M) (hk : 0<K) :
    1/((K+1:Nat):Rat) ≤ meshLog M (K+1)-meshLog M K := by
  have low := harmonic_lower (M*K) M (Nat.mul_pos hm hk)
  have card : M*K+M=M*(K+1) := by rw [Nat.mul_succ]
  rw [card] at low
  have v := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos hm (show 0<K+1 by omega))))
  have x := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0<K+1 by omega)))
  have eq : (M:Rat)*(1/((M*(K+1):Nat):Rat))=1/((K+1:Nat):Rat) := by
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c:=((K+1:Nat):Rat)) _ (Rat.natCast_pos.mpr (by omega)) <;>
      rw [Rat.natCast_mul] at * <;> grind -zetaDelta only
  rw [eq] at low
  unfold meshLog; grind -zetaDelta only

private theorem mode_compare {r t s J : Nat} (hj : 0<J) (hs : 100*(J+1)≤s) (sr : s≤r) (st : s≤t) :
    J*(modeTop r t*modeBottom s s)<(J+1)*(modeTop s s*modeBottom r t) ∧
    J*(modeTop s s*modeBottom r t)<(J+1)*(modeTop r t*modeBottom s s) := by
  have hs' : 0<s := by omega
  have sj : (100:Rat)*((J+1:Nat):Rat)≤(s:Rat) := by exact_mod_cast hs
  have jpos := Rat.natCast_pos.mpr (show 0<J+1 by omega)
  have spos := Rat.natCast_pos.mpr hs'
  have margin : 24/(s:Rat) < 1/((J+1:Nat):Rat) := by
    apply (Rat.lt_div_iff jpos).2; rw [Rat.mul_comm]
    apply (Rat.mul_lt_mul_right (c:=(s:Rat)) spos).1
    have f := Rat.div_mul_cancel (a:=24) (Rat.ne_of_gt spos)
    rw [Rat.mul_assoc,f,Rat.one_mul]
    grind -zetaDelta only
  obtain ⟨c,h⟩ := common_shape hs' sr st
  obtain ⟨M,mp,small⟩ := small_mesh (c+2) (1/((J+1:Nat):Rat)-24/(s:Rat)) (by grind)
  let A:=modeTop r t
  let B:=modeBottom r t
  let X:=modeTop s s
  let Y:=modeBottom s s
  have ⟨ap,bp⟩ := mode_pos (Nat.lt_of_lt_of_le hs' sr) (Nat.lt_of_lt_of_le hs' st)
  have ⟨xp,yp⟩ := mode_pos hs' hs'
  have l₁ := log_mul M A Y mp ap yp
  have l₂ := log_mul M X B mp xp bp
  have l₃ := log_mul M J (A*Y) mp hj (Nat.mul_pos ap yp)
  have l₄ := log_mul M (J+1) (X*B) mp (by omega) (Nat.mul_pos xp bp)
  have l₅ := log_mul M J (X*B) mp hj (Nat.mul_pos xp bp)
  have l₆ := log_mul M (J+1) (A*Y) mp (by omega) (Nat.mul_pos ap yp)
  have inc := increment_lower mp hj
  have sc := h M mp
  change Close _ (meshLog M A-meshLog M B) (meshLog M X-meshLog M Y) at sc
  obtain ⟨lo,hi⟩ := sc
  constructor <;> apply compare (M:=M) <;> grind -zetaDelta only

end Bootstrap.StirlingShape

namespace Bootstrap.StirlingShape
open LogLikelihood LogScale Bernoulli Faces Wallis Poisson ProductPolynomial

private theorem symmetric_mode (s : Nat) :
    modeTop s s*(s*(central s)^2)=(2*16^s)*modeBottom s s := by
  have sum : s+s=2*s := by omega
  have twop : ((2:Nat)^(2*s))^2=16^s := by
    rw [←Nat.pow_mul,show 2*s*2=4*s by omega,Nat.pow_mul]
  have eq : pointMass s s (s+s) s=central s*s^(s+s) := by
    rw [pointMass_formula,Nat.add_sub_cancel_left,Nat.mul_assoc,←Nat.pow_add,sum]
    rfl
  unfold modeTop modeBottom
  rw [eq,sum,Nat.mul_pow,Nat.mul_pow,twop,Nat.mul_pow]
  ac_rfl

/-- Sharp local normalization at an arbitrary tilted binomial mode.
The centered atom times sqrt(rt/(r+t)) tends to 1/sqrt(2π)
uniformly as both r and t grow. Here π is the Wallis cut. -/
theorem mode_wallis (K : Nat) (hk : 0<K) : ∃D,∀ r t, D≤r → D≤t →
    let N:=r+t
    let W:=N^N
    let P:=pointMass r t N r
    BelowPi (K*(N*W^2)) ((K+1)*(2*(r*t*P^2))) ∧
    ¬BelowPi ((K+1)*(N*W^2)) (K*(2*(r*t*P^2))) := by
  let J:=4*K+4
  let s:=100*(J+1)
  have jp : 0<J := by dsimp only [J]; omega
  have sp : 0<s := by dsimp only [s]; omega
  refine ⟨s,fun r t hr ht => ?_⟩
  let A:=modeTop r t
  let B:=modeBottom r t
  let X:=modeTop s s
  let Y:=modeBottom s s
  let Q:=(central s)^2
  let S:=16^s
  have qp : 0<Q := Nat.pow_pos (central_positive s)
  have yp : 0<Y := (mode_pos sp sp).2
  have sum := symmetric_mode s
  change X*(s*Q)=(2*S)*Y at sum
  obtain ⟨low,high⟩ := mode_compare (r:=r) (t:=t) (s:=s) jp (Nat.le_refl _) hr ht
  change J*(A*Y)<(J+1)*(X*B) at low
  change J*(X*B)<(J+1)*(A*Y) at high
  have lu (s J A B X Y Q S : Nat) (sp : 0<s) (yp : 0<Y) (qp : 0<Q) (sum : X*(s*Q)=(2*S)*Y)
      (low : J*(A*Y)<(J+1)*(X*B)) (high : J*(X*B)<(J+1)*(A*Y)) :
      J*(A*(s*Q))<(J+1)*(2*S*B) ∧ J*(2*S*B)<(J+1)*(A*(s*Q)) := by
    constructor
    ·
      apply (Nat.mul_lt_mul_right yp).mp
      calc
        _ = (J*(A*Y))*(s*Q) := by ac_rfl
        _ < ((J+1)*(X*B))*(s*Q) := Nat.mul_lt_mul_of_pos_right low (Nat.mul_pos sp qp)
        _ = (J+1)*B*(X*(s*Q)) := by ac_rfl
        _ = _ := by rw [sum]; ac_rfl
    ·
      apply (Nat.mul_lt_mul_right yp).mp
      calc
        _ = J*B*((2*S)*Y) := by ac_rfl
        _ = (J*(X*B))*(s*Q) := by rw [←sum]; ac_rfl
        _ < ((J+1)*(A*Y))*(s*Q) := Nat.mul_lt_mul_of_pos_right high (Nat.mul_pos sp qp)
        _ = _ := by ac_rfl
  obtain ⟨l,u⟩ := lu s J A B X Y Q S sp yp qp sum low high
  have c₁ : K*(2*s+1)*(J+1)≤2*(K+1)*J*s := by
    have o := Nat.mul_le_mul_left s (show 2*K≤J by dsimp [J]; omega)
    have y := Nat.mul_le_mul_left J (show 2*K≤s by dsimp [s,J]; omega)
    have z := Nat.le_mul_of_pos_right K jp
    grind -zetaDelta only
  have c₂ : K*(J+1)≤(K+1)*J := by dsimp only [J]; simp only [Nat.mul_add,Nat.add_mul]; omega
  have cut (s J K A B Q S : Nat) (jp : 0<J) (sp : 0<s) (hk : 0<K)
      (l : J*(A*(s*Q))<(J+1)*(2*S*B)) (u : J*(2*S*B)<(J+1)*(A*(s*Q)))
      (c₁ : K*(2*s+1)*(J+1)≤2*(K+1)*J*s) (c₂ : K*(J+1)≤(K+1)*J) :
      (K*A)*((2*s+1)*Q)<((K+1)*(2*B))*(2*S) ∧ (K*(2*B))*S≤((K+1)*A)*(s*Q) := by
    constructor
    ·
      apply (Nat.mul_lt_mul_right (Nat.mul_pos jp sp)).mp
      calc
        _ = (J*(A*(s*Q)))*(K*(2*s+1)) := by ac_rfl
        _ < ((J+1)*(2*S*B))*(K*(2*s+1)) := Nat.mul_lt_mul_of_pos_right l (Nat.mul_pos hk (by omega))
        _ = (K*(2*s+1)*(J+1))*(2*S*B) := by ac_rfl
        _ ≤ (2*(K+1)*J*s)*(2*S*B) := Nat.mul_le_mul_right _ c₁
        _ = _ := by ac_rfl
    ·
      have rev : K*(2*S*B)≤(K+1)*(A*(s*Q)) := by
        apply Nat.le_of_mul_le_mul_left (c:=J) _ jp
        calc
          _ = K*(J*(2*S*B)) := by ac_rfl
          _ ≤ K*((J+1)*(A*(s*Q))) := Nat.mul_le_mul_left _ (Nat.le_of_lt u)
          _ = (K*(J+1))*(A*(s*Q)) := by ac_rfl
          _ ≤ ((K+1)*J)*(A*(s*Q)) := Nat.mul_le_mul_right _ c₂
          _ = _ := by ac_rfl
      have reverse : (K*(2*B))*S≤((K+1)*A)*(s*Q) := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using rev
      exact reverse
  have both := cut s J K A B Q S jp sp hk l u c₁ c₂
  change BelowPi (K*A) ((K+1)*(2*B)) ∧ ¬BelowPi ((K+1)*A) (K*(2*B))
  exact ⟨(central_wallis_enclosure s sp _ _).1 both.1,
    fun z => Nat.not_lt_of_ge both.2 ((central_wallis_enclosure s sp _ _).2 z)⟩

end Bootstrap.StirlingShape
