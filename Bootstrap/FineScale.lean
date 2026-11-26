import Bootstrap.FineLocalOutcome
import Bootstrap.FineInversion

/-! Canonical choices for the gain scale, round count and dyadic error.
The only moderate-deviation probability input is the uniform gain condition
on the single-child binomial tail. -/
namespace Bootstrap.FineScale

open Faces Bernoulli FineSchedule FineLocalOutcome

def L (s : Nat) := LogScale.logFloor s
def unit (s : Nat) := FineInversion.root (s/L s)
def A (s : Nat) := 8*unit s
def width (s : Nat) := 2*unit s*(L s)^2
def errorExponent (s : Nat) := (L s)^3/128

theorem log_cap (s : Nat) : L s≤s.log2+2 := by
  let j := s.log2
  have h := LogScale.harmonic_mono (Nat.le_of_lt (Nat.lt_log2_self (n:=s)))
  have up := (LogScale.two_bounds (j+1)).2
  have fl := (LogScale.floor_range s).1
  have rat : (L s:Rat) ≤ (j:Rat)+2 := by
    change LogScale.harmonic s≤LogScale.harmonic (2^(j+1)) at h
    change (L s:Rat)≤LogScale.harmonic s at fl
    simp only [Rat.natCast_add] at up
    grind
  exact_mod_cast rat

/-- Any fixed polynomial in log s is eventually dominated by sqrt(s/L). -/
theorem unit_dominates (c e : Nat) : ∃ S, ∀ s, S≤s → c*(s.log2+2)^e≤unit s := by
  obtain ⟨J,poly⟩ := Bootstrap.eventual_poly_le_two_pow (c^2*2^(2*e+1)) (2*e+1)
  obtain ⟨R,hR⟩ := LogScale.diverges 1
  refine ⟨max R (2^J),?_⟩
  intro s hs
  have sj : 2^J≤s := Nat.le_trans (Nat.le_max_right _ _) hs
  have pos : s≠0 := by have := Nat.two_pow_pos J; omega
  let j := s.log2
  have cut : J≤j := (Nat.le_log2 pos).mpr sj
  have hL : 0<L s := hR s (Nat.le_trans (Nat.le_max_left _ _) hs)
  apply FineInversion.root_le_iff.mpr
  apply (Nat.le_div_iff_mul_le hL).mpr
  have jl := log_cap s
  calc
    _ ≤ (c*(j+2)^e)^2*(j+2) := Nat.mul_le_mul_left _ jl
    _ = c^2*(j+2)^(2*e+1) := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm e 2,Nat.pow_succ (j+2) (2*e)]; ac_rfl
    _ ≤ c^2*(2*(j+1))^(2*e+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (c^2*2^(2*e+1))*(j+1)^(2*e+1) := by rw [Nat.mul_pow 2]; ac_rfl
    _ ≤ 2^j := poly _ cut
    _ ≤ s := Nat.log2_self_le pos

theorem unit_window (s : Nat) (hL : 0<L s) (hu : 0<unit s) :
    (unit s)^2*L s≤s ∧ s≤4*((unit s)^2*L s) := by
  have ⟨lo,hi⟩ := FineInversion.root_spec (s/L s)
  have lb := (Nat.le_div_iff_mul_le hL).mp lo
  have ub : s < (unit s+1)^2*L s := (Nat.div_lt_iff_lt_mul hL).mp hi
  have coef := Nat.pow_le_pow_left (show unit s+1≤2*unit s by omega) 2
  have up := Nat.mul_le_mul_right (L s) coef
  rw [Nat.mul_pow 2,Nat.mul_assoc] at up
  exact ⟨lb,Nat.le_trans (Nat.le_of_lt ub) up⟩

/-- All deterministic requirements in FineLocalOutcome at fixed lower bounds
p≥1/K and k≥s/K. The support threshold r may exceed Np by A L. -/
theorem budgets (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r, S≤s → s=k+ell → s≤K*k →
    0<a → a+b≤K*a → (a+b)*r≤a*(2*k+ell)+(a+b)*(A s*L s) →
    4≤L s ∧ 2*stages (L s)<k ∧ A s*(L s)^2≤2*k ∧ 0<width s ∧
    (a+b)*((r-A s*(L s)^2)+2*width s)≤a*(2*k+ell) ∧
    2*(errorExponent s+1)*(2*k+ell)≤width s*width s ∧
    (2*k+1)^stages (L s)*2^(errorExponent s+1)≤2^(A s) ∧ cap (L s)≤s := by
  obtain ⟨D,hu⟩ := unit_dominates (64*K) 4
  obtain ⟨E,loglarge⟩ := LogScale.diverges 16
  refine ⟨max D E,?_⟩
  intro s k ell a b r hs size dim ap pLower threshold
  let j := s.log2
  let x := j+2
  let U := unit s
  let l := L s
  have big : 64*K*x^4≤U := hu s (Nat.le_trans (Nat.le_max_left _ _) hs)
  have logBig : 16≤l := loglarge s (Nat.le_trans (Nat.le_max_right _ _) hs)
  have lx : l≤x := log_cap s
  have xbig : 16≤x := by omega
  have xpos : 0<x := by omega
  have x4 : x≤x^4 := by simpa using Nat.pow_le_pow_right xpos (by decide : 1≤4)
  have x3 : x^3≤x^4 := Nat.pow_le_pow_right xpos (by decide)
  have x2 : x^2≤x^4 := Nat.pow_le_pow_right xpos (by decide)
  have big' : 64*x^4≤U := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 64≤64*K)) big
  have upos : 0<U := by omega
  have lp : 0<l := by omega
  have ⟨lower,upper⟩ := unit_window s lp upos
  change U^2*l≤s at lower
  change s≤4*(U^2*l) at upper
  have klim : K*(8*l)≤U := by
    calc _ ≤ K*(64*x^4) := Nat.mul_le_mul_left _ (by omega)
         _ = 64*K*x^4 := by ac_rfl
         _ ≤ U := big
  have space : K*(A s*l^2)≤s := by
    apply Nat.le_trans _ lower
    calc
      _ = (K*(8*l))*(U*l) := by unfold A; dsimp only [U]; rw [Nat.pow_two]; ac_rfl
      _ ≤ U*(U*l) := Nat.mul_le_mul_right _ klim
      _ = U^2*l := by rw [Nat.pow_two,Nat.mul_assoc]
  have targetFit : A s*l^2≤k := Nat.le_of_mul_le_mul_left (Nat.le_trans space dim) hK
  have logp := Nat.log2_le_self l
  have Us : U≤s := by
    have hU : U≤U^2 := by simpa using Nat.pow_le_pow_right upos (by decide : 1≤2)
    exact Nat.le_trans hU (Nat.le_trans (Nat.le_mul_of_pos_right _ lp) lower)
  have capSmall : cap l≤s := by unfold cap; omega
  have times := (schedule_time l s capSmall).2
  have hlog := Nat.log2_le_self (l.log2+1)
  have time : stages l≤x+8 := by omega
  have widthPos : 0<width s := Nat.mul_pos (Nat.mul_pos (by decide) upos) (Nat.pow_pos lp)
  have squares : 2*l≤l^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right l (show 2≤l by omega)
  have extras : 2*width s + A s*l ≤ A s*l^2 := by
    have tmp := Nat.mul_le_mul_left (4*U) squares
    change 2*(2*U*l^2)+8*U*l≤8*U*l^2
    grind
  have bfit : (a+b)*(2*width s)≤a*(2*k+ell) := by
    calc _ ≤ (K*a)*(A s*l^2) := Nat.mul_le_mul pLower (by omega)
         _ = a*(K*(A s*l^2)) := by ac_rfl
         _ ≤ a*s := Nat.mul_le_mul_left _ space
         _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have dev : (a+b)*((r-A s*l^2)+2*width s)≤a*(2*k+ell) := by
    by_cases rr : r≤A s*l^2
    · simpa only [Nat.sub_eq_zero_of_le rr,Nat.zero_add] using bfit
    · have balance := Nat.mul_le_mul_left (a+b) extras
      have dec := congrArg ((a+b)*·) (Nat.sub_add_cancel (Nat.le_of_not_ge rr))
      dsimp only at dec
      rw [Nat.mul_add] at balance dec ⊢
      change (a+b)*r≤a*(2*k+ell)+(a+b)*(A s*l) at threshold
      omega
  have cL : 128≤l^3 := Nat.le_trans (by decide : 128≤16^3) (Nat.pow_le_pow_left logBig 3)
  let H := errorExponent s
  have oh : 1≤H := (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr (by simpa using cL)
  have err : 64*(H+1)≤l^3 := by
    have h : H*128≤l^3 := Nat.div_mul_le_self _ _
    omega
  have count : 2*k+ell≤8*(U^2*l) := by omega
  have variance : 2*(H+1)*(2*k+ell)≤width s*width s := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ count)
    calc
      _ = 16*(H+1)*(U^2*l) := by grind
      _ ≤ l^3*(U^2*l) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2*U*l^2)*(2*U*l^2) := by
        have eq : l^3*(U^2*l) = (U*l^2)*(U*l^2) := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
        rw [eq]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
  have countBits : 2*k+1≤2^(j+3) := by
    have h : s<2^(j+1) := Nat.lt_log2_self
    rw [show j+3=(j+1)+2 by omega,Nat.pow_add]; omega
  have slots : stages l*(j+3)≤4*x^2 := by
    have he := Nat.mul_le_mul (show stages l≤2*x by omega) (show j+3≤2*x by dsimp [x]; omega)
    rw [Nat.pow_two]; exact Nat.le_trans he (Nat.le_of_eq (by grind))
  have h3 := Nat.pow_le_pow_left lx 3
  have budget : (j+3)*stages l+(H+1)≤A s := by
    rw [Nat.mul_comm (j+3)]; change _≤8*U; omega
  have pay : (2*k+1)^stages l*2^(H+1)≤2^(A s) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left countBits (stages l)))
    rw [←Nat.pow_mul,←Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) budget
  have card : 2*stages l<k := by
    have hpow : 1≤l^2 := Nat.pow_pos lp
    have h := Nat.le_mul_of_pos_right (A s) hpow
    change 8*U≤A s*l^2 at h; omega
  exact ⟨by change 4≤l; omega,card,Nat.le_trans targetFit (by omega),widthPos,dev,variance,pay,capSmall⟩

/-- The threshold inequality with the variance factor Np(1-p) and logarithm
L already implies the looser linear room needed by the terminal root test. -/
theorem root_room {s k ell a b r : Nat} (size : s=k+ell) (large : 0<L s) (unitPos : 0<unit s)
    (hyp : ((a+b)*r-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*L s) :
    (a+b)*r≤a*(2*k+ell)+(a+b)*(A s*L s) := by
  let U := unit s
  let X := (a+b)*r-a*(2*k+ell)
  have upper := (unit_window s large unitPos).2
  change s≤4*(U^2*L s) at upper
  have cap : 2*k+ell≤8*(U^2*L s) := by omega
  have ab : a*b≤(a+b)^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h : X^2≤((a+b)*(A s*L s))^2 := by
    apply Nat.le_trans hyp (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ab cap)) _)
    have eq : (a+b)^2*(8*(U^2*L s))*L s = 8*((a+b)*U*L s)^2 := by simp only [Nat.pow_two]; ac_rfl
    rw [eq]
    calc
      _ ≤ 64*((a+b)*U*L s)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by dsimp only [A,U]; simp only [Nat.pow_two]; grind
  have bound : X≤(a+b)*(A s*L s) := by
    by_cases good : X≤(a+b)*(A s*L s)
    · exact good
    · exact False.elim ((Nat.not_lt_of_ge h) (Nat.pow_lt_pow_left (by omega) (by decide)))
  dsimp only [X] at bound; omega

/-- For all sufficiently large s, the sole additional binomial input needed
for both physical models is GainCondition. The round count and failure
exponent are uniform over all p≥1/K, k≥s/K, and admissible side lengths. -/
theorem weak_local (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r, S≤s → s=k+ell → s≤K*k →
    0<a → 0<b → a+b≤K*a → k≤r →
    ((a+b)*r-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*L s →
    GainCondition a b k ell r (A s) (L s) →
    let time := stages (L s)+1
    time ≤ height s+3 ∧ time≤((L s).log2+1).log2+7 ∧
    (∀ n, 3≤n → ∀ x : Site k n,
      modelWeight a b (fun bits : Node k n ell → Bool => ¬BaseEstimate.torusProcess bits time (physical ell x))*
        2^errorExponent s≤(a+b)^inputCount k n ell) ∧
    (∀ n, 3≤n → ∀ lo hi x : Site k n, (∀ i, (lo i).val<(hi i).val) → rectangle lo hi x →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) →
      modelWeight a b (fun bits : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) bits time (physical ell x))*
        2^errorExponent s≤(a+b)^inputCount k n ell) := by
  obtain ⟨B,hB⟩ := budgets K hK
  obtain ⟨J,logbig⟩ := LogScale.diverges 1
  obtain ⟨D,ubig⟩ := unit_dominates 1 0
  refine ⟨max B (max J D),?_⟩
  intro s k ell a b r hs size dim ap bp range threshold tail gain
  have hp : 0<L s := logbig s (by omega)
  have us : 0<unit s := by simpa using ubig s (by omega)
  have ⟨l,room,fit,wp,below,slope,overhead,capRoom⟩ := hB s k ell a b r (by omega) size dim ap range
    (root_room size hp us tail)
  have ⟨t1,t2⟩ := schedule_time (L s) s capRoom
  refine ⟨t1,t2,?_,?_⟩
  · intro n hn x
    exact FineLocalOutcome.torus hn a b r _ _ _ _ bp l room fit threshold gain wp below slope overhead x
  · intro n hn lo hi x wide inside padded
    exact FineLocalOutcome.box hn a b r _ _ _ _ bp l room fit threshold gain wp below slope overhead lo hi x wide inside padded

end Bootstrap.FineScale
