import Bootstrap.FineGain
import Bootstrap.FineScale

/-! Population sizes, mode width and prefactor for the moderate upper tail
needed by the fine local estimate. When a shifted target is below the
mean we compare it to the tail at the ceiling of that mean. -/
namespace Bootstrap.GainPopulation

open Bernoulli FineInversion FineSchedule FineScale

def R (a b M r0 s z : Nat) := max (r0-A s*z) (ceilQuot (a*M) (a+b))
def window (K s : Nat) := unit s/(1024*K)
def modeWidth (s : Nat) := 2*(root s+1)
def cost (K : Nat) := 2^28*K^2

structure Bounds (a b k ell r0 s z M K : Nat) : Prop where
  positive : 0<R a b M r0 s z
  complement : 0<M-R a b M r0 s z
  window_pos : 0<window K s
  window_fits : window K s≤M-R a b M r0 s z
  variance : R a b M r0 s z*(M-R a b M r0 s z) ≤ M*(modeWidth s*modeWidth s)
  high : a*(M-R a b M r0 s z)≤b*R a b M r0 s z
  slow : 2*window K s*((b*R a b M r0 s z-a*(M-R a b M r0 s z))+(a+b)*window K s) ≤ b*R a b M r0 s z
  pay : 32*A s*(a+b)*(8*modeWidth s)*(root s+1)≤(k-2*stages (L s))*b*window K s*cost K

  gap_cap : b*R a b M r0 s z-a*(M-R a b M r0 s z)≤(a+b)*(10*(unit s*L s))
  doubled_population : s≤2*M

private theorem quotient_range (x D : Nat) (hD : 0<D) :
    x≤D*ceilQuot x D ∧ D*ceilQuot x D≤x+D := by
  have lo := (ceilQuot_le_iff (x:=x) (m:=ceilQuot x D) hD).mp (Nat.le_refl _)
  have up := Nat.div_mul_le_self (x+(D-1)) D
  change ceilQuot x D*D ≤ x+(D-1) at up
  rw [Nat.mul_comm D]; omega

/-- Everything in the finite binomial lower bound except the sharp
likelihood comparison is uniform for all sufficiently large populations. -/
theorem eventual (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r0, S≤s → s=k+ell → s≤K*k →
    0<a → a≤b → a+b≤K*a → ((a+b)*r0-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*L s →
    ∀ z M, M≤2*k+ell → 2*k+ell≤M+2*stages (L s) → Bounds a b k ell r0 s z M K := by
  obtain ⟨S,unitLarge⟩ := unit_dominates (2048*K) 1
  obtain ⟨E,logLarge⟩ := LogScale.diverges 16
  refine ⟨max S E,?_⟩
  intro s k ell a b r0 hs sk dim ha hab denRange dev z M upper depleted
  let U := unit s
  let l := L s
  let T := stages l
  let N := 2*k+ell
  let D := a+b
  let g := k-2*T
  let rr := R a b M r0 s z
  let w := window K s
  let t := M-rr
  have dpos : 0<D := by dsimp [D]; omega
  have hb : 0<b := by omega
  have lbig : 16≤l := logLarge s (by omega)
  have lx : l≤s.log2+2 := log_cap s
  have grow : 2048*K*(s.log2+2)≤U := by simpa only [Nat.pow_one] using unitLarge s (by omega)
  have uLarge : 2048*K≤U := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) grow
  have uPos : 0<U := by omega
  have lower := (unit_window s (by omega) uPos).1
  change U^2*l≤s at lower
  have LP : U≤U*l := Nat.le_mul_of_pos_right _ (by omega)
  have wide : 2048*K*(U*l)≤s := by
    apply Nat.le_trans _ lower
    simpa only [Nat.pow_two,Nat.mul_assoc] using (Nat.mul_le_mul_right (U*l) uLarge)
  have Us : 2048*K*U≤s := Nat.le_trans (Nat.mul_le_mul_left _ LP) wide
  have KU := (by omega : 2048≤2048*K)
  have realSpace : 2048*(U*l)≤s := Nat.le_trans (Nat.mul_le_mul_right _ KU) wide
  have lsmall : l≤U*l := Nat.le_mul_of_pos_left _ uPos
  have cfit : cap l≤s := by have := Nat.log2_le_self l; unfold cap; omega
  have times := (schedule_time l s cfit).2
  have times₂ := Nat.log2_le_self (l.log2+1)
  have times₃ := Nat.log2_le_self l
  have small : 2*T≤U := by
    have ltU := Nat.le_trans (Nat.mul_le_mul_right (s.log2+2) KU) grow
    change 2*stages l≤U; omega
  have strong : 2048*U≤k := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ hK
    exact Nat.le_trans (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Us) dim
  have gSpace : s≤2*K*g := by
    apply Nat.le_trans dim
    have db : k≤2*g := by dsimp [g]; omega
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left K db
  have Mlarge : s≤2*M := by dsimp only [N,T,l] at *; omega
  have maxM : M≤2*s := by dsimp only [N] at *; omega
  have mw : 0<w := (Nat.le_div_iff_mul_le (by omega : 0<1024*K)).mpr (by simp; omega)
  have wRoom : w*(1024*K)≤U := Nat.div_mul_le_self _ _
  have Ubound : U≤2048*K*w := by
    have rem := Nat.mod_lt U (by omega : 0<1024*K)
    have eq := Nat.div_add_mod U (1024*K)
    change 1024*K*w+U%(1024*K)=U at eq
    have h := Nat.le_mul_of_pos_right (1024*K) mw
    have tw : 2048*K*w=1024*K*w+1024*K*w := by grind
    omega
  have wU : w≤U := Nat.div_le_self _ _
  have mean := quotient_range (a*M) D dpos
  let qq := ceilQuot (a*M) D
  have lb : a*M≤D*rr := Nat.le_trans mean.1 (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  have qm : D*qq≤a*M+D := mean.2
  have r0room := root_room sk (by omega) uPos dev
  change D*r0≤a*N+D*(8*U*l) at r0room
  have dep : N≤M+U := by change 2*k+ell≤M+U; change 2*k+ell≤M+2*T at depleted; omega
  have upR : D*rr ≤ a*M+D*(10*(U*l)) := by
    have base : D*(r0-A s*z)≤D*r0 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have err := Nat.mul_le_mul_left a dep
    rw [Nat.mul_add a M U] at err
    have ad : a≤D := by dsimp [D]; omega
    have aa := Nat.mul_le_mul ad LP
    have lo : D*(r0-A s*z)≤a*M+D*(10*(U*l)) := by
      calc _ ≤ D*r0 := base
           _ ≤ a*N+D*(8*U*l) := r0room
           _ ≤ a*M+(a*U+D*(8*U*l)) := by omega
           _ ≤ _ := by
             apply Nat.add_le_add_left
             apply Nat.le_trans (Nat.add_le_add_right aa _) _
             rw [←Nat.mul_add]; apply Nat.mul_le_mul_left; grind
    have dq : D*qq≤a*M+D*(10*(U*l)) := Nat.le_trans qm (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (by have := Nat.mul_pos uPos (by omega : 0<l); omega)) _)
    change D*max (r0-A s*z) qq≤_
    rw [Nat.max_def]; split <;> assumption
  have balanced : 2*rr≤M+20*(U*l) := by
    apply Nat.le_of_mul_le_mul_left (c:=D) _ dpos
    have ah : 2*a≤D := by dsimp [D]; omega
    have twice := Nat.mul_le_mul_left 2 upR
    have one := Nat.mul_le_mul_right M ah
    calc _ = 2*(D*rr) := by ac_rfl
         _ ≤ 2*(a*M+D*(10*(U*l))) := twice
         _ = (2*a)*M+D*(20*(U*l)) := by rw [Nat.mul_add]; grind
         _ ≤ _ := by rw [Nat.mul_add D]; exact Nat.add_le_add_right one _
  have room : rr+w≤M := by omega
  have rpositive : 0<rr := by
    have val : 0<a*M := Nat.mul_pos ha (by omega)
    by_cases eq : rr=0
    · rw [eq,Nat.mul_zero] at lb; omega
    · omega
  have tr : t+rr=M := Nat.sub_add_cancel (by omega)
  have kt : M≤K*rr := by
    apply Nat.le_of_mul_le_mul_left (c:=a) _ ha
    apply Nat.le_trans lb; exact Nat.le_trans (Nat.mul_le_mul_right _ denRange) (Nat.le_of_eq (by ac_rfl))
  have comp : a*t≤b*rr := by
    have exp : a*t+a*rr=a*M := by rw [←Nat.mul_add,tr]
    change a*M≤(a+b)*rr at lb; rw [Nat.add_mul] at lb; omega
  have gap : b*rr-a*t ≤ D*(10*(U*l)) := by
    have exp : a*t+a*rr=a*M := by rw [←Nat.mul_add,tr]
    change (a+b)*rr≤a*M+D*(10*(U*l)) at upR
    rw [Nat.add_mul] at upR; omega
  have paySlow : 2*w*((b*rr-a*t)+D*w) ≤ b*rr := by
    have sig := Nat.le_trans (Nat.add_le_add gap (Nat.mul_le_mul_left D (Nat.le_trans wU LP)))
      (Nat.le_of_eq (show D*(10*(U*l))+D*(U*l)=D*(11*(U*l)) by rw [←Nat.mul_add]; grind))
    have sR : s≤2*(K*rr) := by omega
    have dh : D≤2*b := by dsimp [D]; omega
    apply Nat.le_of_mul_le_mul_left (c:=4*K) _ (by omega)
    calc
      _ ≤ (4*K)*(2*w*(D*(11*(U*l)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sig)
      _ = D*((88*K*w)*(U*l)) := by grind
      _ ≤ D*(U*(U*l)) := by
        apply Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_)
        have aux := Nat.mul_le_mul_right w (show 88*K≤1024*K by omega)
        exact Nat.le_trans aux (by rw [Nat.mul_comm w] at wRoom; exact wRoom)
      _ ≤ D*s := Nat.mul_le_mul_left _ (by simpa [Nat.pow_two,Nat.mul_assoc] using lower)
      _ ≤ (2*b)*(2*(K*rr)) := Nat.mul_le_mul dh sR
      _ = _ := by grind
  have rootSize := (root_spec s).1
  have rs : 0<root s := root_le_iff.mpr (by have := Nat.mul_pos uPos (by omega : 0<l); simp; omega)
  have rootPlus : (root s+1)^2≤4*s := by
    have h := Nat.pow_le_pow_left (show root s+1≤2*root s by omega) 2
    rw [Nat.mul_pow] at h; exact Nat.le_trans h (Nat.mul_le_mul_left 4 rootSize)
  have vWidth : M≤modeWidth s*modeWidth s := by
    obtain ⟨_,hr⟩ := root_spec s
    change M≤(2*(root s+1))*(2*(root s+1))
    rw [Nat.pow_two] at hr
    have eq : 2*(root s+1)*(2*(root s+1))=4*((root s+1)*(root s+1)) := by grind
    rw [eq]; omega
  have vr : rr*t≤M*(modeWidth s*modeWidth s) := Nat.mul_le_mul (by omega) (Nat.le_trans (by omega) vWidth)
  have bigPay : 32*A s*D*(8*modeWidth s)*(root s+1) ≤ g*b*w*cost K := by
    calc
      _ = 4096*U*D*(root s+1)^2 := by dsimp [A,U,modeWidth]; rw [Nat.pow_two]; grind
      _ ≤ 4096*U*(2*b)*(4*s) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by dsimp [D]; omega)) rootPlus
      _ ≤ 4096*(2048*K*w)*(2*b)*(4*(2*K*g)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Ubound)) (Nat.mul_le_mul_left _ gSpace)
      _ ≤ g*b*w*cost K := by
        rw [cost,Nat.pow_two K]
        change _≤g*b*w*(268435456*(K*K))
        have eq : 4096*(2048*K*w)*(2*b)*(4*(2*K*g)) = g*b*w*(134217728*(K*K)) := by grind
        rw [eq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  exact ⟨rpositive,by change 0<t; omega,mw,by change w≤t; omega,vr,comp,paySlow,bigPay,gap,Mlarge⟩

/-- The sole remaining input is the likelihood comparison for the shifted
binomial mode. This includes the monotonicity step when the unadjusted
threshold falls below the new mean. -/
theorem condition_of_likelihood (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r0, S≤s → s=k+ell → s≤K*k →
    0<a → a≤b → a+b≤K*a → ((a+b)*r0-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*L s →
    (∀ z, z≤cap (L s) → ∀ M, M≤2*k+ell → 2*k+ell≤M+2*stages (L s) →
      let rr := R a b M r0 s z
      let t := M-rr
      2^z*cost K*((rr*(a+b))^rr*(t*(a+b))^t) ≤ (root s+1)*((M*a)^rr*(M*b)^t)) →
    FineLocalOutcome.GainCondition a b k ell r0 (A s) (L s) := by
  obtain ⟨S,enough⟩ := eventual K hK
  refine ⟨S,?_⟩
  intro s k ell a b r0 large sk dim ha hab range dev likelihood z hz M upper depleted
  let rr := R a b M r0 s z
  let t := M-rr
  let w := window K s
  let g := k-2*stages (L s)
  have facts := enough s k ell a b r0 large sk dim ha hab range dev z M upper depleted
  have pos : 0<t := facts.complement
  have total : rr+t=M := Nat.add_sub_of_le (by dsimp [t] at pos; omega)
  have compare := likelihood z hz M upper depleted
  change 2^z*cost K*((rr*(a+b))^rr*(t*(a+b))^t) ≤ (root s+1)*((M*a)^rr*(M*b)^t) at compare
  have result := FineGain.from_likelihood (r:=rr) (t:=t) (w:=w) (g:=g) (z:=z) (C:=cost K) (L:=modeWidth s)
    facts.positive facts.complement (by omega : 0<b) (by dsimp [modeWidth]; omega) facts.window_pos
    facts.window_fits (by rw [total]; exact facts.variance) facts.high facts.slow facts.pay
    (by rw [total]; exact compare) (Nat.mul_pos (by decide) (Nat.pow_pos hK))
  rw [total] at result
  apply Nat.le_trans result (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  apply weight_mono
  intro bits h
  exact Nat.le_trans (Nat.le_max_left (r0-A s*z) _) h

end Bootstrap.GainPopulation
