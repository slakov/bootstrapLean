import Bootstrap.GainPopulation
import Bootstrap.ShiftedGain

/-! Uniform scalar estimates for the shifted binomial moderate-deviation
calculation. The rounding, variance loss and cubic likelihood error are
controlled at the actual logarithmic gain scale. -/
namespace Bootstrap.GainScales
open FineScale FineSchedule GainPopulation

def u (s : Nat) := 2*stages (L s)+1
def G0 (a b N r0 : Nat) := (a+b)*r0-a*N
def G (a b M rr : Nat) := b*rr-a*(M-rr)

structure Bounds (a b k ell r0 s z M K C : Nat) : Prop where
  error : (2*G0 a b (2*k+ell) r0+(a+b)*u s)*u s*(a+b)≤(2*k+ell)*a*b
  lost : (2*k+ell-M)*L s≤2*k+ell
  scale : 32*(2*k+ell)*a*b≤(a+b)^2*(A s)^2*L s
  comparable : 2*k+ell≤2*M
  room : 2*(C+4*cap (L s))≤L s
  cubic : let rr := R a b M r0 s z
          let g := G a b M rr
          3*(M:Rat)*(((g:Rat)/((M*a:Nat):Rat))^3+((g:Rat)/((M*b:Nat):Rat))^3)≤1
  upper : G a b M (R a b M r0 s z)≤M*a
  lower : 2*G a b M (R a b M r0 s z)≤M*b

private theorem cap_room (C : Nat) : ∃D, ∀s, D≤s → 2*(C+4*cap (L s))≤L s := by
  obtain ⟨J,hJ⟩ := Bootstrap.eventual_poly_le_two_pow 48 1
  obtain ⟨D,hD⟩ := LogScale.diverges (2^J+4*C)
  refine ⟨D,fun s hs => ?_⟩
  let l := L s
  have size : 2^J+4*C≤l := hD s hs
  have le : 2^J≤l := by omega
  have lp : 0<l := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) le
  have j := (Nat.le_log2 (Nat.ne_of_gt lp)).2 le
  have pay := hJ l.log2 j
  rw [Nat.pow_one] at pay
  have step := Nat.log2_self_le (Nat.ne_of_gt lp)
  change 2*(C+4*(3*(l.log2+1)))≤l
  have hsum := Nat.add_le_add (Nat.le_trans (Nat.le_add_left (4*C) (2^J)) size) (Nat.le_trans pay step)
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = 4*C+48*(l.log2+1) := by grind
    _ ≤ l+l := hsum
    _ = _ := (Nat.two_mul _).symm

private theorem product_four (a b : Nat) (h : a≤b) : 4*(a*b)≤(a+b)^2 := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  have eq : (a+(a+c))^2=4*(a*(a+c))+c*c := by rw [Nat.pow_two]; grind
  rw [eq]; omega

/-- The constants depend only on the fixed compact-density and margin
parameters. Every stage and every allowed depleted population satisfies
the bounds simultaneously. -/
theorem eventual (K C : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r0, S≤s → s=k+ell → s≤K*k →
    0<a → a≤b → a+b≤K*a → ((a+b)*r0-a*(2*k+ell))^2≤a*b*(2*k+ell)*L s →
    ∀ z M, z≤cap (L s) → M≤2*k+ell → 2*k+ell≤M+2*stages (L s) → Bounds a b k ell r0 s z M K C := by
  let W := 20*K
  obtain ⟨S,units⟩ := unit_dominates (48*W^3+1024*K) 1
  obtain ⟨E,logs⟩ := LogScale.diverges 16
  obtain ⟨J,room⟩ := cap_room C
  obtain ⟨D,pop⟩ := GainPopulation.eventual K hK
  refine ⟨S+E+J+D,?_⟩
  intro s k ell a b r0 hs sz dims ap ab range start z M _ fit deplete
  let N := 2*k+ell
  let U := unit s
  let l := L s
  let B := a+b
  let x := s.log2+2
  let R' := R a b M r0 s z
  let g := G a b M R'
  let g₀ := G0 a b N r0
  let c := u s
  have bp : 0<b := by omega
  have lp : 16≤l := logs s (by omega)
  have lx : l≤x := log_cap s
  have huge : (48*W^3+1024*K)*x≤U := by simpa only [Nat.pow_one] using units s (by omega)
  have cp : 0<c := by dsimp [c,u]; omega
  have csmall : c≤17*x := by
    have hi : height (cap l)≤cap l := height_le_iff.2 (le_tower_self _)
    have logle := Nat.log2_le_self l
    change 2*(height (cap l)+2)+1≤17*x
    dsimp only [cap] at *
    omega
  have uc : 34*K*c≤U := by
    calc
      _ ≤ 34*K*(17*x) := Nat.mul_le_mul_left _ csmall
      _ = (578*K)*x := by grind
      _ ≤ (48*W^3+1024*K)*x := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := huge
  have cc : c≤U := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<34*K)) uc
  have up : 0<U := by omega
  have ⟨lo,hi⟩ := unit_window s (by omega) up
  change U^2*l≤s at lo
  change s≤4*(U^2*l) at hi
  have ub : N≤8*(U^2*l) := by dsimp only [N]; omega
  have minN : s≤N := by dsimp only [N]; omega
  have uL : U≤U*l := Nat.le_mul_of_pos_right _ (by omega)
  have low : U*(U*l)≤N := by simpa only [Nat.pow_two,Nat.mul_assoc] using Nat.le_trans lo minN
  have raw := root_room sz (by omega) up start
  change B*r0≤a*N+B*(8*U*l) at raw
  have g0cap : g₀≤B*(8*(U*l)) := by change B*r0-a*N≤_; rw [←Nat.mul_assoc 8 U l]; omega
  have eb : 2*g₀+B*c ≤ B*(17*(U*l)) := by
    calc
      _ ≤ 2*(B*(8*(U*l)))+B*(U*l) := Nat.add_le_add (Nat.mul_le_mul_left _ g0cap) (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by grind
  have prod : B*B≤(2*K)*(a*b) := by
    calc
      _ ≤ (K*a)*(2*b) := Nat.mul_le_mul range (by dsimp [B]; omega)
      _ = _ := by ac_rfl
  have round : (2*g₀+B*c)*c*B≤N*a*b := by
    calc
      _ ≤ (B*(17*(U*l)))*c*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ eb)
      _ = ((17*c)*(U*l))*(B*B) := by ac_rfl
      _ ≤ ((17*c)*(U*l))*((2*K)*(a*b)) := Nat.mul_le_mul_left _ prod
      _ = ((34*K*c)*(U*l))*(a*b) := by grind
      _ ≤ (U*(U*l))*(a*b) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ uc)
      _ ≤ N*(a*b) := Nat.mul_le_mul_right _ low
      _ = _ := by ac_rfl
  have rem : N-M≤U := by change N≤M+2*stages l at deplete; change 2*stages l+1≤U at cc; omega
  have lost : (N-M)*l≤N := Nat.le_trans (Nat.mul_le_mul_right _ rem) (Nat.le_trans (Nat.le_mul_of_pos_left _ up) low)
  have comp : N≤2*M := by
    have mult := Nat.mul_le_mul_left U (show 2≤U*l from Nat.le_trans (by omega : 2≤l) (Nat.le_mul_of_pos_left _ up))
    omega
  have scaling : 32*N*a*b≤B^2*(A s)^2*l := by
    calc
      _ ≤ 32*(8*(U^2*l))*a*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 ub))
      _ = (4*(a*b))*(64*U^2*l) := by grind
      _ ≤ B^2*(64*U^2*l) := Nat.mul_le_mul_right _ (product_four a b ab)
      _ = _ := by change _=B^2*(8*U)^2*l; rw [Nat.mul_pow]; grind
  have f := pop s k ell a b r0 (by omega) sz dims ap ab range start z M fit deplete
  have cap : g≤B*(10*(U*l)) := f.gap_cap
  have sc : g*U≤W*(M*a) := by
    calc
      _ ≤ (B*(10*(U*l)))*U := Nat.mul_le_mul_right _ cap
      _ ≤ ((K*a)*(10*(U*l)))*U := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ range)
      _ = (10*K*a)*(U^2*l) := by rw [Nat.pow_two]; grind
      _ ≤ (10*K*a)*(2*M) := Nat.mul_le_mul_left _ (Nat.le_trans lo f.doubled_population)
      _ = _ := by dsimp [W]; grind
  have sb := Nat.le_trans sc (Nat.mul_le_mul_left W (Nat.mul_le_mul_left M ab))
  have cubeRoom : 48*W^3*l≤U := Nat.le_trans (Nat.mul_le_mul (by omega) lx) huge
  have Wfit : 2*W≤U := by
    have enough : 2*W≤48*W^3+1024*K := by dsimp [W]; omega
    exact Nat.le_trans enough (Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0<x)) huge)
  have wp : 0<W := by dsimp [W]; omega
  have top : g≤M*a := Nat.le_of_mul_le_mul_right (c:=W) (Nat.le_trans (Nat.mul_le_mul_left _ (by omega : W≤U)) (by rwa [Nat.mul_comm W] at sc)) wp
  have bot : 2*g≤M*b := by
    apply Nat.le_of_mul_le_mul_right (c:=W) _ wp
    calc
      _ = g*(2*W) := by ac_rfl
      _ ≤ g*U := Nat.mul_le_mul_left _ Wfit
      _ ≤ W*(M*b) := sb
      _ = _ := by ac_rfl
  have Mp : 0<M := by have rr:=f.complement; omega
  have c₃ := LogLikelihood.cubic_budget M (M*a) (M*b) g U l W up (Nat.mul_pos Mp ap) (Nat.mul_pos Mp bp)
    (by simpa only [Nat.pow_two,Nat.mul_assoc] using Nat.le_trans fit ub) sc sb cubeRoom
  exact ⟨round,lost,scaling,comp,room s (by omega),c₃,top,bot⟩

end Bootstrap.GainScales
