import Bootstrap.FineLocal
import Bootstrap.CreditScale
import Bootstrap.VariableBase
import Bootstrap.EndpointFilling

/-! The refined sub-half upper test on ordinary boxes of all fixed
aspect ratios strictly greater than one. -/
namespace Bootstrap.FineLinear
open Faces Bernoulli FineScale FineSchedule

/-- Every positive rational slope s/t>1 admits a fixed reference density
h/(2h+1)<1/2 that fills the small-dimensional cells. -/
theorem reference (s t : Nat) (ht : 0<t) (slope : t<s) :
    ∃h : Nat, 0<h ∧ 2^t*(h+1)^s<(h+(h+1))^s := by
  let h := 2*s
  let x := h+(h+1)
  let y := 2*(h+1)
  have ys : x+1=y := by dsimp [x,y]; omega
  have sp : 0<s := by omega
  let i := s-1
  have si : i+1=s := by dsimp [i]; omega
  have inc := EndpointFilling.pow_increment x y (Nat.le_of_eq ys) i
  rw [ys,si] at inc
  have py : 0<y^i := Nat.pow_pos (by dsimp [y]; omega)
  have slack : 2*s*y^i<y^s := by
    have m := Nat.mul_lt_mul_of_pos_right (show 2*s<y by dsimp [y,h]; omega) py
    rw [Nat.mul_comm y (y^i),←Nat.pow_succ] at m; exact (show i.succ=s from si) ▸ m
  have py2 : 2*(2^t*(h+1)^s)≤y^s := by
    dsimp [y]; rw [Nat.mul_pow,←Nat.mul_assoc,Nat.mul_comm 2 (2^t),←Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) slope)
  refine ⟨h,by dsimp [h]; omega,?_⟩
  change 2^t*(h+1)^s<x^s
  have dbl : 2*(s*y^i)=2*s*y^i := by ac_rfl
  omega

/-- The top-dimension square test already places the density above any
fixed h/(2h+1), uniformly over integer presentations in the compact range. -/
private theorem dominates_reference (K h : Nat) :
    ∃D, ∀d a b, D≤d → 0<d → a≤b → a+b≤K*a → (b-a)^2*d≤2*a*b*L d →
      (a+b)*h≤(h+(h+1))*a := by
  obtain ⟨D,hD⟩ := LogScale.sublinear (2*K*h^2)
  refine ⟨D,fun d a b hd dp ab range square => ?_⟩
  have enough := hD d hd
  change 2*K*h^2*L d≤d at enough
  let diff := b-a
  have cmp : (diff*h)^2*d≤a^2*d := by
    calc
      _ = ((b-a)^2*d)*h^2 := by dsimp [diff]; rw [Nat.mul_pow]; ac_rfl
      _ ≤ (2*a*b*L d)*h^2 := Nat.mul_le_mul_right _ square
      _ ≤ (2*a*(K*a)*L d)*h^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = a^2*(2*K*h^2*L d) := by rw [Nat.pow_two a]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ enough
  have sq := Nat.le_of_mul_le_mul_right cmp dp
  have small := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).1 sq
  have x := congrArg (·*h) (Nat.sub_add_cancel ab)
  change (diff+a)*h=b*h at x
  rw [Nat.add_mul] at x
  simp only [Nat.add_mul,Nat.succ_mul] at *
  rw [Nat.mul_comm h a]; omega

private theorem large_cell (K : Nat) (hK : 0<K) :
    ∃J, ∀d k a b m T, J≤k → k≤d → d≤m → 0<a → a≤b → a+b≤K*a →
      (b-a)^2*d≤2*a*b*(L d-(FineLocal.margin K+1)) →
      (2*m+2)^k≤T → maxFailure a b k 0 m T*16^m≤(a+b)^T := by
  obtain ⟨Z,localTest⟩ := FineLocal.local_filling K hK
  obtain ⟨J,profile⟩ := CreditScale.profile (FineLocal.margin K)
  obtain ⟨P,entropy⟩ := FineTorus.path_budget
  refine ⟨Z+J+P+256,?_⟩
  intro d k a b m T hj kd dm ap ab pcompact dev normal
  let t := stages (L k)+1
  have kp : 0<k := by omega
  have dp : 0<d := by omega
  have credit := profile k d (by omega) kd
  have test : (b-a)^2*k≤2*a*b*(L k-FineLocal.margin K) := by
    apply Nat.le_of_mul_le_mul_right (c:=d) _ dp
    calc
      _ = ((b-a)^2*d)*k := by ac_rfl
      _ ≤ (2*a*b*(L d-(FineLocal.margin K+1)))*k := Nat.mul_le_mul_right k dev
      _ = (2*a*b)*(k*(L d-(FineLocal.margin K+1))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ credit
      _ = _ := by ac_rfl
  have square : ((a+b)*k-a*(2*k+0))^2≤a*b*(2*k+0)*(L k-FineLocal.margin K) := by
    have eq : (a+b)*k-a*(2*k+0)=(b-a)*k := by
      rw [Nat.add_mul,Nat.sub_mul,Nat.add_zero,Nat.mul_left_comm a 2,Nat.two_mul]
      omega
    rw [eq,Nat.mul_pow,Nat.add_zero]
    have cap := Nat.mul_le_mul_right k test
    simpa only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cap
  have loc := (localTest k k 0 a b (by omega) rfl (Nat.le_mul_of_pos_left _ hK) ap ab pcompact square).2.2.2
  have ent := entropy k (by omega)
  have bigger : (8*16)*(k+1)≤(2*k+1)^2 := by
    have big := Nat.mul_le_mul (show 128≤2*k+1 by omega) (show k+1≤2*k+1 by omega)
    simpa only [Nat.pow_two] using big
  have cost : ((8*16)*(k+1))^(16*t)≤2^errorExponent k := by
    apply Nat.le_trans (Nat.pow_le_pow_left bigger _)
    rw [←Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2*(16*t)≤56*t)) ent
  apply VariableBase.local_to_base_rate 16 (by decide) (ell:=0) (by omega) (by omega) (by omega) (by dsimp [t]; omega)
    (by simpa using normal) cost
  intro w x hx
  let n := paddedLength w
  have hmin : m+2≤n := by dsimp [n,paddedLength]; split <;> omega
  have pad (i : Fin k) : m+(w i).val+1<n := by
    dsimp [n,paddedLength]; split
    · rename_i g; have := g i; omega
    · have := (w i).isLt; omega
  let lo : Site k n := fun _ => ⟨1,by omega⟩
  let hi : Site k n := fun i => ⟨m+(w i).val,by have := pad i; omega⟩
  have active : rectangle lo hi=activeWidths w := rfl
  exact loc n (by omega) lo hi x (fun _ => by dsimp [lo,hi]; omega) hx (fun y hy => BaseEstimate.width_has_padding w y hy)

end Bootstrap.FineLinear

namespace Bootstrap.FineLinear
open Faces Bernoulli FineScale FineSchedule LinearUpper

/-- Uniform refined upper bound on every ordinary box of side n≥(s/t)d
with s/t>1. At a compact density passing the one-dimensional top-profile
test the probability of failure is eventually at most 1/C, uniformly over
all larger sides and all such densities. -/
theorem eventual (K s t C : Nat) (hK : 0<K) (ht : 0<t) (slope : t<s) :
    ∃ D, ∀d n a b, D≤d → s*d≤t*n → 0<a → a≤b → a+b≤K*a →
      (b-a)^2*d≤2*a*b*(L d-(FineLocal.margin K+1)) →
      weight a b (sites n d).length (fun u => ¬fillEvent boxAdj u)*C ≤ (a+b)^(n^d) := by
  obtain ⟨h,hp,ref⟩ := reference s t ht slope
  obtain ⟨R,dom⟩ := dominates_reference K h
  obtain ⟨J,large⟩ := large_cell K hK
  obtain ⟨S,small⟩ := SmallCells.low_sum_unconditional h (h+1) 1 J (2*C) s t hp (by omega) (by decide)
    (by omega) ht (by simpa only [Nat.pow_one] using ref)
  refine ⟨R+S+2*t+2*C+4,?_⟩
  intro d n a b hd side ap ab range dev
  have ex := Nat.mul_le_mul_right d slope
  have plus : d+2≤n := by
    apply Nat.le_of_mul_le_mul_left (c:=t) _ ht
    calc
      _ = t*d+2*t := by grind
      _ ≤ (t+1)*d := by rw [Nat.succ_mul t d]; exact Nat.add_le_add_left (by omega) _
      _ ≤ s*d := ex
      _ ≤ _ := side
  let m := n-2
  let T := (2*m+2)^d
  have np : 4≤n := by omega
  have eq : n=m+2 := by dsimp [m]; omega
  have dm : d≤m := by dsimp [m]; omega
  have order := dom d a b (by omega) (by omega) ab range
    (Nat.le_trans dev (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have low := low_cap h (h+1) a b d m T 1 J (2*C) (by omega) order (Nat.le_refl _)
    (small d m T (by omega) (by rwa [←eq]) (Nat.le_refl _))
  have high : highSum d a b m T J*2^(2*C)≤(a+b)^T := by
    apply FaceTwoRounds.summed_cells_mass
    intro k kp kd
    by_cases big : J≤k
    · simp only [if_pos big]
      have face := large d k a b m T big kd dm ap ab range dev (Nat.pow_le_pow_right (by omega : 0<2*m+2) kd)
      have power : 2^(2*C+3*d)≤16^m := by
        change 2^(2*C+3*d)≤(2^4)^m
        rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans (Nat.mul_le_mul_left _ power) face
    · simp [big]
  have bh : 2*C≤2^(2*C) := Nat.le_of_lt Nat.lt_two_pow_self
  have high' := Nat.le_trans (Nat.mul_le_mul_left _ bh) high
  have base := residual_bound a b d n 1 J np
  let F := weight a b (sites n d).length (fun u => ¬fillEvent boxAdj u)
  have inc : F≤weight a b (sites n d).length (fun u => PassBelow 1 u ∧ ¬fillEvent boxAdj u) :=
    weight_mono (fun u no => ⟨fun _ h₁ h₂ => by omega,no⟩)
  have cap := Nat.le_trans (Nat.mul_le_mul_right ((a+b)^(T-n^d)) inc) base
  change F*(a+b)^(T-n^d)≤lowSum d a b m T 1 J+highSum d a b m T J at cap
  have joint := Nat.mul_le_mul_right (2*C) cap
  rw [Nat.add_mul] at joint
  have half : F*(a+b)^(T-n^d)*C≤(a+b)^T := by
    have eq' : F*(a+b)^(T-n^d)*(2*C)=2*(F*(a+b)^(T-n^d)*C) := by ac_rfl
    rw [eq'] at joint; omega
  have fit : n^d≤T := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  apply Nat.le_of_mul_le_mul_right (c:=(a+b)^(T-n^d)) _ (Nat.pow_pos (by omega))
  calc
    _ = F*(a+b)^(T-n^d)*C := by dsimp only [F]; ac_rfl
    _ ≤ _ := half
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le fit]

end Bootstrap.FineLinear
