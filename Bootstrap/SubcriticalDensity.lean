import Bootstrap.CoverStages
import Bootstrap.Absorb
import Bootstrap.Concentration
import Bootstrap.ProfileDeficit

/-! Exponential costs for the subcritical torus. -/
namespace Bootstrap.SubcriticalDensity

open Bootstrap.Cover.Periodic Bootstrap.Multiscale Bootstrap.Bernoulli

private theorem geometric_four (k : Nat) : 2^(k/4)*3^k ≤ 4^k := by
  have block : 2*3^4 ≤ 4^4 := by decide
  let q := k/4
  let r := k%4
  have split (u : Nat) : (u^4)^q*u^r=u^k := by
    rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]
  calc
    _ = (2*3^4)^q*3^r := by rw [Nat.mul_pow,Nat.mul_assoc,split]
    _ ≤ (4^4)^q*4^r := Nat.mul_le_mul (Nat.pow_le_pow_left block q)
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) r)
    _ = _ := split _

/-- Absorb both the empty-background probability and all window errors,
retaining a fixed dyadic exponent `K/16` in the global filling estimate. -/
theorem absorb_global :
    ∃ B, ∀ K H W T : Nat, B ≤ K → H ≤ K →
      let E := T/2^(K/2)
      W*4^K ≤ T*3^K+(E+K*(H*E))*4^K → 2^(K/16)*W ≤ T := by
  obtain ⟨D,poly⟩ := Absorb.linear_le_two_pow 1 16 (by decide)
  refine ⟨D+16,?_⟩
  intro K H W T large hH
  let E := T/2^(K/2)
  let q := K/16
  change W*4^K ≤ T*3^K+(E+K*(H*E))*4^K → _
  intro bound
  have pref : K+1 ≤ 2^q := by simpa only [Nat.one_mul,q] using poly K (by omega)
  have hf : (1+K*H) ≤ (K+1)*(K+1) := by
    have hp := Nat.mul_le_mul_left K hH
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  have he : (1+K*H)*2^(q+1) ≤ 2^(K/2) := by
    calc
      _ ≤ (2^q*2^q)*2^(q+1) := Nat.mul_le_mul_right _ (Nat.le_trans hf (Nat.mul_le_mul pref pref))
      _ = 2^((q+q)+(q+1)) := by rw [Nat.pow_add 2 (q+q),Nat.pow_add 2 q q]
      _ ≤ 2^(K/2) := Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)
  have hcost : (E+K*(H*E))*2^(q+1) ≤ T := by
    calc
      _ = E*((1+K*H)*2^(q+1)) := by simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]; ac_rfl
      _ ≤ E*2^(K/2) := Nat.mul_le_mul_left _ he
      _ ≤ T := Nat.div_mul_le_self _ _
  have hg : 3^K*2^(q+1) ≤ 4^K := by
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide)
      (show q+1 ≤ K/4 by dsimp [q]; omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) (by simpa only [Nat.mul_comm] using geometric_four K)
  have res : (W*4^K)*2^(q+1) ≤ (T+T)*4^K := by
    calc
      _ ≤ (T*3^K+(E+K*(H*E))*4^K)*2^(q+1) := Nat.mul_le_mul_right _ bound
      _ = T*(3^K*2^(q+1))+((E+K*(H*E))*2^(q+1))*4^K := by rw [Nat.add_mul]; ac_rfl
      _ ≤ T*4^K+T*4^K := Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_right _ hcost)
      _ = (T+T)*4^K := (Nat.add_mul ..).symm
  have hc : ((2^q*W)*2)*4^K ≤ (T*2)*4^K := by
    rw [Nat.pow_succ] at res
    simpa only [Nat.mul_two,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using res
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by decide))) (by decide)


private theorem absorb_density {W U T H d K c : Nat} (hc : 0 < c) (hd : 2*c ≤ d)
    (hK : 8*d ≤ K) (hH : H ≤ d) (base : 2^(d/c)*U ≤ T)
    (bound : W ≤ U + T/2^(K/2) + H*(T/2^(K/2))) : 2^(d/(c*2))*W ≤ T := by
  let q := d/c/2
  let E := T/2^(K/2)
  have h2 : 2 ≤ d/c := (Nat.le_div_iff_mul_le hc).mpr hd
  have hq : q+1 ≤ d/c := by dsimp only [q]; omega
  have qd : q ≤ d := Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
  have hU : U*2^(q+1) ≤ T := Nat.le_trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_right (by decide) hq)) (by rwa [Nat.mul_comm])
  have hpow : (1+H)*2^(q+1) ≤ 2^(K/2) := by
    have hlin : 1+H ≤ 2^d := by have := Nat.lt_two_pow_self (n := d); omega
    calc
      _ ≤ 2^d * 2^(q+1) := Nat.mul_le_mul_right _ hlin
      _ = 2^(d+(q+1)) := (Nat.pow_add ..).symm
      _ ≤ 2^(K/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hE : (E+H*E)*2^(q+1) ≤ T := by
    calc
      _ = E*((1+H)*2^(q+1)) := by simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]; ac_rfl
      _ ≤ E*2^(K/2) := Nat.mul_le_mul_left _ hpow
      _ ≤ T := Nat.div_mul_le_self _ _
  have hsum : W*2^(q+1) ≤ T+T := by
    have hh := Nat.mul_le_mul_right (2^(q+1)) bound
    change W*2^(q+1) ≤ (U+E+H*E)*2^(q+1) at hh
    rw [Nat.add_assoc,Nat.add_mul] at hh
    exact Nat.le_trans hh (Nat.add_le_add hU hE)
  rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add] at hsum
  have hh : W*2^q ≤ T := by omega
  simpa only [q,Nat.div_div_eq_div_mul,Nat.mul_comm W] using hh

private theorem cube_budget {d C : Nat} (hC : 0 < C) (hd : 8*C ≤ d) : 8*d ≤ d^3/C := by
  apply (Nat.le_div_iff_mul_le hC).mpr
  have pos : 1 ≤ d := by omega
  calc
    _ = (8*C)*d := by ac_rfl
    _ ≤ d*d := Nat.mul_le_mul_right _ hd
    _ ≤ d*d*d := by have hh := Nat.mul_le_mul_left (d*d) pos; simpa only [Nat.mul_one] using hh
    _ = d^3 := by simp [Nat.pow_succ,Nat.mul_assoc]

/-- Translate a rational bound on the mean deficit to a bound for every
torus side whose tower height obeys that deficit. -/
private theorem density_from_local (a b e f c₃ c₁ d₀ : Nat) (hb : 0 < b) (hf : 0 < f)
    (hc₃ : 0<c₃) (hc₁ : 0<c₁)
    (localTest : ∀ d n, d₀ ≤ d → 3 ≤ n →
      f*(a*(2*d)+b*height n)+e*((a+b)*d) ≤ f*((a+b)*d) →
      let g := (e*d)/(8*f)
      let T := (a+b)^(sites n d).length
      (∀ j, j ≤ height n → ∀ (x : Site d n) (p : Profile d n j), ProfileProper p →
        2^(d^3/c₃)*weight a b _ (fun u => Witness.marks Backward.neighbours
          (fun z => seedSet u z ∨ ProfileInside p z) d 2 g 2 x) ≤ T) ∧
      (∀ x : Site d n, weight a b _ (fun u => Witness.barrier Backward.neighbours
        (seedSet u) d 2 g 2 x)*4 ≤ T*3) ∧
      (∀ x : Site d n, 2^(d/c₁)*weight a b _ (fun u => Witness.barrier Backward.neighbours
        (seedSet u) d 2 g 2 x ∧ ¬seedSet u x) ≤ T)) :
    ∃ c₃' c₁' D, 0<c₃' ∧ 0<c₁' ∧ ∀ d n, D ≤ d → 3≤n →
      f*(a*(2*d)+b*height n)+e*((a+b)*d) ≤ f*((a+b)*d) →
      (2^(d^3/c₃')*fillWeight (torusAdj (d:=d) (n:=n)) a b ≤ (a+b)^(sites n d).length) ∧
      ∀ x : Site d n, 2^(d/c₁')*weight a b _ (newlyInfected torusAdj x) ≤ (a+b)^(sites n d).length := by
  let C := c₃*2
  have hC : 0 < C := Nat.mul_pos hc₃ (by decide)
  obtain ⟨D,run⟩ := tower_nonpercolation_from_local_test C 0 2 hC (by decide)
  obtain ⟨mask,absorb⟩ := absorb_global
  obtain ⟨pack,box⟩ := ScaleGrowth.eventual_packing_budget 2
  obtain ⟨poly,sizes⟩ := ScaleGrowth.eventual_ball_budget 3
  refine ⟨C*16,c₁*2,D+mask+pack+poly+d₀+8*C+2*c₁, Nat.mul_pos hC (by decide),
    Nat.mul_pos hc₁ (by decide),?_⟩
  intro d n hd hn hdef
  let H := height n
  let K := d^3/C
  let g := (e*d)/(8*f)
  let T := (a+b)^(sites n d).length
  have hheight : H ≤ d := by
    have hraw : a*(2*d)+b*height n ≤ (a+b)*d := Nat.le_of_mul_le_mul_left (c := f) (by omega) hf
    rw [Nat.add_mul,show a*(2*d)=2*(a*d) by ac_rfl] at hraw
    exact Nat.le_of_mul_le_mul_left (c := b) (by dsimp only [H]; omega) hb
  have Kd : 8*d ≤ K := cube_budget hC (by omega)
  have hmask : mask ≤ K := by omega
  have hkexp : 2*K ≤ d^3/c₃ := by
    have h := Nat.mul_div_le (d^3/c₃) 2
    rwa [Nat.div_div_eq_div_mul] at h
  have bounded : K ≤ 2^d := by
    calc
      _ ≤ d^3 := Nat.div_le_self _ _
      _ ≤ (2*d+1)^3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^(d/2) := sizes d (by omega)
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) (Nat.div_le_self ..)
  have hpack : K*(2*d+1)^(2*2) ≤ n^d :=
    Nat.le_trans (Nat.mul_le_mul_right _ bounded) (Nat.le_trans (box d (by omega)) (Nat.pow_le_pow_left hn _))
  have inputs := localTest d n (by omega) hn hdef
  have result := run d (by omega) n H K g a b hn hheight
    (by simpa only [Nat.pow_zero,H,tower] using le_tower_height n) (Nat.le_refl _)
    (Nat.pow_pos (by omega)) (fun j hj x p hp => Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hkexp))
      (by simpa only [g,Nat.mul_comm] using inputs.1 j hj x p hp)) inputs.2.1 K hpack
  constructor
  · have h := absorb K H (fillWeight (torusAdj (d:=d) (n:=n)) a b) T hmask (by omega) result.1
    simpa only [K,Nat.div_div_eq_div_mul] using h
  · intro x
    exact absorb_density hc₁ (by omega) Kd hheight (inputs.2.2 x) (result.2 x)


/-- The torus conclusion of Theorem 1.3 at every rational initial density
`a/(a+b)` and every fixed rational positive mean deficit `e/f`.
The dimension threshold and both exponential constants are independent
of the side length and the choice of site. -/
theorem rational_torus_density (a b e f : Nat) (hab : a ≤ b) (hb : 0 < b) (he : 0 < e) (hf : 0 < f) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ ∀ d n, D ≤ d → 3≤n →
      f*(a*(2*d)+b*height n)+e*((a+b)*d) ≤ f*((a+b)*d) →
      (2^(d^3/c₃)*fillWeight (torusAdj (d:=d) (n:=n)) a b ≤ (a+b)^(sites n d).length) ∧
      ∀ x : Site d n, 2^(d/c₁)*weight a b _ (newlyInfected torusAdj x) ≤ (a+b)^(sites n d).length := by
  obtain ⟨c₃,c₁,d₀,hc₃,hc₁,localBd⟩ := Concentration.linear_deficit a b e f hb he hf
  apply density_from_local a b e f c₃ c₁ (d₀+2*c₁) hb hf hc₃ hc₁
  intro d n hd hn hdef
  let H := height n
  let g := (e*d)/(8*f)
  let k := (sites n d).length
  have tests (j : Nat) (hj : j ≤ H) (x : Site d n) (p : Profile d n j) (hp : ProfileProper p) :=
    localBd d n H (by omega) hn hdef x (ProfileInside p)
      (fun z hz => Nat.le_trans (profile_support hn p hp z hz) hj)
  let p₀ : Profile d n 0 := fun i => Fin.elim0 i
  have hp₀ : ProfileProper p₀ := fun i => Fin.elim0 i
  have base x := (tests 0 (Nat.zero_le H) x p₀ hp₀).2
  refine ⟨fun j hj x p hp => (tests j hj x p hp).1,?_,base⟩
  intro x
  apply barrier_three_quarters x a b hab
  have h₂ : 2 ≤ d/c₁ := (Nat.le_div_iff_mul_le hc₁).mpr (by omega)
  have hfour := Nat.pow_le_pow_right (n := 2) (by decide) h₂
  exact Nat.le_trans (Nat.mul_le_mul_left _ hfour) (by simpa only [Nat.mul_comm] using base x)

end Bootstrap.SubcriticalDensity
