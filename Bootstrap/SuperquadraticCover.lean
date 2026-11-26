import Bootstrap.SubcriticalDensity

/-! Proposition 2.4 with its superquadratic rarity hypothesis, uniform
in the torus, the density, the rectangle budget and the growth threshold. -/
namespace Bootstrap.Cover.Periodic

open Multiscale Bernoulli Witness Backward

private theorem trace_quadratic {d h J K : Nat} (hd : 0<d) (hJ : J≤d)
    (budget : (3^(h+1)+1)*(d*d)≤K) : ((2^(3^(h+1)))^d+1)^J≤2^K := by
  let c := 3^(h+1)
  have base : (2^c)^d+1≤2^(c*d+1) := by
    rw [←Nat.pow_mul,Nat.pow_succ]; have := Nat.two_pow_pos (c*d); omega
  have e : (c*d+1)*J≤K := by
    apply Nat.le_trans (Nat.mul_le_mul (show c*d+1≤(c+1)*d by rw [Nat.succ_mul]; omega) hJ)
    rwa [Nat.mul_assoc]
  exact Nat.le_trans (Nat.pow_le_pow_left base J) (by rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) e)

/-- A single cutoff works whenever K(d)/d² tends to infinity and K(d)≤2^d.
The error in the one-site probability is at most (H+1)2^(-floor(K/2)). -/
theorem superquadratic_nonpercolation (A h : Nat) (hh : 0<h) (K : Nat→Nat)
    (super : ∀ z, ∃ D, ∀ d, D≤d → z*(d*d)≤K d) :
    ∃ D, ∀ d, D≤d → ∀ n H g a b, 3≤n → H≤d → n≤iterTower H (d^A) →
      K d≤2^d → 0<a+b →
      (∀ j, j≤H → ∀ (x : Site d n) (p : Profile d n j), ProfileProper p →
        weight a b _ (fun s => marks neighbours (fun z=>seedSet s z ∨ ProfileInside p z) d h g h x)*
          2^(2*K d)≤(a+b)^(sites n d).length) →
      (∀ x : Site d n, weight a b _ (fun u=>barrier neighbours (seedSet u) d h g h x)*4≤(a+b)^(sites n d).length*3) →
      let T := (a+b)^(sites n d).length
      2^(K d/16)*fillWeight (torusAdj (d:=d) (n:=n)) a b≤T ∧
      ∀ x : Site d n, weight a b _ (newlyInfected torusAdj x)≤
        weight a b _ (fun u=>barrier neighbours (seedSet u) d h g h x ∧ ¬seedSet u x)+(H+1)*(T/2^(K d/2)) := by
  obtain ⟨B,absorb⟩ := SubcriticalDensity.absorb_global
  obtain ⟨S,room⟩ := ScaleGrowth.eventually_ready_superquadratic A (h+1) K super
  obtain ⟨P,pack⟩ := ScaleGrowth.eventual_packing_budget h
  obtain ⟨U,tr⟩ := super (3^(h+1)+1)
  refine ⟨B+S+P+U+1,?_⟩
  intro d size n H g a b hn hd ht Kcap ab profile empty T
  obtain ⟨J,hJ,sch,start,d16⟩ := schedule_of_controlled (room d (by omega)) ht
  have tr' := tr d (by omega)
  have sd : d≤K d := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<d))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (3^(h+1)))) tr')
  have capacity := Nat.le_trans (Nat.mul_le_mul_right _ Kcap)
    (Nat.le_trans (pack d (by omega)) (Nat.pow_le_pow_left hn d))
  have res := nonpercolation_from_local_test sch d16 hn hh (a:=a) (b:=b) (Nat.pow_pos ab)
    (by rw [start]; exact trace_quadratic (by omega) (by omega) tr')
    (by rw [start]; exact profile J hJ) empty (K d) capacity
  dsimp only at res
  rw [start] at res
  have err : J*(T/2^(K d/2))≤H*(T/2^(K d/2)) := Nat.mul_le_mul_right _ hJ
  refine ⟨absorb (K d) J _ _ (by omega) (by omega) res.1,?_⟩
  intro x
  have hit := res.2 x
  change _ ≤ _ + (H+1)*(T/2^(K d/2))
  rw [Nat.succ_mul]
  dsimp only [T] at err ⊢
  omega


private theorem geometric_eight (k : Nat) : 2^(k/8)*7^k ≤ 8^k := by
  have block : 2*7^8 ≤ 8^8 := by decide
  let q := k/8
  let r := k%8
  have split (u : Nat) : (u^8)^q*u^r=u^k := by
    rw [← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod]
  calc
    _ = (2*7^8)^q*7^r := by rw [Nat.mul_pow,Nat.mul_assoc,split]
    _ ≤ (8^8)^q*8^r := Nat.mul_le_mul (Nat.pow_le_pow_left block q)
      (Nat.pow_le_pow_left (by decide : 7 ≤ 8) r)
    _ = _ := split _

/-- Absorb both the empty-background probability and all window errors,
retaining a fixed dyadic exponent `K/32` in the global filling estimate. -/
theorem absorb_seven :
    ∃ B, ∀ K H W T : Nat, B ≤ K → H ≤ K →
      let E := T/2^(K/2)
      W*8^K ≤ T*7^K+(E+K*(H*E))*8^K → 2^(K/32)*W ≤ T := by
  obtain ⟨D,poly⟩ := Absorb.linear_le_two_pow 1 32 (by decide)
  refine ⟨D+32,?_⟩
  intro K H W T large hH
  let E := T/2^(K/2)
  let q := K/32
  change W*8^K ≤ T*7^K+(E+K*(H*E))*8^K → _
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
  have hg : 7^K*2^(q+1) ≤ 8^K := by
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide)
      (show q+1 ≤ K/8 by dsimp [q]; omega)
    exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) (by simpa only [Nat.mul_comm] using geometric_eight K)
  have res : (W*8^K)*2^(q+1) ≤ (T+T)*8^K := by
    calc
      _ ≤ (T*7^K+(E+K*(H*E))*8^K)*2^(q+1) := Nat.mul_le_mul_right _ bound
      _ = T*(7^K*2^(q+1))+((E+K*(H*E))*2^(q+1))*8^K := by rw [Nat.add_mul]; ac_rfl
      _ ≤ T*8^K+T*8^K := Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_right _ hcost)
      _ = (T+T)*8^K := (Nat.add_mul ..).symm
  have hc : ((2^q*W)*2)*8^K ≤ (T*2)*8^K := by
    rw [Nat.pow_succ] at res
    simpa only [Nat.mul_two,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using res
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hc (Nat.pow_pos (by decide))) (by decide)



theorem superquadratic_relaxed (A h : Nat) (hh : 0<h) (K : Nat→Nat)
    (super : ∀ z, ∃ D, ∀ d, D≤d → z*(d*d)≤K d) :
    ∃ D, ∀ d, D≤d → ∀ n H g a b, 3≤n → H≤d → n≤iterTower H (d^A) →
      K d≤4*2^d → 0<a+b →
      (∀ j, j≤H → ∀ (x : Site d n) (p : Profile d n j), ProfileProper p →
        weight a b _ (fun s => marks neighbours (fun z=>seedSet s z ∨ ProfileInside p z) d h g h x)*
          2^(2*K d-5)≤(a+b)^(sites n d).length) →
      (∀ x : Site d n, weight a b _ (fun u=>barrier neighbours (seedSet u) d h g h x)*8≤(a+b)^(sites n d).length*7) →
      let T := (a+b)^(sites n d).length
      2^(K d/32)*fillWeight (torusAdj (d:=d) (n:=n)) a b≤T ∧
      ∀ x : Site d n, weight a b _ (newlyInfected torusAdj x)≤
        weight a b _ (fun u=>barrier neighbours (seedSet u) d h g h x ∧ ¬seedSet u x)+(H+1)*(T/2^(K d/2)) := by
  obtain ⟨B,absorb⟩ := absorb_seven
  obtain ⟨S,room⟩ := ScaleGrowth.eventually_ready_superquadratic A (h+1) K super
  obtain ⟨P,pack⟩ := ScaleGrowth.eventual_packing_budget (h+1)
  obtain ⟨U,tr⟩ := super (2*(3^(h+1)+1))
  refine ⟨B+S+P+U+1,?_⟩
  intro d size n H g a b hn hd ht Kcap ab profile empty T
  obtain ⟨J,hJ,sch,start,d16⟩ := schedule_of_controlled (room d (by omega)) ht
  have tr' := tr d (by omega)
  have tr1 : (3^(h+1)+1)*(d*d)≤K d-5 := by
    rw [Nat.mul_assoc] at tr'
    have dd : 16≤d*d := Nat.le_trans (by omega : 16≤d) (Nat.le_mul_of_pos_left _ (by omega : 0<d))
    have big : d*d≤(3^(h+1)+1)*(d*d) := Nat.le_mul_of_pos_left (d*d) (Nat.succ_pos (3^(h+1)))
    have z := Nat.mul_pos (Nat.succ_pos (3^(h+1))) (Nat.mul_pos (by omega : 0<d) (by omega : 0<d))
    omega
  have sd : d≤K d := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<d))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (3^(h+1)))) (Nat.le_trans tr1 (Nat.sub_le ..)))
  have gain : 4≤(2*d+1)^2 := Nat.le_trans (by decide : 4≤2^2) (Nat.pow_le_pow_left (by omega) 2)
  have capacity : K d*(2*d+1)^(2*h)≤n^d := calc
    _ ≤ (4*2^d)*(2*d+1)^(2*h) := Nat.mul_le_mul_right _ Kcap
    _ = 2^d*((2*d+1)^(2*h)*4) := by ac_rfl
    _ ≤ 2^d*((2*d+1)^(2*h)*(2*d+1)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gain)
    _ = 2^d*(2*d+1)^(2*(h+1)) := by rw [←Nat.pow_add,show 2*h+2=2*(h+1) by omega]
    _ ≤ n^d := Nat.le_trans (pack d (by omega)) (Nat.pow_le_pow_left hn d)
  have trace := trace_quadratic (J:=J) (by omega : 0<d) (by omega) tr1
  let B := T/2^(2*K d-5)
  have initial (x : Site d n) : weight a b _ (possibleLate x h g J)*2^(sch.K 0)≤T := by
    rw [start]
    have hp := possibleLate_weight a b hn x h g J B (fun p h =>
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (profile J hJ x p h))
    calc
      _ ≤ (((2^(3^(h+1)))^d+1)^J*B)*2^(K d) := Nat.mul_le_mul_right _ hp
      _ ≤ (2^(K d-5)*B)*2^(K d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ trace)
      _ = 2^(2*K d-5)*B := by rw [show 2*K d-5=(K d-5)+K d by omega,Nat.pow_add]; ac_rfl
      _ ≤ T := Nat.mul_div_le _ _
  have err := scheduled_stage_errors sch d16 hn (Nat.pow_pos ab) initial
  dsimp only at err
  rw [start] at err
  obtain ⟨xs,len,sep⟩ := exists_packing hn (2*h) (K d) capacity
  have bound := fill_weight_separated_ratio a b 7 8 hn hh (scheduledStages sch g) xs _ _
    (Nat.pow_pos ab) err.1 (fun x _ i=>err.2 x i) empty sep
  rw [len] at bound
  refine ⟨absorb (K d) J _ _ (by omega) (by omega) bound,?_⟩
  intro x
  have hit := new_infection_weight a b hn hh (scheduledStages sch g) x _ _ err.1 (err.2 x)
  have inc := Nat.mul_le_mul_right (T/2^(K d/2)) hJ
  change _ ≤ _ + (H+1)*(T/2^(K d/2))
  rw [Nat.succ_mul]
  dsimp only [T] at inc ⊢
  omega

end Bootstrap.Cover.Periodic
