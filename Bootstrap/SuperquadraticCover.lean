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

end Bootstrap.Cover.Periodic
