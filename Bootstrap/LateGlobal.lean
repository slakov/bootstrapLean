import Bootstrap.ManyCentres
import Bootstrap.DensityTheorem

/-! Connecting the local exceptional events in Proposition 2.5 to the
actual tower schedule in the fixed-height-deficit regime. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward Multiscale Cover.Periodic

theorem uncovered_stages {d n h g J : Nat} (hn : 3≤n) (hh : 0<h) (a b R : Nat)
    (S : RandomStages d n h g J) (x : Site d n) (E : Nat)
    (term : weight a b _ (fun s=>(S s).Terminal)≤E)
    (hit : ∀ y i, weight a b _ (fun s=>WindowHit (h+1) y ((S s).layer i))≤E) :
    weight a b _ (fun s=>Uncovered x (seedSet s) (h*g) R (h-1)) ≤
      (1+(2*d+1)^R*J)*E := by
  let F (s : Inputs d n) := ∃ z∈endpoints x R,(S s).AnyHit z
  have cover : weight a b _ (fun s=>Uncovered x (seedSet s) (h*g) R (h-1)) ≤
      weight a b _ (fun s=>(S s).Terminal ∨ F s) := weight_mono (fun s bad=>
    (stages_uncovered hn hh (S s) x bad).imp_right (fun ⟨y,hy,hh⟩=>⟨y,ball_subset hn hy,hh⟩))
  have hg:=ShortPath.weighted_union (fun y (s:Inputs d n)=>(S s).AnyHit y) (endpoints x R) 1 (J*E)
    (fun y _=>by simpa using window_weight a b S y E (hit y))
  simp only [Nat.mul_one,endpoints_length] at hg
  have un:=weight_union_le a b _ (fun s=>(S s).Terminal) F
  calc
    _ ≤ _ := Nat.le_trans cover un
    _ ≤ E + (2*d+1)^R * (J*E) := Nat.add_le_add term hg
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

/-- Uncovered weight is smaller than every fixed exponential in the dimension
under the rational height-deficit hypothesis. The tolerance may be chosen
arbitrarily small before invoking this theorem. -/
theorem uncovered_arbitrary_exponential (a b f R Z : Nat) (hb : 0<b) (hf : 0<f) :
    ∃ D, ∀ d n, D≤d → 3≤n → HeightDeficit a b 1 f d n → ∀ x : Site d n,
      2^(Z*d)*weight a b _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 1) ≤
        (a+b)^(sites n d).length := by
  obtain ⟨c,_,d₀,hc,_,localBd⟩:=Concentration.linear_deficit a b 1 f hb (by decide) hf
  let A:=2*c
  have posA : 0<A := by dsimp only [A]; omega
  obtain ⟨D,schs⟩:=tower_schedule A 0 2 posA
  obtain ⟨B,ball⟩:=ScaleGrowth.eventual_ball_budget R
  refine ⟨D+d₀+B+(3^(2+1)+1)*A+(Z+3)*2*A+1,?_⟩
  intro d n hd hn deficit x
  let H:=height n
  let g:=d/(8*f)
  let K:=d^3/A
  let W:=(a+b)^(sites n d).length
  have HH : H≤d := by
    have le:=Nat.le_of_mul_le_mul_left (c:=f)
      (show f*(a*(2*d)+b*height n) ≤ f*((a+b)*d) by unfold HeightDeficit at deficit; omega) hf
    rw [Nat.add_mul,show a*(2*d)=2*(a*d) by ac_rfl] at le
    exact Nat.le_of_mul_le_mul_left (c:=b) (by dsimp [H]; omega) hb
  have start : 2*K≤d^3/c := by
    have q:=Nat.mul_div_le (d^3/c) 2
    rw [Nat.div_div_eq_div_mul] at q
    simpa only [K,A,Nat.mul_comm c 2] using q
  have side : n≤iterTower H (d^0) := by simpa only [Nat.pow_zero,H,tower] using le_tower_height n
  obtain ⟨J,hJ,S,zero,hd16⟩:=schs d (by omega) n H K side (Nat.le_refl _)
  have profile (y : Site d n) (p : Profile d n J) (hp : ProfileProper p) :=
    (localBd d n H (by omega) hn deficit y (ProfileInside p)
      (fun z hz=>Nat.le_trans (profile_support hn p hp z hz) hJ)).1
  have errs:=scheduled_stage_errors (g:=g) (a:=a) (b:=b) S hd16 hn (Nat.pow_pos (by omega))
    (initial_mark_cost hn (by rw [zero]; exact trace_budget posA (by omega) (by omega) (Nat.le_refl _))
      (fun y p hp=>by
        rw [zero]
        have h:=profile y p hp
        simp only [Nat.one_mul] at h
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) start))
          (by simpa only [g,Nat.mul_comm] using h)))
  dsimp only at errs
  rw [zero] at errs
  have u:=uncovered_stages hn (by decide : 0<2) a b R (scheduledStages S g) x (W/2^(K/2)) errs.1 errs.2
  have poly : 1+(2*d+1)^R*J≤2^(3*d) := by
    have s:=Nat.le_trans (ball d (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 2))
    have j:=Nat.le_trans (Nat.le_trans hJ HH) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h:=Nat.mul_le_mul s j
    rw [←Nat.pow_add] at h
    have gt:=Nat.pow_lt_pow_right (by decide : 1<2) (show d+d<3*d by omega)
    omega
  have scalar : (Z+3)*d≤K/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le posA).mpr
    calc
      _ = ((Z+3)*2*A)*d := by ac_rfl
      _ ≤ d*d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d*d*d := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by grind only
  have den : 2^(Z*d)*(1+(2*d+1)^R*J)≤2^(K/2) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ poly)
    rw [←Nat.pow_add,←Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) scalar
  calc
    _ ≤ 2^(Z*d)*((1+(2*d+1)^R*J)*(W/2^(K/2))) := Nat.mul_le_mul_left _ u
    _ = (2^(Z*d)*(1+(2*d+1)^R*J))*(W/2^(K/2)) := (Nat.mul_assoc ..).symm
    _ ≤ 2^(K/2)*(W/2^(K/2)) := Nat.mul_le_mul_right _ den
    _ ≤ W := Nat.mul_div_le _ _

end Bootstrap.LateInfections
