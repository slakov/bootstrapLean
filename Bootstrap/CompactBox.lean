import Bootstrap.CompactMany
import Bootstrap.BoxLateTheorem

/-! Uniform exponential estimates at ordinary box boundaries for compact ranges of densities. -/
namespace Bootstrap.LateInfections
open Bernoulli Multiscale Witness Backward LocalIndependence

private theorem shifted_box_compact {H d n M a b : Nat} (hn : 2≤n) (law : CompactLaw H a b)
    (x : Site d n) :
    weight a b _ (boxTest x (d-M))≤2*(H*(d+1))^M*firstRoundWeight boxAdj d x a b := by
  let k:=(boxList x).length
  let W:=(sites n d).length
  let s:=a+b
  let C:=H*(d+1)
  have ha:=law.pos
  have hb:=law.subcritical
  have h:=box_shifted_tail a b k d M (box_degree_lower hn x)
  have bound : a+b*d≤a*C := by
    have low:=law.low
    have m:=Nat.mul_le_mul_right d (show b≤H*a by omega)
    have id : a*C=H*a*d+H*a := by dsimp only [C]; grind only
    omega
  have tail : binomialTailWeight a b k (d-M)≤C^M*binomialTailWeight a b k d := by
    apply (Nat.mul_le_mul_left_iff (Nat.pow_pos ha (n:=M))).mp
    calc
      _ ≤ _ := h
      _ ≤ (a*C)^M*binomialTailWeight a b k d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound M)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have card : k+1≤W:=box_sample_size x
  have fac : s^(W-k)=s*s^(W-(k+1)) := by
    rw [show W-k=(W-(k+1))+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [box_test_marginal,box_firstRoundWeight,←sites_length n d]
  change binomialTailWeight a b k (d-M)*s^(W-k)≤2*C^M*(b*binomialTailWeight a b k d*s^(W-(k+1)))
  rw [fac]
  calc
    _ ≤ (C^M*binomialTailWeight a b k d)*((2*b)*s^(W-(k+1))) :=
      Nat.mul_le_mul tail (Nat.mul_le_mul_right _ (by dsimp [s]; omega))
    _ = _ := by ac_rfl

private theorem box_test_compact {H d n M a b : Nat} (hn : 3≤n) (law : CompactLaw H a b)
    (y : Site d n) :
    weight a b _ (boxTest y (d-M))*((a+b)^2)^d ≤
      (a+b)^(sites n d).length*((4*a*b)^d*H^M) := by
  have p:=Nat.le_of_lt law.subcritical
  let W:=(sites n d).length
  have incl (s : Inputs d n) : countOn (seedSet s) (boxList y)≤countOn (seedSet s) (neighbours y) :=
    Concentration.transfer_count y (boxList_nodup y)
      (fun z h hz=>⟨(mem_neighbours hn y z).mpr (Or.inl (mem_gridNeighbours.mp h)),hz⟩)
  have h:=weight_mono (a:=a) (b:=b) (E:=boxTest y (d-M))
    (F:=fun s=>d-M≤countOn (seedSet s) (neighbours y))
    (fun s ht=>Nat.le_trans ht (incl s))
  rw [show (fun s=>d-M≤countOn (seedSet s) (neighbours y))=(fun s=>d-M≤countOn (seedsOn (sites n d) s) (neighbours y)) from rfl,
    full_marginal hn] at h
  have t:=Nat.le_trans (binomial_tail_le a b (2*d) (d-M) p) (relaxed_mass law d M)
  have card : 2*d≤W := by
    have all:=Concentration.transfer_count y (P:=fun _=>True) (Q:=fun _=>True)
      (ys:=sites n d) (neighbours_nodup hn y) (fun z _ _=>⟨mem_sites z,trivial⟩)
    simpa only [Concentration.count_true,neighbours_length] using all
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  change (binomialTailWeight a b (2*d) (d-M)*(a+b)^(W-2*d))*((a+b)^2)^d≤_
  rw [Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_add,Nat.sub_add_cancel card,Nat.mul_comm (binomialTailWeight ..)]
  exact Nat.mul_le_mul_left _ t

theorem box_pair_compact {H d n M a b : Nat} (hn : 3≤n) (law : CompactLaw H a b)
    {x y : Site d n} (edge : boxAdj x y) :
    weight a b _ (fun s=>boxTest x (d-M) s ∧ boxTest y (d-M) s)*((a+b)^2)^d ≤
      (2*(H*(d+1))^M*firstRoundWeight boxAdj d x a b)*((4*a*b)^d*H^M) := by
  let W:=(a+b)^(sites n d).length
  let X:=weight a b _ (boxTest x (d-M))
  let Y:=weight a b _ (boxTest y (d-M))
  let I:=weight a b _ (fun s=>boxTest x (d-M) s ∧ boxTest y (d-M) s)
  have dep : I*W=X*Y := disjoint_factor (box_test_depends x _) (box_test_depends y _)
    (fun _ hx hy=>box_neighbours_disjoint edge hx hy)
  have first:=shifted_box_compact (by omega) law x (M:=M)
  have second:=box_test_compact (M:=M) hn law y
  have ha:=law.pos
  have wp : 0<W := Nat.pow_pos (by omega)
  apply (Nat.mul_le_mul_right_iff wp).mp
  change (I*((a+b)^2)^d)*W≤_
  calc
    _ = (I*W)*((a+b)^2)^d := by ac_rfl
    _ = X*(Y*((a+b)^2)^d) := by rw [dep,Nat.mul_assoc]
    _ ≤ (2*(H*(d+1))^M*firstRoundWeight boxAdj d x a b)*(W*((4*a*b)^d*H^M)) := Nat.mul_le_mul first second
    _ = _ := by ac_rfl

private theorem box_floor_compact {H d n a b : Nat} (hn : 2≤n) (law : CompactLaw H a b) (x : Site d n) :
    (a+b)^(sites n d).length ≤ (2*H^d)*firstRoundWeight boxAdj d x a b := by
  let F:=firstRoundWeight boxAdj d x a b
  have ha:=law.pos
  have hb:=law.subcritical
  apply (Nat.mul_le_mul_left_iff (Nat.mul_pos (show 0<b by omega) (Nat.pow_pos ha (n:=d)))).mp
  calc
    _ ≤ _ := box_first_round_floor hn a b x
    _ ≤ ((H*a)^d*(2*b))*F := by
      rw [Nat.pow_succ]; exact Nat.mul_le_mul_right F (Nat.mul_le_mul (Nat.pow_le_pow_left law.low _) (by omega))
    _ = _ := by dsimp only [F]; rw [Nat.mul_pow]; ac_rfl

/-- Any uniform component bound yields the exponential post-first-round estimate
on a box, with constants common to all laws in the fixed compact interval. -/
theorem compact_box_from_component (H : Nat) (hH : 0<H) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (T : Nat→Nat→Nat→Prop)
    (component : ∀ Z, ∃ M D, 2≤M ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d →
      ∀ x : Site d (n d),
        2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length) :
    ∃ c D, 0<c ∧ ∀ a b, CompactLaw H a b → ∀ d, D≤d → T a b d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b := by
  let Z:=2*(H+2)
  obtain ⟨M,S,_,rare⟩:=component Z
  obtain ⟨c,cp,boost⟩:=compact_boost H 2 hH (by decide)
  let C:=8*H^M*H^M
  obtain ⟨D,budget⟩:=boost C (M+1)
  refine ⟨c,S+D+1,cp,?_⟩
  intro a b law d hd ready x
  let P:=4*a*b
  let Q:=(a+b)^2
  have ha:=law.pos
  let W:=(a+b)^(sites (n d) d).length
  let F:=firstRoundWeight boxAdj d x a b
  let B:=weight a b _ (fun u=>Exceeds (seedSet u) x M)
  let E:=fun (y : Site d (n d)) (u : Inputs d (n d))=>boxTest x (d-M) u ∧ boxTest y (d-M) u
  let U:=weight a b _ (fun u=>∃ y∈boxList x,E y u)
  let scale:=2^(d/c)
  have exc : (2*scale)*B≤F := by
    have rareB : 2^(Z*d)*B≤W := rare a b law d (by omega) ready x
    have low:=box_floor_compact (by have:=side d; omega) law x
    have sc : (2*scale)*(2*H^d)≤2^(Z*d) := by
      have cap:=Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=H))) d
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap))
      dsimp only [scale,Z]
      rw [show 2*(2^(d/c))*(2*(2^H)^d)=2^(2+d/c+H*d) by
        rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,show (2:Nat)^2=2*2 by decide]; ac_rfl]
      apply Nat.pow_le_pow_right (by decide)
      have dd:=Nat.div_le_self d c
      have id : 2*(H+2)*d=2*(H*d)+4*d := by grind only
      omega
    have hp : 0<2*H^d:=Nat.mul_pos (by decide) (Nat.pow_pos hH)
    apply (Nat.mul_le_mul_left_iff hp).mp
    calc
      _ = ((2*scale)*(2*H^d))*B := by ac_rfl
      _ ≤ 2^(Z*d)*B := Nat.mul_le_mul_right _ sc
      _ ≤ W := rareB
      _ ≤ _ := low
  have uni:=ShortPath.weighted_union E (boxList x) (Q^d) ((2*(H*(d+1))^M*F)*(P^d*H^M))
    (fun y hy=>box_pair_compact (side d) law (mem_gridNeighbours.mp hy))
  change U*Q^d≤(boxList x).length*((2*(H*(d+1))^M*F)*(P^d*H^M)) at uni
  have poly:=budget d (d/c) (by omega) (Nat.mul_div_le _ _) a b law
  have scaleUnion : (2*scale)*U≤F := by
    have cost : (2*scale)*(boxList x).length*2*(H*(d+1))^M*H^M*P^d≤Q^d := by
      apply Nat.le_trans _ poly
      change _ ≤ C*(d+1)^(M+1)*scale*P^d
      have size : (boxList x).length≤2*(d+1) := Nat.le_trans (box_degree_upper x) (by omega)
      calc
        _ = (boxList x).length*((2*scale)*2*(H*(d+1))^M*H^M*P^d) := by ac_rfl
        _ ≤ (2*(d+1))*((2*scale)*2*(H*(d+1))^M*H^M*P^d) := Nat.mul_le_mul_right _ size
        _ = _ := by dsimp only [C]; rw [Nat.mul_pow,Nat.pow_succ]; change _ = (2*2*2*H^M*H^M)*_*_*_; ac_rfl
    have qpos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (by omega))
    apply (Nat.mul_le_mul_right_iff qpos).mp
    calc
      _ = (2*scale)*(U*Q^d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ uni
      _ = ((2*scale)*(boxList x).length*2*(H*(d+1))^M*H^M*P^d)*F := by ac_rfl
      _ ≤ Q^d*F := Nat.mul_le_mul_right _ cost
      _ = _ := Nat.mul_comm _ _
  have inclusion : boxLateWeight a b x ≤ B+U := by
    apply Nat.le_trans _ (weight_union_le ..)
    apply weight_mono
    intro u late
    by_cases big : Exceeds (seedSet u) x M
    · exact Or.inl big
    · obtain ⟨xs,cap,all⟩:=Classical.byContradiction (fun h=>big h)
      obtain ⟨y,xy,hit₁,hit₂⟩:=box_late_pair late xs cap all
      exact Or.inr ⟨y,mem_gridNeighbours.mpr xy,hit₁,hit₂⟩
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  change 2*(scale*boxLateWeight a b x) ≤ 2*F
  calc
    _ = (2*scale)*boxLateWeight a b x := by ac_rfl
    _ ≤ (2*scale)*(B+U) := Nat.mul_le_mul_left _ inclusion
    _ = _ := Nat.mul_add _ _ _
    _ ≤ F+F := Nat.add_le_add exc scaleUnion
    _ = _ := (Nat.two_mul _).symm

end Bootstrap.LateInfections
