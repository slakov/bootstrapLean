import Bootstrap.Box
import Bootstrap.LocalIndependence

/-! Ambient diameter of a final healthy torus component and the corresponding
short-path bound for failure to fill. -/
namespace Bootstrap.TorusSurvival

open Backward Box ShortPath Witness Bernoulli

def diameterBound (d n : Nat) := max ((d+1)/2) (n/2)

private theorem count_complement {V : Type} (P : V → Prop) (xs : List V) :
    countOn P xs + countOn (fun y => ¬P y) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases h : P y <;> simp [countOn,h] <;> omega

private theorem coord_le {d n : Nat} (x y : Site d n) (i : Fin d) :
    cycleDistance (x i) (y i) ≤ distance x y := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change _ ≤ cycleDistance (x 0) (y 0) + _; omega
    · have hh := ih (fun i => x i.succ) (fun i => y i.succ) j
      change _ ≤ cycleDistance (x 0) (y 0) + distance (fun i => x i.succ) (fun i => y i.succ)
      exact Nat.le_add_left_of_le hh

private theorem dist_bound {d n : Nat} (x y : Site d n) : distance x y ≤ n*d := by
  induction d with
  | zero => simp [distance]
  | succ d ih =>
    have hh := ih (fun i => x i.succ) (fun i => y i.succ)
    have hv : cycleDistance (x 0) (y 0) ≤ n := by
      unfold cycleDistance
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    rw [Nat.mul_succ]
    change cycleDistance (x 0) (y 0) + distance (fun i => x i.succ) (fun i => y i.succ) ≤ _
    omega

private theorem antipode {n : Nat} (a : Fin n) : ∃ b : Fin n, cycleDistance a b = n/2 := by
  have ha := a.isLt
  by_cases h : a.val+n/2 < n
  · refine ⟨⟨a.val+n/2,h⟩,?_⟩
    unfold cycleDistance; simp only [Nat.min_def]; split <;> omega
  · refine ⟨⟨a.val+n/2-n,by omega⟩,?_⟩
    unfold cycleDistance; simp only [Nat.min_def]; split <;> omega

private theorem reach_healthy {d n : Nat} {A : Site d n → Prop} {x y : Site d n}
    (h : HealthyReach torusAdj d A x y) : ¬closure torusAdj d A y := by
  cases h with | start h => exact h | extend _ _ h => exact h

/-- A final healthy component has diameter at least both the half-dimension
(rounded up) and half the torus side (rounded down). The path is allowed
to stay inside that same component. -/
theorem healthy_distance {d n : Nat} (hn : 3 ≤ n) {A : Site d n → Prop} {x : Site d n}
    (hx : ¬closure torusAdj d A x) :
    ∃ y, HealthyReach torusAdj d A x y ∧ diameterBound d n ≤ distance x y := by
  classical
  let C := HealthyReach torusAdj d A x
  obtain ⟨v,hv,hmax⟩ := Box.exists_max_on (C := C) (distance x) ⟨x,.start hx⟩ (n*d)
    (fun y _ => dist_bound x y)
  have hV : ¬closure torusAdj d A v := reach_healthy hv
  have hi : countOn (closure torusAdj d A) (neighbours v) < d := by
    apply Classical.byContradiction
    intro h
    exact hV (closure_closed torusAdj d A v ((torus_support_iff_count hn _ _).2 (by omega)))
  have hh := count_complement (closure torusAdj d A) (neighbours v)
  rw [neighbours_length] at hh
  have hcover : countOn (fun y => ¬ closure torusAdj d A y) (neighbours v) ≤
      countOn (fun y => distance x y ≠ distance x v + 1) (neighbours v) := by
    let P := fun y => ¬closure torusAdj d A y ∧ y ∈ neighbours v
    have he : countOn (fun y => ¬closure torusAdj d A y) (neighbours v) = countOn P (neighbours v) :=
      countOn_congr _ (fun y hy => ⟨fun h => ⟨h,hy⟩,fun h => h.1⟩)
    rw [he]
    apply countOn_mono
    intro y ⟨h,hy⟩
    have hr : C y := .extend hv ((mem_neighbours hn v y).mp hy) h
    have hle := hmax y hr
    omega
  have hback := torus_backward hn x v
  have hd : (d+1)/2 ≤ distance x v := by omega
  obtain ⟨i,hi'⟩ := healthy_component_projects_onto_cycle (by omega : 2 ≤ n) hx
  obtain ⟨b, hb⟩ := antipode (x i)
  obtain ⟨y,hy,hyi⟩ := hi' b
  have hside := coord_le x y i
  rw [hyi,hb] at hside
  exact ⟨v,hv,Nat.max_le.mpr ⟨hd,Nat.le_trans hside (hmax y hy)⟩⟩

private theorem walk_snoc {V : Type} {nbr : V → List V} {S : V → Prop} {x y z : V}
    (w : Walk nbr S x y) (he : z ∈ nbr y) (hz : S z) : Walk nbr S x z := by
  induction w with
  | stop h => exact .step h he (.stop hz)
  | step h e _ ih => exact .step h e (ih he)

private theorem ball_dist {d n : Nat} (hn : 3 ≤ n) (r : Nat) (x y : Site d n)
    (h : y ∈ ball neighbours r x) : distance x y ≤ r := by
  induction r generalizing x with
  | zero =>
    have he : y = x := by simpa [ball] using h
    simp [he]
  | succ r ih =>
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp h
    have hzy := ih z hy
    rcases List.mem_cons.mp hz with he | he
    · subst z; omega
    · have h₁ := neighbour_distance_one hn he
      have ht := distance_triangle x z y
      omega

theorem failure_has_far_survivors {d n : Nat} (hn : 3 ≤ n) (A : Site d n → Prop)
    (t : Nat) (hfail : ¬Fills torusAdj d A) :
    FarConnection neighbours (fun y => ¬round torusAdj d A t y) (diameterBound d n-1) := by
  classical
  obtain ⟨x,hx⟩ : ∃ x, ¬closure torusAdj d A x := Classical.byContradiction
    (fun h => hfail (fun y => Classical.byContradiction (fun hh => h ⟨y,hh⟩)))
  obtain ⟨y,hy,hd⟩ := healthy_distance hn hx
  refine ⟨x,y,?_,?_⟩
  · clear hd
    induction hy with
    | start hh => exact .stop (fun h => hh ⟨t,h⟩)
    | extend _ he hh ih =>
      exact walk_snoc ih ((mem_neighbours hn _ _).mpr he) (fun h => hh ⟨t,h⟩)
  · intro h
    have hb := ball_dist hn _ _ _ h
    have hpos : 0 < diameterBound d n := by unfold diameterBound; omega
    omega

/-- The `8t`-th power of the torus failure bound, with the one-site survival
probability bounded by the rational number `N/M`. -/
theorem torus_path_bound (a b d n t N M : Nat) (hn : 3 ≤ n) (ht : 0 < t)
    (hab : 0 < a+b) (hM : 0 < M) (branch : ((2*d+1)^(2*t))^4*N ≤ M)
    (site : ∀ x : Site d n, weight a b (sites n d).length
      (fun s => ¬ round torusAdj d (seedsOn (sites n d) s) t x)*M ≤ (a+b)^(sites n d).length*N) :
    (weight a b (sites n d).length (fun s => ¬fillEvent torusAdj s))^(8*t)*M^(diameterBound d n) ≤
      (n^d*(a+b)^(n^d))^(8*t)*N^(diameterBound d n) := by
  have hb := LocalIndependence.survivor_short_path (sites n d) neighbours torusAdj
    mem_sites (fun x y => (mem_neighbours hn x y).symm) (fun _ _ h => torusAdj_symm h) d
    (fun x => Nat.le_of_eq (neighbours_length x)) ht
    (show 0 < diameterBound d n by unfold diameterBound; omega)
    (Nat.pow_pos hab) hM branch site
  have hew := weight_mono (a := a) (b := b) (fun s hf =>
    failure_has_far_survivors hn (seedsOn (sites n d) s) t hf)
  have h := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hew _)) hb
  simpa only [sites_length,show 4*(2*t)=8*t by omega] using h

private theorem succ_le_two_pow (q : Nat) : q+1 ≤ 2^q := by
  induction q with
  | zero => decide
  | succ q ih => rw [Nat.pow_succ]; omega

/-- The cost of the `n^d` possible path starts is controlled uniformly in
the side by the two geometric lower bounds on the path length. -/
theorem volume_cost (d n : Nat) (hd : 0 < d) (_hn : 3 ≤ n) :
    n^d * 2^d ≤ (2*d+1)^(5*diameterBound d n) := by
  have hnle : n ≤ d*2^(n/d) := Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ n hd))
    (Nat.mul_le_mul_left d (succ_le_two_pow _))
  have hpow := Nat.pow_le_pow_left hnle d
  rw [Nat.mul_pow,← Nat.pow_mul] at hpow
  have he := Nat.div_mul_le_self n d
  have hpow' := Nat.le_trans hpow (Nat.mul_le_mul_left (d^d)
    (Nat.pow_le_pow_right (by decide : 0 < 2) he))
  let B := 2*d+1
  have hA : (2*d)^d ≤ B^d := Nat.pow_le_pow_left (by dsimp [B]; omega) _
  have hB : 2^n ≤ B^n := Nat.pow_le_pow_left (by dsimp [B]; omega) _
  have hrad : d+n ≤ 5*diameterBound d n := by
    unfold diameterBound
    have h₁ := Nat.le_max_left ((d+1)/2) (n/2)
    have h₂ := Nat.le_max_right ((d+1)/2) (n/2)
    omega
  calc
    n^d * 2^d ≤ (d^d*2^n)*2^d := Nat.mul_le_mul_right _ hpow'
    _ = (2*d)^d*2^n := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ B^d*B^n := Nat.mul_le_mul hA hB
    _ = B^(d+n) := (Nat.pow_add _ _ _).symm
    _ ≤ B^(5*diameterBound d n) := Nat.pow_le_pow_right (by dsimp [B]; omega) hrad

/-- If every site survives `t` rounds with probability at most `1/M`
and `M ≥ (2d+1)^(40t)`, the probability of torus failure is at most
`2^(-d)`, uniformly in `n ≥ 3`. -/
theorem uniform_failure (a b d n t M : Nat) (hd : 0 < d) (hn : 3 ≤ n) (ht : 0 < t)
    (hab : 0 < a+b) (rare : (2*d+1)^(40*t) ≤ M)
    (site : ∀ x : Site d n, weight a b (sites n d).length
      (fun s => ¬round torusAdj d (seedsOn (sites n d) s) t x)*M ≤ (a+b)^(sites n d).length) :
    weight a b (sites n d).length (fun s => ¬fillEvent torusAdj s)*2^d ≤ (a+b)^(n^d) := by
  let W := weight a b (sites n d).length (fun s => ¬fillEvent torusAdj s)
  let T := (a+b)^(n^d)
  let R := diameterBound d n
  let e := 8*t
  have ep : 0 < e := by dsimp [e]; omega
  have hbase : 0 < 2*d+1 := by omega
  have hm := Nat.lt_of_lt_of_le (Nat.pow_pos hbase) rare
  have branch : ((2*d+1)^(2*t))^4*1 ≤ M := by
    rw [Nat.mul_one,← Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_right hbase (by omega)) rare
  have hb : W^e*M^R ≤ (n^d*T)^e := by
    simpa only [Nat.one_pow,Nat.mul_one] using torus_path_bound a b d n t 1 M hn ht hab hm branch
      (fun x => by simpa only [Nat.mul_one] using site x)
  have cost : (n^d*2^d)^e ≤ M^R := by
    apply Nat.le_trans (Nat.pow_le_pow_left (volume_cost d n hd hn) e)
    have heq : (5*R)*e = (40*t)*R := by dsimp [e]; rw [show 40=5*8 by decide]; ac_rfl
    change ((2*d+1)^(5*R))^e ≤ M^R
    rw [← Nat.pow_mul,heq,Nat.pow_mul]
    exact Nat.pow_le_pow_left rare _
  have h := Nat.le_trans (Nat.mul_le_mul_left (W^e) cost) hb
  change W*2^d ≤ T
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ep)).mp
  apply Nat.le_of_mul_le_mul_right (c := (n^d)^e) _ (Nat.pow_pos (Nat.pow_pos (by omega)))
  calc
    (W*2^d)^e*(n^d)^e = W^e*((n^d*2^d)^e) := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ (n^d*T)^e := h
    _ = T^e*(n^d)^e := by rw [Nat.mul_pow,Nat.mul_comm]

end Bootstrap.TorusSurvival

