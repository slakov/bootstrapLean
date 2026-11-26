import Bootstrap.FineLocalGeometry
import Bootstrap.Concentration

/-! Expansion of uninfected torus sites through successive outward spheres
after the weak local estimate in Section 4. -/
namespace Bootstrap.SurvivorSpheres

open Backward Witness Concentration ShortPath

open Classical in
noncomputable def sphere {d n : Nat} (x : Site d n) (r : Nat) :=
  (sites n d).filter (fun z => decide (distance x z = r))

theorem mem_sphere {d n r : Nat} {x z : Site d n} : z ∈ sphere x r ↔ distance x z=r := by
  classical
  simp [sphere,mem_sites]

theorem sphere_nodup {d n : Nat} (x : Site d n) (r : Nat) : (sphere x r).Nodup :=
  List.Pairwise.filter _ (sites_nodup n d)

private def walkEnds {d n : Nat} : Nat → Site d n → List (Site d n)
  | 0, x => [x]
  | r+1, x => (neighbours x).flatMap (walkEnds r)

private theorem walk_mem {d n r : Nat} (hn : 3≤n) {x y : Site d n} (w : TorusWalk x r y) :
    y ∈ walkEnds r x := by
  induction w with
  | nil x => simp [walkEnds]
  | step edge _ ih => exact List.mem_flatMap.mpr ⟨_,(mem_neighbours hn _ _).mpr edge,ih⟩

theorem sphere_size {d n : Nat} (hn : 3≤n) (x : Site d n) (r : Nat) : (sphere x r).length≤(2*d)^r := by
  have ht := transfer_count x (P:=fun _ => True) (Q:=fun _ => True) (ys:=walkEnds r x) (sphere_nodup x r)
    (fun z hz _ => ⟨walk_mem hn ((mem_sphere.mp hz) ▸ shortest_walk hn x z),trivial⟩)
  simp only [Concentration.count_true] at ht
  apply Nat.le_trans ht
  clear ht
  induction r generalizing x with
  | zero => simp [walkEnds]
  | succ r ih =>
    apply Nat.le_trans (length_flatMap_le (neighbours x) _ _ ih)
    rw [neighbours_length,Nat.pow_succ,Nat.mul_comm (2*d)]; exact Nat.le_refl _

open Classical in
noncomputable def survivors {d n : Nat} (A : Site d n → Prop) (x : Site d n) (r t : Nat) :=
  (sphere x r).filter (fun z => decide (¬round torusAdj d A t z))

theorem mem_survivors {d n r t : Nat} {A : Site d n → Prop} {x z : Site d n} :
    z ∈ survivors A x r t ↔ distance x z=r ∧ ¬round torusAdj d A t z := by
  classical
  simp [survivors,mem_sphere]

private theorem partition {V : Type} (P : V→Prop) (xs : List V) :
    countOn P xs + countOn (fun z => ¬P z) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [countOn,h] <;> omega

/-- The exact one-layer incidence inequality before rounding k/4. -/
theorem one_layer {d n : Nat} (hn : 3≤n) (A : Site d n → Prop) (x : Site d n) (r t : Nat) :
    (d-2*r)*(survivors A x r (t+1)).length ≤
      2*(r+1)*(survivors A x (r+1) t).length := by
  let C := survivors A x r (t+1)
  let L := survivors A x (r+1) t
  apply incidence_lower (fun y z => z∈neighbours y) C L
  · intro y hy
    obtain ⟨lev,alive⟩ := mem_survivors.mp hy
    have low : countOn (round torusAdj d A t) (neighbours y)<d := by
      apply Nat.lt_of_not_ge
      exact fun h => alive (Or.inr ((torus_support_iff_count hn _ _).mpr h))
    have healthy := partition (round torusAdj d A t) (neighbours y)
    rw [neighbours_length] at healthy
    let P (z : Site d n) := distance x z=r+1 ∧ ¬round torusAdj d A t z
    have cover := countOn_cover (P:=fun z => ¬round torusAdj d A t z) (Q:=P)
      (R:=fun z => distance x z≠distance x y+1) (fun z h => by
        by_cases hL : distance x z=r+1
        · exact Or.inl ⟨hL,h⟩
        · exact Or.inr (by simpa only [lev] using hL)) (neighbours y)
    have omitted := torus_backward hn x y
    have hrow : d-2*r≤countOn P (neighbours y) := by omega
    apply Nat.le_trans hrow (transfer_count y (neighbours_nodup hn y) ?_)
    intro z hz ok
    exact ⟨mem_survivors.mpr ok,hz⟩
  · intro z hz
    have lev := (mem_survivors.mp hz).1
    have ndup : C.Nodup := List.Pairwise.filter _ (sphere_nodup x r)
    apply Nat.le_trans (transfer_count z (Q:=fun y => distance x y≠distance x z+1)
      (ys:=neighbours z) ndup ?_)
    · simpa only [lev] using torus_backward hn x z
    · intro y hy adj
      have lv := (mem_survivors.mp hy).1
      exact ⟨(mem_neighbours hn _ _).mpr (torusAdj_symm ((mem_neighbours hn _ _).mp adj)),by omega⟩

def factorial : Nat → Nat
  | 0 => 1
  | r+1 => factorial r*(r+1)

/-- A surviving root at time t+u forces at least (d/4)^u/u! distinct
survivors at time t on sphere u. All powers and counts are integral. -/
theorem expansion {d n : Nat} (hn : 3≤n) (A : Site d n → Prop) (x : Site d n) (u t : Nat)
    (small : 4*u≤d) (survives : ¬round torusAdj d A (t+u) x) :
    d^u ≤ 4^u*factorial u*(survivors A x u t).length := by
  induction u generalizing t with
  | zero =>
    have member : x ∈ survivors A x 0 t := mem_survivors.mpr ⟨distance_self x,by simpa using survives⟩
    simpa [factorial] using List.length_pos_of_mem member
  | succ r ih =>
    have ind := ih (t+1) (by omega) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using survives)
    have hstep := one_layer hn A x r t
    have drow := Nat.mul_le_mul_right (survivors A x r (t+1)).length (show d≤2*(d-2*r) by omega)
    have htwo := Nat.mul_le_mul_left 2 hstep
    rw [Nat.mul_assoc] at drow
    have row : d*(survivors A x r (t+1)).length≤4*(r+1)*(survivors A x (r+1) t).length := by
      apply Nat.le_trans drow (Nat.le_trans htwo _); apply Nat.le_of_eq; rw [←Nat.mul_assoc,←Nat.mul_assoc]
    rw [Nat.pow_succ]
    apply Nat.le_trans (Nat.mul_le_mul_right d ind)
    calc
      _ = (4^r*factorial r)*(d*(survivors A x r (t+1)).length) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ row
      _ = _ := by rw [Nat.pow_succ 4 r]; dsimp only [factorial]; ac_rfl

end Bootstrap.SurvivorSpheres
