import Bootstrap.LateError
import Bootstrap.BlockGrowth

/-! Box geometry and deterministic part of the boundary estimate in Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward

noncomputable abbrev boxList {d n : Nat} (x : Site d n) := gridNeighbours boxAdj x

theorem boxList_nodup {d n : Nat} (x : Site d n) : (boxList x).Nodup :=
  List.Nodup.sublist List.filter_sublist (sites_nodup n d)

theorem box_support {d n r : Nat} (P : Site d n → Prop) (x : Site d n) :
    HasSupport boxAdj P r x ↔ r≤countOn P (boxList x) := by
  have eq : (fun u v : Site d n=>v∈boxList u)=boxAdj := funext (fun _=>funext (fun _=>propext mem_gridNeighbours))
  rw [←hasSupport_iff_countOn (boxList_nodup x),eq]

theorem box_degree_upper {d n : Nat} (x : Site d n) : (boxList x).length≤2*d := by
  have t:=Concentration.transfer_count x (P:=fun _=>True) (Q:=fun _=>True)
    (ys:=boxNeighbours x) (boxList_nodup x) (fun z hz _=>⟨(mem_boxNeighbours x z).mpr (mem_gridNeighbours.mp hz),trivial⟩)
  rw [Concentration.count_true,Concentration.count_true] at t
  exact Nat.le_trans t (BlockGrowth.box_degree x)

private def inStep {n : Nat} (hn : 2≤n) (x : Fin n) : Fin n :=
  if h : x.val=0 then ⟨1,by omega⟩ else ⟨x.val-1,by have h':=x.isLt; omega⟩

private theorem inStep_edge {n : Nat} (hn : 2≤n) (x : Fin n) :
    x.val+1=(inStep hn x).val ∨ (inStep hn x).val+1=x.val := by
  unfold inStep
  split <;> simp_all <;> omega

theorem box_degree_lower {d n : Nat} (hn : 2≤n) (x : Site d n) : d≤(boxList x).length := by
  let f (i : Fin d) (j : Fin d) := if j=i then inStep hn (x j) else x j
  have e (i : Fin d) : boxAdj x (f i) :=
    ⟨i,fun j hj=>by simp [f,hj],by simpa [f] using inStep_edge hn (x i)⟩
  have actual : HasSupport boxAdj (fun _=>True) d x := by
    refine ⟨f,?_,fun i=>⟨e i,trivial⟩⟩
    intro i j same
    by_cases ij : i=j
    · exact ij
    · have val:=congrFun same i
      simp only [f,if_pos rfl,ij,if_false] at val
      have impossible:=inStep_edge hn (x i)
      rw [val] at impossible
      omega
  simpa only [Concentration.count_true] using (box_support _ x).mp actual

private theorem binary_degree {d : Nat} (x : Site d 2) : (boxList x).length=d := by
  have size (m : Nat) (v : Site m 2) : (boxNeighbours v).length=m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (((intervalSteps (v 0)).map _) ++ (boxNeighbours (fun i=>v i.succ)).map _).length=_
      have h : (intervalSteps (v 0)).length=1 := by
        have hv:=(v 0).isLt
        by_cases z : (v 0).val=0
        · simp [intervalSteps,z]
        · simp [intervalSteps,z,show ¬(v 0).val+1<2 by omega]
      rw [List.length_append,List.length_map,List.length_map,ih,h,Nat.add_comm]
  have t:=Concentration.transfer_count x (P:=fun _=>True) (Q:=fun _=>True)
    (ys:=boxNeighbours x) (boxList_nodup x) (fun z hz _=>⟨(mem_boxNeighbours x z).mpr (mem_gridNeighbours.mp hz),trivial⟩)
  rw [Concentration.count_true,Concentration.count_true,size] at t
  exact Nat.le_antisymm t (box_degree_lower (by decide) x)

def BoxAfterOne {d n : Nat} (A : Site d n→Prop) (x : Site d n) :=
  closure boxAdj d A x ∧ ¬round boxAdj d A 1 x

private theorem box_parents {d n : Nat} {A : Site d n→Prop} {x : Site d n}
    (new : closure boxAdj d A x) (hx : ¬A x) : ∃ t, HasSupport boxAdj (round boxAdj d A t) d x := by
  obtain ⟨t,h⟩:=new
  induction t with
  | zero => exact False.elim (hx h)
  | succ t ih => rcases h with prev|step; exact ih prev; exact ⟨t,step⟩

private theorem late_neighbour {d n : Nat} {A : Site d n→Prop} {x : Site d n}
    (late : BoxAfterOne A x) : ∃ y, boxAdj x y ∧ closure boxAdj d A y ∧ ¬A y := by
  classical
  obtain ⟨t,f,inj,all⟩:=box_parents late.1 (fun h=>late.2 (Or.inl h))
  apply Classical.byContradiction
  intro missing
  apply late.2
  exact Or.inr ⟨f,inj,fun i=>⟨(all i).1,Classical.byContradiction (fun h=>missing ⟨f i,(all i).1,⟨t,(all i).2⟩,h⟩)⟩⟩

/-- On the binary box each vertex requires every neighbour. A healthy
adjacent pair stays healthy forever, so new infections end after one round. -/
theorem binary_no_late {d : Nat} (A : Site d 2→Prop) (x : Site d 2) : ¬BoxAfterOne A x := by
  intro late
  obtain ⟨y,edge,_,hy⟩:=late_neighbour late
  have hx : ¬A x:=fun h=>late.2 (Or.inl h)
  have blocked (u v : Site d 2) (e : boxAdj u v) (P : Site d 2→Prop) (miss : ¬P v) :
      ¬HasSupport boxAdj P d u := by
    have gain:=gain_of_extra P v (boxList u) (mem_gridNeighbours.mpr e) miss
    have full:=countOn_mono (P:=fun z=>P z ∨ z=v) (Q:=fun _=>True) (fun _ _=>trivial) (boxList u)
    rw [Concentration.count_true,binary_degree] at full
    intro h
    have hd:=(box_support P u).mp h
    omega
  have never (t : Nat) : ¬round boxAdj d A t x ∧ ¬round boxAdj d A t y := by
    induction t with
    | zero => exact ⟨hx,hy⟩
    | succ t ih => exact ⟨fun h=>h.elim ih.1 (blocked x y edge _ ih.2),
      fun h=>h.elim ih.2 (blocked y x (boxAdj_symm edge) _ ih.1)⟩
  obtain ⟨t,infected⟩:=late.1
  exact (never t).1 infected

/-- Adjacent box sites have disjoint open neighbourhoods, also at the
boundary. Embedding into a larger torus preserves the edges, and the
larger torus has zero common neighbours for an edge. -/
theorem box_neighbours_disjoint {d n : Nat} {x y z : Site d n} (xy : boxAdj x y)
    (xz : boxAdj x z) (yz : boxAdj y z) : False := by
  let f:=embedSide (show n≤n+4 by omega) (d:=d)
  have map {u v : Site d n} (ed : boxAdj u v) : torusAdj (f u) (f v) :=
    Or.inl (embedSide_boxAdj (by omega) ed)
  have e:=adjacent_common_count (by omega : 3≤n+4) (map xy)
  rw [if_neg (by omega : n+4≠3)] at e
  have one:=support_le_countOn (x:=f x) (N:=neighbours) (P:=torusAdj (f y)) (n:=1)
    ⟨fun _=>f z,fun _ _ _=>Subsingleton.elim _ _,fun _=>⟨(mem_neighbours (by omega) _ _).mpr (map xz),map yz⟩⟩
  omega

/-- On a torus component with at most `M` sites, a late infection in the
embedded box needs two adjacent vertices with at least `d-M` seed
neighbours in the actual box. -/
theorem box_late_pair {d n M : Nat} {A : Site d n→Prop} {x : Site d n}
    (late : BoxAfterOne A x) (xs : List (Site d n)) (cap : xs.length≤M)
    (inside : ∀ y, Joined A x y → y∈xs) :
    ∃ y, boxAdj x y ∧ d-M≤countOn A (boxList x) ∧ d-M≤countOn A (boxList y) := by
  obtain ⟨y,xy,yc,hy⟩:=late_neighbour late
  have hx : ¬A x:=fun h=>late.2 (Or.inl h)
  have xj : Joined A x x:=.root ⟨box_to_torus (fun _ h=>h) x late.1,hx⟩
  have yj : Joined A x y:=.step xj (Or.inl xy) ⟨box_to_torus (fun _ h=>h) y yc,hy⟩
  have near (z : Site d n) (path : Joined A x z) (zc : closure boxAdj d A z) (hz : ¬A z) :
      d-M≤countOn A (boxList z) := by
    obtain ⟨t,sup⟩:=box_parents zc hz
    have req:=(box_support _ z).mp sup
    let previous:=round boxAdj d A t
    let extra:=fun v=>previous v ∧ ¬A v
    have cov:=countOn_cover (P:=previous) (Q:=A) (R:=extra)
      (fun v hv=>by by_cases a : A v; exact Or.inl a; exact Or.inr ⟨hv,a⟩) (boxList z)
    have count:=Concentration.transfer_count z (P:=extra) (Q:=fun _=>True) (ys:=xs)
      (boxList_nodup z) (fun v h q=>⟨inside v (.step path (Or.inl (mem_gridNeighbours.mp h))
        ⟨box_to_torus (fun _ h=>h) v ⟨t,q.1⟩,q.2⟩),trivial⟩)
    rw [Concentration.count_true] at count
    change d≤countOn previous (boxList z) at req
    omega
  exact ⟨y,xy,near x xj late.1 hx,near y yj yc hy⟩

end Bootstrap.LateInfections
