import Bootstrap.LateInfections

/-! Common neighbours of an edge on a discrete torus. -/
namespace Bootstrap.LateInfections

open Witness Backward

private def cycleEdge {n : Nat} (x y : Fin n) : Prop :=
  x.val+1=y.val ∨ y.val+1=x.val ∨ (x.val=0 ∧ y.val+1=n) ∨ (y.val=0 ∧ x.val+1=n)

private theorem cycle_ne {n : Nat} (hn : 3≤n) {x y : Fin n} (h : cycleEdge x y) : x≠y := by
  rintro rfl
  rcases h with h|h|h|h <;> omega

private theorem one_axis {d n : Nat} (hn : 3≤n) (x y : Site d n) :
    torusAdj x y ↔ ∃ i, (∀ j, j≠i → x j=y j) ∧ cycleEdge (x i) (y i) := by
  constructor
  · rintro (⟨i,hs,e|e⟩|⟨i,hs,_,u|v⟩)
    · exact ⟨i,hs,Or.inl e⟩
    · exact ⟨i,hs,Or.inr (Or.inl e)⟩
    · exact ⟨i,hs,Or.inr (Or.inr (Or.inl u))⟩
    · exact ⟨i,hs,Or.inr (Or.inr (Or.inr v))⟩
  · rintro ⟨i,hs,hi⟩
    have ne := cycle_ne hn hi
    rcases hi with h|h|h
    · exact Or.inl ⟨i,hs,Or.inl h⟩
    · exact Or.inl ⟨i,hs,Or.inr h⟩
    · exact Or.inr ⟨i,hs,ne,h⟩

private theorem aligned {d n : Nat} (hn : 3≤n) {x y z : Site d n} {i : Fin d}
    (same : ∀ j, j≠i → x j=y j) (edge : cycleEdge (x i) (y i))
    (xz : torusAdj x z) (yz : torusAdj y z) :
    (∀ j, j≠i → x j=z j) ∧ cycleEdge (x i) (z i) ∧ cycleEdge (y i) (z i) := by
  obtain ⟨j,xsame,xMove⟩ := (one_axis hn x z).mp xz
  obtain ⟨k,ysame,yMove⟩ := (one_axis hn y z).mp yz
  have ne := cycle_ne hn edge
  have hxne := cycle_ne hn xMove
  have hyne := cycle_ne hn yMove
  have samej : i=j := by
    apply Classical.byContradiction
    intro hij
    have hik : i=k := by
      apply Classical.byContradiction
      intro h
      exact ne ((xsame i hij).trans (ysame i h).symm)
    exact hxne ((same j (Ne.symm hij)).trans (ysame j (by omega)))
  subst j
  have samek : i=k := by
    apply Classical.byContradiction
    intro hik
    exact hyne ((same k (Ne.symm hik)).symm.trans (xsame k (Ne.symm hik)))
  subst k
  exact ⟨xsame,xMove,yMove⟩

private theorem only_three {n : Nat} (hn : 3≤n) {x y z : Fin n}
    (xy : cycleEdge x y) (xz : cycleEdge x z) (yz : cycleEdge y z) : n=3 := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  rcases xy with h|h|h|h <;> rcases xz with j|j|j|j <;>
    rcases yz with k|k|k|k <;> omega

private theorem third_site {d : Nat} {x y : Site d 3} {i : Fin d}
    (same : ∀ j, j≠i → x j=y j) (edge : cycleEdge (x i) (y i)) :
    ∃ w, torusAdj x w ∧ torusAdj y w ∧ ∀ z, torusAdj x z → torusAdj y z → z=w := by
  have valne : (x i).val≠(y i).val := fun e=>cycle_ne (by decide) edge (Fin.ext e)
  have hxi := (x i).isLt
  have hyi := (y i).isLt
  let v : Fin 3 := ⟨3-(x i).val-(y i).val,by omega⟩
  let w : Site d 3 := fun j=>if j=i then v else x j
  have wx : cycleEdge (x i) v := by
    dsimp [v,cycleEdge]
    omega
  have wy : cycleEdge (y i) v := by
    dsimp [v,cycleEdge]
    omega
  refine ⟨w,(one_axis (by decide) x w).mpr ⟨i,fun j hj=>by simp [w,hj],by simpa [w] using wx⟩,
    (one_axis (by decide) y w).mpr ⟨i,fun j hj=>by simp [w,hj,same j hj],by simpa [w] using wy⟩,?_⟩
  intro z xz yz
  obtain ⟨zs,xmove,ymove⟩ := aligned (by decide) same edge xz yz
  funext j
  by_cases hj : j=i
  · subst j
    have xx : (x i).val≠(z i).val := fun h=>cycle_ne (by decide) xmove (Fin.ext h)
    have yy : (y i).val≠(z i).val := fun h=>cycle_ne (by decide) ymove (Fin.ext h)
    have hz := (z i).isLt
    simp only [w,if_pos rfl]
    apply Fin.ext
    dsimp [v]
    omega
  · simpa [w,hj] using (zs j hj).symm

/-- On a torus of side `n≥3`, adjacent vertices have one common neighbour
for `n=3` and none for `n≥4`. -/
theorem adjacent_common_count {d n : Nat} (hn : 3≤n) {x y : Site d n}
    (xy : torusAdj x y) :
    countOn (torusAdj y) (neighbours x) = if n=3 then 1 else 0 := by
  obtain ⟨i,same,move⟩ := (one_axis hn x y).mp xy
  by_cases h : n=3
  · subst n
    obtain ⟨w,xw,yw,uniq⟩ := third_site same move
    have inc := Concentration.transfer_count x (P:=torusAdj y) (Q:=fun _=>True)
      (ys:=[w]) (neighbours_nodup hn x) (fun z mem yz=>by
        have e := uniq z ((mem_neighbours hn x z).mp mem) yz
        exact ⟨by simp [e],trivial⟩)
    rw [Concentration.count_true] at inc
    have lo := support_le_countOn (x:=x) (N:=neighbours) (P:=torusAdj y) (n:=1)
      ⟨fun _=>w,fun _ _ _=>Subsingleton.elim _ _, fun _=>⟨(mem_neighbours hn x w).mpr xw,yw⟩⟩
    change _≤1 at inc
    change _ = 1
    exact Nat.le_antisymm inc lo
  · rw [if_neg h]
    have inc := Concentration.transfer_count x (P:=torusAdj y) (Q:=fun _=>True)
      (ys:=[]) (neighbours_nodup hn x) (fun z mem yz=>by
        obtain ⟨_,xm,ym⟩ := aligned hn same move ((mem_neighbours hn x z).mp mem) yz
        exact False.elim (h (only_three hn move xm ym)))
    exact Nat.le_zero.mp inc

private def replaceAxis {d n : Nat} (x : Site d n) (i : Fin d) (v : Fin n) : Site d n :=
  fun j=>if j=i then v else x j

private theorem axis_representation {d n : Nat} (x z : Site d n) (i : Fin d)
    (agree : ∀ j, j≠i → x j=z j) : z=replaceAxis x i (z i) := by
  funext j
  by_cases e : j=i <;> simp [replaceAxis,e,agree j]

private theorem overlap_cover {d n : Nat} (hn : 3≤n) {x y : Site d n} (xy : x≠y) :
    ∃ u v, ∀ z, torusAdj x z → torusAdj y z → z=u ∨ z=v := by
  classical
  obtain ⟨i,diff⟩ : ∃ i, x i≠y i := Classical.byContradiction (fun missing=>
    xy (funext (fun i=>Classical.byContradiction (fun h=>missing ⟨i,h⟩))))
  by_cases only : ∀ j, j≠i → x j=y j
  · refine ⟨replaceAxis x i (next (x i)),replaceAxis x i (prev (x i)),?_⟩
    intro z xz yz
    obtain ⟨j,xsame,xmove⟩ := (move_iff_adj hn).mpr xz
    obtain ⟨k,ysame,ymove⟩ := (one_axis hn y z).mp yz
    have eq : i=j := by
      apply Classical.byContradiction
      intro ij
      have ik : i=k := Classical.byContradiction (fun ik=>diff ((xsame i ij).trans (ysame i ik).symm))
      subst k
      have fixed : z=x := by
        funext t
        by_cases tj : t=j
        · subst t
          exact (ysame j (Ne.symm ij)).symm.trans (only j (Ne.symm ij)).symm
        · exact (xsame t tj).symm
      exact torusAdj_irrefl x (fixed ▸ xz)
    subst j
    have rep:=axis_representation x z i xsame
    rcases xmove with plus|minus
    · exact Or.inl (by simpa [plus] using rep)
    · exact Or.inr (by simpa [minus] using rep)
  · refine ⟨replaceAxis x i (y i),replaceAxis y i (x i),?_⟩
    intro z xz yz
    obtain ⟨j,xs,_⟩ := (one_axis hn x z).mp xz
    obtain ⟨k,ys,_⟩ := (one_axis hn y z).mp yz
    by_cases ij : i=j
    · subst j
      have ik : i≠k := fun e=>only (fun t ti=>(xs t ti).trans (ys t (e ▸ ti)).symm)
      exact Or.inl (by simpa [←ys i ik] using axis_representation x z i xs)
    · have ik : i=k := Classical.byContradiction (fun ik=>diff ((xs i ij).trans (ys i ik).symm))
      subst k
      exact Or.inr (by simpa [←xs i ij] using axis_representation y z i ys)

/-- Any two distinct sites have at most two common neighbours, including
on sides 3 and 4. -/
theorem common_count_le_two {d n : Nat} (hn : 3≤n) {x y : Site d n} (xy : x≠y) :
    countOn (torusAdj y) (neighbours x)≤2 := by
  obtain ⟨u,v,cover⟩:=overlap_cover hn xy
  have h:=Concentration.transfer_count x (P:=torusAdj y) (Q:=fun _=>True)
    (ys:=[u,v]) (neighbours_nodup hn x) (fun z hz yz=>by
      have h:=cover z ((mem_neighbours hn x z).mp hz) yz
      exact ⟨by simpa using h,trivial⟩)
  simpa [Concentration.count_true] using h

end Bootstrap.LateInfections
