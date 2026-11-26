import Bootstrap.CanonicalLines
import Bootstrap.FirstRound

/-! All coordinate directions of the corner edge-lines of a box.
In dimension `d+1` a line consists of its free axis and `d` binary boundary choices. -/
namespace Bootstrap.CornerEdges

open Bootstrap.Bernoulli
abbrev Line (d : Nat) := Fin (d+1) × Site d 2

def lines (d : Nat) : List (Line d) :=
  (List.ofFn (fun i : Fin (d+1) => i)).flatMap (fun i => (sites 2 d).map (fun c => (i,c)))

theorem mem_lines {d : Nat} (e : Line d) : e ∈ lines d :=
  List.mem_flatMap.mpr ⟨e.1,List.mem_ofFn.mpr ⟨e.1,rfl⟩,List.mem_map.mpr ⟨e.2,mem_sites _,rfl⟩⟩

theorem lines_length (d : Nat) : (lines d).length = (d+1)*2^d := by
  simp [lines,List.length_flatMap,sites_length,List.map_const',List.sum_replicate_nat,Nat.succ_mul,Nat.add_comm]

theorem lines_nodup (d : Nat) : (lines d).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (sites_nodup 2 d).imp fun h => fun e => h (congrArg Prod.snd e)
  · have uniq : (List.ofFn (fun i : Fin (d+1) => i)).Nodup := by
      rw [List.Nodup, List.pairwise_iff_getElem]
      intro a b ha hb hab eq
      exact Nat.ne_of_lt hab (by simpa only [List.getElem_ofFn] using congrArg Fin.val eq)
    apply uniq.imp
    rintro i j h x hx y hy e
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    exact h (congrArg Prod.fst e)

private def swap {k : Nat} (i j x : Fin k) := if x=i then j else if x=j then i else x

private theorem swap_self_inv {k : Nat} (i j x : Fin k) : swap i j (swap i j x)=x := by
  by_cases a : x=i <;> by_cases b : x=j <;> by_cases c : i=j <;> simp_all [swap]

private def other {d : Nat} (i : Fin (d+1)) (j : Fin d) := swap i (Fin.last d) j.castSucc

private theorem cast_ne (d : Nat) (j : Fin d) : j.castSucc ≠ Fin.last d := fun e =>
  Nat.ne_of_lt j.isLt (congrArg Fin.val e)

private theorem swap_last {d : Nat} (i : Fin (d+1)) : swap i (Fin.last d) (Fin.last d)=i := by
  by_cases h : Fin.last d=i <;> simp [swap,h]

private theorem other_ne {d : Nat} (i : Fin (d+1)) (j : Fin d) : other i j ≠ i := by
  intro h
  have hh := congrArg (swap i (Fin.last d)) h
  rw [other,swap_self_inv] at hh
  exact cast_ne _ _ (by simpa [swap] using hh)

private theorem coord_cases {d : Nat} (i j : Fin (d+1)) : j=i ∨ ∃ a, j=other i a := by
  have h : ∀ x : Fin (d+1), swap i (Fin.last d) x=i ∨ ∃ a, swap i (Fin.last d) x=other i a :=
    Fin.lastCases (Or.inl (swap_last i)) (fun a => Or.inr ⟨a,rfl⟩)
  simpa only [swap_self_inv] using h (swap i (Fin.last d) j)

def bound {n : Nat} (hn : 2 ≤ n) (b : Fin 2) : Fin n :=
  if b.val=0 then ⟨0,by omega⟩ else ⟨n-1,by omega⟩

private theorem bound_inj {n : Nat} (hn : 2 ≤ n) {a b : Fin 2} (h : bound hn a=bound hn b) :
    a=b := by
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have eq := congrArg Fin.val h
  by_cases ax : a.val=0 <;> by_cases bx : b.val=0 <;> simp [bound,ax,bx] at eq <;> omega

def point {d n : Nat} (hn : 2≤n) (e : Line d) (z : Fin n) : Site (d+1) n :=
  fun i => Fin.lastCases (motive := fun _ => Fin n) z (fun j => bound hn (e.2 j))
    (swap e.1 (Fin.last d) i)

@[simp] theorem point_axis {d n : Nat} (hn : 2 ≤ n) (e : Line d) (z : Fin n) :
    point hn e z e.1 = z := by simp [point,swap]

@[simp] private theorem point_other {d n : Nat} (hn : 2 ≤ n) (e : Line d) (z : Fin n) (j : Fin d) :
    point hn e z (other e.1 j) = bound hn (e.2 j) := by
  simp [point,other,swap_self_inv]

def low {n : Nat} (hn : 2 ≤ n) : Fin n := ⟨0,by omega⟩
def high {n : Nat} (hn : 2 ≤ n) : Fin n := ⟨n-1,by omega⟩
def interior {n : Nat} (hn : 2 ≤ n) (j : Fin (n-2)) : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩

def OnEnd {d n : Nat} (hn : 2 ≤ n) (e : Line d) (x : Site (d+1) n) : Prop :=
  x = point hn e (low hn) ∨ x = point hn e (high hn)

theorem ends_differ {d n : Nat} (hn : 2≤n) (e : Line d) :
    point hn e (low hn) ≠ point hn e (high hn) := by
  intro he
  have eq := congrArg Fin.val (congrFun he e.1)
  simp [low,high] at eq
  omega

private theorem fixed_end {d n : Nat} (hn : 2≤n) (e : Line d) (z : Fin n)
    (i : Fin (d+1)) (h : i ≠ e.1) :
    (point hn e z i).val = 0 ∨ (point hn e z i).val+1=n := by
  obtain hi | ⟨j,rfl⟩ := coord_cases e.1 i
  · exact (h hi).elim
  · rw [point_other]
    unfold bound
    split <;> simp <;> omega

theorem end_is_corner {d n : Nat} {hn : 2≤n} {e : Line d} {x : Site (d+1) n} (hx : OnEnd hn e x) :
    Box.IsCorner x := by
  intro i
  by_cases h : i=e.1
  · subst i
    rcases hx with rfl | rfl <;> simp [low,high] <;> omega
  · rcases hx with rfl | rfl <;> exact fixed_end hn e _ _ h

private theorem same_axis {d n : Nat} {hn : 2≤n} {e f : Line d} (axis : e.1=f.1)
    {u v : Fin n} (h : point hn e u=point hn f v) : e=f := by
  apply Prod.ext axis
  funext j
  apply bound_inj hn
  calc
    _ = point hn e u (other e.1 j) := (point_other ..).symm
    _ = point hn f v (other f.1 j) := by rw [h,axis]
    _ = _ := point_other ..

theorem interior_injective {d n : Nat} (hn : 2≤n) {e f : Line d} {i j : Fin (n-2)}
    (he : point hn e (interior hn i) = point hn f (interior hn j)) : e=f ∧ i=j := by
  have same : e.1=f.1 := by
    apply Classical.byContradiction
    intro ne
    have h := fixed_end hn f (interior hn j) e.1 ne
    rw [←he,point_axis] at h
    have hi := i.isLt
    dsimp [interior] at h
    omega
  have linesEq := same_axis same he
  subst f
  have h := congrArg Fin.val (congrFun he e.1)
  simp [interior] at h
  exact ⟨rfl,Fin.ext h⟩

theorem interior_not_corner {d n : Nat} (hn : 2≤n) (e : Line d) (i : Fin (n-2)) :
    ¬Box.IsCorner (point hn e (interior hn i)) := by
  intro corner
  have h := corner e.1
  rw [point_axis] at h
  dsimp [interior] at h
  have hi := i.isLt
  omega

private def boundaryChoice {n : Nat} (x : Fin n) : Fin 2 :=
  if x.val=0 then 0 else 1

private theorem choice_bound {n : Nat} (hn : 2≤n) (z : Fin 2) : boundaryChoice (bound hn z)=z := by
  apply Fin.ext
  have h := z.isLt
  by_cases hz : z.val=0 <;> simp [boundaryChoice,bound,hz,show n-1 ≠ 0 by omega] <;> omega

def through {d n : Nat} (x : Site (d+1) n) (i : Fin (d+1)) : Line d :=
  (i,fun j => boundaryChoice (x (other i j)))

theorem through_point {d n : Nat} (hn : 2≤n) (e : Line d) (z : Fin n) :
    through (point hn e z) e.1 = e := by
  apply Prod.ext (show (through (point hn e z) e.1).1 = e.1 from rfl)
  funext j
  exact (congrArg boundaryChoice (point_other hn e z j)).trans (choice_bound ..)

def overlap {d n : Nat} (hn : 2≤n) (e f : Line d) : Prop :=
  ∃ x, OnEnd hn e x ∧ OnEnd hn f x

/-- Besides the given line, only the `d` other axes at each of its two
endpoints can contribute to the endpoint covariance. -/
def neighbours {d n : Nat} (hn : 2≤n) (e : Line d) : List (Line d) :=
  (List.ofFn (fun j => through (point hn e (low hn)) (other e.1 j))) ++
  (List.ofFn (fun j => through (point hn e (high hn)) (other e.1 j)))

theorem neighbours_length {d n : Nat} (hn : 2≤n) (e : Line d) : (neighbours hn e).length=2*d := by
  simp [neighbours,Nat.two_mul]

theorem overlap_partner {d n : Nat} {hn : 2≤n} {e f : Line d} (h : overlap hn e f) :
    e=f ∨ f ∈ neighbours hn e := by
  obtain ⟨x,he,hf⟩ := h
  have recover : through x f.1=f := by rcases hf with rfl | rfl <;> exact through_point ..
  rcases coord_cases e.1 f.1 with ax | ⟨j,hj⟩
  · have recE : through x e.1=e := by rcases he with rfl | rfl <;> exact through_point ..
    rw [ax,recE] at recover
    exact Or.inl recover
  · apply Or.inr
    rw [←recover,hj]
    rcases he with rfl | rfl
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)

/-- Through a specified corner, the point with coordinate `v` on a given axis
keeps each of the other corner coordinates. -/
theorem point_through_corner {d n : Nat} (hn : 2≤n) (c : Site (d+1) n) (hc : Box.IsCorner c)
    (i : Fin (d+1)) (v : Fin n) :
    point hn (through c i) v = fun j => if j=i then v else c j := by
  funext j
  rcases coord_cases i j with rfl | ⟨l,rfl⟩
  · change point hn (through c j) v (through c j).1 = _
    simp
  · change point hn (through c i) v (other (through c i).1 l) = _
    rw [point_other,if_neg (other_ne i l)]
    change bound hn (boundaryChoice (c (other i l))) = _
    apply Fin.ext
    rcases hc (other i l) with h | h
    · simp [boundaryChoice,bound,h]
    · have he : (c (other i l)).val ≠ 0 := by omega
      simp [boundaryChoice,bound,he]; omega

/-- The empty-line obstruction applies to every coordinate direction
represented in the canonical list of corner edges. -/
theorem filling_hits_edge {d n : Nat} (hn : 2≤n) (e : Line d) (A : Site (d+1) n → Prop)
    (full : Fills boxAdj (d+1) A) : ∃ v, A (point hn e v) := by
  let σ := swap e.1 (Fin.last d)
  let M (x : Site (d+1) n) : Site (d+1) n := fun i => x (σ i)
  have inv (x : Site (d+1) n) : M (M x)=x := by funext i; simp [M,σ,swap_self_inv]
  have mapped {x y : Site (d+1) n} (h : boxAdj x y) : boxAdj (M x) (M y) := by
    obtain ⟨j,same,step⟩ := h
    refine ⟨σ j,?_,by simpa only [M,σ,swap_self_inv] using step⟩
    intro l ne
    exact same (σ l) (fun eq => ne (by simpa only [σ,swap_self_inv] using congrArg σ eq))
  have perm (t : Nat) (x : Site (d+1) n) (atx : round boxAdj (d+1) A t x) :
      round boxAdj (d+1) (fun y => A (M y)) t (M x) := by
    induction t generalizing x with
    | zero => simpa only [round,inv] using atx
    | succ t ih =>
      rcases atx with old | ⟨f,inj,hits⟩
      · exact Or.inl (ih _ old)
      · refine Or.inr ⟨fun j => M (f j),fun j l eq => inj j l ?_,fun j => ⟨mapped (hits j).1,ih _ (hits j).2⟩⟩
        simpa only [inv] using congrArg M eq
  let c : Site d n := fun i => bound hn (e.2 i)
  have hc : Box.IsCorner c := by
    intro j
    dsimp [c,bound]
    split <;> simp <;> omega
  have rotated : Fills boxAdj (d+1) (fun y => A (M y)) := by
    intro y
    obtain ⟨t,ht⟩ := full (M y)
    exact ⟨t,by simpa only [inv] using perm t (M y) ht⟩
  obtain ⟨x,hline,seed⟩ := Box.filling_hits_corner_lines (by omega) hc rotated
  refine ⟨x (Fin.last d),?_⟩
  have eq : M x = point hn e (x (Fin.last d)) := by
    funext j
    change x (σ j) = Fin.lastCases (motive := fun _ => Fin n) (x (Fin.last d)) c (σ j)
    exact Fin.lastCases (by simp) (fun u => by simpa using hline u) (σ j)
  exact eq ▸ seed

end Bootstrap.CornerEdges
