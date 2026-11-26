import Bootstrap.BaseEstimate
import Bootstrap.FaceTwoRounds

/-! The outward tests of Lemma 4.4. Each child contributes its initial
private and outward physical seed bits. Only initially healthy updating
children can supply the additional units of support in later rounds. -/
namespace Bootstrap.FineLocalGeometry

open Faces BaseEstimate Backward Witness Growth Bernoulli

def outwardBit {k n ell : Nat} (level : Site k n → Nat) (x : Site k n) (z : Node k n ell) :=
  z.1.val<ell ∨ level z.2 = level x+1

open Classical in
noncomputable def outwardNodes {k n : Nat} (level : Site k n → Nat) (ell : Nat) (x : Site k n) :=
  (fullNodes ell x).filter (fun z => decide (outwardBit level x z))

noncomputable def initialSupport {k n ell : Nat} (level : Site k n → Nat) (bits : Node k n ell → Bool)
    (x : Site k n) := countOn (fun z => bits z=true) (outwardNodes level ell x)

def qualifies {k n ell : Nat} (level : Site k n → Nat) (F : Site k n → Prop)
    (bits : Node k n ell → Bool) (r : Nat) (v w : Site k n) : Prop :=
  level w=level v+1 ∧ F w ∧ bits (physical ell w)=false ∧ r≤initialSupport level bits w

noncomputable def gains {k n ell : Nat} (level : Site k n → Nat) (F : Site k n → Prop)
    (bits : Node k n ell → Bool) (r : Nat) (v : Site k n) := countOn (qualifies level F bits r v) (neighbours v)

private theorem filter_count {V : Type} (P Q : V → Prop) (xs : List V) [DecidablePred P] :
    countOn Q (xs.filter (fun x => decide (P x))) = countOn (fun x => P x ∧ Q x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> by_cases g : Q x <;> simp [countOn,h,g,ih]

private theorem count_map {V W : Type} (f : V → W) (P : W → Prop) (xs : List V) :
    countOn P (xs.map f) = countOn (fun x => P (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countOn,ih]

private theorem count_append {V : Type} (P : V → Prop) (xs ys : List V) :
    countOn P (xs++ys) = countOn P xs + countOn P ys := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih => by_cases h : P x <;> simp [countOn,h,ih,Nat.add_assoc]

private theorem persist {V : Type} (e : V → V → Prop) (F A : V → Prop) (k t : Nat) (z : V) (hz : A z) :
    faceRound e F A k t z := by
  induction t with
  | zero => exact hz
  | succ t ih => exact Or.inl ih

/-- An active site with enough distinct initially infected support and
enough initially healthy children by time t becomes infected at t+1. -/
private theorem trigger {k n ell : Nat} (hn : 3≤n) (level : Site k n → Nat) (F : Site k n → Prop)
    (bits : Node k n ell → Bool) (e : Node k n ell → Node k n ell → Prop) (t : Nat)
    (v : Site k n) (hv : F v)
    (valid : ∀ w, w ∈ fullNodes ell v → e (physical ell v) w)
    (enough : k ≤ initialSupport level bits v + countOn (fun w =>
      level w=level v+1 ∧ bits (physical ell w)=false ∧
      faceRound e (updates F) (fun z => bits z=true) k t (physical ell w)) (neighbours v)) :
    faceRound e (updates F) (fun z => bits z=true) k (t+1) (physical ell v) := by
  classical
  let I := faceRound e (updates F) (fun z => bits z=true) k t
  let P (z : Node k n ell) := outwardBit level v z ∧ bits z=true
  let Q (z : Node k n ell) := z.1.val=ell ∧ level z.2=level v+1 ∧ bits z=false ∧ I z
  have union := TwoRounds.count_disjoint (P:=P) (Q:=Q) (T:=I)
    (fun z h => persist _ _ _ _ t z h.2) (fun _ h => h.2.2.2)
    (fun _ h p => Bool.noConfusion (h.2.2.1.symm.trans p.2)) (fullNodes ell v)
  have pc : countOn P (fullNodes ell v) = initialSupport level bits v :=
    (filter_count _ _ _).symm
  have qcount : countOn (fun w => level w=level v+1 ∧ bits (physical ell w)=false ∧ I (physical ell w)) (neighbours v)
      ≤ countOn Q (fullNodes ell v) := by
    rw [fullNodes,count_append,count_map]
    exact Nat.le_trans (countOn_mono (fun _ hw => ⟨rfl,hw⟩) _) (Nat.le_add_right _ _)
  rw [pc] at union
  have hsum := Nat.le_trans (Nat.le_trans enough (Nat.add_le_add_left qcount _)) union
  obtain ⟨f,inj,members⟩ := (hasSupport_iff_countOn (N:=fun _ => fullNodes ell v)
    (x:=physical ell v) (P:=I) (full_nodup hn ell v)).2 hsum
  exact Or.inr ⟨⟨rfl,hv⟩,f,inj,fun i => ⟨valid _ (members i).1,(members i).2⟩⟩

/-- The initial-support tests at each sphere and the final root test
force infection by T+1. The underlying sample is unchanged between stages. -/
theorem sphere_tests {k n ell : Nat} (hn : 3≤n) (level : Site k n → Nat) (F : Site k n → Prop)
    (e : Node k n ell → Node k n ell → Prop) (bits : Node k n ell → Bool)
    (root : Site k n) (hr : F root) (zero : level root=0)
    (valid : ∀ v, F v → ∀ z, z ∈ fullNodes ell v → e (physical ell v) z)
    (r T : Nat) (kr : k≤r) (b : Nat → Nat) (b0 : b 0=0)
    (tests : ∀ i, i<T → ∀ v, F v → level v+i+1=T → b (i+1)≤gains level F bits (r-b i) v)
    (top : r-b T ≤ initialSupport level bits root) :
    faceRound e (updates F) (fun z => bits z=true) k (T+1) (physical ell root) := by
  let I := faceRound e (updates F) (fun z => bits z=true) k
  let newAt (i : Nat) (v w : Site k n) := level w=level v+1 ∧ bits (physical ell w)=false ∧ I i (physical ell w)
  have stage (i : Nat) (hi : i≤T) (v : Site k n) (hv : F v) (lev : level v+i=T) :
      b i ≤ countOn (newAt i v) (neighbours v) := by
    induction i generalizing v with
    | zero => rw [b0]; omega
    | succ i ih =>
      have target := tests i (by omega) v hv (by omega)
      apply Nat.le_trans target (countOn_mono (fun w hw => ?_) _)
      refine ⟨hw.1,hw.2.2.1,?_⟩
      have lvl := hw.1
      have prior := ih (by omega) w hw.2.1 (by omega)
      apply trigger hn level F bits e i w hw.2.1 (valid w hw.2.1)
      have basic := hw.2.2.2
      change b i ≤ countOn (fun y => level y=level w+1 ∧ bits (physical ell y)=false ∧ I i (physical ell y)) (neighbours w) at prior
      dsimp only [I] at prior
      omega
  have finalStage := stage T (Nat.le_refl _) root hr (by omega)
  apply trigger hn level F bits e T root hr (valid root hr)
  change b T ≤ countOn (fun y => level y=level root+1 ∧ bits (physical ell y)=false ∧ I T (physical ell y)) (neighbours root) at finalStage
  dsimp only [I] at finalStage
  omega

theorem box_distance_self {k n : Nat} (x : Site k n) : boxDistance x x=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change pathGap (x 0) (x 0)+boxDistance (fun j => x j.succ) (fun j => x j.succ)=0
    rw [ih]; simp [pathGap]

theorem padded_neighbours {k n : Nat} (x : Site k n) (pad : HasPadding x) : neighbours x=boxNeighbours x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have head := pad 0
    have nonzero : (x 0).val≠0 := by omega
    simp only [neighbours,boxNeighbours,intervalSteps,head.2,nonzero,if_true,if_false,
      List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    congr 3
    exact ih _ (fun j => pad j.succ)

/-- Box tests use ordinary ambient Manhattan distance, including when an
outward non-updating exterior seed is read. -/
theorem sphere_tests_box {k n ell : Nat} (hn : 3≤n) (F : Site k n → Prop)
    (pad : ∀ x, F x → HasPadding x) (bits : Node k n ell → Bool)
    (root : Site k n) (hr : F root) (r T : Nat) (kr : k≤r) (b : Nat → Nat) (b0 : b 0=0)
    (tests : ∀ i, i<T → ∀ v, F v → boxDistance root v+i+1=T →
      b (i+1)≤gains (boxDistance root) F bits (r-b i) v)
    (top : r-b T ≤ initialSupport (boxDistance root) bits root) :
    faceProcess F bits (T+1) (physical ell root) :=
  sphere_tests hn _ F edge bits root hr (box_distance_self root)
    (fun v hv _ hz => full_edge hn (pad v hv) hz) r T kr b b0 tests top

/-- The same test on the torus uses shortest cyclic distances on each axis. -/
theorem sphere_tests_torus {k n ell : Nat} (hn : 3≤n) (bits : Node k n ell → Bool)
    (root : Site k n) (r T : Nat) (kr : k≤r) (b : Nat → Nat) (b0 : b 0=0)
    (tests : ∀ i, i<T → ∀ v, distance root v+i+1=T →
      b (i+1)≤gains (distance root) (fun _ => True) bits (r-b i) v)
    (top : r-b T ≤ initialSupport (distance root) bits root) :
    torusProcess bits (T+1) (physical ell root) := by
  apply sphere_tests hn _ (fun _ => True) torusEdge bits root trivial (distance_self root) _ r T kr b b0
    (fun i hi v _ => tests i hi v) top
  intro v _ z hz
  rcases List.mem_append.mp hz with hphys | hpriv
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hphys
    exact ⟨rfl,Or.inl ⟨rfl,(mem_neighbours hn _ _).mp hy⟩⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hpriv
    exact ⟨rfl,Or.inr ⟨i.isLt,rfl⟩⟩

private theorem count_true {V : Type} (xs : List V) : countOn (fun _ => True) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countOn,ih,Nat.add_comm]

private theorem count_partition {V : Type} (P : V → Prop) (xs : List V) :
    countOn P xs + countOn (fun z => ¬P z) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : P x <;> simp [countOn,h] <;> omega

/-- Exact number of usable seed inputs. Non-outward physical neighbours are
the only excluded coordinates; all private inputs remain. -/
theorem source_count {k n : Nat} (level : Site k n → Nat) (ell : Nat) (x : Site k n) :
    (outwardNodes level ell x).length +
      countOn (fun y => level y ≠ level x+1) (neighbours x) = 2*k+ell := by
  classical
  let P := fun y => level y = level x+1
  have per : countOn (outwardBit level x) (privateNodes ell x) = ell := by
    apply Eq.trans _ ((count_true _).trans (private_length ell x))
    apply countOn_congr
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨fun _ => trivial,fun _ => Or.inl i.isLt⟩
  have eq : (outwardNodes level ell x).length = countOn P (neighbours x)+ell := by
    rw [←count_true, outwardNodes,filter_count]
    simp only [and_true]
    rw [fullNodes,count_append,count_map,per]
    simp [outwardBit,physical,P]
  rw [eq]
  have h := count_partition P (neighbours x)
  rw [neighbours_length] at h
  change countOn P (neighbours x)+countOn (fun z => level z ≠ level x+1) (neighbours x)=2*k at h
  omega

theorem source_nodup {k n : Nat} (hn : 3≤n) (level : Site k n→Nat) (ell : Nat) (x : Site k n) :
    (outwardNodes level ell x).Nodup :=
  List.Pairwise.filter _ (full_nodup hn ell x)

theorem box_source_count {k n : Nat} (ell : Nat) (root x : Site k n) (pad : HasPadding x) :
    2*k+ell ≤ (outwardNodes (boxDistance root) ell x).length + boxDistance root x := by
  have h := source_count (boxDistance root) ell x
  rw [padded_neighbours x pad] at h
  have b := box_backward root x
  omega

theorem torus_source_count {k n : Nat} (hn : 3≤n) (ell : Nat) (root x : Site k n) :
    2*k+ell ≤ (outwardNodes (distance root) ell x).length + 2*distance root x := by
  have h := source_count (distance root) ell x
  have b := torus_backward hn root x
  omega

/-- Even at a corner, at least k−dist(root,v) updating children remain. -/
theorem box_candidates {k n : Nat} (hn : 3≤n) (lo hi root v : Site k n)
    (wide : ∀ i, (lo i).val<(hi i).val) (inside : rectangle lo hi v) (pad : HasPadding v) :
    k ≤ countOn (fun w => boxDistance root w=boxDistance root v+1 ∧ rectangle lo hi w) (neighbours v) +
      boxDistance root v := by
  have enough := FaceTwoRounds.one_inward_per_axis hn wide inside
  have split := countOn_cover (P:=rectangle lo hi)
    (Q:=fun w => boxDistance root w=boxDistance root v+1 ∧ rectangle lo hi w)
    (R:=fun w => boxDistance root w≠boxDistance root v+1)
    (fun w h => by by_cases e : boxDistance root w=boxDistance root v+1 <;> simp [e,h]) (neighbours v)
  have back := box_backward root v
  rw [←padded_neighbours v pad] at back
  unfold FaceTwoRounds.inPlane at enough
  omega

theorem torus_candidates {k n : Nat} (hn : 3≤n) (root v : Site k n) :
    2*k ≤ countOn (fun w => distance root w=distance root v+1 ∧ True) (neighbours v) + 2*distance root v := by
  simp only [and_true]
  have part := count_partition (fun w => distance root w=distance root v+1) (neighbours v)
  rw [neighbours_length] at part
  have back := torus_backward hn root v
  change countOn (fun w => distance root w=distance root v+1) (neighbours v)+countOn (fun w => distance root w≠distance root v+1) (neighbours v)=2*k at part
  omega

/-- A child test reads its physical health, its own private bits, and its
outward physical neighbours. Ineligible children read no bits. -/
def readsChild {k n ell : Nat} (level : Site k n → Nat) (F : Site k n → Prop) (v w : Site k n)
    (z : Node k n ell) := level w=level v+1 ∧ F w ∧
      (z=physical ell w ∨ z ∈ outwardNodes level ell w)

theorem child_local {k n ell : Nat} (level : Site k n → Nat) (F : Site k n → Prop) (r : Nat)
    (v w : Site k n) (s t : Node k n ell → Bool)
    (agree : ∀ z, readsChild level F v w z → s z=t z) :
    qualifies level F s r v w ↔ qualifies level F t r v w := by
  by_cases eligible : level w=level v+1 ∧ F w
  · have he := agree (physical ell w) ⟨eligible.1,eligible.2,Or.inl rfl⟩
    have hs : initialSupport level s w=initialSupport level t w := countOn_congr _
      (fun z hz => by rw [agree z ⟨eligible.1,eligible.2,Or.inr hz⟩])
    simp only [qualifies,he,hs]
  · exact ⟨fun h => (eligible ⟨h.1,h.2.1⟩).elim,fun h => (eligible ⟨h.1,h.2.1⟩).elim⟩

/-- No physical or private seed is read by more than four qualifying-child
tests at a given parent, uniformly on both geometries and at corners. -/
theorem child_read_bound {k n ell : Nat} (hn : 3≤n) (level : Site k n → Nat) (F : Site k n → Prop)
    (v : Site k n) (z : Node k n ell) : countOn (fun w => readsChild level F v w z) (neighbours v) ≤ 4 := by
  classical
  apply Nat.le_trans _ (TwoRounds.reads_at_most_four hn v z.2)
  apply countOn_mono
  rintro w ⟨lev,_,eq | hz⟩
  · exact Or.inl (congrArg Prod.snd eq)
  · have mem := (List.mem_filter.mp hz).1
    have out := of_decide_eq_true (List.mem_filter.mp hz).2
    rcases List.mem_append.mp mem with hp | hp
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      have hu' : level u=level w+1 := by simpa [outwardBit,physical] using out
      exact Or.inr ⟨fun he => by change u=v at he; rw [he] at hu'; omega,(mem_neighbours hn _ _).mp hu⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
      exact Or.inl rfl

/-- Exact probability for an eligible child: its own healthy bit is
independent of the binomial support tail over the remaining seed list. -/
theorem qualifying_weight {k n ell : Nat} (hn : 3≤n) (a b r : Nat) (level : Site k n → Nat)
    (F : Site k n → Prop) (v w : Site k n) (lev : level w=level v+1) (active : F w) :
    modelWeight a b (fun bits : Node k n ell → Bool => qualifies level F bits r v w) =
      b * binomialTailWeight a b (outwardNodes level ell w).length r *
        (a+b)^(inputCount k n ell-((outwardNodes level ell w).length+1)) := by
  classical
  let xs := outwardNodes level ell w
  let y := physical ell w
  have absent : y∉xs := by
    intro hy
    have out := of_decide_eq_true (List.mem_filter.mp hy).2
    change outwardBit level w (physical ell w) at out
    simp [outwardBit,physical] at out
  have hu := List.nodup_cons.mpr (And.intro absent (source_nodup hn level ell w))
  let f (i : Fin (xs.length+1)) := idx ((y::xs)[i])
  have inj (i j : Fin (xs.length+1)) (e : f i=f j) : i=j := by
    have he := idx_inj _ _ e
    apply Fin.ext
    apply List.getElem?_inj i.isLt hu
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some he
  let E (s : Bits (xs.length+1)) := s 0=false ∧ r≤ones xs.length (fun i => s i.succ)
  have eq (s : Bits (enumNodes k n ell).length) : qualifies level F (fun z => s (idx z)) r v w ↔
      E (fun i => s (f i)) := by
    have hs := ones_on_list (fun z => s (idx z)) xs
    change (level w=level v+1 ∧ F w ∧ s (idx y)=false ∧ r≤countOn (fun z => s (idx z)=true) xs) ↔
      s (idx y)=false ∧ r≤ones xs.length (fun i => s (idx xs[i]))
    simp only [lev,active,true_and,hs]
  have marginal : weight a b (xs.length+1) E = b*binomialTailWeight a b xs.length r := by
    change b*weight a b _ (fun s => E (prepend false s))+a*weight a b _ (fun s => E (prepend true s))=_
    simp [E,binomialTailWeight]
  unfold modelWeight
  rw [weight_congr eq,weight_projection a b _ _ f inj E,marginal,enum_length]

end Bootstrap.FineLocalGeometry
