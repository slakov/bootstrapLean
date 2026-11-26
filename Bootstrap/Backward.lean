import Bootstrap.Witness

/-!
# The backward bound on the discrete torus

The neighbour list takes both cyclic steps in each coordinate. Distance is the
sum of shortest cyclic coordinate distances. For a coordinate equal to the
root's coordinate, either step increases the distance by one. Each of the
remaining coordinates can contribute at most two backward neighbours.
-/

namespace Bootstrap.Backward

universe u v

open Bootstrap.Witness

private def cons {d n : Nat} (a : Fin n) (x : Site d n) : Site (d + 1) n := Fin.cases a x

private def tail {d n : Nat} (x : Site (d + 1) n) : Site d n := fun i => x i.succ

@[simp] private theorem cons_zero {d n : Nat} (a : Fin n) (x : Site d n) :
    cons a x 0 = a := rfl

@[simp] private theorem tail_cons {d n : Nat} (a : Fin n) (x : Site d n) :
    tail (cons a x) = x := by
  funext i
  rfl

private theorem cons_eta {d n : Nat} (x : Site (d + 1) n) :
    cons (x 0) (tail x) = x := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

def next {n : Nat} (a : Fin n) : Fin n :=
  if h : a.val + 1 < n then ⟨a.val + 1, h⟩ else ⟨0, by have := a.isLt; omega⟩

def prev {n : Nat} (a : Fin n) : Fin n :=
  if h : a.val = 0 then ⟨n - 1, by have := a.isLt; omega⟩
  else ⟨a.val - 1, by have := a.isLt; omega⟩

private theorem next_val {n : Nat} (a : Fin n) :
    (next a).val = if a.val + 1 < n then a.val + 1 else 0 := by
  unfold next
  split <;> simp_all

private theorem prev_val {n : Nat} (a : Fin n) :
    (prev a).val = if a.val = 0 then n - 1 else a.val - 1 := by
  unfold prev
  split <;> simp_all

def cycleDistance {n : Nat} (a b : Fin n) : Nat :=
  let gap := a.val - b.val + (b.val - a.val)
  min gap (n - gap)

@[simp] theorem cycleDistance_self {n : Nat} (a : Fin n) : cycleDistance a a = 0 := by
  simp [cycleDistance]

private theorem cycleDistance_pos {n : Nat} {a b : Fin n} (h : a ≠ b) :
    0 < cycleDistance a b := by
  have hne : a.val ≠ b.val := fun he => h (Fin.ext he)
  have ha := a.isLt
  have hb := b.isLt
  simp only [cycleDistance, Nat.min_def]
  split <;> omega

theorem cycleDistance_next {n : Nat} (hn : 3 ≤ n) (a : Fin n) :
    cycleDistance a (next a) = 1 := by
  have ha := a.isLt
  by_cases h : a.val + 1 < n <;>
    simp [cycleDistance, next, h, Nat.min_def] <;> (try split) <;> omega

theorem cycleDistance_prev {n : Nat} (hn : 3 ≤ n) (a : Fin n) :
    cycleDistance a (prev a) = 1 := by
  have ha := a.isLt
  by_cases h : a.val = 0 <;>
    simp [cycleDistance, prev, h, Nat.min_def] <;> (try split) <;> omega

def distance {n : Nat} : {d : Nat} → Site d n → Site d n → Nat
  | 0, _, _ => 0
  | _ + 1, r, x => cycleDistance (r 0) (x 0) + distance (tail r) (tail x)

def neighbours {n : Nat} : {d : Nat} → Site d n → List (Site d n)
  | 0, _ => []
  | _ + 1, x =>
    cons (next (x 0)) (tail x) :: cons (prev (x 0)) (tail x) ::
      (neighbours (tail x)).map (cons (x 0))

private theorem count_map {V : Type u} {W : Type v} (f : V → W) (P : W → Prop)
    (xs : List V) : countOn P (xs.map f) = countOn (fun y => P (f y)) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [countOn, ih]

private theorem count_two_le {V : Type u} (P : V → Prop) (a b : V) (xs : List V) :
    countOn P (a :: b :: xs) ≤ 2 + countOn P xs := by
  by_cases ha : P a <;> by_cases hb : P b <;> simp [countOn, ha, hb] <;> omega

/-- Equation (backward), including neighbours on the current sphere. -/
theorem torus_backward {d n : Nat} (hn : 3 ≤ n) (r x : Site d n) :
    countOn (fun y => distance r y ≠ distance r x + 1) (neighbours x) ≤
      2 * distance r x := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    let P := fun y => distance r y ≠ distance r x + 1
    let ys := (neighbours (tail x)).map (cons (x 0))
    let a := cons (next (x 0)) (tail x)
    let b := cons (prev (x 0)) (tail x)
    have htail : countOn P ys =
        countOn (fun y => distance (tail r) y ≠ distance (tail r) (tail x) + 1)
          (neighbours (tail x)) := by
      dsimp only [ys]
      rw [count_map]
      apply countOn_congr
      intro y _
      dsimp only [P]
      simp only [distance, cons_zero, tail_cons] <;> omega
    have hi := ih (tail r) (tail x)
    change countOn P (a :: b :: ys) ≤
      2 * (cycleDistance (r 0) (x 0) + distance (tail r) (tail x))
    by_cases he : r 0 = x 0
    · have ha : ¬ P a := by
        simp only [P, a, distance, cons_zero, tail_cons, he, cycleDistance_self,
          cycleDistance_next hn, Nat.zero_add] <;> omega
      have hb : ¬ P b := by
        simp only [P, b, distance, cons_zero, tail_cons, he, cycleDistance_self,
          cycleDistance_prev hn, Nat.zero_add] <;> omega
      simpa [countOn, ha, hb, he, htail] using hi
    · have hh := cycleDistance_pos he
      have hb := count_two_le P a b ys
      omega


theorem cycleDistance_symm {n : Nat} (x y : Fin n) : cycleDistance x y = cycleDistance y x := by
  unfold cycleDistance
  rw [Nat.add_comm (x.val - y.val) (y.val - x.val)]

set_option maxHeartbeats 1000000 in
theorem cycleDistance_triangle {n : Nat} (x y z : Fin n) :
    cycleDistance x z ≤ cycleDistance x y + cycleDistance y z := by
  let gap := fun (a b : Fin n) => a.val - b.val + (b.val - a.val)
  change min (gap x z) (n - gap x z) ≤
    min (gap x y) (n - gap x y) + min (gap y z) (n - gap y z)
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  by_cases hxy : gap x y ≤ n - gap x y <;>
    by_cases hyz : gap y z ≤ n - gap y z <;>
    by_cases hxz : gap x z ≤ n - gap x z <;>
    simp only [Nat.min_def, hxy, hyz, hxz, if_true, if_false] <;>
    dsimp only [gap] at * <;> omega

@[simp] theorem distance_self {d n : Nat} (x : Site d n) : distance x x = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [distance, ih]

theorem distance_symm {d n : Nat} (x y : Site d n) : distance x y = distance y x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change cycleDistance (x 0) (y 0) + distance (tail x) (tail y) =
      cycleDistance (y 0) (x 0) + distance (tail y) (tail x)
    rw [cycleDistance_symm (x 0) (y 0), ih (tail x) (tail y)]

theorem distance_triangle {d n : Nat} (x y z : Site d n) :
    distance x z ≤ distance x y + distance y z := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have hc := cycleDistance_triangle (x 0) (y 0) (z 0)
    have ht := ih (tail x) (tail y) (tail z)
    simp only [distance] <;> omega

theorem neighbour_distance_one {d n : Nat} (hn : 3 ≤ n) {x y : Site d n}
    (hy : y ∈ neighbours x) : distance x y = 1 := by
  induction d with
  | zero => simp [neighbours] at hy
  | succ d ih =>
    rcases List.mem_cons.mp hy with he | hrest
    · subst y
      simp [distance, cycleDistance_next hn]
    · rcases List.mem_cons.mp hrest with he | hrest'
      · subst y
        simp [distance, cycleDistance_prev hn]
      · obtain ⟨z, hz, he⟩ := List.mem_map.mp hrest'
        subst y
        simp [distance, ih (x := tail x) (y := z) hz]

private theorem toward_bound {d n : Nat} (hn : 3 ≤ n) (x z : Site d n) :
    countOn (fun y => distance y z < distance x z) (neighbours x) ≤ 2 * distance x z := by
  have he := countOn_mono (P := fun y => distance y z < distance x z)
    (Q := fun y => distance z y ≠ distance z x + 1) (fun y hy => by
      change distance z y ≠ distance z x + 1
      change distance y z < distance x z at hy
      rw [distance_symm z y, distance_symm z x]
      omega) (neighbours x)
  have hb := torus_backward hn z x
  rw [distance_symm z x] at hb
  calc
    _ ≤ countOn (fun y => distance z y ≠ distance z x + 1) (neighbours x) := he
    _ ≤ 2 * distance x z := by
      rw [distance_symm z x]
      exact hb

theorem torus_outward {d n h g : Nat} (hn : 3 ≤ n) (r : Site d n) (I : Site d n → Prop)
    (i : Nat) (hi : i ≤ h) (hm : marks neighbours I d h g i r) :
    outward neighbours I (distance r) d h g (2 * h) i r := by
  refine marks_imply_outward (N := neighbours) (I := I) (level := distance r)
    (b := 2 * h) (fun x hx => Nat.le_trans (torus_backward hn r x) (by omega)) i r ?_ hm
  simpa using hi

/-- At a parent whose child tests have depth i, one bit is read by at most
2(i+2) children. The bound is uniform over the torus side, root and observed bit. -/
theorem torus_read_multiplicity {d n : Nat} (hn : 3 ≤ n) (r x z : Site d n) (i : Nat) :
    countOn (fun y => distance r y = distance r x + 1 ∧ reads neighbours (distance r) i y z)
      (neighbours x) ≤ 2 * (i + 2) :=
  read_multiplicity (δ := distance) distance_self (distance_triangle r)
    (fun a b c hb => by
      have ht := distance_triangle a b c
      have he := neighbour_distance_one hn hb
      omega) (toward_bound hn) i x z

def move {d n : Nat} (x y : Site d n) : Prop :=
  ∃ i, (∀ j, j ≠ i → x j = y j) ∧ (y i = next (x i) ∨ y i = prev (x i))

private theorem cycle_move_iff {n : Nat} (hn : 3 ≤ n) (a b : Fin n) :
    (b = next a ∨ b = prev a) ↔
      ((a.val + 1 = b.val ∨ b.val + 1 = a.val) ∨
        (a ≠ b ∧ ((a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n)))) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hnxt : a.val + 1 < n <;> by_cases hz : a.val = 0 <;>
    simp only [ne_eq, Fin.ext_iff, next_val, hnxt, if_true, if_false] <;>
    simp only [prev_val, hz, if_true, if_false] <;> simp_all <;> omega

theorem move_iff_adj {d n : Nat} (hn : 3 ≤ n) {x y : Site d n} :
    move x y ↔ torusAdj x y := by
  constructor
  · rintro ⟨i, hs, hm⟩
    rcases (cycle_move_iff hn _ _).mp hm with ho | ⟨hne, hw⟩
    · exact Or.inl ⟨i, hs, ho⟩
    · exact Or.inr ⟨i, hs, hne, hw⟩
  · rintro (⟨i, hs, ho⟩ | ⟨i, hs, hne, hw⟩)
    · exact ⟨i, hs, (cycle_move_iff hn _ _).mpr (Or.inl ho)⟩
    · exact ⟨i, hs, (cycle_move_iff hn _ _).mpr (Or.inr ⟨hne, hw⟩)⟩

private theorem move_head {d n : Nat} (x : Site (d + 1) n) (b : Fin n)
    (hb : b = next (x 0) ∨ b = prev (x 0)) : move x (cons b (tail x)) := by
  refine ⟨0, ?_, hb⟩
  intro j hj
  exact Fin.cases (motive := fun k => k ≠ 0 → x k = cons b (tail x) k)
    (fun h => False.elim (h rfl)) (fun _ _ => rfl) j hj

private theorem move_tail {d n : Nat} (x : Site (d + 1) n) (z : Site d n)
    (hm : move (tail x) z) : move x (cons (x 0) z) := by
  obtain ⟨i, hs, ha⟩ := hm
  refine ⟨i.succ, ?_, ha⟩
  intro j hj
  exact Fin.cases (motive := fun k => k ≠ i.succ → x k = cons (x 0) z k)
    (fun _ => rfl) (fun k hk => hs k (fun he => hk (congrArg Fin.succ he))) j hj

private theorem mem_implies_move {d n : Nat} (x y : Site d n) (hy : y ∈ neighbours x) :
    move x y := by
  induction d with
  | zero => simp [neighbours] at hy
  | succ d ih =>
    rcases List.mem_cons.mp hy with he | hr
    · subst y
      exact move_head x _ (Or.inl rfl)
    · rcases List.mem_cons.mp hr with he | hr'
      · subst y
        exact move_head x _ (Or.inr rfl)
      · obtain ⟨z, hz, he⟩ := List.mem_map.mp hr'
        subst y
        exact move_tail x z (ih _ _ hz)

private theorem move_implies_mem {d n : Nat} (x y : Site d n) (hm : move x y) :
    y ∈ neighbours x := by
  induction d with
  | zero =>
    obtain ⟨i, _⟩ := hm
    exact Fin.elim0 i
  | succ d ih =>
    obtain ⟨i, hs, he⟩ := hm
    refine Fin.cases (motive := fun k => (∀ j, j ≠ k → x j = y j) →
        (y k = next (x k) ∨ y k = prev (x k)) → y ∈ neighbours x) ?_ ?_ i hs he
    · intro hs he
      have ht : tail x = tail y := by
        funext j
        exact hs j.succ (by intro h; have e := congrArg Fin.val h; change j.val + 1 = 0 at e; omega)
      rcases he with h | h
      · exact List.mem_cons.mpr (Or.inl (by rw [← h, ht, cons_eta]))
      · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (by rw [← h, ht, cons_eta]))))
    · intro j hs he
      have h0 : x 0 = y 0 := hs 0 (by
        intro h; have e := congrArg Fin.val h; change 0 = j.val + 1 at e; omega)
      have ht : move (tail x) (tail y) := by
        refine ⟨j, ?_, he⟩
        intro k hk
        apply hs k.succ
        intro h
        apply hk
        apply Fin.ext
        have e := congrArg Fin.val h
        change k.val + 1 = j.val + 1 at e
        omega
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_map.mpr
        ⟨tail y, ih _ _ ht, by rw [h0, cons_eta]⟩))))

/-- The explicit neighbour list realizes the torus graph of the paper. -/
theorem mem_neighbours {d n : Nat} (hn : 3 ≤ n) (x y : Site d n) :
    y ∈ neighbours x ↔ torusAdj x y :=
  ⟨fun h => (move_iff_adj hn).mp (mem_implies_move x y h),
   fun h => move_implies_mem x y ((move_iff_adj hn).mpr h)⟩


theorem neighbours_length {d n : Nat} (x : Site d n) : (neighbours x).length = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [neighbours, ih, Nat.mul_succ] <;> omega

private theorem next_ne_prev {n : Nat} (hn : 3 ≤ n) (a : Fin n) : next a ≠ prev a := by
  intro h
  have he := congrArg Fin.val h
  have ha := a.isLt
  by_cases hv : a.val + 1 < n <;> by_cases hz : a.val = 0 <;>
    simp only [next_val, hv, if_true, if_false] at he <;>
    simp only [prev_val, hz, if_true, if_false] at he <;> omega

private theorem nodup_map_inj {V : Type u} {W : Type v} (f : V → W)
    (hinj : ∀ a b, f a = f b → a = b) (xs : List V) (hd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht.2⟩
    intro hm
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
    exact ht.1 ((hinj b a he) ▸ hb)

private theorem cons_not_mem {d n : Nat} {a b : Fin n} (hab : a ≠ b)
    (v : Site d n) (ys : List (Site d n)) : cons a v ∉ ys.map (cons b) := by
  intro hm
  obtain ⟨w, _, he⟩ := List.mem_map.mp hm
  exact hab (congrArg (fun t : Site (d + 1) n => t 0) he.symm)

theorem neighbours_nodup {d n : Nat} (hn : 3 ≤ n) (x : Site d n) : (neighbours x).Nodup := by
  induction d with
  | zero => simp [neighbours]
  | succ d ih =>
    have hnx : next (x 0) ≠ x 0 := by
      intro he
      have hh : 0 = 1 := by
        simpa only [he, cycleDistance_self] using cycleDistance_next hn (x 0)
      omega
    have hpx : prev (x 0) ≠ x 0 := by
      intro he
      have hh : 0 = 1 := by
        simpa only [he, cycleDistance_self] using cycleDistance_prev hn (x 0)
      omega
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with he | het
      · exact next_ne_prev hn (x 0) (congrArg (fun t : Site (d + 1) n => t 0) he)
      · exact cons_not_mem hnx _ _ het
    · apply List.nodup_cons.mpr
      refine ⟨cons_not_mem hpx _ _, ?_⟩
      exact nodup_map_inj (cons (x 0)) (fun a b he => by
        simpa only [tail_cons] using congrArg tail he) _ (ih (tail x))


theorem torus_support_iff_count {d n k : Nat} (hn : 3 ≤ n) (P : Site d n → Prop)
    (x : Site d n) :
    HasSupport torusAdj P k x ↔ k ≤ countOn P (neighbours x) := by
  have he : (@torusAdj d n) = (fun a b => b ∈ neighbours a) := by
    funext a b
    exact propext (mem_neighbours hn a b).symm
  rw [he]
  exact hasSupport_iff_countOn (neighbours_nodup hn x)


/-- Coordinate steps that stay inside an ordinary box. -/
def intervalSteps {n : Nat} (x : Fin n) : List (Fin n) :=
  (if x.val + 1 < n then [next x] else []) ++ (if x.val = 0 then [] else [prev x])

def pathGap {n : Nat} (a b : Fin n) : Nat := a.val - b.val + (b.val - a.val)

def boxDistance {n : Nat} : {d : Nat} → Site d n → Site d n → Nat
  | 0, _, _ => 0
  | _ + 1, r, x => pathGap (r 0) (x 0) + boxDistance (tail r) (tail x)

def boxNeighbours {n : Nat} : {d : Nat} → Site d n → List (Site d n)
  | 0, _ => []
  | _ + 1, x =>
    ((intervalSteps (x 0)).map (fun b => cons b (tail x))) ++
      (boxNeighbours (tail x)).map (cons (x 0))

private theorem count_append {V : Type u} (P : V → Prop) (xs ys : List V) :
    countOn P (xs ++ ys) = countOn P xs + countOn P ys := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih => simp [countOn, ih, Nat.add_assoc]

set_option maxHeartbeats 1000000 in
private theorem steps_backward {n : Nat} (r x : Fin n) :
    countOn (fun b => pathGap r b ≠ pathGap r x + 1) (intervalSteps x) ≤ pathGap r x := by
  have hx := x.isLt
  have hr := r.isLt
  by_cases hn : x.val + 1 < n <;> by_cases hz : x.val = 0 <;>
    by_cases hf : pathGap r (next x) ≠ pathGap r x + 1 <;>
    by_cases hb : pathGap r (prev x) ≠ pathGap r x + 1 <;>
    simp only [intervalSteps, hn, if_true, if_false] <;>
    simp [hz, countOn, hf, hb] <;>
    simp only [pathGap, next_val, hn, if_true, if_false] at hf hb ⊢ <;>
    simp only [prev_val, hz, if_true, if_false] at hf hb ⊢ <;> omega

/-- The sharper constant κ = 1 in (backward) for the ordinary box. -/
theorem box_backward {d n : Nat} (r x : Site d n) :
    countOn (fun y => boxDistance r y ≠ boxDistance r x + 1) (boxNeighbours x) ≤
      boxDistance r x := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    let P := fun y => boxDistance r y ≠ boxDistance r x + 1
    have hhead : countOn P ((intervalSteps (x 0)).map (fun b => cons b (tail x))) =
        countOn (fun b => pathGap (r 0) b ≠ pathGap (r 0) (x 0) + 1) (intervalSteps (x 0)) := by
      rw [count_map]
      apply countOn_congr
      intro b _
      simp only [P, boxDistance, cons_zero, tail_cons] <;> omega
    have htail : countOn P ((boxNeighbours (tail x)).map (cons (x 0))) =
        countOn (fun y => boxDistance (tail r) y ≠ boxDistance (tail r) (tail x) + 1)
          (boxNeighbours (tail x)) := by
      rw [count_map]
      apply countOn_congr
      intro y _
      simp only [P, boxDistance, cons_zero, tail_cons] <;> omega
    change countOn P (_ ++ _) ≤ pathGap (r 0) (x 0) + boxDistance (tail r) (tail x)
    rw [count_append, hhead, htail]
    exact Nat.add_le_add (steps_backward _ _) (ih _ _)

private theorem mem_intervalSteps {n : Nat} (a b : Fin n) :
    b ∈ intervalSteps a ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases hnext : a.val + 1 < n <;> by_cases hz : a.val = 0 <;>
    simp only [intervalSteps, hnext, if_true, if_false] <;>
    simp [hz, Fin.ext_iff, next_val, prev_val, hnext] <;> (try split) <;> omega

private theorem boxAdj_split {d n : Nat} (x y : Site (d + 1) n) :
    boxAdj x y ↔
      ((tail x = tail y ∧ ((x 0).val + 1 = (y 0).val ∨ (y 0).val + 1 = (x 0).val)) ∨
       (x 0 = y 0 ∧ boxAdj (tail x) (tail y))) := by
  constructor
  · rintro ⟨i, hs, he⟩
    refine Fin.cases (motive := fun k => (∀ j, j ≠ k → x j = y j) →
      ((x k).val + 1 = (y k).val ∨ (y k).val + 1 = (x k).val) →
      ((tail x = tail y ∧ ((x 0).val + 1 = (y 0).val ∨ (y 0).val + 1 = (x 0).val)) ∨
       (x 0 = y 0 ∧ boxAdj (tail x) (tail y)))) ?_ ?_ i hs he
    · intro hs he
      refine Or.inl ⟨?_, he⟩
      funext j
      exact hs j.succ (by intro h; have e := congrArg Fin.val h; change j.val + 1 = 0 at e; omega)
    · intro j hs he
      apply Or.inr
      refine ⟨hs 0 (by intro h; have e := congrArg Fin.val h; change 0 = j.val + 1 at e; omega),
        j, ?_, he⟩
      intro k hk
      apply hs k.succ
      intro h
      apply hk
      apply Fin.ext
      have e := congrArg Fin.val h
      change k.val + 1 = j.val + 1 at e
      omega
  · rintro (⟨ht, he⟩ | ⟨hh, j, hs, he⟩)
    · refine ⟨0, ?_, he⟩
      intro k hk
      exact Fin.cases (motive := fun t => t ≠ 0 → x t = y t)
        (fun h => False.elim (h rfl)) (fun j _ => congrFun ht j) k hk
    · refine ⟨j.succ, ?_, he⟩
      intro k hk
      exact Fin.cases (motive := fun t => t ≠ j.succ → x t = y t)
        (fun _ => hh) (fun l hl => hs l (fun h => hl (congrArg Fin.succ h))) k hk

theorem mem_boxNeighbours {d n : Nat} (x y : Site d n) :
    y ∈ boxNeighbours x ↔ boxAdj x y := by
  induction d with
  | zero =>
    constructor
    · intro h; simp [boxNeighbours] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ d ih =>
    rw [boxAdj_split]
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨b, hb, he⟩ := List.mem_map.mp h
        subst y
        exact Or.inl ⟨rfl, (mem_intervalSteps _ _).mp hb⟩
      · obtain ⟨z, hz, he⟩ := List.mem_map.mp h
        subst y
        exact Or.inr ⟨rfl, (ih _ _).mp hz⟩
    · rintro (⟨ht, he⟩ | ⟨hh, ht⟩)
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨y 0, (mem_intervalSteps _ _).mpr he, by rw [ht, cons_eta]⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨tail y, (ih _ _).mpr ht, by rw [hh, cons_eta]⟩))


set_option maxHeartbeats 1000000 in
private theorem cycle_step_closer {n : Nat} (hn : 3 ≤ n) {r x : Fin n} (he : r ≠ x) :
    cycleDistance r (next x) + 1 = cycleDistance r x ∨
      cycleDistance r (prev x) + 1 = cycleDistance r x := by
  have hr := r.isLt
  have hx := x.isLt
  have hne : r.val ≠ x.val := fun h => he (Fin.ext h)
  by_cases hf : x.val + 1 < n <;> by_cases hz : x.val = 0 <;>
    simp only [cycleDistance, next_val, hf, if_true, if_false] <;>
    simp only [prev_val, hz, if_true, if_false] <;> omega

theorem distance_zero_eq {d n : Nat} (r x : Site d n) (hz : distance r x = 0) :
    r = x := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    change cycleDistance (r 0) (x 0) + distance (tail r) (tail x) = 0 at hz
    have hh : r 0 = x 0 := by
      apply Classical.byContradiction
      intro hn
      have hp := cycleDistance_pos hn
      omega
    have ht := ih (tail r) (tail x) (by omega)
    calc
      r = cons (r 0) (tail r) := (cons_eta r).symm
      _ = cons (x 0) (tail x) := by rw [hh, ht]
      _ = x := cons_eta x

private theorem neighbour_closer {d n : Nat} (hn : 3 ≤ n) (r x : Site d n)
    (hp : 0 < distance r x) : ∃ y ∈ neighbours x, distance r y + 1 = distance r x := by
  induction d with
  | zero => simp [distance] at hp
  | succ d ih =>
    by_cases he : r 0 = x 0
    · have ht : 0 < distance (tail r) (tail x) := by
        simpa only [distance, he, cycleDistance_self, Nat.zero_add] using hp
      obtain ⟨z, hz, hd⟩ := ih (tail r) (tail x) ht
      refine ⟨cons (x 0) z, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
        (Or.inr (List.mem_map.mpr ⟨z, hz, rfl⟩)))), ?_⟩
      simpa only [distance, cons_zero, tail_cons, he, cycleDistance_self, Nat.zero_add] using hd
    · rcases cycle_step_closer hn he with hf | hb
      · refine ⟨cons (next (x 0)) (tail x), List.mem_cons.mpr (Or.inl rfl), ?_⟩
        simp only [distance, cons_zero, tail_cons]
        omega
      · refine ⟨cons (prev (x 0)) (tail x), List.mem_cons.mpr (Or.inr
          (List.mem_cons.mpr (Or.inl rfl))), ?_⟩
        simp only [distance, cons_zero, tail_cons]
        omega

/-- Walks of a prescribed length in the torus adjacency of the preprint. -/
inductive TorusWalk {d n : Nat} : Site d n → Nat → Site d n → Prop where
  | nil (x) : TorusWalk x 0 x
  | step {x y z k} : torusAdj x y → TorusWalk y k z → TorusWalk x (k + 1) z

theorem distance_le_walk {d n k : Nat} (hn : 3 ≤ n) {x z : Site d n}
    (hw : TorusWalk x k z) : distance x z ≤ k := by
  induction hw with
  | nil v => simp
  | @step x y z k he _ ih =>
    have ht := distance_triangle x y z
    have hs := neighbour_distance_one hn ((mem_neighbours hn x y).mpr he)
    omega

/-- The coordinate distance attains the shortest-path length on the specified graph. -/
theorem shortest_walk {d n : Nat} (hn : 3 ≤ n) (x r : Site d n) :
    TorusWalk x (distance x r) r := by
  have build : ∀ k (v : Site d n), distance r v = k → TorusWalk v k r := by
    intro k
    induction k with
    | zero =>
      intro v he
      have hv := distance_zero_eq r v he
      subst v
      exact .nil r
    | succ k ih =>
      intro v he
      obtain ⟨y, hy, hd⟩ := neighbour_closer hn r v (by omega)
      exact .step ((mem_neighbours hn v y).mp hy) (ih y (by omega))
  exact build _ x (distance_symm r x)

end Bootstrap.Backward
