import Bootstrap.AdjacentGeometry
import Bootstrap.FirstRound

/-! Exact finite two-site term for the late infection probability. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward

private structure Parts (V : Type) where
  both : List V
  left : List V
  right : List V

open Classical in
private noncomputable def nearby {d n : Nat} (x y : Site d n) : Parts (Site d n) :=
  let verts := sites n d
  ⟨verts.filter (fun z=>decide (torusAdj x z ∧ torusAdj y z)),
   verts.filter (fun z=>decide (torusAdj x z ∧ z≠y ∧ ¬torusAdj y z)),
   verts.filter (fun z=>decide (torusAdj y z ∧ z≠x ∧ ¬torusAdj x z))⟩

private theorem in_both {d n : Nat} (x y z : Site d n) :
    z∈(nearby x y).both ↔ torusAdj x z ∧ torusAdj y z := by classical simp [nearby,mem_sites]
private theorem in_left {d n : Nat} (x y z : Site d n) :
    z∈(nearby x y).left ↔ torusAdj x z ∧ z≠y ∧ ¬torusAdj y z := by classical simp [nearby,mem_sites]
private theorem in_right {d n : Nat} (x y z : Site d n) :
    z∈(nearby x y).right ↔ torusAdj y z ∧ z≠x ∧ ¬torusAdj x z := by classical simp [nearby,mem_sites]

private theorem disjoint_points {d n : Nat} {x y : Site d n} (xy : torusAdj x y) :
    (x::y::((nearby x y).both ++ (nearby x y).left ++ (nearby x y).right)).Nodup := by
  classical
  have xx := torusAdj_irrefl x
  have yy := torusAdj_irrefl y
  have ne : x≠y := fun e=>xx (e.symm ▸ xy)
  have a : (nearby x y).both.Nodup := List.Nodup.sublist List.filter_sublist (sites_nodup n d)
  have b : (nearby x y).left.Nodup := List.Nodup.sublist List.filter_sublist (sites_nodup n d)
  have c : (nearby x y).right.Nodup := List.Nodup.sublist List.filter_sublist (sites_nodup n d)
  simp only [List.nodup_cons,List.nodup_append,List.mem_cons,List.mem_append,in_both,in_left,in_right]
  grind

private theorem partition_x {d n : Nat} {x y : Site d n} (xy : torusAdj x y) (z : Site d n) :
    z ∈ y::((nearby x y).both++(nearby x y).left) ↔ torusAdj x z := by
  classical
  simp only [List.mem_cons,List.mem_append,in_both,in_left]
  grind
private theorem partition_y {d n : Nat} {x y : Site d n} (xy : torusAdj x y) (z : Site d n) :
    z ∈ x::((nearby x y).both++(nearby x y).right) ↔ torusAdj y z := by
  classical
  have := torusAdj_symm xy
  simp only [List.mem_cons,List.mem_append,in_both,in_right]
  grind

private theorem part_nodup_x {d n : Nat} {x y : Site d n} (xy : torusAdj x y) :
    (y::((nearby x y).both++(nearby x y).left)).Nodup := by
  have h := disjoint_points xy
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at *
  grind
private theorem part_nodup_y {d n : Nat} {x y : Site d n} (xy : torusAdj x y) :
    (x::((nearby x y).both++(nearby x y).right)).Nodup := by
  have h := disjoint_points xy
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at *
  grind

private theorem same_count {V : Type} (x : V) (A : V → Prop) {L R : List V}
    (nodupL : L.Nodup) (nodupR : R.Nodup) (same : ∀ z, z∈L ↔ z∈R) :
    countOn A L = countOn A R := by
  exact Nat.le_antisymm (Concentration.transfer_count x nodupL (fun z hz p=>⟨(same z).mp hz,p⟩))
    (Concentration.transfer_count x nodupR (fun z hz p=>⟨(same z).mpr hz,p⟩))

private theorem part_lengths {d n : Nat} (hn : 3≤n) {x y : Site d n} (xy : torusAdj x y) :
    let D := nearby x y
    let tau : Nat := if n=3 then 1 else 0
    D.both.length=tau ∧ D.left.length=2*d-1-tau ∧ D.right.length=2*d-1-tau := by
  let D := nearby x y
  have xmem := fun z=> (partition_x xy z).trans (mem_neighbours hn x z).symm
  have ymem := fun z=> (partition_y xy z).trans (mem_neighbours hn y z).symm
  have lx := same_count x (fun _=>True) (part_nodup_x xy) (neighbours_nodup hn x) xmem
  have ly := same_count y (fun _=>True) (part_nodup_y xy) (neighbours_nodup hn y) ymem
  simp only [Concentration.count_true, List.length_cons, List.length_append, neighbours_length] at lx ly
  have nd : D.both.Nodup := List.Nodup.sublist List.filter_sublist (sites_nodup n d)
  have lhs := Concentration.transfer_count x (P:=fun _=>True) (Q:=torusAdj y) (ys:=neighbours x)
    nd (fun z hh _=>⟨(mem_neighbours hn x z).mpr ((in_both _ _ _).mp hh).1,((in_both _ _ _).mp hh).2⟩)
  have rhs := Concentration.transfer_count x (P:=torusAdj y) (Q:=fun _=>True) (ys:=D.both)
    (neighbours_nodup hn x) (fun z hz hh=>⟨(in_both _ _ _).mpr ⟨(mem_neighbours hn x z).mp hz,hh⟩,trivial⟩)
  rw [Concentration.count_true,adjacent_common_count hn xy] at lhs rhs
  dsimp only at *
  change D.both.length + D.left.length + 1 = 2*d at lx
  change D.both.length + D.right.length + 1 = 2*d at ly
  change D.both.length=_ ∧ D.left.length=_ ∧ D.right.length=_
  omega

private def wordMoment (a b L : Nat) (f : List Bool → Nat) :=
  weightedValue a b L (fun s=> f (List.ofFn s))

private theorem moment_succ (a b L : Nat) (f : List Bool → Nat) :
    wordMoment a b (L+1) f = b*wordMoment a b L (fun s=>f (false::s)) +
      a*wordMoment a b L (fun s=>f (true::s)) := by
  simp only [wordMoment,weightedValue,List.ofFn_succ,prepend_zero,prepend_succ]

private theorem moment_zero (a b L : Nat) : wordMoment a b L (fun _=>0)=0 := by
  induction L with
  | zero => rfl
  | succ L ih => rw [moment_succ,ih]; simp

private theorem moment_split (a b m n : Nat) (f : List Bool → Nat) :
    wordMoment a b (m+n) f =
    wordMoment a b m (fun u=>wordMoment a b n (fun v=>f (u++v))) := by
  induction m generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add,moment_succ,moment_succ a b m,ih (fun s=>f (false::s)),ih (fun s=>f (true::s))]
    rfl

private theorem moment_congr (a b n : Nat) {f g : List Bool → Nat}
    (h : ∀ s, s.length=n → f s=g s) : wordMoment a b n f=wordMoment a b n g := by
  apply congrArg (weightedValue a b n)
  funext s
  exact h _ List.length_ofFn

private theorem bits_count (n : Nat) (s : Bits n) : (List.ofFn s).count true = ones n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases h : s 0 <;> simp [List.ofFn_succ,ones,h,ih,Nat.add_comm]

private theorem scaled_indicator (a b n Q : Nat) (E : Bits n → Prop) [∀ s, Decidable (E s)] :
    weightedValue a b n (fun s=>if E s then Q else 0) = Q*weight a b n E := by
  induction n with
  | zero => by_cases h : E (fun i => Fin.elim0 i) <;> simp [weightedValue, weight,h]
  | succ n ih =>
    simp only [weightedValue,weight]
    rw [ih (fun s=>E (prepend false s)),ih (fun s=>E (prepend true s)),Nat.mul_add]
    ac_rfl

private def wordEvent (d c l : Nat) : List Bool → Prop
  | false::false::bits =>
    let z := (bits.take c).count true
    z + ((bits.drop c).take l).count true + 1 = d ∧
      d ≤ z + ((bits.drop c).drop l).count true
  | _ => False

private theorem word_event_join (d : Nat) (cs ls rs : List Bool) :
    wordEvent d cs.length ls.length (false::false::(cs++ls++rs)) ↔
      cs.count true+ls.count true+1=d ∧ d≤cs.count true+rs.count true := by
  simp [wordEvent,List.append_assoc]

/-- The numerators of the two independent private-neighbour tests when
there are already `z` infected common neighbours. -/
noncomputable def pairPrivateWeight (a b d m z : Nat) : Nat :=
  weight a b m (fun s=>z+ones m s+1=d) * binomialTailWeight a b m (d-z)

private theorem word_pair_weight (a b d c m : Nat) :
    weight a b (c+m+m+2) (fun s=>wordEvent d c m (List.ofFn s)) =
      b^2 * weightedValue a b c (fun s=>pairPrivateWeight a b d m (ones c s)) := by
  classical
  rw [← weightedValue_indicator]
  change wordMoment a b ((c+m+m)+1+1) (fun w=>if wordEvent d c m w then 1 else 0) = _
  rw [moment_succ, moment_succ a b (c+m+m)]
  simp only [wordEvent, ↓reduceIte, moment_zero, Nat.mul_zero, Nat.add_zero]
  have split : c+m+m=c+(m+m) := Nat.add_assoc _ _ _
  rw [split,moment_split]
  have eq : wordMoment a b c (fun cs => wordMoment a b (m+m) (fun rest =>
        if wordEvent d c m (false::false::(cs++rest)) then 1 else 0)) =
      weightedValue a b c (fun s=>pairPrivateWeight a b d m (ones c s)) := by
    rw [show (fun s=>pairPrivateWeight a b d m (ones c s)) = (fun s=>pairPrivateWeight a b d m ((List.ofFn s).count true)) by funext s; rw [bits_count]]
    change wordMoment a b c _ = wordMoment a b c (fun cs=>pairPrivateWeight a b d m (cs.count true))
    apply moment_congr
    intro cs hcs
    rw [moment_split]
    change weightedValue a b m (fun ls=>wordMoment a b m (fun rs=>
        if wordEvent d c m (false::false::(cs++(List.ofFn ls++rs))) then 1 else 0)) = _
    let E := fun ls=>cs.count true + ones m ls+1=d
    let Q := binomialTailWeight a b m (d-cs.count true)
    have inner (ls : Bits m) : wordMoment a b m (fun rs=>
        if wordEvent d c m (false::false::(cs++(List.ofFn ls++rs))) then 1 else 0) =
        (if E ls then Q else 0) := by
      have hh (rs : List Bool) : wordEvent d c m (false::false::(cs++(List.ofFn ls++rs))) ↔
          E ls ∧ d-cs.count true≤rs.count true := by
        have w := word_event_join d cs (List.ofFn ls) rs
        rw [hcs,List.length_ofFn,List.append_assoc,bits_count] at w
        simpa only [E,Nat.sub_le_iff_le_add, Nat.add_comm (cs.count true)] using w
      by_cases h : E ls
      · simp only [hh,h,true_and,if_pos]
        dsimp only [Q,wordMoment,binomialTailWeight]
        simp only [bits_count]
        simpa only [Nat.one_mul] using scaled_indicator a b m 1 (fun s=>d-cs.count true≤ones m s)
      · simp only [hh,h,false_and,if_false,moment_zero]
    simp only [inner]
    change weightedValue a b m (fun s=>if E s then Q else 0) = _
    rw [scaled_indicator]
    exact Nat.mul_comm _ _
  change b*(b*wordMoment a b c (fun cs=>wordMoment a b (m+m) (fun rest=>
    if wordEvent d c m (false::false::(cs++rest)) then 1 else 0))) = _
  rw [eq,Nat.pow_two]
  ac_rfl

private theorem count_append {V : Type} (A : V → Prop) (u v : List V) :
    countOn A (u++v) = countOn A u + countOn A v := by
  induction u with
  | nil => simp [countOn]
  | cons x xs ih => by_cases h : A x <;> simp [countOn,h,ih,Nat.add_assoc]

private theorem word_map {V : Type} (v : List V) (f : V → Bool) :
    List.ofFn (fun i : Fin v.length=>f v[i])=v.map f := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    rw [List.ofFn_succ]
    exact congrArg (List.cons (f x)) ih

private theorem physical_word {d n : Nat} (hn : 3≤n) {x y : Site d n} (xy : torusAdj x y)
    (s : Bits (sites n d).length) :
    let D := nearby x y
    let near := x::y::(D.both++D.left++D.right)
    PairEvent (seedsOn (sites n d) s) x y ↔
      wordEvent d D.both.length D.left.length
        (List.ofFn (fun i : Fin near.length=>s (siteIndex near[i]))) := by
  let D := nearby x y
  let B := fun z=>s (siteIndex z)
  let A := seedsOn (sites n d) s
  have c (v : List (Site d n)) : (v.map B).count true=countOn A v := by
    rw [←word_map,bits_count,ones_on_list]
    exact countOn_congr _ (fun z _ => (seedsOn_iff_siteIndex z s).symm)
  have xx := same_count x A (part_nodup_x xy) (neighbours_nodup hn x)
    (fun z=>(partition_x xy z).trans (mem_neighbours hn x z).symm)
  have yy := same_count y A (part_nodup_y xy) (neighbours_nodup hn y)
    (fun z=>(partition_y xy z).trans (mem_neighbours hn y z).symm)
  dsimp only
  rw [word_map (x::y::(D.both++D.left++D.right)) B]
  change PairEvent A x y ↔ wordEvent d D.both.length D.left.length
    ((x::y::(D.both++D.left++D.right)).map B)
  simp only [List.map_cons,List.map_append]
  have hx : A x ↔ B x=true := seedsOn_iff_siteIndex x s
  have hy : A y ↔ B y=true := seedsOn_iff_siteIndex y s
  rw [PairEvent,←xx,←yy]
  simp only [countOn]
  change (torusAdj x y ∧ ¬A x ∧ ¬A y ∧
    _ ∧ _) ↔ _
  rw [count_append,count_append,hx,hy]
  cases bx : B x <;> cases byy : B y
  · have w:=word_event_join d (D.both.map B) (D.left.map B) (D.right.map B)
    simp only [List.length_map,c] at w
    rw [w]
    simp [xy,D]
  all_goals simp [wordEvent]

/-- Exact canonical iid mass of the oriented adjacent-pair event.
The common-neighbour count has one Bernoulli trial on the ternary torus
and zero on every larger torus. The two private counts have independent
binomial laws of degree `2*d-1-tau`. -/
theorem adjacent_pair_weight (a b : Nat) {d n : Nat} (hn : 3≤n) {x y : Site d n}
    (xy : torusAdj x y) :
    let tau : Nat := if n=3 then 1 else 0
    let m := 2*d-1-tau
    weight a b (sites n d).length (fun s=>PairEvent (seedsOn (sites n d) s) x y) =
      b^2 * weightedValue a b tau (fun s=>pairPrivateWeight a b d m (ones tau s)) *
        (a+b)^(n^d-(tau+m+m+2)) := by
  let D := nearby x y
  let near := x::y::(D.both++D.left++D.right)
  let E (s : Bits near.length) := wordEvent d D.both.length D.left.length (List.ofFn s)
  let f (i : Fin near.length) := siteIndex near[i]
  calc
    _ = weight a b (sites n d).length (fun s=>E (fun i=>s (f i))) :=
      weight_congr (physical_word hn xy)
    _ = weight a b near.length E * (a+b)^((sites n d).length-near.length) :=
      weight_projection _ _ _ _ _ (sample_indices_injective near (disjoint_points xy)) E
    _ = _ := by
      obtain ⟨hc,hl,hr⟩:=part_lengths hn xy
      let test (k c m : Nat) := weight a b k (fun s=>wordEvent d c m (List.ofFn s))
      change test near.length D.both.length D.left.length * (a+b)^((sites n d).length-near.length) = _
      simp only [near,D,List.length_cons,List.length_append,hc,hl,hr,sites_length]
      exact congrArg (fun w=>w * _) (word_pair_weight a b d _ _)

end Bootstrap.LateInfections
