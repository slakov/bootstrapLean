import Bootstrap.CornerEdges
import Bootstrap.LocalIndependence

/-! Conditional law of empty edge-lines on the actual iid box sites. -/
namespace Bootstrap.CornerEdges

open Bootstrap.Bernoulli Bootstrap.Witness Bootstrap.LocalIndependence

abbrev Input (d n : Nat) := Bits (sites n (d+1)).length

def interiorEmpty {d n : Nat} (hn : 2≤n) (e : Line d) (s : Input d n) : Prop :=
  ∀ j : Fin (n-2), s (siteIndex (point hn e (interior hn j))) = false

def empty {d n : Nat} (hn : 2≤n) (e : Line d) (s : Input d n) : Prop :=
  ∀ z : Fin n, s (siteIndex (point hn e z)) = false

def exposed {d n : Nat} (c : Site (d+1) n → Bool) (s : Input d n) : Prop :=
  ∀ x, Box.IsCorner x → s (siteIndex x) = c x

def eligible {d n : Nat} (hn : 2≤n) (c : Site (d+1) n → Bool) (e : Line d) : Bool :=
  !(c (point hn e (low hn)) || c (point hn e (high hn)))

def activeLines {d n : Nat} (hn : 2≤n) (c : Site (d+1) n → Bool) : List (Line d) :=
  (lines d).filter (eligible hn c)

noncomputable def emptyCount {d n : Nat} (hn : 2≤n) (s : Input d n) :=
  countOn (fun e => empty hn e s) (lines d)

private theorem cls {n : Nat} (hn : 2≤n) (z : Fin n) :
    z=low hn ∨ z=high hn ∨ ∃ j, z=interior hn j := by
  have hz := z.isLt
  by_cases h : z.val=0
  · exact Or.inl (Fin.ext h)
  by_cases h' : z.val=n-1
  · exact Or.inr (Or.inl (Fin.ext h'))
  exact Or.inr (Or.inr ⟨⟨z.val-1,by omega⟩,Fin.ext (by change z.val=z.val-1+1; omega)⟩)

private theorem empty_conditioned {d n : Nat} (hn : 2≤n) (c : Site (d+1) n → Bool) (s : Input d n)
    (hc : exposed c s) (e : Line d) : empty hn e s ↔ eligible hn c e = true ∧ interiorEmpty hn e s := by
  have loEnd := hc _ (end_is_corner (e := e) (Or.inl rfl : OnEnd hn e (point hn e (low hn))))
  have hiEnd := hc _ (end_is_corner (e := e) (Or.inr rfl : OnEnd hn e (point hn e (high hn))))
  have flags : eligible hn c e = true ↔ c (point hn e (low hn)) = false ∧ c (point hn e (high hn))=false := by
    simp [eligible]
  constructor
  · intro he
    exact ⟨flags.mpr ⟨loEnd.symm.trans (he _),hiEnd.symm.trans (he _)⟩,fun j => he _⟩
  · rintro ⟨yes,inside⟩ z
    rcases cls hn z with rfl | rfl | ⟨j,rfl⟩
    · exact loEnd.trans (flags.mp yes).1
    · exact hiEnd.trans (flags.mp yes).2
    · exact inside j

private theorem count_filter {V : Type} (xs : List V) (p : V → Bool) (Q : V → Prop) :
    countOn Q (xs.filter p) = countOn (fun e => p e = true ∧ Q e) xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases a : p x <;> by_cases b : Q x <;> simp [countOn,a,b,ih]

theorem count_when_exposed {d n : Nat} (hn : 2≤n) (c : Site (d+1) n → Bool) (s : Input d n)
    (hc : exposed c s) : emptyCount hn s = countOn (fun e => interiorEmpty hn e s) (activeLines hn c) := by
  unfold emptyCount activeLines
  rw [count_filter]
  exact countOn_congr _ (fun e _ => empty_conditioned hn c s hc e)

private theorem emptyBlock_test {r : Nat} (n : Nat) (x : Bits (r+n)) :
    emptyLineBit n x = true ↔ ∀ j, lineSite n x j = false := by
  induction n with
  | zero => exact ⟨fun _ j => Fin.elim0 j,fun _ => rfl⟩
  | succ n ih =>
    cases h : x 0 with
    | false =>
      simp only [emptyLineBit,h,Bool.false_eq_true,if_false]
      rw [ih]
      exact ⟨fun hh => Fin.cases h hh,fun hh j => hh j.succ⟩
    | true =>
      simp only [emptyLineBit,h,if_true,Bool.false_eq_true]
      exact ⟨False.elim,fun hh => by have := hh 0; change x 0 = false at this; simp [h] at this⟩

private theorem emptyBits_test {e n m : Nat} (s : Bits (lineLayout e n m)) (i : Fin m) :
    emptyLineBits e n m s i = true ↔ ∀ j, lineBit e n m s i j = false := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    exact Fin.cases (emptyBlock_test n s) (fun j => ih (afterLine n s) j) i

private theorem uniq_get {V : Type} (xs : List V) (hu : xs.Nodup)
    {i j : Fin xs.length} (eq : xs[i]=xs[j]) : i=j := by
  have h := List.pairwise_iff_getElem.mp hu
  apply Fin.ext
  by_cases hi : i.val < j.val
  · exact (h _ _ i.isLt j.isLt hi eq).elim
  by_cases hj : j.val < i.val
  · exact (h _ _ j.isLt i.isLt hj eq.symm).elim
  omega

private theorem index_inj {d n : Nat} {x y : Site d n} (h : siteIndex x=siteIndex y) : x=y :=
  (siteIndex_spec x).symm.trans ((congrArg (fun i : Fin (sites n d).length => (sites n d)[i]) h).trans
    (siteIndex_spec y))

/-- Any fixed list of distinct lines has independent empty-interior indicators
with common probability `(b/(a+b))^(n-2)`. Other sites are integrated out. -/
theorem interior_law {d n : Nat} (hn : 2≤n) (a b : Nat) (xs : List (Line d)) (hu : xs.Nodup)
    (test : Nat → Prop) :
    let k := (sites n (d+1)).length
    let m := xs.length
    weight a b k (fun s => test (countOn (fun e => interiorEmpty hn e s) xs)) =
      weight (b^(n-2)) ((a+b)^(n-2)-b^(n-2)) m (fun bits => test (ones m bits)) *
        (a+b)^(k-lineLayout 0 (n-2) m) := by
  classical
  let r := n-2
  let m := xs.length
  let k := (sites n (d+1)).length
  let row := rowCol r m
  let idx (p : Fin (lineLayout 0 r m)) := siteIndex (point hn xs[(row p).1] (interior hn (row p).2))
  have inj i j (h : idx i=idx j) : i=j := by
    have split := interior_injective hn (index_inj h)
    exact rowCol_inj r m i j (Prod.ext (uniq_get xs hu split.1) split.2)
  let Q (u : Bits (lineLayout 0 r m)) := test (ones m (emptyLineBits 0 r m u))
  have events (s : Input d n) : Q (fun i => s (idx i)) ↔
      test (countOn (fun e => interiorEmpty hn e s) xs) := by
    let mask (e : Line d) := decide (interiorEmpty hn e s)
    have eq : emptyLineBits 0 r m (fun i => s (idx i)) = fun i => mask xs[i] := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [emptyBits_test]
      simp only [mask,decide_eq_true_eq]
      have read (j : Fin r) := lineBit_picture r m
        (fun i j => s (siteIndex (point hn xs[i] (interior hn j)))) i j
      constructor
      · intro yes j
        exact (read j).symm.trans (yes j)
      · intro yes j
        exact (read j).trans (yes j)
    dsimp only [Q]
    rw [eq,ones_on_list]
    simp only [mask,decide_eq_true_eq]
  change weight a b k _ = _
  rw [weight_congr (fun s => (events s).symm),weight_projection _ _ _ _ idx inj,show weight a b (lineLayout 0 r m) Q =
    weight (b^r) ((a+b)^r-b^r) m (fun u => test (ones m u)) by
      simpa only [Q,Nat.pow_zero,Nat.mul_one] using weight_emptyLineBits a b 0 r m (fun u => test (ones m u))]

/-- Conditional on every corner bit, the number of empty corner lines has the
binomial law with `activeLines.length` trials and success probability
`(b/(a+b))^(n-2)`. Cross multiplication includes zero-mass corner states. -/
theorem conditional_empty_count {d n : Nat} (hn : 2≤n) (a b : Nat)
    (c : Site (d+1) n → Bool) (test : Nat → Prop) :
    let k := (sites n (d+1)).length
    let m := (activeLines hn c).length
    weight a b k (fun s => exposed c s ∧ test (emptyCount hn s))*(a+b)^k =
      weight a b k (exposed c) *
        (weight (b^(n-2)) ((a+b)^(n-2)-b^(n-2)) m (fun u => test (ones m u)) *
          (a+b)^(k-lineLayout 0 (n-2) m)) := by
  let xs := activeLines hn c
  let k := (sites n (d+1)).length
  let G (s : Input d n) := test (countOn (fun e => interiorEmpty hn e s) xs)
  have ge (s : Input d n) : exposed c s ∧ test (emptyCount hn s) ↔ exposed c s ∧ G s := by
    constructor <;> intro ⟨hc,ht⟩
    · exact ⟨hc,(congrArg test (count_when_exposed hn c s hc)).mp ht⟩
    · exact ⟨hc,(congrArg test (count_when_exposed hn c s hc)).mpr ht⟩
  let corners (i : Fin k) := Box.IsCorner (sites n (d+1))[i]
  have left : DependsOn (exposed c) corners := by
    intro s u he
    have ag (x : Site (d+1) n) (hx : Box.IsCorner x) := he (siteIndex x)
      (show corners (siteIndex x) by exact (congrArg Box.IsCorner (siteIndex_spec x)).mpr hx)
    exact ⟨fun hs x hx => (ag x hx).symm.trans (hs x hx),fun hu x hx => (ag x hx).trans (hu x hx)⟩
  have right : DependsOn G (fun i => ¬corners i) := by
    intro s u he
    have eq (e : Line d) : interiorEmpty hn e s ↔ interiorEmpty hn e u := by
      have agree (j : Fin (n-2)) := he (siteIndex (point hn e (interior hn j)))
        (by intro h; exact interior_not_corner hn e j ((congrArg Box.IsCorner (siteIndex_spec _)).mp h))
      exact ⟨fun h j => (agree j).symm.trans (h j),fun h j => (agree j).trans (h j)⟩
    exact iff_of_eq (congrArg test (countOn_congr xs (fun e _ => eq e)))
  change weight a b k _ * (a+b)^k = _
  rw [weight_congr ge,disjoint_factor left right (fun _ h f => f h)]
  exact congrArg (weight a b k (exposed c) * ·) (interior_law hn a b xs
    (List.Nodup.sublist List.filter_sublist (lines_nodup d)) test)

end Bootstrap.CornerEdges
