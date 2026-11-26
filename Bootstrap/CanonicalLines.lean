import Bootstrap.GridProbability
import Bootstrap.LinesProbability

/-! Projection of the iid site bits onto the parallel corner lines. -/
namespace Bootstrap.Bernoulli

private def eraseIndex {k : Nat} (pos i : Fin (k+1)) (hne : i ≠ pos) : Fin k :=
  ⟨if i.val < pos.val then i.val else i.val-1, by
    have hi := i.isLt
    have hp := pos.isLt
    have h := fun e : i.val = pos.val => hne (Fin.ext e)
    split <;> omega⟩

private theorem eraseIndex_injective {k : Nat} {p i j : Fin (k+1)} (hi : i ≠ p)
    (hj : j ≠ p) (h : eraseIndex p i hi = eraseIndex p j hj) : i = j := by
  have hv := congrArg Fin.val h
  have hni : i.val ≠ p.val := fun e => hi (Fin.ext e)
  have hnj : j.val ≠ p.val := fun e => hj (Fin.ext e)
  change (if i.val < p.val then i.val else i.val-1) =
    (if j.val < p.val then j.val else j.val-1) at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

private def insertSlot {k : Nat} (pos : Fin (k+1)) (c : Bool) (s : Bits k) :
    Bits (k+1) := fun i => if h : i = pos then c else s (eraseIndex pos i h)

private theorem insertSlot_zero (c : Bool) (s : Bits k) :
    insertSlot 0 c s = prepend c s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [insertSlot]
  · simp [insertSlot, eraseIndex, Fin.succ_ne_zero, prepend]

private theorem insertSlot_succ (p : Fin (k+1)) (c t : Bool) (s : Bits k) :
    insertSlot p.succ c (prepend t s) = prepend t (insertSlot p c s) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hne : (0 : Fin (k+2)) ≠ p.succ := Fin.succ_ne_zero p |>.symm
    have he : eraseIndex p.succ 0 hne = 0 := Fin.ext (by simp [eraseIndex])
    simp [insertSlot, hne, he]
  · by_cases hj : j = p
    · subst j
      simp [insertSlot]
    · have hne : j.succ ≠ p.succ := fun e => hj (Fin.succ_inj.mp e)
      have he : eraseIndex p.succ j.succ hne = (eraseIndex p j hj).succ := by
        apply Fin.ext
        have hnj : j.val ≠ p.val := fun e => hj (Fin.ext e)
        simp only [eraseIndex, Fin.val_succ, Nat.add_lt_add_iff_right]
        split <;> omega
      simp [insertSlot, hj, hne, he]

private theorem weight_expand_slot (a b k : Nat) (p : Fin (k+1)) (E : Bits (k+1) → Prop) :
    weight a b (k+1) E =
      b*weight a b k (fun s => E (insertSlot p false s)) +
      a*weight a b k (fun s => E (insertSlot p true s)) := by
  induction k with
  | zero =>
    have he : p = 0 := Fin.ext (by have := p.isLt; omega)
    subst p
    change b*weight a b 0 (fun s => E (prepend false s)) + a*weight a b 0 (fun s => E (prepend true s)) = _
    congr 1 <;> congr 1 <;> apply congrArg (weight a b 0) <;> funext s <;> rw [insertSlot_zero]
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) p
    · simp only [insertSlot_zero, weight]
    · change b*weight a b (k+1) (fun s => E (prepend false s)) +
        a*weight a b (k+1) (fun s => E (prepend true s)) = _
      rw [ih j (fun s => E (prepend false s)), ih j (fun s => E (prepend true s))]
      simp only [weight, insertSlot_succ, Nat.mul_add]
      ac_rfl

/-- Projecting iid bits along any injection yields the iid law on those bits.
The extra factor is the total weight of the unused coordinates. -/
theorem weight_projection (a b m k : Nat) (f : Fin m → Fin k)
    (hf : ∀ i j, f i = f j → i = j) (E : Bits m → Prop) :
    weight a b k (fun s => E (fun i => s (f i))) =
      weight a b m E * (a+b)^(k-m) := by
  induction m generalizing k with
  | zero =>
    have hu (s : Bits k) : (fun i : Fin 0 => s (f i)) = (fun i => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    by_cases h : E (fun i => Fin.elim0 i) <;> simp [hu, h, weight]
  | succ m ih =>
    cases k with
    | zero => exact Fin.elim0 (f 0)
    | succ k =>
      let p := f 0
      have hne (i : Fin m) : f i.succ ≠ p := fun e => Fin.succ_ne_zero i (hf _ _ e)
      let g (i : Fin m) := eraseIndex p (f i.succ) (hne i)
      have hg (i j : Fin m) (e : g i = g j) : i = j :=
        Fin.succ_inj.mp (hf _ _ (eraseIndex_injective (hne i) (hne j) e))
      have proj (s : Bits k) (c : Bool) :
          (fun i => insertSlot p c s (f i)) = prepend c (fun i => s (g i)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change insertSlot p c s p = c
          simp [insertSlot]
        · simp [insertSlot, hne j, g]
      rw [weight_expand_slot a b k p]
      simp only [proj]
      rw [ih k g hg (fun s => E (prepend false s)), ih k g hg (fun s => E (prepend true s))]
      simp only [weight, Nat.add_sub_add_right, Nat.add_mul]
      ac_rfl

private def headIndex (r n : Nat) (j : Fin n) : Fin (r+n) :=
  ⟨j.val, by have := j.isLt; omega⟩

private def tailIndex (r n : Nat) (i : Fin r) : Fin (r+n) :=
  ⟨n+i.val, by have := i.isLt; omega⟩

private theorem read_after {r : Nat} (n : Nat) (x : Bits (r+n)) (i : Fin r) :
    afterLine n x i = x (tailIndex r n i) := by
  induction n with
  | zero => simp [afterLine, tailIndex]
  | succ n ih =>
    change afterLine n (lineTail x) i = _
    rw [ih]
    apply congrArg x
    apply Fin.ext
    simp [tailIndex, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem read_head {r : Nat} (n : Nat) (x : Bits (r+n)) (j : Fin n) :
    lineSite n x j = x (headIndex r n j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact ih (lineTail x) j

/-- Locate the row and column of a bit in the corner-line layout. -/
def rowCol (n : Nat) : (m : Nat) → Fin (lineLayout 0 n m) → Fin m × Fin n
  | 0, p => Fin.elim0 p
  | m+1, p =>
    if h : p.val < n then (0, ⟨p.val,h⟩)
    else
      let q : Fin (lineLayout 0 n m) := ⟨p.val-n, by
        have hp : p.val < lineLayout 0 n m + n := p.isLt
        omega⟩
      let ij := rowCol n m q
      (ij.1.succ, ij.2)

theorem rowCol_inj (n m : Nat) (x y : Fin (lineLayout 0 n m))
    (he : rowCol n m x = rowCol n m y) : x = y := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m ih =>
    have hx' : x.val < lineLayout 0 n m + n := x.isLt
    have hy' : y.val < lineLayout 0 n m + n := y.isLt
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · have h := congrArg (fun ij => ij.2.val) he
      simpa [rowCol, hx, hy, Fin.ext_iff] using h
    · have h := congrArg (fun ij => ij.1.val) he
      simp [rowCol, hx, hy] at h
    · have h := congrArg (fun ij => ij.1.val) he
      simp [rowCol, hx, hy] at h
    · let u : Fin (lineLayout 0 n m) := ⟨x.val-n, by omega⟩
      let v : Fin (lineLayout 0 n m) := ⟨y.val-n, by omega⟩
      have hh : rowCol n m u = rowCol n m v := by
        apply Prod.ext
        · apply Fin.succ_inj.mp
          simpa [rowCol,hx,hy,u,v] using congrArg Prod.fst he
        · simpa [rowCol,hx,hy,u,v] using congrArg Prod.snd he
      have huv := congrArg Fin.val (ih u v hh)
      change x.val-n = y.val-n at huv
      apply Fin.ext
      omega

theorem lineBit_picture (n m : Nat) (f : Fin m → Fin n → Bool) (i : Fin m) (j : Fin n) :
    lineBit 0 n m (fun p => f (rowCol n m p).1 (rowCol n m p).2) i j = f i j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change lineSite n _ j = _
      rw [read_head]
      simp [rowCol, headIndex, j.isLt]
    · change lineBit 0 n m (afterLine n _) i j = _
      have hs : afterLine n (fun p => f (rowCol n (m+1) p).1 (rowCol n (m+1) p).2) =
          (fun p => f (rowCol n m p).1.succ (rowCol n m p).2) := by
        funext p
        rw [read_after]
        have hh : ¬ n+p.val<n := by omega
        simp [rowCol, tailIndex, hh]
      exact (congrArg (fun s => lineBit 0 n m s i j) hs).trans (ih (fun z => f z.succ) i)

private def onCorner {d n : Nat} (c : Site d n) (j : Fin n) : Site (d+1) n :=
  fun i => if h : i.val < d then c ⟨i.val,h⟩ else j

private theorem onCorner_fixed {d n : Nat} (c : Site d n) (j : Fin n) :
    Box.OnLine c (onCorner c j) := by
  intro i
  simp [onCorner, i.isLt]

private theorem onCorner_last {d n : Nat} (c : Site d n) (j : Fin n) :
    onCorner c j (Fin.last d) = j := by simp [onCorner]

private theorem onCorner_unique {d n : Nat} (c : Site d n) (x : Site (d+1) n)
    (hx : Box.OnLine c x) : onCorner c (x (Fin.last d)) = x := by
  funext i
  by_cases hi : i.val < d
  · let a : Fin d := ⟨i.val,hi⟩
    have he : a.castSucc = i := Fin.ext rfl
    exact he ▸ (onCorner_fixed c (x (Fin.last d)) a).trans (hx a).symm
  · have he : i = Fin.last d := Fin.ext (by have := i.isLt; change i.val=d; omega)
    subst i
    exact onCorner_last _ _

/-- Index of a vertex in the canonical enumeration of the grid. -/
noncomputable def siteIndex {d n : Nat} (x : Site d n) : Fin (sites n d).length :=
  Classical.choose (List.mem_iff_get.mp (mem_sites x))

theorem siteIndex_spec {d n : Nat} (x : Site d n) :
    (sites n d)[siteIndex x] = x :=
  Classical.choose_spec (List.mem_iff_get.mp (mem_sites x))

theorem seeded_index {d n : Nat} (x : Site d n) (s : Bits (sites n d).length)
    (h : seedsOn (sites n d) s x) : s (siteIndex x) = true := by
  obtain ⟨i,hi,hs⟩ := h
  have hpair := List.pairwise_iff_getElem.mp (sites_nodup n d)
  have he : (sites n d)[i] = (sites n d)[siteIndex x] := hi.trans (siteIndex_spec x).symm
  have eq : i = siteIndex x := by
    apply Fin.ext
    apply Classical.byContradiction
    intro hn
    by_cases less : i.val < (siteIndex x).val
    · exact (hpair _ _ i.isLt (siteIndex x).isLt less) he
    · have gt : (siteIndex x).val < i.val := by omega
      exact (hpair _ _ (siteIndex x).isLt i.isLt gt) he.symm
  exact eq ▸ hs

theorem seedsOn_iff_siteIndex {d n : Nat} (x : Site d n) (s : Bits (sites n d).length) :
    seedsOn (sites n d) s x ↔ s (siteIndex x) = true :=
  ⟨seeded_index x s, fun h => ⟨siteIndex x, siteIndex_spec x, h⟩⟩

/-- Equation (empty-lines) for the canonical iid sample used to define
`Bootstrap.fillWeight`. The box dimension is `d+1`. At rational density
`a/(a+b)`, this gives filling probability at most `(1-(b/(a+b))^n)^(2^d)`.
The final factor accounts for the sites outside the selected lines. -/
theorem box_fillWeight_empty_lines (a b d n : Nat) (hn : 2 ≤ n) :
    fillWeight (boxAdj (d := d+1) (n := n)) a b ≤
      ((a+b)^n-b^n)^(2^d) * (a+b)^(n^(d+1)-n*(2^d)) := by
  let L := lineLayout 0 n (2^d)
  let cols := cornerOfLabel n hn d
  let place (i : Fin (2^d)) (j : Fin n) := onCorner (cols i) j
  let index (p : Fin L) := siteIndex (place (rowCol n (2^d) p).1 (rowCol n (2^d) p).2)
  have hi (p q : Fin L) (e : index p = index q) : p = q := by
    let c := rowCol n (2^d) p
    let c' := rowCol n (2^d) q
    have eq : place c.1 c.2 = place c'.1 c'.2 :=
      (siteIndex_spec _).symm.trans ((congrArg (fun j => (sites n (d+1))[j]) e).trans (siteIndex_spec _))
    apply rowCol_inj
    apply Prod.ext
    · have same : cols c.1 = cols c'.1 := by
        funext j
        exact (onCorner_fixed _ _ j).symm.trans
          ((congrFun eq j.castSucc).trans (onCorner_fixed _ _ j))
      exact (cornerLabel_inverse n hn d c.1).symm.trans
        ((congrArg (cornerLabel d) same).trans (cornerLabel_inverse n hn d c'.1))
    · exact (onCorner_last _ _).symm.trans
        ((congrFun eq (Fin.last d)).trans (onCorner_last _ _))
  have hle : fillWeight (boxAdj (d := d+1) (n := n)) a b ≤
      weight a b (sites n (d+1)).length
        (fun s => allLinesSeeded 0 n (2^d) (fun p => s (index p))) := by
    apply weight_mono
    intro s hfill
    apply allLinesSeeded_of_hit
    intro i
    obtain ⟨x,hx,hs⟩ := Box.filling_hits_corner_lines (by omega : 0<n)
      (cornerOfLabel_isCorner n hn d i) hfill
    let j := x (Fin.last d)
    refine ⟨j, ?_⟩
    have eq := lineBit_picture n (2^d) (fun i j => s (siteIndex (place i j))) i j
    exact eq.trans (by
      change s (siteIndex (onCorner (cols i) (x (Fin.last d)))) = true
      rw [onCorner_unique _ _ hx]
      exact seeded_index _ _ hs)
  rw [weight_projection a b L _ index hi, weight_allLinesSeeded] at hle
  simpa [L, sites_length, lineLayout_eq] using hle

end Bootstrap.Bernoulli
