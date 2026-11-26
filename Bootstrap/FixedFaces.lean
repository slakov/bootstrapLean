import Bootstrap.FaceTranslation

/-! Failure on a fixed-dimensional face. In dimension one the active
interval fills as soon as one of its interior seeds, private marks, or two
axial exterior seeds is present. -/
namespace Bootstrap.FixedFaces

open Faces Bernoulli Growth

private theorem weight_zeros (a b k : Nat) :
    weight a b k (fun s => ∀ i, s i = false) = b^k := by
  induction k with
  | zero => simp [weight]; intro i; exact Fin.elim0 i
  | succ k ih =>
    have same : (fun s : Bits k => ∀ i, prepend false s i = false) = fun s => ∀ i, s i = false := by
      funext s
      apply propext
      exact ⟨fun h i => h i.succ, fun h i => Fin.cases rfl h i⟩
    have emp : (fun s : Bits k => ∀ i, prepend true s i = false) = fun _ => False := by
      funext s; apply propext; exact ⟨fun h => Bool.noConfusion (h 0),False.elim⟩
    simp only [weight,same,emp,weight_empty,ih,Nat.mul_zero,Nat.add_zero,Nat.pow_succ]
    ac_rfl

/-- Exact iid probability that every node in an arbitrary duplicate-free
list is initially healthy. Physical, exterior and private nodes can all be
included in that same list. -/
theorem all_healthy_weight {k n ell : Nat} (a b : Nat) (xs : List (Node k n ell)) (nodup : xs.Nodup) :
    modelWeight a b (fun bits => ∀ z, z ∈ xs → bits z = false) =
      b^xs.length * (a+b)^(inputCount k n ell-xs.length) := by
  let f (i : Fin xs.length) := idx xs[i]
  have hf (i j : Fin xs.length) (e : f i = f j) : i=j := by
    have he := idx_inj _ _ e
    apply Fin.ext
    apply List.getElem?_inj i.isLt nodup
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some he
  have he (s : Bits (enumNodes k n ell).length) :
      (∀ z, z ∈ xs → s (idx z) = false) ↔ ∀ i, s (f i) = false := by
    constructor
    · intro h i; exact h xs[i] (List.getElem_mem _)
    · intro h z hz; obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
      rw [← hi]; exact h i
  unfold modelWeight
  rw [weight_congr he,weight_projection a b _ _ f hf (fun s => ∀ i, s i = false),
      weight_zeros,enum_length]

private def pt {n : Nat} (a : Fin n) : Site 1 n := fun _ => a

private theorem pt_eta {n : Nat} (z : Site 1 n) : pt (z 0) = z := by
  funext i; have e : i = 0 := Fin.ext (by have := i.isLt; omega); rw [e]; rfl

def interior {n : Nat} (m : Nat) (x : Site 1 n) : Prop := 1 ≤ (x 0).val ∧ (x 0).val ≤ m

def lineRelevant {n ell : Nat} (m : Nat) (z : Node 1 n ell) : Prop :=
  interior m z.2 ∨ (z.1.val = ell ∧ ((z.2 0).val = 0 ∨ (z.2 0).val = m+1))

private theorem pt_adj {n : Nat} {u v : Fin n} (h : u.val+1 = v.val ∨ v.val+1 = u.val) :
    boxAdj (pt u) (pt v) :=
  ⟨0, fun i hn => (hn (Fin.ext (by have := i.isLt; omega))).elim, h⟩

private theorem one_support {V : Type} {adj : V → V → Prop} {A : V → Prop} {x y : V}
    (h : adj x y) (ha : A y) : HasSupport adj A 1 x :=
  ⟨fun _ => y,fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega), fun _ => ⟨h,ha⟩⟩

private def infected {n ell : Nat} (m : Nat) (bits : Node 1 n ell → Bool) (u : Fin n) :=
  ∃ t, faceProcess (interior m) bits t (physical ell (pt u))

private theorem infect_adj {n ell m : Nat} (bits : Node 1 n ell → Bool) {u v : Fin n}
    (hv : interior m (pt v)) (adj : u.val+1 = v.val ∨ v.val+1 = u.val)
    (hu : infected m bits u) : infected m bits v := by
  obtain ⟨t,ht⟩ := hu
  exact ⟨t+1,Or.inr ⟨⟨rfl,hv⟩,one_support (y := physical ell (pt u)) ⟨rfl,Or.inl ⟨rfl,pt_adj adj.symm⟩⟩ ht⟩⟩

private theorem fills_from_interior {n ell m : Nat} (bits : Node 1 n ell → Bool) (u : Fin n)
    (hu : interior m (pt u)) (hi : infected m bits u) : succeeds (interior m) bits := by
  have hu' : 1 ≤ u.val ∧ u.val ≤ m := hu
  have spread (k : Nat) (v : Fin n) (hv : interior m (pt v)) (dist : v.val-u.val+(u.val-v.val)=k) :
      infected m bits v := by
    induction k using Nat.strongRecOn generalizing v with
    | ind k ih =>
      have hv' : 1 ≤ v.val ∧ v.val ≤ m := hv
      by_cases h : v = u
      · exact h ▸ hi
      · have he : v.val ≠ u.val := fun e => h (Fin.ext e)
        by_cases hl : u.val < v.val
        · let z : Fin n := ⟨v.val-1,by have := v.isLt; omega⟩
          have hzi : interior m (pt z) := by change 1 ≤ v.val-1 ∧ v.val-1 ≤ m; omega
          apply infect_adj bits hv (u := z) (Or.inl (by dsimp [z]; omega))
          apply ih _ _ z hzi rfl
          dsimp [z]; omega
        · let z : Fin n := ⟨v.val+1,by have := u.isLt; omega⟩
          have hzi : interior m (pt z) := by change 1 ≤ v.val+1 ∧ v.val+1 ≤ m; omega
          apply infect_adj bits hv (u := z) (Or.inr rfl)
          apply ih _ _ z hzi rfl
          dsimp [z]; omega
  intro x hx
  have h := spread _ (x 0) (by simpa [pt_eta] using hx) rfl
  simpa only [infected,pt_eta] using h

private theorem source_fills {n ell m : Nat} (hm : 0 < m) (pad : m+1 < n)
    (bits : Node 1 n ell → Bool) {z : Node 1 n ell} (hr : lineRelevant m z) (hb : bits z = true) :
    succeeds (interior m) bits := by
  obtain ⟨c,x⟩ := z
  rcases hr with hi | ⟨hc,hend⟩
  · have hx := pt_eta x
    apply fills_from_interior bits (x 0) (by simpa only [hx] using hi)
    by_cases h : c.val = ell
    · have he : c = Fin.last ell := Fin.ext h
      exact ⟨0,by simpa only [physical,hx,←he] using hb⟩
    · have hlt : c.val < ell := by have := c.isLt; omega
      refine ⟨1,Or.inr ⟨⟨rfl,?_⟩,one_support (y := (c,x)) ⟨rfl,Or.inr ⟨hlt,hx⟩⟩ hb⟩⟩
      simpa [hx] using hi
  · have he : c = Fin.last ell := Fin.ext hc
    subst c
    let v : Fin n := if (x 0).val = 0 then ⟨1,by omega⟩ else ⟨m,by omega⟩
    have hv : interior m (pt v) := by change 1 ≤ v.val ∧ v.val ≤ m; by_cases h : (x 0).val=0 <;> simp [v,h] <;> omega
    apply fills_from_interior bits v hv
    refine ⟨1,Or.inr ⟨⟨rfl,hv⟩,one_support (y := (Fin.last ell,x)) ⟨rfl,Or.inl ⟨rfl,?_⟩⟩ hb⟩⟩
    change (x 0).val = 0 ∨ (x 0).val = m+1 at hend
    have ha : boxAdj (pt v) (pt (x 0)) := by
      apply pt_adj
      by_cases h : (x 0).val=0 <;> simp [v,h] <;> omega
    exact (congrArg (boxAdj (pt v)) (pt_eta x)).mp ha

private theorem adjacent_relevant {n ell m : Nat} {z y : Node 1 n ell}
    (hz : updates (interior m) z) (hedge : edge z y) : lineRelevant m y := by
  have hi : 1 ≤ (z.2 0).val ∧ (z.2 0).val ≤ m := hz.2
  rcases hedge.2 with ⟨hp,i,_,hd⟩ | ⟨_,he⟩
  · have ez : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    change (1 ≤ (y.2 0).val ∧ (y.2 0).val ≤ m) ∨ _
    by_cases h : 1 ≤ (y.2 0).val ∧ (y.2 0).val ≤ m
    · exact Or.inl h
    · exact Or.inr ⟨hp,by omega⟩
  · exact Or.inl (he ▸ hz.2)

/-- Exactly the interior physical/private bits and the two exterior endpoint
seeds must vanish for a one-dimensional M(1,ℓ) test to fail. -/
theorem line_failure_iff {n ell m : Nat} (hm : 0 < m) (pad : m+1 < n) (bits : Node 1 n ell → Bool) :
    ¬succeeds (interior m) bits ↔ ∀ z, lineRelevant m z → bits z = false := by
  constructor
  · intro hf z hz
    cases h : bits z
    · rfl
    · exact (hf (source_fills hm pad bits hz h)).elim
  · intro zero hpass
    have stay (t : Nat) (z : Node 1 n ell) (hz : faceProcess (interior m) bits t z) : bits z = true := by
      induction t generalizing z with
      | zero => exact hz
      | succ t ih =>
        rcases hz with old | ⟨ha,f,_,h⟩
        · exact ih _ old
        · have h0 := zero (f 0) (adjacent_relevant ha (h 0).1)
          have h1 := ih _ (h 0).2
          simp [h0] at h1
    let first : Fin n := ⟨1,by omega⟩
    have hfirst : interior m (pt first) := ⟨Nat.le_refl _,hm⟩
    obtain ⟨t,ht⟩ := hpass (pt first) hfirst
    have he := stay _ _ ht
    rw [zero _ (Or.inl hfirst)] at he
    contradiction

private def innerMap {n ell m : Nat} (pad : m+1 < n) (z : Node 1 m ell) : Node 1 n ell :=
  (z.1,pt ⟨(z.2 0).val+1,by have := (z.2 0).isLt; omega⟩)

private theorem inner_inj {n ell m : Nat} (pad : m+1 < n) (x y : Node 1 m ell)
    (he : innerMap pad x = innerMap pad y) : x=y := by
  refine Prod.ext (show x.1=y.1 from congrArg (fun z : Node 1 n ell => z.1) he) ?_
  have hv := congrArg (fun z : Node 1 n ell => (z.2 0).val) he
  change (x.2 0).val+1 = (y.2 0).val+1 at hv
  have h : x.2 0 = y.2 0 := Fin.ext (by omega)
  exact (pt_eta _).symm.trans ((congrArg pt h).trans (pt_eta _))

private theorem interior_iff {n ell m : Nat} (pad : m+1 < n) (z : Node 1 n ell) :
    z ∈ (enumNodes 1 m ell).map (innerMap pad) ↔ interior m z.2 := by
  constructor
  · rintro hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    change 1 ≤ (w.2 0).val+1 ∧ (w.2 0).val+1 ≤ m
    have he := (w.2 0).isLt; omega
  · intro h
    have h' : 1 ≤ (z.2 0).val ∧ (z.2 0).val ≤ m := h
    let w : Fin m := ⟨(z.2 0).val-1,by omega⟩
    refine List.mem_map.mpr ⟨(z.1,pt w),mem_enum _,Prod.ext rfl ?_⟩
    have eq : (innerMap pad (z.1,pt w)).2 0 = z.2 0 := by
      apply Fin.ext; change (z.2 0).val-1+1 = _; omega
    exact (pt_eta _).symm.trans ((congrArg pt eq).trans (pt_eta _))

/-- The exact failure probability of a one-dimensional interval of length
`m` is `(1-p)^((1+ℓ)m+2)`, with the common denominator cleared. -/
theorem line_failure_weight {n ell m : Nat} (a b : Nat) (hm : 0 < m) (pad : m+1 < n) :
    modelWeight a b (fun z : Node 1 n ell → Bool => ¬succeeds (interior m) z) =
      b^((ell+1)*m+2) * (a+b)^(inputCount 1 n ell-((ell+1)*m+2)) := by
  let left : Node 1 n ell := physical ell (pt ⟨0,by omega⟩)
  let right : Node 1 n ell := physical ell (pt ⟨m+1,pad⟩)
  let inner := (enumNodes 1 m ell).map (innerMap pad)
  let xs := left :: right :: inner
  have hne : left ≠ right := by
    intro he
    have hv := congrArg (fun z : Node 1 n ell => (z.2 0).val) he
    change 0=m+1 at hv; omega
  have hleft : left ∉ inner := by
    intro h
    have he : 1 ≤ 0 := ((interior_iff pad left).1 h).1
    omega
  have hright : right ∉ inner := by
    intro h
    have he : m+1 ≤ m := ((interior_iff pad right).1 h).2
    omega
  have hu : xs.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hne hleft,
      List.nodup_cons.mpr ⟨hright,List.pairwise_map.mpr ?_⟩⟩
    exact List.Pairwise.imp (fun h e => h (inner_inj pad _ _ e)) (nodup_enum 1 m ell)
  have len : xs.length = (ell+1)*m+2 := by simp [xs,inner,enum_length,inputCount]
  have mem (z : Node 1 n ell) : z ∈ xs ↔ lineRelevant m z := by
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · subst z; exact Or.inr ⟨rfl,Or.inl rfl⟩
      · rcases List.mem_cons.mp h with h | h
        · subst z; exact Or.inr ⟨rfl,Or.inr rfl⟩
        · exact Or.inl ((interior_iff pad z).1 h)
    · intro h
      rcases h with hi | ⟨hc,he | he⟩
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((interior_iff pad z).2 hi))
      · have hv : z.2 0 = left.2 0 := Fin.ext he
        have ez : z=left := Prod.ext (Fin.ext hc)
          ((pt_eta _).symm.trans ((congrArg pt hv).trans (pt_eta _)))
        exact List.mem_cons.mpr (Or.inl ez)
      · have hv : z.2 0 = right.2 0 := Fin.ext he
        have ez : z=right := Prod.ext (Fin.ext hc)
          ((pt_eta _).symm.trans ((congrArg pt hv).trans (pt_eta _)))
        exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl ez))
  have eq : (fun bits : Node 1 n ell → Bool => ¬succeeds (interior m) bits) =
      (fun bits => ∀ z, z ∈ xs → bits z=false) := by
    funext bits; apply propext; rw [line_failure_iff hm pad]; simp only [mem]
  rw [eq,all_healthy_weight _ _ _ hu,len]

theorem cap_mono (a b T r s : Nat) (hrs : r ≤ s) (hs : s ≤ T) :
    b^s * (a+b)^(T-s) ≤ b^r * (a+b)^(T-r) := by
  have hb := Nat.pow_le_pow_left (by omega : b ≤ a+b) (s-r)
  calc
    b^s*(a+b)^(T-s) = b^r*(b^(s-r)*(a+b)^(T-s)) := by rw [← Nat.mul_assoc,← Nat.pow_add,show r+(s-r)=s by omega]
    _ ≤ b^r*((a+b)^(s-r)*(a+b)^(T-s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
    _ = _ := by rw [← Nat.pow_add,show s-r+(T-s)=T-r by omega]

/-- The maximum over all sides in `[m,2m]` is attained at side `m`. -/
theorem maxFailure_one (a b ell m T : Nat) (hm : 0 < m) (hT : (ell+1)*(2*m+2) ≤ T) :
    maxFailure a b 1 ell m T = b^((ell+1)*m+2) * (a+b)^(T-((ell+1)*m+2)) := by
  have eval (w : Fin 1 → Fin (m+1)) :
      rectangleFailure a b ell T w =
      b^((ell+1)*(m+(w 0).val)+2) * (a+b)^(T-((ell+1)*(m+(w 0).val)+2)) := by
    let n := paddedLength w
    let W := m + (w 0).val
    have hw := (w 0).isLt
    have hp : W+1 < n := by
      dsimp only [n,paddedLength]
      split
      next h => have hh := h 0; dsimp [W]; omega
      next => dsimp [W]; omega
    have he : @activeWidths 1 m n w = interior W := by
      funext x; apply propext
      constructor
      · intro h; exact h 0
      · intro h i; have ei : i=0 := Fin.ext (by have := i.isLt; omega)
        subst i; exact h
    have ht : inputCount 1 n ell ≤ T := Nat.le_trans (normalizer_fits w ell) (by simpa using hT)
    have hsites : (ell+1)*W+2 ≤ inputCount 1 n ell := by
      have hh := Nat.mul_le_mul_left (ell+1) (show W+2 ≤ n by omega)
      simp only [inputCount,Nat.pow_one]
      rw [Nat.mul_add] at hh; omega
    change rectWeight a b ell n w * _ = _
    rw [rectWeight, he, line_failure_weight a b (by dsimp [W];omega) hp, Nat.mul_assoc,← Nat.pow_add]
    apply congrArg (fun i => b^((ell+1)*W+2)*(a+b)^i)
    change inputCount 1 n ell-((ell+1)*W+2)+(T-inputCount 1 n ell)=T-((ell+1)*W+2)
    omega
  apply Nat.le_antisymm
  · apply maxFailure_le
    intro w
    rw [eval]
    apply cap_mono
    · have h := Nat.mul_le_mul_left (ell+1) (Nat.le_add_right m (w 0).val); omega
    · have hw := (w 0).isLt
      have h := Nat.mul_le_mul_left (ell+1) (by omega : m+(w 0).val+2 ≤ 2*m+2)
      rw [Nat.mul_add (ell+1) (m+(w 0).val) 2] at h; omega
  · let w : Fin 1 → Fin (m+1) := fun _ => 0
    have h := individual_le_max a b 1 ell m T w
    simpa only [eval,w,Fin.val_zero,Nat.add_zero] using h

end Bootstrap.FixedFaces
