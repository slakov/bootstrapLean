import Bootstrap.FaceMaximum

/-! Translation of subbox tests, including their one-site exterior layers,
between different finite rectangular embeddings of M(k,ℓ). -/

namespace Bootstrap.Faces

open Growth Bernoulli

/-- The active coordinates are `offset+1,…,offset+width`. -/
def translated {k n : Nat} (offset width : Fin k → Nat) (x : Site k n) : Prop :=
  ∀ i, offset i < (x i).val ∧ (x i).val ≤ offset i+width i

private def shift {k s n : Nat} (hSN : s ≤ n) (o : Fin k → Fin n) (x : Site k s) : Site k n :=
  fun i => ⟨if (o i).val + (x i).val < n then (o i).val + (x i).val
    else (o i).val+(x i).val-n, by
      have h₁ := (o i).isLt; have h₂ := (x i).isLt
      split <;> omega⟩

private theorem shift_inj {k s n : Nat} {hSN : s ≤ n} {o : Fin k → Fin n} {x y : Site k s}
    (h : shift hSN o x = shift hSN o y) : x = y := by
  funext i; apply Fin.ext
  have h₁ := (o i).isLt; have h₂ := (x i).isLt; have h₃ := (y i).isLt
  have heq := congrArg (fun z : Site k n => (z i).val) h
  dsimp only [shift] at heq
  split at heq <;> split at heq <;> omega

private theorem shift_spec {k s n : Nat} (hSN : s ≤ n) (o : Fin k → Fin n) (x : Site k s)
    (i : Fin k) (hh : (o i).val+(x i).val < n) :
    ((shift hSN o x) i).val = (o i).val + (x i).val := by simp [shift,hh]

private theorem active_iff {k s n : Nat} (hSN : s ≤ n) (o : Fin k → Fin n) (w : Fin k → Nat)
    (inside : ∀ i, (o i).val+w i+1 < n) (x : Site k s) :
    translated (fun _ => 0) w x ↔ translated (fun i => (o i).val) w (shift hSN o x) := by
  constructor
  · intro h i
    obtain ⟨hl,hr⟩ := h i
    dsimp only at hl hr ⊢
    have hb := inside i
    rw [shift_spec hSN o x i (by omega)]
    omega
  · intro h i
    obtain ⟨hl,hr⟩ := h i
    have hs := (x i).isLt
    dsimp only [shift] at hl hr ⊢
    split at hl <;> rename_i hb <;> simp [hb] at hr <;> omega

private theorem near_coord {k n : Nat} {x y : Site k n} (h : boxAdj x y) (j : Fin k) :
    (y j).val ≤ (x j).val+1 ∧ (x j).val ≤ (y j).val+1 := by
  obtain ⟨i,hi,hstep⟩ := h
  by_cases e : j = i
  · subst j; omega
  · rw [hi j e]; omega

private theorem shift_adj_iff {k s n : Nat} (hSN : s ≤ n) (o : Fin k → Fin n) (x y : Site k s)
    (sx : ∀ i, (o i).val + (x i).val < n) (sy : ∀ i, (o i).val + (y i).val < n) :
    boxAdj x y ↔ boxAdj (shift hSN o x) (shift hSN o y) := by
  constructor
  · rintro ⟨i,h,h'⟩
    refine ⟨i,fun j hj => Fin.ext ?_,?_⟩
    · rw [shift_spec _ _ _ _ (sx j),shift_spec _ _ _ _ (sy j),h j hj]
    · rw [shift_spec _ _ _ _ (sx i),shift_spec _ _ _ _ (sy i)]; omega
  · rintro ⟨i,h,h'⟩
    refine ⟨i,fun j hj => Fin.ext ?_,?_⟩
    · have hv := congrArg Fin.val (h j hj)
      rw [shift_spec _ _ _ _ (sx j),shift_spec _ _ _ _ (sy j)] at hv
      omega
    · rw [shift_spec _ _ _ _ (sx i),shift_spec _ _ _ _ (sy i)] at h'
      omega

private theorem preimage {k s n : Nat} (hSN : s ≤ n) (o : Fin k → Fin n)
    (w : Fin k → Nat) (hs : ∀ i, w i+1 < s) (z : Site k n)
    (bounds : ∀ i, (o i).val ≤ (z i).val ∧ (z i).val ≤ (o i).val+w i+1) :
    ∃ y : Site k s, shift hSN o y = z := by
  let y (i : Fin k) : Fin s := ⟨(z i).val-(o i).val,by have := hs i; have := bounds i; omega⟩
  refine ⟨y,?_⟩
  funext i
  apply Fin.ext
  have hg := bounds i
  have hz := (z i).isLt
  have he : (o i).val+(y i).val = (z i).val := by dsimp [y]; omega
  rw [shift_spec _ _ _ _ (by omega),he]

private def liftNode {k s n ell : Nat} (hSN : s ≤ n) (o : Fin k → Fin n) (z : Node k s ell) :
    Node k n ell := (z.1,shift hSN o z.2)

private theorem liftNode_inj {k s n ell : Nat} {hSN : s ≤ n} {o : Fin k → Fin n}
    (x y : Node k s ell) (e : liftNode hSN o x = liftNode hSN o y) : x = y :=
  Prod.ext (congrArg (fun z : Node k n ell => z.1) e) (shift_inj (hSN := hSN) (congrArg (fun z : Node k n ell => z.2) e))

/-- Exact equality after translation of each active site together with every
possibly consulted exterior or private input. Input coordinates outside the
one-site layer may wrap in the padding; an active site and each of its
neighbours map by ordinary integer translation. -/
theorem translated_process {k s n ell : Nat} (hSN : s ≤ n) (o : Fin k → Fin n)
    (w : Fin k → Nat) (hs : ∀ i, w i+1 < s) (hn : ∀ i, (o i).val+w i+1 < n)
    (bits : Node k n ell → Bool) (t : Nat) (x : Node k s ell) :
    faceProcess (translated (fun _ => 0) w) (fun z => bits (liftNode hSN o z)) t x ↔
      faceProcess (translated (fun i => (o i).val) w) bits t (liftNode hSN o x) := by
  let F : Site k s → Prop := translated (fun _ : Fin k => 0) w
  let G : Site k n → Prop := translated (fun i : Fin k => (o i).val) w
  let map := @liftNode k s n ell hSN o
  have act (z : Node k s ell) : updates F z ↔ updates G (map z) :=
    and_congr_right fun _ => active_iff hSN o w hn z.2
  have edgeF (z v : Node k s ell) (hz : updates F z) (he : edge z v) : edge (map z) (map v) := by
    rcases he with ⟨hc,⟨hp,ha⟩ | ⟨hp,eq⟩⟩
    · apply And.intro hc; left; refine ⟨hp,(shift_adj_iff hSN o _ _ ?_ ?_).1 ha⟩
      · intro i; have := hn i; have hv : (z.2 i).val ≤ 0+w i := (hz.2 i).2; omega
      · intro i; have := hn i; have hv : (z.2 i).val ≤ 0+w i := (hz.2 i).2; have := near_coord ha i; omega
    · exact ⟨hc,Or.inr ⟨hp,congrArg (shift hSN o) eq⟩⟩
  have edgeB (z : Node k s ell) (v : Node k n ell) (hz : updates F z) (he : edge (map z) v) :
      ∃ u : Node k s ell, edge z u ∧ map u = v := by
    rcases he with ⟨hc,⟨hp,ha⟩ | ⟨hp,eq⟩⟩
    · have hleft (i : Fin k) : (o i).val+(z.2 i).val < n := by
        have := hn i; have hv : (z.2 i).val ≤ 0+w i := (hz.2 i).2; omega
      have hb : ∀ i, (o i).val ≤ (v.2 i).val ∧ (v.2 i).val ≤ (o i).val+w i+1 := by
        intro i; have hne := near_coord ha i
        change (v.2 i).val ≤ (shift hSN o z.2 i).val+1 ∧ _ at hne
        have hval := shift_spec hSN o z.2 i (hleft i)
        have hf := hz.2 i
        change 0 < (z.2 i).val ∧ (z.2 i).val ≤ 0 + w i at hf
        change (v.2 i).val ≤ (shift hSN o z.2 i).val+1 ∧
          (shift hSN o z.2 i).val ≤ (v.2 i).val+1 at hne
        omega
      obtain ⟨u,hu⟩ := preimage hSN o w hs v.2 hb
      have hu' (i : Fin k) : (o i).val+(u i).val < n := by
        have e := congrArg (fun x : Site k n => (x i).val) hu
        have hbound := hb i
        have hi := (u i).isLt
        dsimp only [shift] at e
        split at e <;> omega
      refine ⟨(v.1,u),⟨hc,Or.inl ⟨hp,(shift_adj_iff hSN o _ u hleft hu').2 ?_⟩⟩,
        Prod.ext rfl hu⟩
      simpa [hu] using ha
    · exact ⟨(v.1,z.2),⟨hc,Or.inr ⟨hp,rfl⟩⟩,Prod.ext rfl eq⟩
  change faceProcess F _ t x ↔ faceProcess G _ t (map x)
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro (old | ⟨hu,f,hfi,hf⟩)
      · exact Or.inl ((ih x).1 old)
      · exact Or.inr ⟨(act x).1 hu,fun i => map (f i),
          fun i j e => hfi i j (liftNode_inj (hSN := hSN) (o := o) _ _ e),
          fun i => ⟨edgeF x (f i) hu (hf i).1,(ih _).1 (hf i).2⟩⟩
    · rintro (old | ⟨hu,f,hfi,hf⟩)
      · exact Or.inl ((ih x).2 old)
      · have hl := (act x).2 hu
        have choices (i : Fin k) := edgeB x (f i) hl (hf i).1
        let g (i : Fin k) := Classical.choose (choices i)
        have hg (i : Fin k) := Classical.choose_spec (choices i)
        refine Or.inr ⟨hl,g,fun i j e => hfi i j ?_,fun i => ⟨(hg i).1,(ih _).2 ?_⟩⟩
        · exact (hg i).2.symm.trans ((congrArg map e).trans (hg j).2)
        · change faceProcess G _ t (map (g i))
          rw [(hg i).2]; exact (hf i).2

private theorem shifted_success {k s n ell : Nat} (hSN : s ≤ n) (o : Fin k → Fin n)
    (w : Fin k → Nat) (hs : ∀ i, w i+1 < s) (hn : ∀ i, (o i).val+w i+1 < n)
    (bits : Node k n ell → Bool) :
    succeeds (translated (fun _ => 0) w) (fun z => bits (liftNode hSN o z)) ↔
      succeeds (translated (fun i => (o i).val) w) bits := by
  constructor
  · intro h y hy
    obtain ⟨x,hx⟩ := preimage hSN o w hs y (by
      intro i; obtain ⟨h₁,h₂⟩ := hy i
      dsimp only at h₁ h₂
      constructor <;> omega)
    have hax := (active_iff hSN o w hn x).2 (hx ▸ hy)
    obtain ⟨t,ht⟩ := h x hax
    refine ⟨t,?_⟩
    have hp := (translated_process hSN o w hs hn bits t (physical ell x)).1 ht
    change faceProcess _ _ t (physical ell (shift hSN o x)) at hp
    rwa [hx] at hp
  · intro h x hx
    obtain ⟨t,ht⟩ := h (shift hSN o x) ((active_iff hSN o w hn x).1 hx)
    exact ⟨t,(translated_process hSN o w hs hn bits t (physical ell x)).2 ht⟩

/-- Translation and ambient padding leave the normalized failure probability
unchanged, provided the one-site exterior layer fits in both ambient grids. -/
theorem shifted_weight {k s n ell : Nat} (a b T : Nat) (hSN : s ≤ n) (o : Fin k → Fin n)
    (w : Fin k → Nat) (hs : ∀ i, w i+1 < s) (hn : ∀ i, (o i).val+w i+1 < n)
    (hT : inputCount k n ell ≤ T) :
    modelWeight a b (fun bits : Node k n ell → Bool => ¬ succeeds (translated (fun i => (o i).val) w) bits)
      * (a+b)^(T-inputCount k n ell) =
    modelWeight a b (fun bits : Node k s ell → Bool => ¬ succeeds (translated (fun _ => 0) w) bits)
      * (a+b)^(T-inputCount k s ell) := by
  let E (bits : Node k s ell → Bool) := ¬ succeeds (translated (fun _ => 0) w) bits
  let H (bits : Node k n ell → Bool) := ¬ succeeds (translated (fun i => (o i).val) w) bits
  have he : H = fun bits => E (fun z => bits (liftNode hSN o z)) := by
    funext bits; exact propext (not_congr (shifted_success hSN o w hs hn bits)).symm
  change modelWeight a b H * _ = _
  rw [he,model_projection a b (liftNode hSN o) (liftNode_inj (hSN := hSN) (o := o)) E,Nat.mul_assoc,← Nat.pow_add]
  have hlevels : inputCount k s ell ≤ inputCount k n ell :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSN _)
  rw [show inputCount k n ell - inputCount k s ell + (T-inputCount k n ell) = T-inputCount k s ell by omega]

/-- A block anywhere inside a padded target grid is one of the rectangles
used for `g_{k,ℓ}(m)`. The whole target configuration may be retained when
testing the block. The bound needs just one exterior layer at each side. -/
theorem subrectangle_bound {k n ell : Nat} (a b m T : Nat) (hm : 0 < m)
    (lo hi : Site k n) (pos : ∀ i, 1 ≤ (lo i).val) (endFit : ∀ i, (hi i).val+1 < n)
    (widthLo : ∀ i, m ≤ (hi i).val+1-(lo i).val)
    (widthHi : ∀ i, (hi i).val+1-(lo i).val ≤ 2*m)
    (Tbig : inputCount k n ell ≤ T) (Tcanon : (ell+1)*(2*m+2)^k ≤ T) :
    modelWeight a b (fun bits : Node k n ell → Bool => ¬succeeds (rectangle lo hi) bits) *
      (a+b)^(T-inputCount k n ell) ≤ maxFailure a b k ell m T := by
  let w (i : Fin k) : Fin (m+1) := ⟨(hi i).val+1-(lo i).val-m,by have := widthHi i; omega⟩
  let v (i : Fin k) := m+(w i).val
  have hv (i : Fin k) : v i = (hi i).val+1-(lo i).val := by
    have := widthLo i; dsimp [v,w]; omega
  let o (i : Fin k) : Fin n := ⟨(lo i).val-1,by have := (lo i).isLt; omega⟩
  let p := paddedLength w
  have hp' : 0 < p := by dsimp [p,paddedLength]; split <;> omega
  let zeroO (_i : Fin k) : Fin p := ⟨0,hp'⟩
  have hpn (i : Fin k) : v i+1 < p := by
    dsimp only [p,paddedLength]; split
    next h => have hh := h i; dsimp [v]; omega
    next => have hh := (w i).isLt; dsimp [v]; omega
  have htn (i : Fin k) : (o i).val+v i+1 < n := by
    have h₁ := pos i; have h₂ := endFit i; have h₃ := widthLo i
    rw [hv]; dsimp [o]; omega
  let s := min n p
  have hs (i : Fin k) : v i+1 < s := by
    have h₁ := htn i; have h₂ := hpn i
    exact Nat.lt_min.mpr ⟨by omega,h₂⟩
  have hr : rectangle lo hi = translated (fun i => (o i).val) v := by
    funext x; apply propext
    constructor <;> intro h i <;> have hh := h i <;> have h₁ := pos i <;> have h₂ := widthLo i <;>
      dsimp [rectangle,translated,o] at hh ⊢ <;> rw [hv] at * <;> omega
  have hz : @translated k p (fun i => (zeroO i).val) v = activeWidths w := by
    funext x; apply propext; constructor <;> intro h i <;> have hh := h i <;>
      dsimp [translated,activeWidths,zeroO,v] at hh ⊢ <;> omega
  have htar := shifted_weight (k := k) (ell := ell) a b T (Nat.min_le_left n p)
    o v hs htn Tbig
  have hcan := shifted_weight (k := k) (ell := ell) a b T (Nat.min_le_right n p)
    zeroO v hs (by simpa [zeroO] using hpn) (Nat.le_trans (normalizer_fits w ell) Tcanon)
  rw [hz] at hcan
  rw [hr,htar,← hcan]
  exact individual_le_max a b k ell m T w

end Bootstrap.Faces
