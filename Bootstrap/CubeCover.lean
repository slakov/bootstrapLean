import Bootstrap.FaceTranslation

/-! The `2^k`-cube reduction in the fixed-dimensional estimate. In each
coordinate choose the leftmost or rightmost interval of length `m`. Their
products cover any allowed rectangle since each side is at most `2m`. -/
namespace Bootstrap.CubeCover

open Faces Bernoulli Growth

theorem active_mono {V : Type} (e : V → V → Prop) {F G : V → Prop} (fg : ∀ x, F x → G x)
    (A : V → Prop) (r t : Nat) (x : V) :
    faceRound e F A r t x → faceRound e G A r t x := by
  induction t generalizing x with
  | zero => exact id
  | succ t ih =>
    rintro (old | ⟨ha,f,hi,h⟩)
    · exact Or.inl (ih _ old)
    · exact Or.inr ⟨fg _ ha,f,hi,fun i => ⟨(h i).1,ih _ (h i).2⟩⟩

theorem fill_from_cover {V : Type} {d n ell : Nat} (G : Site d n → Prop) (F : V → Site d n → Prop)
    (subset : ∀ i x, F i x → G x) (cover : ∀ x, G x → ∃ i, F i x)
    (bits : Node d n ell → Bool) (success : ∀ i, succeeds (F i) bits) : succeeds G bits := by
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  obtain ⟨t,ht⟩ := success i x hi
  exact ⟨t,active_mono edge (fun z hz => ⟨hz.1,subset i z.2 hz.2⟩)
    (fun z => bits z=true) d t _ ht⟩

theorem model_union {V : Type} {d n ell : Nat} (a b H U : Nat) (ls : List V)
    (E : V → (Node d n ell → Bool) → Prop) (per : ∀ v, v ∈ ls → modelWeight a b (E v)*H ≤ U) :
    modelWeight a b (fun s => ∃ v, v ∈ ls ∧ E v s)*H ≤ ls.length*U := by
  induction ls with
  | nil => simp [modelWeight]
  | cons x xs ih =>
    let H' (s : Node d n ell → Bool) := ∃ v, v ∈ xs ∧ E v s
    have h₁ := per x (by simp)
    have h₂ : modelWeight a b H' * H ≤ xs.length*U := ih (fun v h => per v (by simp [h]))
    have hu : modelWeight a b (fun s => E x s ∨ H' s) ≤ modelWeight a b (E x) + modelWeight a b H' :=
      weight_union_le a b _ _ _
    have hm : modelWeight a b (fun s => ∃ v, v ∈ x::xs ∧ E v s) ≤
        modelWeight a b (fun s => E x s ∨ H' s) := by
      apply modelWeight_mono
      rintro s ⟨v,hv,he⟩
      rcases List.mem_cons.mp hv with eq | h
      · exact Or.inl (eq ▸ he)
      · exact Or.inr ⟨v,h,he⟩
    have hsum := Nat.mul_le_mul_right H (Nat.le_trans hm hu)
    rw [Nat.add_mul] at hsum
    simp only [List.length_cons,Nat.succ_mul]; omega

noncomputable def cubeFailure (a b k ell m T : Nat) := rectangleFailure (j := k) a b ell T (fun _ : Fin k => (0 : Fin (m+1)))

/-- The worst rectangular failure probability is at most `2^k` times the
failure probability on the cube of minimum side, with all denominators
cleared. The corner cubes can overlap. -/
theorem maxFailure_le_cube (a b k ell m T : Nat) (Tfit : (ell+1)*(2*m+2)^k ≤ T) :
    maxFailure a b k ell m T ≤ 2^k * cubeFailure a b k ell m T := by
  apply maxFailure_le
  intro w
  let n := paddedLength w
  have nmin : m+2 ≤ n := by dsimp [n,paddedLength]; split <;> omega
  have widthfit (i : Fin k) : m+(w i).val+1 < n := by
    unfold n paddedLength; split
    next h => rw [h i]; omega
    next => have := (w i).isLt; omega
  let offset (c : Site k 2) (i : Fin k) : Fin n :=
    ⟨if (c i).val=0 then 0 else (w i).val, by
      have hi := widthfit i
      split <;> omega⟩
  let F (c : Site k 2) : Site k n → Prop := translated (fun i => (offset c i).val) (fun _ => m)
  have subset (c : Site k 2) (x : Site k n) (hx : F c x) : activeWidths w x := by
    intro i
    have h := hx i
    change (offset c i).val < (x i).val ∧ (x i).val ≤ (offset c i).val+m at h
    by_cases hc : (c i).val=0 <;> simp [offset,hc] at h <;> omega
  have cover (x : Site k n) (hx : activeWidths w x) : ∃ c, F c x := by
    let c (i : Fin k) : Fin 2 := if (x i).val ≤ m then 0 else 1
    refine ⟨c,?_⟩
    intro i
    have he := hx i
    have hb := (w i).isLt
    change (offset c i).val < (x i).val ∧ (x i).val ≤ (offset c i).val+m
    by_cases hi : (x i).val ≤ m <;> simp [offset,c,hi] <;> omega
  let E (c : Site k 2) (bits : Node k n ell → Bool) := ¬ succeeds (F c) bits
  have per (c : Site k 2) : modelWeight a b (E c)*(a+b)^(T-inputCount k n ell) = cubeFailure a b k ell m T := by
    let z : Fin k → Fin (m+1) := fun _ => 0
    have nz : paddedLength z = m+2 := by simp [paddedLength,z]
    have hz : @activeWidths k m (m+2) z = translated (fun _ => 0) (fun _ => m) := by
      funext x; apply propext
      simp [activeWidths,z,translated]; rfl
    have hsf := shifted_weight (ell := ell) a b T nmin (offset c) (fun _ => m) (fun _ => by change m+1 < m+2; omega)
      (by intro i; have h := widthfit i; by_cases he : (c i).val=0 <;> simp [offset,he] <;> omega)
      (Nat.le_trans (normalizer_fits w ell) Tfit)
    change _ = rectangleFailure a b ell T z
    rw [rectangleFailure,nz, rectWeight,hz]
    exact hsf
  have hinc : modelWeight a b (fun s : Node k n ell → Bool => ¬succeeds (activeWidths w) s) ≤
      modelWeight a b (fun s => ∃ c, c ∈ sites 2 k ∧ E c s) := by
    apply modelWeight_mono
    intro s hf
    apply Classical.byContradiction
    intro hnone
    exact hf (fill_from_cover _ F subset cover s (fun c => Classical.byContradiction
      (fun he => hnone ⟨c,mem_sites c,he⟩)))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hinc)
  simpa only [sites_length] using model_union a b ((a+b)^(T-inputCount k n ell))
    (cubeFailure a b k ell m T) (sites 2 k) E (fun c _ => Nat.le_of_eq (per c))

end Bootstrap.CubeCover
