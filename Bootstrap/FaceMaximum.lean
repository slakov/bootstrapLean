import Bootstrap.BoundarySum

/-! Maximize the failure probability of M(k,ℓ) over side vectors in
`[m,2m]`. Padding each box by a one-site exterior layer puts all its
neighbour seeds in the ambient grid. A common exponent clears the varying
product denominators before taking the maximum. -/

namespace Bootstrap.Faces

open Bernoulli

open Classical in
/-- Every side length is `m + w i`, with `w i` between zero and `m`.
The cube of minimum side fits in `m+2`. For other boxes we use a uniform
ambient padding of `2m+2`. -/
noncomputable def paddedLength {j m : Nat} (w : Fin j → Fin (m+1)) :=
  if ∀ i, (w i).val = 0 then m+2 else 2*m+2

def activeWidths {j m N : Nat} (w : Fin j → Fin (m+1)) (x : Site j N) : Prop :=
  ∀ i, 1 ≤ (x i).val ∧ (x i).val ≤ m + (w i).val

noncomputable def rectWeight {j m : Nat} (a b ell N : Nat) (w : Fin j → Fin (m+1)) :=
  modelWeight a b (fun s : Node j N ell → Bool => ¬ succeeds (activeWidths w) s)

noncomputable def rectangleFailure {j m : Nat} (a b ell T : Nat) (w : Fin j → Fin (m+1)) :=
  rectWeight a b ell (paddedLength w) w *
    (a+b)^(T-inputCount j (paddedLength w) ell)

private def largest : List Nat → Nat
  | [] => 0
  | x::xs => max x (largest xs)

private theorem le_largest (xs : List Nat) {x : Nat} (hx : x ∈ xs) : x ≤ largest xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Integer numerator of `g_{j,ℓ}(m)` on denominator `(a+b)^T`, when
`T ≥ (ℓ+1)(2m+2)^j`. Each possible side vector occurs in the maximum. -/
noncomputable def maxFailure (a b j ell m T : Nat) :=
  largest ((sites (m+1) j).map (rectangleFailure a b ell T))

theorem individual_le_max (a b j ell m T : Nat) (w : Fin j → Fin (m+1)) :
    rectangleFailure a b ell T w ≤ maxFailure a b j ell m T :=
  le_largest _ (List.mem_map.mpr ⟨w, mem_sites w, rfl⟩)

/-- At dimension zero the threshold is zero, so every active site fills by
the first round, irrespective of the seeds or private bits. -/
private theorem zero_succeeds {N ell : Nat} (F : Site 0 N → Prop) (s : Node 0 N ell → Bool) :
    succeeds F s := by
  intro x hx
  exact ⟨1, Or.inr ⟨⟨rfl,hx⟩,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

theorem zero_dim_maxFailure (a b ell m T : Nat) : maxFailure a b 0 ell m T = 0 := by
  have hz (w : Fin 0 → Fin (m+1)) : rectangleFailure a b ell T w = 0 := by
    have z (s : Node 0 (paddedLength w) ell → Bool) : ¬succeeds (activeWidths w) s ↔ False :=
      ⟨fun h => h (zero_succeeds _ s),False.elim⟩
    simp [rectangleFailure,rectWeight,modelWeight,z]
  simp [maxFailure,sites,largest,hz]

theorem maxFailure_le {a b j ell m T U : Nat}
    (h : ∀ w : Fin j → Fin (m+1), rectangleFailure a b ell T w ≤ U) :
    maxFailure a b j ell m T ≤ U := by
  have bound (xs : List (Fin j → Fin (m+1))) :
      largest (xs.map (rectangleFailure a b ell T)) ≤ U := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih => exact Nat.max_le.mpr ⟨h x, ih⟩
  exact bound _

theorem maxFailure_mul_le {a b j ell m T c U : Nat}
    (h : ∀ w : Fin j → Fin (m+1), rectangleFailure a b ell T w * c ≤ U) :
    maxFailure a b j ell m T * c ≤ U := by
  have bound (xs : List (Fin j → Fin (m+1))) :
      largest (xs.map (rectangleFailure a b ell T)) * c ≤ U := by
    induction xs with
    | nil => simp [largest]
    | cons x xs ih =>
      change max _ _ * c ≤ U
      rw [Nat.max_def]; split
      · exact ih
      · exact h x
  exact bound _

theorem normalizer_fits {j m : Nat} (w : Fin j → Fin (m+1)) (ell : Nat) :
    inputCount j (paddedLength w) ell ≤ (ell+1)*(2*m+2)^j := by
  have hp : paddedLength w ≤ 2*m+2 := by unfold paddedLength; split <;> omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

theorem cube_le_max (a b j m T : Nat) (hm : 2 ≤ m) :
    modelWeight a b (fun s : Node j (m+2) 0 → Bool => ¬ succeeds CellProbability.inner s) *
      (a+b)^(T-inputCount j (m+2) 0) ≤ maxFailure a b j 0 m T := by
  let w : Fin j → Fin (m+1) := fun _ => 0
  have he : paddedLength w = m+2 := by simp [paddedLength, w]
  have hF : @activeWidths j m (m+2) w = CellProbability.inner := by
    funext x
    apply propext
    rw [CellProbability.inner_iff_rectangle (by omega)]
    simp [activeWidths, rectangle, w]
  have hw := individual_le_max a b j 0 m T w
  rw [rectangleFailure, he, rectWeight,hF] at hw
  exact hw

theorem sum_mul (f : Nat → Nat) (d c : Nat) :
    positiveSum f d * c = positiveSum (fun j => f j*c) d := by
  induction d with
  | zero => simp [positiveSum]
  | succ d ih => simp only [positiveSum,Nat.add_mul,ih]

theorem sum_le (f g : Nat → Nat) (d : Nat) (h : ∀ j, 0 < j → j ≤ d → f j ≤ g j) :
    positiveSum f d ≤ positiveSum g d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    exact Nat.add_le_add (ih (fun j hp hj => h j hp (by omega))) (h _ (by omega) (by omega))

/-- Lemma 3.1 with the actual rectangular maximum in place of every
dimension-`j` cube probability. The common exponent `T = (2(n−2)+2)^d`
is large enough for every local law. -/
theorem boundary_face_maximum (d n a b : Nat) (hn : 4 ≤ n) :
    let m := n-2
    let T := (2*m+2)^d
    weight a b (sites n d).length (fun s => ¬ fillEvent boxAdj s) * (a+b)^(T-n^d) ≤
      positiveSum (fun j => choose d j * 2^(d-j) * maxFailure a b j 0 m T) d := by
  let m := n-2
  let T := (2*m+2)^d
  have hnm : n = m+2 := by dsimp [m]; omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hT : n^d ≤ T := Nat.pow_le_pow_left (by omega) _
  apply Nat.le_trans (Nat.mul_le_mul_right ((a+b)^(T-n^d)) (boundary_model_sum d n a b hn))
  rw [sum_mul]
  apply sum_le
  intro j _ hj
  have hjd : n^j ≤ n^d := Nat.pow_le_pow_right (by omega) hj
  have hc := cube_le_max a b j m T hm
  rw [← hnm] at hc
  have hsplit : n^d-inputCount j n 0+(T-n^d) = T-inputCount j n 0 := by
    simp only [inputCount,Nat.zero_add,Nat.one_mul]
    omega
  simp only [Nat.mul_assoc,← Nat.pow_add,hsplit]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

end Bootstrap.Faces
