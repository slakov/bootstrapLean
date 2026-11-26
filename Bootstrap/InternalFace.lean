import Bootstrap.AxisFace
import Bootstrap.BlockGrowth

/-! Growth of an ordinary internally seeded box across a layer in any coordinate.
The face test reads only the seeds within its patch. -/
namespace Bootstrap.InternalFace

open Faces BlockGrowth Growth

theorem axis_cases {k : Nat} (i j : Fin (k+1)) :
    j = i ∨ ∃ u : Fin k, j = axisFree i u := by
  have aux (z : Fin (k+1)) : swapIndex i z = i ∨ ∃ u : Fin k, swapIndex i z = axisFree i u :=
    Fin.cases (Or.inl (swapIndex_zero i)) (fun u => Or.inr ⟨u,rfl⟩) z
  simpa only [swapIndex_swap] using aux (swapIndex i j)

theorem slice_adj {k n : Nat} (i : Fin (k+1)) (front : Fin n) {x y : Site k n}
    (h : boxAdj x y) : boxAdj (axisSlice i front x) (axisSlice i front y) := by
  obtain ⟨l,same,step⟩ := h
  refine ⟨axisFree i l,?_,by simpa only [axisSlice_free] using step⟩
  intro j different
  rcases axis_cases i j with rfl | ⟨u,rfl⟩
  · simp
  · simp only [axisSlice_free]
    exact same u (fun eq => different (congrArg (axisFree i) eq))

theorem crossing_adj {k n : Nat} (i : Fin (k+1)) (front back : Fin n)
    (near : front.val+1 = back.val ∨ back.val+1 = front.val) (x : Site k n) :
    boxAdj (axisSlice i front x) (axisSlice i back x) := by
  refine ⟨i,?_,by simpa only [axisSlice_at] using near⟩
  intro j hji
  rcases axis_cases i j with e | ⟨u,rfl⟩
  · exact (hji e).elim
  · simp

def layerNode {k n : Nat} (i : Fin (k+1)) (front : Fin n) (z : Node k n 0) : Node (k+1) n 0 :=
  physical 0 (axisSlice i front z.2)

private theorem slice_injective {k n : Nat} (i : Fin (k+1)) (front : Fin n)
    (z w : Node k n 0) (h : axisSlice i front z.2 = axisSlice i front w.2) : z = w := by
  apply Prod.ext
  · exact Fin.ext (by have := z.1.isLt; have := w.1.isLt; omega)
  · simpa only [axisDrop_axisSlice] using congrArg (axisDrop i) h

/-- The tests read the ordinary Bernoulli law on the layer in the original sample. -/
theorem layer_law {k n : Nat} (a b : Nat) (i : Fin (k+1)) (front : Fin n)
    (E : (Node k n 0 → Bool) → Prop) :
    modelWeight a b (fun bits => E (fun z => bits (layerNode i front z))) =
      modelWeight a b E * (a+b)^(inputCount (k+1) n 0-inputCount k n 0) :=
  model_projection a b _ (fun z w h => slice_injective i front z w (congrArg Prod.snd h)) E

/-- The inward layer supplies one distinct neighbour to every updating site.
Each remaining neighbour and each seed comes from the internally seeded
face process. The active face and the target can be arbitrary sets. -/
theorem layer {k n : Nat} (i : Fin (k+1)) (front back : Fin n)
    (adjacent : front.val+1 = back.val ∨ back.val+1 = front.val)
    (F : Site k n → Prop) (G : Site (k+1) n → Prop)
    (inside : ∀ x, F x → G (axisSlice i front x)) (bits : Node (k+1) n 0 → Bool)
    (inward : ∀ x, F x → Reached G (insideBits G bits) (axisSlice i back x))
    (pass : internallySpans F (fun z => bits (layerNode i front z))) :
    ∀ x, F x → Reached G (insideBits G bits) (axisSlice i front x) := by
  let src := fun z => bits (layerNode i front z)
  let im := fun z : Node k n 0 => axisSlice i front z.2
  intro x hx
  obtain ⟨t,ht⟩ := pass x hx
  apply faceRound_lift (adj := edge) (adj' := boxAdj) (r := k) (active := updates F)
    (seeds := fun z => insideBits F src z = true) (ready := Reached G (insideBits G bits))
    im (slice_injective i front) ?_ ?_ ?_ ?_ t (physical 0 x) ht
  · intro z w he
    rcases he.2 with ⟨_,hit⟩ | ⟨bad,_⟩
    · exact slice_adj i front hit
    · omega
  · intro z hz
    by_cases hF : F z.2
    · refine ⟨0,?_⟩
      change insideBits G bits (layerNode i front z) = true
      have hG : G (layerNode i front z).2 := inside _ hF
      simpa [insideBits,hG] using (show bits (layerNode i front z) = true by
        simpa [insideBits,hF,src] using hz)
    · simp [insideBits,hF] at hz
  · exact fun z hz supp => reached_closed (im z) (inside _ hz.2) supp
  · intro z hz
    refine ⟨axisSlice i back z.2,crossing_adj i front back adjacent z.2,inward _ hz.2,?_⟩
    intro w _ eq
    have he : back = front := by simpa [im] using congrFun eq i
    have hv := congrArg Fin.val he
    omega

end Bootstrap.InternalFace
