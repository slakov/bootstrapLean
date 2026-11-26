import Bootstrap.SlabPatches
import Bootstrap.InternalPacking
import Bootstrap.SlabToCube

/-! The finite fixed-dimension recursion of Lemma 3.4. The short slab starts
from any internally spanning candidate. At every scheduled layer, small
tested cubes cover the entire face, including when its side lengths are
not multiples of the patch size. -/
namespace Bootstrap.SlabBound

open Faces SlabPatches BoxSchedule BlockGrowth Bernoulli CandidateCubes

private theorem cover_patch {k m h ell : Nat} (hh : 0<h) (lo hi : Site k (m+2))
    (bounds : ∀ j, 0<(lo j).val ∧ (lo j).val+h ≤ (hi j).val+1 ∧ (hi j).val ≤ m)
    (bits : Node k (m+2) ell → Bool)
    (pass : ∀ o : Site k m, (∀ j, (o j).val+h≤m) → succeeds (patch h o) bits) :
    succeeds (rectangle lo hi) bits := by
  intro x hx
  let offset (j : Fin k) := max ((lo j).val-1) ((x j).val-h)
  have interval (j : Fin k) : (lo j).val ≤ offset j+1 ∧ offset j+h ≤ (hi j).val ∧
      offset j < (x j).val ∧ (x j).val ≤ offset j+h := by
    have hb := bounds j
    have hin := hx j
    dsimp [offset]; omega
  let o (j : Fin k) : Fin m := ⟨offset j,by have := interval j; have := bounds j; omega⟩
  have fit (j : Fin k) : (o j).val+h ≤ m := by
    change offset j+h≤m; have := interval j; have := bounds j; omega
  have sub (y : Site k (m+2)) (hy : patch h o y) : rectangle lo hi y := by
    intro j; have b := interval j; have p : offset j < (y j).val ∧ (y j).val≤offset j+h := hy j
    omega
  obtain ⟨t,ht⟩ := pass o fit x (fun j => (interval j).2.2)
  exact ⟨t,CubeCover.active_mono edge (fun z hz => ⟨hz.1,sub z.2 hz.2⟩)
    (fun z => bits z=true) k t _ ht⟩

theorem all_pass_grows {k m h ell : Nat} (P : Plan (k+1) (m+2) h)
    (bits : Node (k+1) (m+2) ell → Bool) (ready : ∀ x, P.nucleus x → Reached P.target bits x)
    (all : ∀ key : Key k m, Pass h key bits) : succeeds P.target bits := by
  have hsize (i : Fin (k+1)) : h ≤ (P.I i).size ∧ (P.I i).size ≤ m := by
    have ha := (P.I i).lower_anchor
    have hb := P.fits i
    have hc := P.paddedLo i
    have hd := P.paddedHi i
    dsimp [Segment.size]; omega
  apply P.grows_reached bits ready m (fun i => (hsize i).2) (Nat.le_trans (hsize 0).1 (hsize 0).2)
  intro t ht i live
  let hs := Nat.lt_of_lt_of_le P.positive ht
  let I := P.I i
  have fb := I.front_bounds hs live
  have fg := (I.outer_geometry (P.paddedLo i) hs live).2.1
  have hib : I.hi+1<m+2 := P.paddedHi i
  have lob : 0<I.lo := P.paddedLo i
  let f : Fin m := ⟨I.front t-1,by change I.hi+1<m+2 at hib; omega⟩
  let c : Fin 2 := if I.outer t < I.front t then 0 else 1
  have ef : front f = I.frontIndex hs live (P.paddedHi i) := by
    apply Fin.ext; change I.front t-1+1=I.front t
    change 0<I.lo at lob; omega
  have eo : outer c f = I.outerIndex hs live (P.paddedLo i) (P.paddedHi i) := by
    apply Fin.ext
    change (if c.val=0 then I.front t-1 else I.front t-1+2) = I.outer t
    by_cases hl : I.outer t<I.front t <;> simp only [c,hl,if_pos,if_neg,not_false_eq_true,Fin.val_zero,Fin.val_one,Nat.one_ne_zero] <;> omega
  apply cover_patch P.positive (P.lower hs i) (P.upper hs i)
  · intro j
    let J := P.I (axisFree i j)
    let v := visit t i (axisFree i j)
    have hv : t≤v := by unfold v visit; split <;> omega
    have bb := J.current_bounds (Nat.lt_of_lt_of_le hs hv)
    have lo : 0<J.lo := P.paddedLo _
    have hi : J.hi+1<m+2 := P.paddedHi _
    have fit : h≤J.size := (hsize _).1
    have w : h≤J.width v := by dsimp [Segment.width]; omega
    change 0<J.start v ∧ J.start v+h≤J.start v+J.width v-1+1 ∧ J.start v+J.width v-1≤m
    omega
  · intro o valid
    have pass := all (i,c,f,o) valid
    change succeeds (patch h o) (fun z => bits (axisPlaneMap i (front f) (outer c f) z)) at pass
    rw [ef,eo] at pass
    exact pass

/-- Every such packing gives one term 2^{-q} for the simultaneous failure
of its q bare seed cubes, and one union term for all transverse patch tests. -/
theorem packing_bound {k m h ell q : Nat} (a b T : Nat) (hm : h≤m)
    (fit : inputCount (k+1) (m+2) ell ≤ T) {F : Site (k+1) (m+2) → Prop}
    (Q : Packing (k+1) (m+2) h q F) (half : AtLeastHalf (boxAdj (d:=k+1) (n:=h)) a b) :
    modelWeight a b (fun bits : Node (k+1) (m+2) ell → Bool => ¬succeeds F bits) *
      (a+b)^(T-inputCount (k+1) (m+2) ell) * 2^q ≤
    (a+b)^T + 2*(k+1)*m^(k+1)*maxFailure a b k (ell+1) h T * 2^q := by
  let N := inputCount (k+1) (m+2) ell
  let E (s : Node (k+1) (m+2) ell → Bool) := ∀ u, ¬internallySpans (Q.plan u).nucleus
      (fun z => s (physical ell z.2))
  let B (s : Node (k+1) (m+2) ell → Bool) := ∃ key : Key k m, ¬Pass h key s
  have hb : modelWeight a b (fun s : Node (k+1) (m+2) ell → Bool => ¬succeeds F s) ≤
      modelWeight a b E + modelWeight a b B := by
    apply Nat.le_trans _ (weight_union_le a b _ _ _)
    apply modelWeight_mono (H := fun s => E s ∨ B s)
    intro s failed
    by_cases bad : B s
    · exact Or.inr bad
    left
    intro u span
    let P := Q.plan u
    have sub (x : Site (k+1) (m+2)) (hx : P.nucleus x) : P.target x := by
      intro i; have hh := hx i; have ha := (P.I i).lower_anchor; have hf := P.fits i
      omega
    rw [←Q.target u] at failed
    exact failed (all_pass_grows P s (InternalPacking.internal_reaches sub s span)
      (fun key => Classical.byContradiction (fun hbad => bad ⟨key,hbad⟩)))
  have seed : modelWeight a b E * 2^q ≤ (a+b)^N := InternalPacking.all_internal_fail Q a b half
  have tests := all_patch_bound (k:=k) (ell:=ell) a b h T hm fit
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ tests)
  calc
    _ = (modelWeight a b E*2^q) * (a+b)^(T-N) := by ac_rfl
    _ ≤ (a+b)^N * (a+b)^(T-N) := Nat.mul_le_mul_right _ seed
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le fit]

private theorem slab_packing {k m h : Nat} (hh : 0<h) (hm : h≤m) :
    Nonempty (Packing (k+2) (m+2) h (m/h) (Slabs.slab (Fin.last (k+1)) m h 0)) := by
  let axis := Fin.last (k+1)
  have different : (0 : Fin (k+2)) ≠ axis := by intro eq; have he := congrArg Fin.val eq; simp [axis] at he
  let lo (_ : Fin (k+2)) : Fin (m+2) := ⟨1,by omega⟩
  let hi (i : Fin (k+2)) : Fin (m+2) := ⟨if i=axis then h else m,by split <;> omega⟩
  have rect : rectangle lo hi = Slabs.slab axis m h 0 := by
    funext x; apply propext
    simp [rectangle,Slabs.slab,translated,lo,hi]
    rfl
  rw [←rect]
  refine ⟨along_first lo hi hh (fun _ => Nat.zero_lt_one) (fun i => ?_) (fun i => ?_) ?_⟩
  · dsimp [hi]; split <;> omega
  · dsimp [lo,hi]; split <;> omega
  · have count := Nat.div_mul_le_self m h
    simp [lo,hi,different]; omega

noncomputable def slabNumerator (a b k ell m h T : Nat) :=
  (a+b)^T + 2*(k+2)*m^(k+2)*maxFailure a b (k+1) (ell+1) h T * 2^(m/h)

def slabDenominator (a b m h T : Nat) := (a+b)^T * 2^(m/h)

/-- The full finite recursion for the true worst rectangular probability
in every dimension d = k+2. The sole probability input is that the bare
ordinary h-cube spans with probability at least one half. Dividing by
the product denominators, the first term is
[2^(-floor(m/h)) + 2d m^d g_(d-1,ℓ+1)(h)]^floor(m/(h+2)).
The second term is 2m g_(d-1,ℓ+1)(m). The outer 2^d covers all rectangles. -/
theorem fixed_face_recursion (a b k ell m h T : Nat) (pos : 0<a+b) (hh : 0<h) (hm : h≤m)
    (fit : (ell+1)*(2*m+2)^(k+2) ≤ T)
    (half : AtLeastHalf (boxAdj (d:=k+2) (n:=h)) a b) :
    maxFailure a b (k+2) ell m T * (slabDenominator a b m h T)^(m/(h+2)) ≤
      2^(k+2) * ((a+b)^T * (slabNumerator a b k ell m h T)^(m/(h+2)) +
        2*m*maxFailure a b (k+1) (ell+1) m T * (slabDenominator a b m h T)^(m/(h+2))) := by
  let axis := Fin.last (k+1)
  let N := inputCount (k+2) (m+2) ell
  have big : N≤T := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by omega : m+2≤2*m+2) _)) fit
  obtain ⟨Q⟩ := slab_packing (k:=k) hh hm
  let W := modelWeight a b (fun bits : Node (k+2) (m+2) ell → Bool => ¬succeeds (Slabs.slab axis m h 0) bits)
  have single := packing_bound (ell:=ell) a b T hm big Q half
  change W*(a+b)^(T-N)*2^(m/h) ≤ slabNumerator a b k ell m h T at single
  have scaled : W*slabDenominator a b m h T ≤ (a+b)^N*slabNumerator a b k ell m h T := by
    calc
      _ = W*((a+b)^N*(a+b)^(T-N))*2^(m/h) := by rw [←Nat.pow_add,Nat.add_sub_of_le big]; simp [slabDenominator,Nat.mul_assoc]
      _ = (a+b)^N*(W*(a+b)^(T-N)*2^(m/h)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ single
  have amp := SlabToCube.amplified a b (k+1) ell m h T _ _ axis pos hh hm big scaled
  apply Nat.le_trans (Nat.mul_le_mul_right _ (CubeCover.maxFailure_le_cube a b (k+2) ell m T fit))
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ amp

end Bootstrap.SlabBound
