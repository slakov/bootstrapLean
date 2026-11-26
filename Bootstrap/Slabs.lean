import Bootstrap.BlockGrowth
import Bootstrap.CubeCover

/-! Independent failures for the separated slabs in Lemma 3.4. The rectangle
on either side of a gap may use every one of its own exterior and private
bits. Two untested layers suffice to separate the resulting input sets. -/
namespace Bootstrap.Slabs

open Faces BlockGrowth Bernoulli LocalIndependence ShortPath

def slab {k : Nat} (axis : Fin k) (m h r : Nat) (x : Site k (m+2)) : Prop :=
  translated (fun j => if j=axis then r*(h+2) else 0)
    (fun j => if j=axis then h else m) x

private theorem band_of_near {k m h r : Nat} (axis : Fin k) (x : Site k (m+2))
    (hx : slab axis m h r x ∨ ∃ y, slab axis m h r y ∧ boxAdj y x) :
    r*(h+2) ≤ (x axis).val ∧ (x axis).val ≤ r*(h+2)+h+1 := by
  rcases hx with inside | ⟨y,hy,j,eq,moved⟩
  · have b := inside axis
    simp only [ite_true] at b
    omega
  · have b := hy axis
    simp only [ite_true] at b
    by_cases he : axis=j
    · subst j; omega
    · rw [←eq axis he]; omega

private theorem slot_fits {m h : Nat} (r : Fin (m/(h+2))) :
    r.val*(h+2)+h+2 ≤ m := by
  have ht := Nat.mul_le_mul_right (h+2) r.isLt
  have hd := Nat.div_mul_le_self m (h+2)
  rw [Nat.succ_mul] at ht
  omega

/-- Each slab has the law of the slab with its short axis at the origin.
The ambient seed sample retains all bits of the entire padded cube. -/
theorem single_law {k m h ell : Nat} (axis : Fin k) (a b : Nat) (hm : h ≤ m)
    (r : Fin (m/(h+2))) :
    modelWeight a b (fun bits : Node k (m+2) ell → Bool => ¬succeeds (slab axis m h r.val) bits) =
      modelWeight a b (fun bits : Node k (m+2) ell → Bool => ¬succeeds (slab axis m h 0) bits) := by
  let N := inputCount k (m+2) ell
  let w (j : Fin k) := if j=axis then h else m
  have hr := slot_fits r
  let o (j : Fin k) : Fin (m+2) := ⟨if j=axis then r.val*(h+2) else 0, by split <;> omega⟩
  have eq := shifted_weight (ell:=ell) (s:=m+2) a b N (Nat.le_refl _) o w
    (fun i => by dsimp [w]; split <;> omega)
    (fun i => by dsimp [o,w]; split <;> omega)
    (Nat.le_refl _)
  have h0 : slab axis m h 0 = @translated k (m+2) (fun _ => 0) w := by
    funext x; apply propext; simp [slab,translated,w]
  rw [h0]
  simpa [o,w,N] using eq

/-- If a single slab has failure probability at most U/V, all
floor(m/(h+2)) separated slab tests fail with probability at most
(U/V)^floor(m/(h+2)). -/
theorem all_slab_failures {k m h ell : Nat} (axis : Fin k) (a b U V : Nat)
    (pos : 0<a+b) (hm : h ≤ m)
    (single : modelWeight a b (fun bits : Node k (m+2) ell → Bool =>
      ¬succeeds (slab axis m h 0) bits) * V ≤ (a+b)^(inputCount k (m+2) ell) * U) :
    modelWeight a b (fun bits : Node k (m+2) ell → Bool =>
      ∀ r : Fin (m/(h+2)), ¬succeeds (slab axis m h r.val) bits) * V^(m/(h+2)) ≤
      (a+b)^(inputCount k (m+2) ell) * U^(m/(h+2)) := by
  let K := (enumNodes k (m+2) ell).length
  let mark (s : Bits K) (r : Fin (m/(h+2))) := ¬succeeds (slab axis m h r.val) (modelBits s)
  let readSet (r : Fin (m/(h+2))) (i : Fin K) :=
    let x := ((enumNodes k (m+2) ell)[i]).2 axis
    r.val*(h+2) ≤ x.val ∧ x.val ≤ r.val*(h+2)+h+1
  have locality (r : Fin (m/(h+2))) : DependsOn (fun s => mark s r) (readSet r) := by
    intro s t agree
    apply not_congr
    apply succeeds_local
    intro z hz
    apply agree (idx z)
    dsimp only [readSet]
    rw [idx_spec]
    exact band_of_near axis z.2 hz
  have ordered {i j : Fin (m/(h+2))} (lt : i.val < j.val) :
      DisjointBits (readSet i) (readSet j) := by
    intro q qi qj
    have hle := Nat.mul_le_mul_right (h+2) lt
    rw [Nat.succ_mul] at hle
    dsimp only [readSet] at qi qj
    omega
  have separated : (List.finRange (m/(h+2))).Pairwise (fun i j => DisjointBits (readSet i) (readSet j)) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    apply ordered
    simpa using hij
  have cap (r : Fin (m/(h+2))) : weight a b K (fun s => mark s r) * V ≤ (a+b)^K*U := by
    have ht := single_law (ell:=ell) axis a b hm r
    change modelWeight a b (fun bits => ¬succeeds (slab axis m h r.val) bits)*V ≤ _
    rw [ht]
    simpa [K,enum_length] using single
  have joint := joint_weight_le locality (Nat.pow_pos pos) cap (List.finRange _) separated
  have law : weight a b K (AllMarked mark (List.finRange _)) =
      modelWeight a b (fun bits : Node k (m+2) ell → Bool =>
        ∀ r : Fin (m/(h+2)), ¬succeeds (slab axis m h r.val) bits) := by
    apply weight_congr
    intro s
    exact ⟨fun hs r => hs r (List.mem_ofFn.mpr ⟨r,rfl⟩),fun hs r _ => hs r⟩
  rw [law,List.length_finRange] at joint
  simpa only [K,enum_length] using joint

end Bootstrap.Slabs
