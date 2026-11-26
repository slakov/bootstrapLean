import Bootstrap.AxisFace
import Bootstrap.CubeCover

/-! The collection of side-h face patches used in a thin slab. Keys range
over all positions in the larger cube, so the same tests work for every
choice of the internally spanning nucleus. -/
namespace Bootstrap.SlabPatches

open Faces CubeCover

abbrev Key (k m : Nat) := Fin (k+1) × Fin 2 × Fin m × Site k m

def front {m : Nat} (f : Fin m) : Fin (m+2) := ⟨f.val+1,by omega⟩

def outer {m : Nat} (c : Fin 2) (f : Fin m) : Fin (m+2) :=
  ⟨if c.val=0 then f.val else f.val+2,by have := f.isLt; split <;> omega⟩

def patch {k m : Nat} (h : Nat) (o : Site k m) : Site k (m+2) → Prop :=
  translated (fun j => (o j).val) (fun _ => h)

def Pass {k m ell : Nat} (h : Nat) (key : Key k m) (bits : Node (k+1) (m+2) ell → Bool) : Prop :=
  (∀ j, (key.2.2.2 j).val+h≤m) →
    succeeds (patch h key.2.2.2) (fun z => bits
      (axisPlaneMap key.1 (front key.2.2.1) (outer key.2.1 key.2.2.1) z))

private def keys (k m : Nat) : List (Key k m) :=
  (List.finRange (k+1)).flatMap fun i => (List.finRange 2).flatMap fun v =>
    (List.finRange m).flatMap fun f => (sites m k).map fun o => (i,v,f,o)

private theorem keys_length (k m : Nat) : (keys k m).length = 2*(k+1)*m^(k+1) := by
  simp only [keys,List.length_flatMap,List.length_map,sites_length,List.map_const',
    List.sum_replicate_nat,List.length_finRange,Nat.pow_succ]
  ac_rfl

private theorem mem_keys {k m : Nat} (key : Key k m) : key ∈ keys k m := by
  rcases key with ⟨i,c,f,o⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_ofFn.mpr ⟨c,rfl⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f,List.mem_ofFn.mpr ⟨f,rfl⟩,List.mem_map.mpr ⟨o,mem_sites o,rfl⟩⟩

/-- The probability of failure for any admissible patch is at most the
maximum for a side-h face. A key whose patch does not fit always passes. -/
theorem patch_bound {k m ell : Nat} (a b h T : Nat) (hm : h≤m) (key : Key k m)
    (fit : inputCount (k+1) (m+2) ell ≤ T) :
    modelWeight a b (fun bits => ¬ Pass (ell:=ell) h key bits) *
      (a+b)^(T-inputCount (k+1) (m+2) ell) ≤ maxFailure a b k (ell+1) h T := by
  rcases key with ⟨i,c,f,o⟩
  by_cases valid : ∀ j, (o j).val+h≤m
  · let n := m+2
    let E := fun bits : Node k n (ell+1) → Bool => ¬succeeds (patch h o) bits
    have ne : outer c f ≠ front f := by
      intro e; have hh := congrArg Fin.val e
      dsimp [outer,front] at hh; split at hh <;> omega
    have law := axis_plane_law a b i (front f) (outer c f) ne E
    have cmp : inputCount k n (ell+1) ≤ inputCount (k+1) n ell := by
      dsimp [inputCount,n]; rw [Nat.pow_succ]
      have hcoeff : ell+1+1 ≤ (ell+1)*(m+2) := by
        have := Nat.mul_le_mul_left (ell+1) (show 2≤m+2 by omega)
        omega
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right ((m+2)^k) hcoeff
    let offset (j : Fin k) : Fin n := ⟨(o j).val,by have := (o j).isLt; dsimp [n]; omega⟩
    have shift := shifted_weight (ell:=ell+1) (s:=h+2) (n:=n) a b T
      (Nat.add_le_add_right hm 2) offset (fun _ => h) (fun _ => by dsimp; omega)
      (fun j => by change (o j).val+h+1<m+2; have := valid j; omega) (Nat.le_trans cmp fit)
    let z : Fin k → Fin (h+1) := fun _ => 0
    have zp : paddedLength z = h+2 := by simp [paddedLength,z]
    have az : @activeWidths k h (h+2) z = translated (fun _ => 0) (fun _ => h) := by
      funext x; apply propext; simp [activeWidths,z,translated]; rfl
    apply Nat.le_trans _ (individual_le_max a b k (ell+1) h T z)
    apply Nat.le_of_eq
    simp only [Pass,valid,forall_const]
    rw [show (modelWeight a b fun bits => ¬succeeds (patch h o)
        (fun z => bits (axisPlaneMap i (front f) (outer c f) z))) =
        modelWeight a b E * (a+b)^(inputCount (k+1) n ell-inputCount k n (ell+1)) from law]
    change _ * (a+b)^(T-inputCount (k+1) n ell) = _
    rw [Nat.mul_assoc,←Nat.pow_add,show inputCount (k+1) n ell-inputCount k n (ell+1)+
      (T-inputCount (k+1) n ell)=T-inputCount k n (ell+1) by change inputCount (k+1) n ell ≤ T at fit; omega,rectangleFailure,zp,rectWeight,az]
    exact shift
  · have ev (s : Node (k+1) (m+2) ell → Bool) : (¬Pass h (i,c,f,o) s) ↔ False :=
      ⟨fun hbad => hbad (fun hv => (valid hv).elim),False.elim⟩
    simp [modelWeight,ev]

/-- The probability paid for every position and direction is at most
2(k+1)m^(k+1) g_{k,ℓ+1}(h), independent of the number of seed candidates. -/
theorem all_patch_bound {k m ell : Nat} (a b h T : Nat) (hm : h≤m)
    (fit : inputCount (k+1) (m+2) ell ≤ T) :
    modelWeight a b (fun bits : Node (k+1) (m+2) ell → Bool => ∃ key : Key k m, ¬ Pass h key bits) *
      (a+b)^(T-inputCount (k+1) (m+2) ell) ≤ 2*(k+1)*m^(k+1)*maxFailure a b k (ell+1) h T := by
  have eq (s : Node (k+1) (m+2) ell → Bool) :
      (∃ key : Key k m, ¬ Pass h key s) ↔ ∃ key, key∈keys k m ∧ ¬ Pass h key s :=
    ⟨fun ⟨key,hk⟩ => ⟨key,mem_keys key,hk⟩,fun ⟨key,_,hk⟩ => ⟨key,hk⟩⟩
  have ub := model_union a b ((a+b)^(T-inputCount (k+1) (m+2) ell))
    (maxFailure a b k (ell+1) h T) (keys k m) (fun key s => ¬Pass h key s)
    (fun key _ => patch_bound a b h T hm key fit)
  rw [keys_length] at ub
  exact Nat.le_trans (Nat.mul_le_mul_right _ (modelWeight_mono fun s hbad => (eq s).mp hbad)) ub

end Bootstrap.SlabPatches
