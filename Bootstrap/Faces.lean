import Bootstrap.Cells
import Bootstrap.Growth
import Bootstrap.CanonicalLines

/-! Frozen exterior seeds and private Bernoulli coordinates in the box
process of Section 3. Ordinary grid sites have channel `ℓ` and their private
bits have channels smaller than `ℓ`. The ambient finite grid can be padded
outside all the active intervals; only sites in the chosen rectangle update. -/

namespace Bootstrap.Faces

open Bernoulli Growth

abbrev Node (k n ell : Nat) := Fin (ell+1) × Site k n

def physical {k n : Nat} (ell : Nat) (x : Site k n) : Node k n ell := (Fin.last ell, x)

def edge {k n ell : Nat} (x y : Node k n ell) : Prop :=
  x.1.val = ell ∧ ((y.1.val = ell ∧ boxAdj x.2 y.2) ∨ (y.1.val < ell ∧ x.2 = y.2))

def updates {k n ell : Nat} (F : Site k n → Prop) (x : Node k n ell) : Prop :=
  x.1.val = ell ∧ F x.2

/-- A rectangular active set, specified by inclusive endpoints in each
coordinate of a padded grid. -/
def rectangle {k n : Nat} (lo hi : Site k n) (x : Site k n) : Prop :=
  ∀ i, (lo i).val ≤ (x i).val ∧ (x i).val ≤ (hi i).val

/-- The process M(k,ℓ), with initially seeded exterior neighbours present at
all times and private bits attached to just their own site. -/
def faceProcess {k n ell : Nat} (F : Site k n → Prop) (bits : Node k n ell → Bool) :=
  faceRound edge (updates F) (fun z => bits z = true) k

def succeeds {k n ell : Nat} (F : Site k n → Prop) (bits : Node k n ell → Bool) : Prop :=
  ∀ x, F x → ∃ t, faceProcess F bits t (physical ell x)

/-- Number of free coordinates of a product cell in the lower/interior/upper decomposition. -/
def dimension {d : Nat} (shape : Fin d → Box.AxisPart) : Nat :=
  ((List.finRange d).filter fun i => decide (shape i = Box.AxisPart.interior)).length

def cellFailure {d n : Nat} (shape : Fin d → Box.AxisPart) (s : Bits (sites n d).length) : Prop :=
  ¬ ∀ x, Box.InCell shape x → ∃ t, Box.cellRound shape (seedsOn (sites n d) s) t x

def enumNodes (k n ell : Nat) : List (Node k n ell) :=
  (List.ofFn (fun i : Fin (ell+1) => i)).flatMap fun c =>
    (sites n k).map (fun x => (c,x))

theorem mem_enum {k n ell : Nat} (x : Node k n ell) : x ∈ enumNodes k n ell :=
  List.mem_flatMap.mpr ⟨x.1,List.mem_ofFn.mpr ⟨x.1,rfl⟩,
    List.mem_map.mpr ⟨x.2,mem_sites x.2,rfl⟩⟩

private theorem nodup_indices {V : Type} {m : Nat} (f : Fin m → V)
    (hf : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.nodup_cons]
    constructor
    · rintro he
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp he
      exact Fin.succ_ne_zero i (hf _ _ hi)
    · exact ih _ (fun i j h => Fin.succ_inj.mp (hf i.succ j.succ h))

theorem nodup_enum (k n ell : Nat) : (enumNodes k n ell).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro c _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) (sites_nodup n k)
  · refine List.Pairwise.imp ?_ (nodup_indices (fun i : Fin (ell+1) => i) (fun _ _ h => h))
    intro a b hab x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst e)

def inputCount (k n ell : Nat) := (ell+1)*n^k

theorem enum_length (k n ell : Nat) : (enumNodes k n ell).length = inputCount k n ell := by
  simp only [enumNodes,List.length_flatMap,List.length_map,sites_length,
    List.map_const',List.length_ofFn,List.sum_replicate_nat,inputCount]

noncomputable def idx {k n ell : Nat} (x : Node k n ell) :
    Fin (enumNodes k n ell).length := Classical.choose (List.mem_iff_get.mp (mem_enum x))

theorem idx_spec {k n ell : Nat} (x : Node k n ell) : (enumNodes k n ell)[idx x] = x :=
  Classical.choose_spec (List.mem_iff_get.mp (mem_enum x))

theorem idx_inj {k n ell : Nat} (x y : Node k n ell) (e : idx x = idx y) : x = y :=
  (idx_spec x).symm.trans ((congrArg (fun i : Fin (enumNodes k n ell).length =>
    (enumNodes k n ell)[i]) e).trans (idx_spec y))

/-- The iid law, as an integer numerator on the common denominator
`(a+b)^inputCount`. Padding gives independent unused variables. -/
noncomputable def modelWeight {k n ell : Nat} (a b : Nat) (E : (Node k n ell → Bool) → Prop) :=
  weight a b (enumNodes k n ell).length (fun s => E (fun x => s (idx x)))

/-- Place all original channels in the face plane, including its in-plane
exterior sites. The new private channel is the outward physical site. -/
def planeMap {k n ell : Nat} (front outer : Fin n) (z : Node k n (ell+1)) : Node (k+1) n ell :=
  Fin.cases (physical ell (slice outer z.2)) (fun j => (j,slice front z.2)) z.1

private theorem planeMap_inj {k n ell : Nat} {front outer : Fin n} (h : outer ≠ front)
    (x y : Node k n (ell+1)) (e : planeMap front outer x = planeMap front outer y) : x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  have allIndices : ∀ p q : Fin (ell+2),
      planeMap front outer (p,x) = planeMap front outer (q,y) → (p,x) = (q,y) := by
    intro p; refine Fin.cases ?_ (fun a => ?_) p
    · intro q; refine Fin.cases ?_ (fun b => ?_) q
      · intro he; congr 1; funext l; exact congrArg (fun z : Node (k+1) n ell => z.2 l.succ) he
      · intro he; exact (h (congrArg (fun z : Node (k+1) n ell => z.2 0) he)).elim
    · intro q; refine Fin.cases ?_ (fun b => ?_) q
      · intro he; exact (h (congrArg (fun z : Node (k+1) n ell => z.2 0) he.symm)).elim
      · intro he
        have e₁ : a = b := congrArg Prod.fst he
        have e₂ : x = y := by funext l; exact congrArg (fun z : Node (k+1) n ell => z.2 l.succ) he
        rw [e₁,e₂]
  exact allIndices i j e

/-- The iid law on model nodes is preserved by projection along any
injective map, including an embedding in a larger padded grid. -/
theorem model_projection {k n ell K N L : Nat} (a b : Nat)
    (map : Node k n ell → Node K N L) (inj : ∀ x y, map x = map y → x = y)
    (E : (Node k n ell → Bool) → Prop) :
    modelWeight a b (fun bits => E (fun z => bits (map z))) =
      modelWeight a b E * (a+b)^(inputCount K N L-inputCount k n ell) := by
  let ys := enumNodes k n ell
  let f (i : Fin ys.length) := idx (map ys[i])
  have hf (i j : Fin ys.length) (hh : f i = f j) : i = j := by
    have same := inj ys[i] ys[j] (idx_inj _ _ hh)
    apply Fin.ext
    apply List.getElem?_inj i.isLt (nodup_enum k n ell)
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some same
  let E' (s : Bits ys.length) := E (fun z => s (idx z))
  have he (s : Bits (enumNodes K N L).length) :
      E (fun z => s (idx (map z))) ↔ E' (fun i => s (f i)) := by
    simp only [E',f,ys,idx_spec]
  unfold modelWeight
  rw [weight_congr he, weight_projection a b ys.length _ f hf E']
  simp only [E',ys,enum_length]

theorem modelWeight_mono {k n ell : Nat} {a b : Nat} {E H : (Node k n ell → Bool) → Prop}
    (he : ∀ s, E s → H s) : modelWeight a b E ≤ modelWeight a b H :=
  weight_mono (fun _ => he _)

/-- The whole face test, with its extra private Bernoulli bit at each active
site, has exactly the standalone M(k,ℓ+1) distribution. This equality holds
for every event on the face inputs, including failure. -/
theorem plane_law {k n ell : Nat} (a b : Nat) (front outer : Fin n) (h : outer ≠ front)
    (E : (Node k n (ell+1) → Bool) → Prop) :
    modelWeight a b (fun bits => E (fun z => bits (planeMap front outer z))) =
      modelWeight a b E * (a+b)^(inputCount (k+1) n ell - inputCount k n (ell+1)) :=
  model_projection a b _ (planeMap_inj h) E

/-- Project the iid seed sample of the ordinary box to any injectively
embedded collection of model inputs. This includes all exterior neighbours
of a boundary-cell test. -/
theorem cell_input_law {d k n ell : Nat} (a b : Nat) (embed : Node k n ell → Site d n)
    (inj : ∀ z w, embed z = embed w → z = w) (E : (Node k n ell → Bool) → Prop) :
    weight a b (sites n d).length (fun s => E (fun z => s (siteIndex (embed z)))) =
      modelWeight a b E * (a+b)^(n^d-inputCount k n ell) := by
  let ys := enumNodes k n ell
  let f (i : Fin ys.length) := siteIndex (embed ys[i])
  have hf (i j : Fin ys.length) (hh : f i = f j) : i = j := by
    have e₁ : embed ys[i] = embed ys[j] :=
      (siteIndex_spec _).symm.trans ((congrArg (fun t : Fin (sites n d).length => (sites n d)[t]) hh).trans (siteIndex_spec _))
    have same := inj ys[i] ys[j] e₁
    apply Fin.ext
    apply List.getElem?_inj i.isLt (nodup_enum k n ell)
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some same
  let E' (s : Bits ys.length) := E (fun z => s (idx z))
  have he (s : Bits (sites n d).length) :
      E (fun z => s (siteIndex (embed z))) ↔ E' (fun i => s (f i)) := by
    simp only [E',f,ys,idx_spec]
  unfold modelWeight
  rw [weight_congr he, weight_projection a b ys.length _ f hf E']
  simp only [E',ys,enum_length,sites_length]

private theorem along_slice {k n : Nat} (front : Fin n) {x y : Site k n} (h : boxAdj x y) :
    boxAdj (slice front x) (slice front y) := by
  obtain ⟨i,ht,hm⟩ := h
  refine ⟨i.succ,?_,hm⟩
  intro j
  exact Fin.cases (fun _ => rfl) (fun a he => ht a (fun e => he (congrArg Fin.succ e))) j

private theorem across_slices {k n : Nat} (a b : Fin n) (x : Site k n)
    (h : a.val+1 = b.val ∨ b.val+1 = a.val) : boxAdj (slice a x) (slice b x) := by
  refine ⟨0,?_,h⟩
  intro j
  exact Fin.cases (fun hn => (hn rfl).elim) (fun _ _ => rfl) j

private theorem plane_edges {k n ell : Nat} (front outer : Fin n)
    (adjacent : front.val+1 = outer.val ∨ outer.val+1 = front.val)
    (x y : Node k n (ell+1)) (he : edge x y) :
    edge (planeMap front outer x) (planeMap front outer y) := by
  obtain ⟨i,x⟩ := x
  have ei : i = (Fin.last ell).succ := Fin.ext he.1
  subst i
  obtain ⟨j,y⟩ := y
  revert he
  refine Fin.cases ?_ (fun a => ?_) j
  · intro h
    rcases h.2 with ⟨h',_⟩ | ⟨_,h'⟩
    · have hf : 0 = ell+1 := h'; omega
    · change x = y at h'; subst y
      exact ⟨rfl,Or.inl ⟨rfl,across_slices front outer x adjacent⟩⟩
  · intro h
    rcases h.2 with ⟨hp,hm⟩ | ⟨hp,hm⟩
    · change a.val+1 = ell+1 at hp
      exact ⟨rfl,Or.inl ⟨by change a.val = ell; omega,along_slice front hm⟩⟩
    · change a.val+1 < ell+1 at hp
      exact ⟨rfl,Or.inr ⟨by change a.val < ell; omega,congrArg (slice front) hm⟩⟩

/-- At positive threshold, freezing inactive sites is equivalent to deleting
their outgoing edges. This identifies the eventual face state with a closed
bootstrap state. -/
private theorem guarded_round {V : Type} (e : V → V → Prop) (F A : V → Prop) (r : Nat)
    (t : Nat) (x : V) :
    faceRound e F A (r+1) t x ↔ round (fun z w => F z ∧ e z w) (r+1) A t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro (old | ⟨hx,f,hi,hf⟩)
      · exact Or.inl ((ih x).1 old)
      · exact Or.inr ⟨f,hi,fun i => ⟨⟨hx,(hf i).1⟩,(ih _).1 (hf i).2⟩⟩
    · rintro (old | ⟨f,hi,hf⟩)
      · exact Or.inl ((ih x).2 old)
      · exact Or.inr ⟨(hf 0).1.1,f,hi,fun i => ⟨(hf i).1.2,(ih _).2 (hf i).2⟩⟩

/-- One inward infected site lowers the threshold from `k+1` to `k`, and the
outward seed supplies the new private bit. The inward plane need only be
eventually infected on the active face. The lateral exterior seeds and all
inherited private bits use their original positions in the target. -/
theorem downward_face {k n ell : Nat} (front back outer : Fin n)
    (frontBack : front.val+1 = back.val ∨ back.val+1 = front.val)
    (frontOuter : front.val+1 = outer.val ∨ outer.val+1 = front.val) (bo : back ≠ outer)
    (F : Site k n → Prop) (G : Site (k+1) n → Prop)
    (inside : ∀ x, F x → G (slice front x)) (bits : Node (k+1) n ell → Bool)
    (inward : ∀ x, F x → ∃ t, faceProcess G bits t (physical ell (slice back x)))
    (pass : succeeds F (fun z => bits (planeMap front outer z))) :
    ∀ x, F x → ∃ t, faceProcess G bits t (physical ell (slice front x)) := by
  let ge (z w : Node (k+1) n ell) := updates G z ∧ edge z w
  let ready := closure ge (k+1) (fun z => bits z = true)
  have hf : outer ≠ front := by
    intro he
    have hval := congrArg Fin.val he
    omega
  have hb : back ≠ front := by
    intro he
    have hval := congrArg Fin.val he
    omega
  have all (t : Nat) (z : Node k n (ell+1)) (h : faceProcess F (fun w => bits (planeMap front outer w)) t z) :
      ready (planeMap front outer z) := by
    apply faceRound_lift (adj := edge) (adj' := edge) (r := k) (active := updates F)
      (seeds := fun w => bits (planeMap front outer w) = true) (ready := ready)
      (planeMap front outer) (planeMap_inj hf) (plane_edges front outer frontOuter)
      (fun u hu => closure_contains_seed _ hu) ?_ ?_ t z h
    · rintro ⟨i,y⟩ ⟨hi,hy⟩ hs
      have ei : i = (Fin.last ell).succ := Fin.ext hi
      subst i
      apply closure_closed ge (k+1) _ _
      obtain ⟨f,hinj,hf'⟩ := hs
      exact ⟨f,hinj,fun j => ⟨⟨⟨rfl,inside y hy⟩,(hf' j).1⟩,(hf' j).2⟩⟩
    · rintro ⟨i,y⟩ ⟨hi,hy⟩
      have ei : i = (Fin.last ell).succ := Fin.ext hi
      subst i
      obtain ⟨t',ht⟩ := inward y hy
      refine ⟨physical ell (slice back y),⟨rfl,Or.inl ⟨rfl,across_slices front back y frontBack⟩⟩,
        ⟨t',(guarded_round edge (updates G) _ k t' _).1 ht⟩,?_⟩
      rintro ⟨j,v⟩ _
      refine Fin.cases ?_ (fun l => ?_) j
      · intro eq
        exact bo (congrArg (fun w : Node (k+1) n ell => w.2 0) eq)
      · intro eq
        exact hb (congrArg (fun w : Node (k+1) n ell => w.2 0) eq)
  intro x hx
  obtain ⟨t,h⟩ := pass x hx
  obtain ⟨s,hs⟩ := all t (physical (ell+1) x) h
  exact ⟨s,(guarded_round edge (updates G) _ k s _).2 hs⟩

end Bootstrap.Faces
