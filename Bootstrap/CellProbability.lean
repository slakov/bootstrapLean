import Bootstrap.Faces
import Bootstrap.Cells

/-! Identify each boundary-cell test with the padded cube M(j,0). -/
namespace Bootstrap.CellProbability
open Box Faces Bernoulli

private def axes {d : Nat} (sh : Fin d → AxisPart) :=
  (List.finRange d).filter (fun i => sh i = .interior)

private theorem axis_mem {d : Nat} {sh : Fin d → AxisPart} {i : Fin d} :
    i ∈ axes sh ↔ sh i = .interior := by
  have h : i ∈ List.finRange d := List.mem_ofFn.mpr ⟨i,rfl⟩
  simp [axes,h]

private theorem axes_nodup {d : Nat} (sh : Fin d → AxisPart) : (axes sh).Nodup := by
  apply List.filter_sublist.nodup
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij h
  have e := congrArg Fin.val h
  simp [List.finRange] at e
  omega

private def axis {d : Nat} (sh : Fin d → AxisPart) (i : Fin (axes sh).length) : Fin d :=
  (axes sh)[i]

private theorem axis_free {d : Nat} (sh : Fin d → AxisPart) (i : Fin (axes sh).length) :
    sh (axis sh i) = .interior := axis_mem.mp (List.getElem_mem i.isLt)

private noncomputable def serial {d : Nat} (sh : Fin d → AxisPart) (i : Fin d)
    (hi : sh i = .interior) : Fin (axes sh).length :=
  Classical.choose (List.mem_iff_get.mp (axis_mem.mpr hi))

private theorem axis_serial {d : Nat} (sh : Fin d → AxisPart) (i : Fin d)
    (hi : sh i = .interior) : axis sh (serial sh i hi) = i :=
  Classical.choose_spec (List.mem_iff_get.mp (axis_mem.mpr hi))

private theorem axis_injective {d : Nat} (sh : Fin d → AxisPart) {i j : Fin (axes sh).length}
    (he : axis sh i = axis sh j) : i = j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt (axes_nodup sh)
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some he

private theorem serial_axis {d : Nat} (sh : Fin d → AxisPart) (i : Fin (axes sh).length) :
    serial sh (axis sh i) (axis_free sh i) = i :=
  axis_injective sh (axis_serial sh _ _)

private def endpoint {n : Nat} (hn : 4 ≤ n) (part : AxisPart) : Fin n :=
  if part = .upper then ⟨n-1,by omega⟩ else ⟨0,by omega⟩

noncomputable def embed {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (z : Site (dimension sh) n) (i : Fin d) : Fin n :=
  if h : sh i = .interior then z (serial sh i h) else endpoint hn (sh i)

private def project {d n : Nat} (sh : Fin d → AxisPart) (x : Site d n) (i : Fin (axes sh).length) :=
  x (axis sh i)

private theorem project_embed {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (z : Site (axes sh).length n) : project sh (embed hn sh z) = z := by
  funext i
  simp [project,embed,axis_free,serial_axis]

private theorem embed_inj {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    {z w : Site (axes sh).length n} (he : embed hn sh z = embed hn sh w) : z = w := by
  simpa only [project_embed] using congrArg (project sh) he

private theorem endpoint_part {n : Nat} (hn : 4 ≤ n) (part : AxisPart)
    (h : part ≠ .interior) : axisPart (endpoint hn part) = part := by
  have hpos : n-1 ≠ 0 := by omega
  have he : n-1+1=n := by omega
  cases part <;> simp_all [axisPart,endpoint]

private theorem endpoint_of_part {n : Nat} (hn : 4 ≤ n) (v : Fin n)
    (h : axisPart v ≠ .interior) : endpoint hn (axisPart v) = v := by
  apply Fin.ext
  by_cases hz : v.val=0
  · simp [axisPart,endpoint,hz]
  · by_cases hu : v.val+1=n
    · simp [axisPart,endpoint,hz,hu]
      omega
    · exact (h (by simp [axisPart,hz,hu])).elim

/-- All free coordinates lie in the interval 1 through n−2 in zero-based coordinates. -/
def inner {j n : Nat} (z : Site j n) : Prop := ∀ i, axisPart (z i) = .interior

/-- In the padded grid the active M(j,0) cell is the ordinary rectangle
with endpoints 1 and n−2 in every one of its j free coordinates. -/
theorem inner_iff_rectangle {j n : Nat} (hn : 4 ≤ n) (z : Site j n) :
    inner z ↔ Faces.rectangle (fun _ => ⟨1,by omega⟩) (fun _ => ⟨n-2,by omega⟩) z := by
  constructor
  · intro h i
    have hi := h i
    have hb := (z i).isLt
    by_cases hz : (z i).val = 0 <;> by_cases he : (z i).val+1=n <;>
      simp [axisPart,hz,he] at hi <;> change 1 ≤ (z i).val ∧ (z i).val ≤ n-2 <;> omega
  · intro h i
    obtain ⟨hl,hu⟩ := h i
    change 1 ≤ (z i).val at hl
    change (z i).val ≤ n-2 at hu
    have hz : (z i).val ≠ 0 := by omega
    have he : (z i).val+1 ≠ n := by omega
    simp [axisPart,hz,he]

private theorem cell_embed {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (z : Site (axes sh).length n) : InCell sh (embed hn sh z) ↔ inner z := by
  constructor
  · intro h i
    have hh := h (axis sh i)
    simpa only [embed,axis_free,dif_pos,serial_axis] using hh
  · intro h i
    by_cases hi : sh i = .interior
    · simpa [embed,hi] using h (serial sh i hi)
    · simpa [embed,hi] using endpoint_part hn (sh i) hi

private theorem embed_project_fixed {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (x : Site d n) (hfix : ∀ i, sh i ≠ .interior → x i = endpoint hn (sh i)) :
    embed hn sh (project sh x) = x := by
  funext i
  by_cases h : sh i = .interior
  · simp [embed,project,h,axis_serial]
  · simpa [embed,h] using (hfix i h).symm

private theorem embed_project_cell {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (x : Site d n) (hx : InCell sh x) : embed hn sh (project sh x) = x := by
  apply embed_project_fixed
  intro i hi
  rw [← hx i]
  exact (endpoint_of_part hn _ (fun e => hi ((hx i).symm.trans e))).symm

private def FreeStep {d n : Nat} (sh : Fin d → AxisPart) (x y : Site d n) : Prop :=
  ∃ i, sh i = .interior ∧ (∀ j, j ≠ i → x j = y j) ∧
    ((x i).val+1 = (y i).val ∨ (y i).val+1 = (x i).val)

private theorem step_embed {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    {z w : Site (axes sh).length n} (he : boxAdj z w) :
    FreeStep sh (embed hn sh z) (embed hn sh w) := by
  obtain ⟨a,hs,hm⟩ := he
  refine ⟨axis sh a,axis_free sh a,?_,?_⟩
  · intro j hj
    by_cases h : sh j = .interior
    · have hne : serial sh j h ≠ a := fun eq => hj ((axis_serial sh j h).symm.trans
          (congrArg (axis sh) eq))
      simpa [embed,h] using hs _ hne
    · simp [embed,h]
  · simpa only [embed,axis_free,dif_pos,serial_axis] using hm

private theorem step_project {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    {z : Site (axes sh).length n} {y : Site d n} (he : FreeStep sh (embed hn sh z) y) :
    boxAdj z (project sh y) ∧ embed hn sh (project sh y) = y := by
  obtain ⟨a,ha,hs,hm⟩ := he
  constructor
  · refine ⟨serial sh a ha,?_,?_⟩
    · intro j hj
      have hne : axis sh j ≠ a := fun eq => hj (axis_injective sh (eq.trans (axis_serial sh a ha).symm))
      have he' := hs _ hne
      simpa only [embed,axis_free,dif_pos,serial_axis,project] using he'
    · simpa [embed,ha,project,axis_serial] using hm
  · apply embed_project_fixed
    intro i hi
    have hne : i ≠ a := fun e => hi (e.symm ▸ ha)
    simpa [embed,hi] using (hs i hne).symm

private theorem support_transfer {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    {P : Site (axes sh).length n → Prop} {B : Site d n → Prop} {z : Site (axes sh).length n}
    (agree : ∀ w, P w ↔ B (embed hn sh w)) :
    HasSupport boxAdj P (axes sh).length z ↔ CellSupport sh B (embed hn sh z) := by
  constructor
  · rintro ⟨f,hf,hnbr⟩
    refine ⟨fun i => embed hn sh (f (serial sh i.val i.property)),?_,?_⟩
    · intro i j he
      have e := hf _ _ (embed_inj hn sh he)
      apply Subtype.ext
      simpa only [axis_serial] using congrArg (axis sh) e
    · intro i
      have h := hnbr (serial sh i.val i.property)
      exact ⟨(agree _).1 h.2,step_embed hn sh h.1⟩
  · rintro ⟨g,hg,hnbr⟩
    let lift (i : Fin (axes sh).length) : FreeAxis sh := ⟨_,axis_free sh i⟩
    have legal (i : Fin (axes sh).length) := step_project hn sh (hnbr (lift i)).2
    refine ⟨fun i => project sh (g (lift i)),?_,?_⟩
    · intro i j he
      have he' := hg _ _ ((legal i).2.symm.trans ((congrArg (embed hn sh) he).trans (legal j).2))
      exact axis_injective sh (congrArg Subtype.val he')
    · intro i
      exact ⟨(legal i).1,(agree _).2 (by rw [(legal i).2]; exact (hnbr (lift i)).1)⟩

private theorem node_eta {d n : Nat} (x : Node d n 0) : physical 0 x.2 = x := by
  apply Prod.ext
  · exact Fin.ext (by have h := x.1.isLt; change 0=x.1.val; omega)
  · rfl

private theorem physical_edge {j n : Nat} (z w : Site j n) :
    edge (physical 0 z) (physical 0 w) ↔ boxAdj z w := by simp [edge,physical]

private theorem support_nodes {j n : Nat} {P : Node j n 0 → Prop} {Q : Site j n → Prop}
    (agree : ∀ v, P (physical 0 v) ↔ Q v) (z : Site j n) :
    HasSupport edge P j (physical 0 z) ↔ HasSupport boxAdj Q j z := by
  constructor
  · rintro ⟨f,hi,hn⟩
    refine ⟨fun i => (f i).2,?_,?_⟩
    · intro i j he
      exact hi i j ((node_eta _).symm.trans ((congrArg (physical 0) he).trans (node_eta _)))
    · intro i
      have hh := hn i
      rw [← node_eta (f i)] at hh
      exact ⟨(physical_edge _ _).1 hh.1,(agree _).1 hh.2⟩
  · rintro ⟨f,hi,hn⟩
    exact ⟨fun i => physical 0 (f i),fun i j e => hi _ _ (congrArg Prod.snd e),
      fun i => ⟨(physical_edge _ _).2 (hn i).1,(agree _).2 (hn i).2⟩⟩

private theorem seed_or_cell {d n : Nat} (sh : Fin d → AxisPart) (A : Site d n → Prop)
    {x : Site d n} (hx : InCell sh x) (ha : A x) (t : Nat) : cellRound sh A t x := by
  induction t with
  | zero => exact ⟨hx,ha⟩
  | succ _ ih => exact Or.inl ih

private theorem process_cell {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (A : Site d n → Prop) (bits : Node (axes sh).length n 0 → Bool)
    (agree : ∀ z, bits (physical 0 z) = true ↔ A (embed hn sh z)) (t : Nat)
    (z : Site (axes sh).length n) :
    faceProcess inner bits t (physical 0 z) ↔ A (embed hn sh z) ∨ cellRound sh A t (embed hn sh z) := by
  induction t generalizing z with
  | zero => exact ⟨fun h => Or.inl ((agree z).1 h), fun h => (agree z).2 (h.elim id And.right)⟩
  | succ t ih =>
    have sup := (support_nodes (P := faceProcess inner bits t)
      (Q := fun z => A (embed hn sh z) ∨ cellRound sh A t (embed hn sh z)) ih z).trans
      (support_transfer hn sh (B := fun x => A x ∨ cellRound sh A t x) (fun _ => Iff.rfl))
    constructor
    · rintro (old | ⟨update,hs⟩)
      · exact (ih z).1 old |>.elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr ⟨(cell_embed hn sh z).2 update.2,sup.1 hs⟩)
    · rintro (seed | old | ⟨hcell,hs⟩)
      · exact Or.inl ((ih z).2 (Or.inl seed))
      · exact Or.inl ((ih z).2 (Or.inr old))
      · exact Or.inr ⟨⟨rfl,(cell_embed hn sh z).1 hcell⟩,sup.2 hs⟩

/-- Exact infection-round correspondence at every active site of the cell. -/
theorem cell_round_iff_face_process {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (A : Site d n → Prop) (bits : Node (dimension sh) n 0 → Bool)
    (agree : ∀ z, bits (physical 0 z) = true ↔ A (embed hn sh z)) (t : Nat)
    (z : Site (dimension sh) n) (hz : inner z) :
    cellRound sh A t (embed hn sh z) ↔ faceProcess inner bits t (physical 0 z) := by
  rw [process_cell hn sh A bits agree]
  exact ⟨Or.inr, fun h => h.elim (fun ha => seed_or_cell sh A ((cell_embed hn sh z).2 hz) ha t) id⟩

private theorem test_success_iff {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart)
    (A : Site d n → Prop) (bits : Node (axes sh).length n 0 → Bool)
    (agree : ∀ z, bits (physical 0 z) = true ↔ A (embed hn sh z)) :
    succeeds inner bits ↔ ∀ x, InCell sh x → ∃ t, cellRound sh A t x := by
  constructor
  · intro h x hx
    let z := project sh x
    have he : embed hn sh z = x := embed_project_cell hn sh x hx
    have hcell : InCell sh (embed hn sh z) := he.symm ▸ hx
    obtain ⟨t,ht⟩ := h z ((cell_embed hn sh z).1 hcell)
    rcases (process_cell hn sh A bits agree t z).1 ht with hseed | hround
    · exact ⟨0,⟨hx,he ▸ hseed⟩⟩
    · exact ⟨t,he ▸ hround⟩
  · intro h z hz
    obtain ⟨t,ht⟩ := h (embed hn sh z) ((cell_embed hn sh z).2 hz)
    exact ⟨t,(process_cell hn sh A bits agree t z).2 (Or.inr ht)⟩

/-- The actual test at an individual cell has the iid M(j,0) failure law
on the (n−2)-side active cube, times the common weight of unused seeds. -/
theorem cell_failure_law {d n : Nat} (hn : 4 ≤ n) (sh : Fin d → AxisPart) (a b : Nat) :
    weight a b (sites n d).length (cellFailure sh) =
    modelWeight a b (fun bits : Node (dimension sh) n 0 → Bool => ¬ succeeds inner bits) *
      (a+b)^(n^d-inputCount (dimension sh) n 0) := by
  let place (w : Node (axes sh).length n 0) := embed hn sh w.2
  have inj (z w : Node (axes sh).length n 0) (he : place z=place w) : z=w :=
    (node_eta z).symm.trans ((congrArg (physical 0) (embed_inj hn sh he)).trans (node_eta w))
  have hd : dimension sh = (axes sh).length := rfl
  rw [hd,← cell_input_law a b place inj (fun bits => ¬ succeeds inner bits)]
  apply weight_congr
  intro s
  exact not_congr ((test_success_iff hn sh _ _ (fun z => (seedsOn_iff_siteIndex _ s).symm)).symm)

/-- Pointwise version of the cell-law identification, on the original
coordinates of an already sampled box. -/
theorem cell_failure_iff {d n : Nat} (hn : 4≤n) (sh : Fin d → AxisPart)
    (bits : Bits (sites n d).length) :
    cellFailure sh bits ↔ ¬succeeds inner (fun z : Node (dimension sh) n 0 =>
      bits (siteIndex (embed hn sh z.2))) :=
  not_congr ((test_success_iff hn sh _ _ (fun _ => (seedsOn_iff_siteIndex _ bits).symm)).symm)

/-- The entire padded line underlying a one-dimensional shape, including
its two endpoints, is precisely a coordinate line through a corner. -/
theorem one_axis_embedding {d n : Nat} (hn : 4≤n) (sh : Fin d → AxisPart) (one : dimension sh=1) :
    ∃ i : Fin d, ∃ c : Site d n, IsCorner c ∧ ∀ v : Fin n,
      embed hn sh (fun _ => v) = (fun j => if j=i then v else c j) := by
  have len : (axes sh).length = 1 := one
  let u : Fin (axes sh).length := ⟨0,by omega⟩
  let i := axis sh u
  let c := embed hn sh (fun _ => ⟨0,by omega⟩)
  have single (j : Fin d) (free : sh j = .interior) : j=i := by
    have he : serial sh j free = u := Fin.ext (by have := (serial sh j free).isLt; dsimp [u]; omega)
    exact (axis_serial sh j free).symm.trans (congrArg (axis sh) he)
  refine ⟨i,c,?_,?_⟩
  · intro j
    dsimp only [c,embed]
    by_cases hf : sh j=.interior
    · simp [hf]
    · rw [dif_neg hf]
      by_cases hu : sh j=.upper <;> simp [endpoint,hu] <;> omega
  · intro v
    funext j
    by_cases hf : sh j=.interior
    · simp [embed,single j hf,axis_free,i]
    · have neq : j≠i := fun he => hf (he ▸ axis_free sh u)
      simp [embed,c,hf,neq]

end Bootstrap.CellProbability
