import Bootstrap.FixedFaces

/-! The lower bound in Lemma 3.4. A line along a corner of the active cube
stays healthy when its own channels and the outward physical neighbours are
healthy. -/
namespace Bootstrap.FixedLine

open Faces Bernoulli

private noncomputable def distinctList {V : Type} : List V → List V
  | [] => []
  | x::xs => by classical exact if x ∈ distinctList xs then distinctList xs else x::distinctList xs

private theorem dedup_props {V : Type} (xs : List V) :
    (distinctList xs).Nodup ∧ (distinctList xs).length ≤ xs.length ∧
      ∀ x, x ∈ distinctList xs ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => simp [distinctList]
  | cons x xs ih =>
    by_cases hx : x ∈ distinctList xs
    · simp only [distinctList,hx,if_true,List.length_cons]
      refine ⟨ih.1,by have := ih.2.1; omega,fun y => ?_⟩
      rw [ih.2.2,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ (ih.2.2 x).1 hx) id⟩
    · simp only [distinctList,hx,if_false,List.nodup_cons,List.length_cons,List.mem_cons]
      exact ⟨⟨id,ih.1⟩,by have := ih.2.1; omega,fun y => or_congr_right (ih.2.2 y)⟩

private def line {d m : Nat} (u : Fin (m+2)) : Site (d+1) (m+2) :=
  Fin.cases u (fun _ => ⟨1,by omega⟩)

private def lateral {d m : Nat} (u : Fin (m+2)) (j : Fin d) (i : Fin (d+1)) : Fin (m+2) :=
  if i=j.succ then ⟨0,by omega⟩ else line u i

private def inside {m : Nat} (i : Fin m) : Fin (m+2) := ⟨i.val+1,by have := i.isLt; omega⟩

private def blacklist (d ell m : Nat) : List (Node (d+1) (m+2) ell) :=
  physical ell (line 0) :: physical ell (line (Fin.last (m+1))) ::
    ((enumNodes 1 m ell).map (fun z => (z.1,line (inside (z.2 0))))) ++
    (List.finRange d).flatMap (fun j => (List.finRange m).map (fun i => physical ell (lateral (inside i) j)))

private theorem mem_line {d ell m : Nat} (i : Fin m) (c : Fin (ell+1)) :
    (c,line (inside i)) ∈ blacklist d ell m := by
  unfold blacklist
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(c,fun _ => i),mem_enum _,rfl⟩))

private theorem mem_lateral {d ell m : Nat} (i : Fin m) (j : Fin d) :
    physical ell (lateral (inside i) j) ∈ blacklist d ell m := by
  unfold blacklist
  apply List.mem_cons_of_mem; apply List.mem_cons_of_mem; apply List.mem_append.mpr; right
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨j,by simp [List.finRange,List.mem_ofFn],i,by simp [List.finRange,List.mem_ofFn],rfl⟩

private theorem blacklist_length (d ell m : Nat) :
    (blacklist d ell m).length = (d+1+ell)*m+2 := by
  simp only [blacklist,List.length_cons,List.length_append,List.length_map,enum_length,inputCount,
    Nat.pow_one,List.length_flatMap,List.length_finRange,List.map_const',List.sum_replicate_nat,
    Nat.add_mul]
  omega

private theorem frozen {d n ell : Nat} {F : Site d n → Prop} {bits : Node d n ell → Bool}
    {z : Node d n ell} (hz : ¬updates F z) {t : Nat} (h : faceProcess F bits t z) : bits z=true := by
  induction t with
  | zero => exact h
  | succ t ih => rcases h with h | ⟨ha,_⟩; exact ih h; exact (hz ha).elim

private def cube {d m : Nat} (z : Site d (m+2)) : Prop :=
  ∀ j, 1 ≤ (z j).val ∧ (z j).val ≤ m

private theorem line_closed {d ell m : Nat} (bits : Node (d+1) (m+2) ell → Bool)
    (zero : ∀ z, z ∈ blacklist d ell m → bits z=false) (t : Nat) (u : Fin (m+2)) :
    ¬ faceProcess cube bits t (physical ell (line u)) := by
  induction t generalizing u with
  | zero =>
    change ¬ bits (physical ell (line u)) = true
    have mem : physical ell (line u) ∈ blacklist d ell m := by
      by_cases h0 : u.val=0
      · have he : u=0 := Fin.ext h0
        subst u; exact List.mem_cons_self
      · by_cases hE : u.val=m+1
        · have he : u=Fin.last (m+1) := Fin.ext hE
          subst u; exact List.mem_cons_of_mem _ List.mem_cons_self
        · let i : Fin m := ⟨u.val-1,by have := u.isLt; omega⟩
          have he : inside i = u := Fin.ext (by dsimp [inside,i]; omega)
          rw [←he]; exact mem_line i (Fin.last ell)
    rw [zero _ mem]; decide
  | succ t ih =>
    rintro (old | ⟨hactive,f,hf,hbits⟩)
    · exact ih u old
    · have hu : 1 ≤ u.val ∧ u.val ≤ m := hactive.2 0
      let i : Fin m := ⟨u.val-1,by omega⟩
      have ei : inside i = u := Fin.ext (by dsimp [inside,i]; omega)
      let inward (j : Fin d) (v : Fin (d+1)) : Fin (m+2) :=
        if v=j.succ then ⟨2,by omega⟩ else line u v
      have axis (a : Fin (d+1)) : ∃ j, (f a).1.val = ell ∧ (f a).2 = inward j := by
        obtain ⟨hedge,hinf⟩ := hbits a
        rcases hedge.2 with ⟨hphys,r,hstay,hstep⟩ | ⟨hpriv,eq⟩
        · have ec : (f a).1 = Fin.last ell := Fin.ext hphys
          by_cases hr : r.val=0
          · have er : r=0 := Fin.ext hr
            subst r
            have el : (f a).2 = line ((f a).2 0) := by
              funext v; refine Fin.cases rfl (fun j => ?_) v
              exact (hstay j.succ (Fin.succ_ne_zero j)).symm
            have e : f a = physical ell (line ((f a).2 0)) := Prod.ext ec el
            exact (ih _ (e ▸ hinf)).elim
          · let j : Fin d := ⟨r.val-1,by have := r.isLt; omega⟩
            have ej : r=j.succ := Fin.ext (by dsimp [j];omega)
            rw [ej] at hstay hstep
            change 1+1 = ((f a).2 j.succ).val ∨ ((f a).2 j.succ).val+1=1 at hstep
            by_cases h0 : ((f a).2 j.succ).val=0
            · have el : (f a).2 = lateral u j := by
                funext v; by_cases hv : v=j.succ
                · subst v; apply Fin.ext; simpa [lateral] using h0
                · simpa [lateral,hv] using (hstay v hv).symm
              have e : f a = physical ell (lateral u j) := Prod.ext ec el
              have hfr : ¬updates cube (f a) := by
                intro ha; have hh := (ha.2 j.succ).1; omega
              have hstart := frozen hfr hinf
              have hzero := zero (physical ell (lateral (inside i) j)) (mem_lateral i j)
              rw [ei,←e] at hzero; simp [hzero] at hstart
            · refine ⟨j,hphys,?_⟩
              funext v; by_cases hv : v=j.succ
              · subst v; apply Fin.ext; simp [inward]; omega
              · simpa [inward,hv] using (hstay v hv).symm
        · have hz : ¬updates cube (f a) := fun h => Nat.ne_of_lt hpriv h.1
          have hstart := frozen hz hinf
          have hzero := zero _ (mem_line (d := d) i (f a).1)
          change line u = (f a).2 at eq
          rw [ei,eq] at hzero; change bits (f a) = false at hzero
          simp [hzero] at hstart
      let faxis (a : Fin (d+1)) := Classical.choose (axis a)
      apply Box.no_injection_succ d faxis
      intro a b he
      obtain ⟨ca,sa⟩ := Classical.choose_spec (axis a)
      obtain ⟨cb,sb⟩ := Classical.choose_spec (axis b)
      apply hf
      exact Prod.ext (Fin.ext (ca.trans cb.symm)) (sa.trans ((congrArg inward he).trans sb.symm))

private theorem width_count (d ell m : Nat) (hm : 0<m) :
    (d+1+ell)*m+2 ≤ inputCount (d+1) (m+2) ell := by
  have hlog (d : Nat) : d+1 ≤ 2^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [Nat.pow_succ]; omega
  have hh : d+1 ≤ (m+2)^d := Nat.le_trans (hlog d) (Nat.pow_le_pow_left (by omega) _)
  have hm' : m+2 ≤ (m+2)^(d+1) := by
    simpa using (Nat.pow_le_pow_right (show 0<m+2 by omega) (show 1≤d+1 by omega))
  have h1 : (d+1)*m+2 ≤ (m+2)^(d+1) := by
    have h' := Nat.mul_le_mul_right (m+2) hh
    change (d+1)*(m+2) ≤ (m+2)^d*(m+2) at h'
    change (d+1)*m+2 ≤ (m+2)^d*(m+2)
    rw [Nat.mul_add (d+1)] at h'
    omega
  have h2 := Nat.mul_le_mul_left ell (by omega : m ≤ (m+2)^(d+1))
  change (d+1+ell)*m+2 ≤ (ell+1)*(m+2)^(d+1)
  rw [Nat.add_mul (d+1),Nat.add_mul ell,Nat.one_mul]; omega

/-- The line obstruction gives the sharp exponential lower bound in Lemma
3.4 for every positive dimension, with `k=d+1` and threshold `k`. -/
theorem fixed_face_lower (a b d ell m T : Nat) (hm : 0<m)
    (hT : (ell+1)*(2*m+2)^(d+1) ≤ T) :
    b^((d+1+ell)*m+2)*(a+b)^(T-((d+1+ell)*m+2)) ≤ maxFailure a b (d+1) ell m T := by
  let k := d+1
  let C := inputCount k (m+2) ell
  let r := (k+ell)*m+2
  let xs := blacklist d ell m
  let ys := distinctList xs
  have props := dedup_props xs
  have hr : r ≤ C := width_count d ell m hm
  have hc : C ≤ T := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : m+2 ≤ 2*m+2) k)) hT
  have hylen : ys.length ≤ r := Nat.le_trans props.2.1 (Nat.le_of_eq (blacklist_length d ell m))
  have event (bits : Node k (m+2) ell → Bool) (h : ∀ z,z ∈ ys → bits z=false) :
      ¬succeeds cube bits := by
    intro pass
    let u := inside (⟨0,hm⟩ : Fin m)
    have hcube : @cube k m (line u) := by
      intro i; exact Fin.cases ⟨Nat.le_refl _,hm⟩ (fun _ => ⟨Nat.le_refl _,hm⟩) i
    obtain ⟨t,ht⟩ := pass _ hcube
    exact line_closed bits (fun z hz => h z ((props.2.2 z).2 hz)) t u ht
  have hew := modelWeight_mono (a := a) (b := b) event
  rw [FixedFaces.all_healthy_weight a b ys props.1] at hew
  let w : Fin k → Fin (m+1) := fun _ => 0
  have he : paddedLength w = m+2 := by simp [paddedLength,w]
  have ha : @activeWidths k m (m+2) w = cube := by
    funext x
    simp [activeWidths,cube,w]
  have hw := individual_le_max a b k ell m T w
  rw [rectangleFailure, he, rectWeight, ha] at hw
  apply Nat.le_trans _ hw
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hew)
  change b^r*(a+b)^(T-r) ≤ (b^ys.length*(a+b)^(C-ys.length))*(a+b)^(T-C)
  rw [Nat.mul_assoc,← Nat.pow_add,show C-ys.length+(T-C)=T-ys.length by omega]
  exact FixedFaces.cap_mono a b T _ _ hylen (Nat.le_trans hr hc)

end Bootstrap.FixedLine
