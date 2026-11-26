import Bootstrap.NucleusGrowth
import Bootstrap.LocalIndependence

/-! Disjoint side-`m` candidate cubes in a translated, padded target.
The candidates are placed along its first axis. Their physical seed events
are independent, including from tests supported outside their own cube. -/
namespace Bootstrap.CandidateCubes

open Bernoulli Faces BoxSchedule LocalIndependence

/-- A packing consists of growth schedules having a common target and
pairwise disjoint initial cubes. -/
structure Packing (d N m q : Nat) (F : Site d N → Prop) where
  plan : Fin q → Plan d N m
  target : ∀ i, (plan i).target = F
  separate : ∀ i j, i ≠ j → ∀ x, (plan i).nucleus x → ¬ (plan j).nucleus x

/-- Construct `q` disjoint candidates in an arbitrary translated
rectangle with the required length in its first direction. -/
def along_first {k N m q : Nat} (lo hi : Site (k+1) N) (hm : 0<m)
    (hl : ∀ i, 0<(lo i).val) (hh : ∀ i, (hi i).val+1<N)
    (sides : ∀ i, (lo i).val+m ≤ (hi i).val+1)
    (long : (lo 0).val+q*m ≤ (hi 0).val+1) :
    Packing (k+1) N m q (rectangle lo hi) := by
  let anchor (u : Fin q) (i : Fin (k+1)) := (lo i).val + if i=0 then u.val*m else 0
  have fit (u : Fin q) (i : Fin (k+1)) : anchor u i + m ≤ (hi i).val+1 := by
    by_cases e : i=0
    · subst i
      have hu := Nat.mul_le_mul_right m u.isLt
      simp only [Nat.succ_mul] at hu
      simp [anchor]; omega
    · simpa [anchor,e] using sides i
  let P (u : Fin q) : Plan (k+1) N m := {
    I := fun i => ⟨(lo i).val,(hi i).val,anchor u i,Nat.le_add_right _ _,by
      have := fit u i; omega⟩
    positive := hm, paddedLo := hl, paddedHi := hh, fits := fit u }
  refine ⟨P,fun _ => rfl,?_⟩
  intro i j hij x hx hy
  have hi := hx 0
  have hj := hy 0
  change anchor i 0 ≤ _ ∧ _ < anchor i 0+m at hi
  change anchor j 0 ≤ _ ∧ _ < anchor j 0+m at hj
  simp [anchor] at hi hj
  have dis (s t : Fin q) (hlt : s.val<t.val) : s.val*m+m ≤ t.val*m := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt
  by_cases he : i.val<j.val
  · have := dis _ _ he; omega
  · have ne : i.val ≠ j.val := fun e => hij (Fin.ext e)
    have := dis j i (by omega); omega

/-- Physical sites of a candidate are initially infected. -/
def Full {d N m ell : Nat} (P : Plan d N m) (bits : Node d N ell → Bool) :=
  ∀ x, P.nucleus x → bits (physical ell x) = true

/-- Events whose inputs have locations outside this candidate. -/
def OffCube {d N m ell : Nat} (P : Plan d N m) (E : (Node d N ell → Bool) → Prop) :=
  ∀ s t, (∀ z, ¬P.nucleus z.2 → s z=t z) → (E s ↔ E t)

private def position {d N m : Nat} (P : Plan d N m) (x : Site d m) : Site d N :=
  fun i => ⟨(P.I i).anchor + (x i).val,by
    have := (x i).isLt
    have := P.fits i
    have := P.paddedHi i
    omega⟩

private theorem position_inj {d N m : Nat} (P : Plan d N m) {x y : Site d m}
    (e : position P x = position P y) : x=y := by
  funext i; apply Fin.ext
  have he := congrArg (fun z : Site d N => (z i).val) e
  simpa only [position,Nat.add_left_cancel_iff] using he

private theorem position_range {d N m : Nat} (P : Plan d N m) (x : Site d N) :
    P.nucleus x ↔ ∃ u, position P u=x := by
  constructor
  · intro hx
    let u (i : Fin d) : Fin m := ⟨(x i).val-(P.I i).anchor,by have := hx i; omega⟩
    refine ⟨u,?_⟩
    funext i; apply Fin.ext
    have := hx i
    change (P.I i).anchor + ((x i).val-(P.I i).anchor) = _
    omega
  · rintro ⟨u,rfl⟩ i
    have := (u i).isLt
    simp only [position]; omega

private theorem weight_ones (a b k : Nat) :
    weight a b k (fun s => ∀ i, s i=true) = a^k := by
  induction k with
  | zero => simp [weight]; intro i; exact Fin.elim0 i
  | succ k ih =>
    have same : (fun s : Bits k => ∀ i, prepend true s i = true) = fun s => ∀ i, s i = true := by
      funext s; apply propext
      exact ⟨fun h i => h i.succ, fun h i => Fin.cases rfl h i⟩
    have emp : (fun s : Bits k => ∀ i, prepend false s i = true) = fun _ => False := by
      funext s; apply propext; exact ⟨fun h => Bool.noConfusion (h 0),False.elim⟩
    simp only [weight,same,emp,weight_empty,ih,Nat.mul_zero,Nat.zero_add,Nat.pow_succ]
    ac_rfl

/-- The exact marginal is the `m^d`-fold product of the seed density. -/
theorem full_weight {d N m : Nat} (P : Plan d N m) (a b ell : Nat) :
    modelWeight a b (Full (ell := ell) P) =
      a^(m^d)*(a+b)^(inputCount d N ell-m^d) := by
  let xs := sites m d
  let f (i : Fin xs.length) := idx (physical ell (position P xs[i]))
  have hf (i j : Fin xs.length) (h : f i=f j) : i=j := by
    have e := idx_inj _ _ h
    have same := position_inj P (congrArg Prod.snd e)
    apply Fin.ext; apply List.getElem?_inj i.isLt (sites_nodup m d)
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some same
  have ev (s : Bits (enumNodes d N ell).length) :
      Full P (fun z => s (idx z)) ↔ ∀ i, s (f i)=true := by
    constructor
    · intro h i; exact h _ ((position_range P _).2 ⟨_,rfl⟩)
    · intro h x hx
      obtain ⟨u,rfl⟩ := (position_range P x).1 hx
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (mem_sites u)
      rw [← hi]; exact h i
  unfold modelWeight
  rw [weight_congr ev, weight_projection a b _ _ f hf (fun s => ∀ i, s i=true), weight_ones]
  simp only [xs,sites_length,enum_length]

private theorem volume_le {k N m : Nat} (P : Plan (k+1) N m) (ell : Nat) :
    m^(k+1) ≤ inputCount (k+1) N ell := by
  have h₁ := P.fits 0; have h₂ := P.paddedHi 0
  have le := Nat.pow_le_pow_left (by omega : m≤N) (k+1)
  unfold inputCount; rw [Nat.succ_mul]; omega

theorem full_marginal {k N m : Nat} (P : Plan (k+1) N m) (a b ell : Nat) :
    modelWeight a b (Full (ell := ell) P) * (a+b)^(m^(k+1)) =
      (a+b)^(inputCount (k+1) N ell)*a^(m^(k+1)) := by
  rw [full_weight,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (volume_le P ell),Nat.mul_comm]

private def OnCube {d N m ell : Nat} (P : Plan d N m) (E : (Node d N ell → Bool) → Prop) :=
  ∀ s t, (∀ z, P.nucleus z.2 → s z=t z) → (E s ↔ E t)

private theorem full_on {d N m ell : Nat} (P : Plan d N m) : OnCube P (Full (ell := ell) P) := by
  intro s t eq
  have he x (hx : P.nucleus x) := eq (physical ell x) hx
  exact ⟨fun h x hx => (he x hx).symm.trans (h x hx),fun h x hx => (he x hx).trans (h x hx)⟩

private theorem on_off_joint {d N m ell : Nat} (P : Plan d N m) (a b : Nat)
    {E H : (Node d N ell → Bool) → Prop} (inside : OnCube P E) (outside : OffCube P H) :
    modelWeight a b (fun s => E s ∧ H s) * (a+b)^(inputCount d N ell) =
      modelWeight a b E * modelWeight a b H := by
  let U (i : Fin (enumNodes d N ell).length) := P.nucleus (enumNodes d N ell)[i].2
  have fact (z : Node d N ell) : U (idx z) ↔ P.nucleus z.2 := by
    change P.nucleus ((enumNodes d N ell)[idx z]).2 ↔ _
    rw [idx_spec z]
  have hE : DependsOn (fun s => E (fun z => s (idx z))) U := by
    intro s t eq
    exact inside _ _ (fun z hz => eq (idx z) ((fact z).2 hz))
  have hH : DependsOn (fun s => H (fun z => s (idx z))) (fun i => ¬U i) := by
    intro s t eq
    exact outside _ _ (fun z hz => eq (idx z) (fun h => hz ((fact z).1 h)))
  simpa only [modelWeight,enum_length] using
    (disjoint_factor (a := a) (b := b) hE hH (fun _ h hn => hn h))

/-- Factorization for the original inputs of a single growth test. -/
theorem full_off_joint {d N m ell : Nat} (P : Plan d N m) (a b : Nat)
    (E : (Node d N ell → Bool) → Prop) (outside : OffCube P E) :
    modelWeight a b (fun s => Full P s ∧ E s) * (a+b)^(inputCount d N ell) =
      modelWeight a b (Full (ell := ell) P) * modelWeight a b E :=
  on_off_joint P a b (full_on P) outside

private theorem model_congr {d N ell a b : Nat} {E H : (Node d N ell → Bool) → Prop}
    (h : ∀ s, E s ↔ H s) : modelWeight a b E = modelWeight a b H :=
  weight_congr (fun _ => h _)

private theorem not_full_marginal {k N m : Nat} (P : Plan (k+1) N m) (a b ell : Nat) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬Full P s) * (a+b)^(m^(k+1)) =
      (a+b)^(inputCount (k+1) N ell)*((a+b)^(m^(k+1))-a^(m^(k+1))) := by
  let A := a^(m^(k+1))
  let V := (a+b)^(m^(k+1))
  let T := (a+b)^(inputCount (k+1) N ell)
  let yes := modelWeight a b (Full (ell := ell) P)
  let no := modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬Full P s)
  have h : yes+no=T := by
    simpa only [yes,no,T,modelWeight,enum_length] using
      weight_add_compl a b (enumNodes (k+1) N ell).length (fun s => Full P (fun z => s (idx z)))
  have all := congrArg (fun x => x*V) h
  change (yes+no)*V = T*V at all
  rw [Nat.add_mul] at all
  have seed : yes*V=T*A := full_marginal P a b ell
  change no*V=T*(V-A)
  rw [Nat.mul_sub]; omega

private def NoneIn {d N m q ell : Nat} {F : Site d N → Prop} (Q : Packing d N m q F)
    (xs : List (Fin q)) (s : Node d N ell → Bool) := ∀ j, j∈xs → ¬Full (Q.plan j) s

private theorem none_list {k N m q ell : Nat} {F : Site (k+1) N → Prop}
    (Q : Packing (k+1) N m q F) (a b : Nat) (hab : 0<a+b) (xs : List (Fin q)) (hd : xs.Nodup) :
    modelWeight a b (NoneIn (ell := ell) Q xs) * ((a+b)^(m^(k+1)))^xs.length =
      (a+b)^(inputCount (k+1) N ell)*((a+b)^(m^(k+1))-a^(m^(k+1)))^xs.length := by
  let V := (a+b)^(m^(k+1))
  let A := a^(m^(k+1))
  let T := (a+b)^(inputCount (k+1) N ell)
  have hT : 0<T := Nat.pow_pos hab
  induction xs with
  | nil =>
    have eq := model_congr (a:=a) (b:=b) (fun s : Node (k+1) N ell → Bool =>
      (show NoneIn Q [] s ↔ True by simp [NoneIn]))
    rw [eq]
    simp only [List.length_nil,Nat.pow_zero,Nat.mul_one,modelWeight,weight_univ,enum_length]
  | cons i xs ih =>
    obtain ⟨absent,hd⟩ := List.nodup_cons.mp hd
    have h := ih hd
    let E (s : Node (k+1) N ell → Bool) := ¬Full (Q.plan i) s
    have law := on_off_joint (Q.plan i) a b (E := E) (H := NoneIn Q xs)
      (fun s t he => not_congr (full_on (Q.plan i) s t he)) (by
        intro s t eq
        have e (j : Fin q) (hj : j∈xs) : Full (Q.plan j) s ↔ Full (Q.plan j) t :=
          full_on _ s t (fun z hz => eq z (Q.separate j i (fun e => absent (e ▸ hj)) _ hz))
        exact ⟨fun h j hj => (not_congr (e j hj)).1 (h j hj),
          fun h j hj => (not_congr (e j hj)).2 (h j hj)⟩)
    have eq : modelWeight a b (NoneIn (ell := ell) Q (i::xs)) =
        modelWeight a b (fun s => E s ∧ NoneIn Q xs s) := by
      apply model_congr; intro s; simp [NoneIn,E]
    have marg : modelWeight a b E*V=T*(V-A) := not_full_marginal (Q.plan i) a b ell
    change modelWeight a b (NoneIn (ell := ell) Q (i::xs)) * V^(xs.length+1) = T*(V-A)^(xs.length+1)
    rw [eq,Nat.pow_succ,Nat.pow_succ]
    apply Nat.eq_of_mul_eq_mul_left hT
    calc
      _ = (modelWeight a b (fun s => E s ∧ NoneIn Q xs s)*T)*(V^xs.length*V) := by ac_rfl
      _ = (modelWeight a b E * V)*(modelWeight a b (NoneIn (ell := ell) Q xs)*V^xs.length) := by
        rw [law]; ac_rfl
      _ = _ := by rw [marg,h]; ac_rfl

private theorem finRange_nodup (q : Nat) : (List.finRange q).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij h
  have e := congrArg Fin.val h
  simp [List.finRange] at e
  omega

/-- Probability that every candidate contains an initially healthy site. -/
theorem none_full {k N m q ell : Nat} {F : Site (k+1) N → Prop}
    (Q : Packing (k+1) N m q F) (a b : Nat) (hab : 0<a+b) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ∀ i, ¬Full (Q.plan i) s) *
        ((a+b)^(m^(k+1)))^q =
      (a+b)^(inputCount (k+1) N ell)*((a+b)^(m^(k+1))-a^(m^(k+1)))^q := by
  have h := none_list (ell := ell) Q a b hab (List.finRange q) (finRange_nodup q)
  have eq : NoneIn (ell := ell) Q (List.finRange q) = fun s => ∀ i, ¬Full (Q.plan i) s := by
    funext s; apply propext
    exact ⟨fun h i => h i (List.mem_ofFn.mpr ⟨i,rfl⟩),fun h i _ => h i⟩
  simpa only [eq,List.length_finRange] using h

private theorem union_scaled {d N ell q : Nat} (a b den num : Nat)
    (E : Fin q → (Node d N ell → Bool) → Prop)
    (cost : ∀ i, modelWeight a b (E i)*den ≤ num) :
    modelWeight a b (fun s => ∃ i, E i s)*den ≤ q*num := by
  have aux (xs : List (Fin q)) :
      modelWeight a b (fun s => ∃ i, i∈xs ∧ E i s)*den ≤ xs.length*num := by
    induction xs with
    | nil => simp [modelWeight]
    | cons i xs ih =>
      let R (s : Node d N ell → Bool) := ∃ j, j∈xs ∧ E j s
      have eq : modelWeight a b (fun s => ∃ j, j∈i::xs ∧ E j s) =
          modelWeight a b (fun s => E i s ∨ R s) := by
        apply model_congr
        intro s
        constructor
        · rintro ⟨j,hj,e⟩
          rcases List.mem_cons.mp hj with he|he
          · exact Or.inl (he ▸ e)
          · exact Or.inr ⟨j,he,e⟩
        · rintro (e|⟨j,hj,e⟩)
          · exact ⟨i,List.mem_cons_self,e⟩
          · exact ⟨j,List.mem_cons_of_mem _ hj,e⟩
      rw [eq]
      have hu : modelWeight a b (fun s => E i s ∨ R s) ≤ modelWeight a b (E i)+modelWeight a b R :=
        weight_union_le a b _ _ _
      exact Nat.le_trans (Nat.mul_le_mul_right den hu) (by
        rw [Nat.add_mul,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*num)]
        exact Nat.add_le_add (cost i) ih)
  have h := aux (List.finRange q)
  have eq : modelWeight a b (fun s => ∃ i, i∈List.finRange q ∧ E i s) =
      modelWeight a b (fun s => ∃ i, E i s) := by
    apply model_congr; intro s
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩⟩
  simpa only [eq,List.length_finRange] using h

/-- With single-cube seed probability `A/V` and growth-failure
probability at most `e/E`, the target failure probability is at most
`((V-A)/V)^q + q*(A/V)*(e/E)`. -/
theorem failure_bound_event {k N m q ell : Nat} {F : Site (k+1) N → Prop}
    (Q : Packing (k+1) N m q F) (a b e E : Nat) (hab : 0<a+b)
    (growth : Fin q → (Node (k+1) N ell → Bool) → Prop)
    (outside : ∀ i, OffCube (Q.plan i) (growth i))
    (cost : ∀ i, modelWeight a b (fun s => ¬growth i s)*E ≤ (a+b)^(inputCount (k+1) N ell)*e)
    (H : (Node (k+1) N ell → Bool) → Prop)
    (sufficient : ∀ i s, Full (Q.plan i) s → growth i s → H s) :
    let A := a^(m^(k+1))
    let V := (a+b)^(m^(k+1))
    let T := (a+b)^(inputCount (k+1) N ell)
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬ H s) * (V^q*(V*E)) ≤
      T*((V-A)^q*(V*E)+q*A*e*V^q) := by
  dsimp only
  let A := a^(m^(k+1))
  let V := (a+b)^(m^(k+1))
  let T := (a+b)^(inputCount (k+1) N ell)
  let none (s : Node (k+1) N ell → Bool) := ∀ i, ¬Full (Q.plan i) s
  let fail (i : Fin q) (s : Node (k+1) N ell → Bool) := Full (Q.plan i) s ∧ ¬growth i s
  have hT : 0<T := Nat.pow_pos hab
  have joint (i : Fin q) : modelWeight a b (fail i)*(V*E) ≤ T*(A*e) := by
    let bad := fun s => ¬growth i s
    have law : modelWeight a b (fail i)*T = modelWeight a b (Full (ell := ell) (Q.plan i))*modelWeight a b bad :=
      full_off_joint _ _ _ _ (fun s t hs => not_congr (outside i s t hs))
    have marg : modelWeight a b (Full (ell := ell) (Q.plan i))*V = T*A := full_marginal _ _ _ _
    apply Nat.le_of_mul_le_mul_left _ hT
    calc
      _ = (modelWeight a b (fail i)*T)*(V*E) := by ac_rfl
      _ = (modelWeight a b (Full (ell := ell) (Q.plan i))*V)*(modelWeight a b bad*E) := by
        rw [law]; ac_rfl
      _ ≤ (T*A)*(T*e) := Nat.mul_le_mul (Nat.le_of_eq marg) (cost i)
      _ = _ := by ac_rfl
  have no : modelWeight a b none*V^q=T*(V-A)^q := none_full Q a b hab
  have some := union_scaled a b (V*E) (T*(A*e)) fail joint
  let bad (s : Node (k+1) N ell → Bool) := ∃ i, fail i s
  have hu : modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬H s) ≤ modelWeight a b none+modelWeight a b bad := by
    apply Nat.le_trans (modelWeight_mono (H := fun s => none s ∨ bad s) ?_) (weight_union_le _ _ _ _ _)
    intro s hf
    by_cases h : ∃ i, Full (Q.plan i) s
    · obtain ⟨i,hi⟩ := h
      exact Or.inr ⟨i,hi,fun pass => hf (sufficient i s hi pass)⟩
    · exact Or.inl (fun i hi => h ⟨i,hi⟩)
  calc
    _ ≤ (modelWeight a b none+modelWeight a b bad)*(V^q*(V*E)) := Nat.mul_le_mul_right _ hu
    _ = (modelWeight a b none*V^q)*(V*E)+(modelWeight a b bad*(V*E))*V^q := by rw [Nat.add_mul]; ac_rfl
    _ ≤ (T*(V-A)^q)*(V*E)+(q*(T*(A*e)))*V^q := by
      rw [no]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ some) _
    _ = _ := by dsimp only [A,V,T]; rw [Nat.mul_add]; ac_rfl

theorem failure_bound {k N m q ell : Nat} {F : Site (k+1) N → Prop}
    (Q : Packing (k+1) N m q F) (a b e E : Nat) (hab : 0<a+b)
    (growth : Fin q → (Node (k+1) N ell → Bool) → Prop)
    (outside : ∀ i, OffCube (Q.plan i) (growth i))
    (cost : ∀ i, modelWeight a b (fun s => ¬growth i s)*E ≤ (a+b)^(inputCount (k+1) N ell)*e)
    (sufficient : ∀ i s, Full (Q.plan i) s → growth i s → succeeds F s) :
    let A := a^(m^(k+1))
    let V := (a+b)^(m^(k+1))
    let T := (a+b)^(inputCount (k+1) N ell)
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬ succeeds F s) * (V^q*(V*E)) ≤
      T*((V-A)^q*(V*E)+q*A*e*V^q) :=
  failure_bound_event Q a b e E hab growth outside cost (succeeds F) sufficient

end Bootstrap.CandidateCubes
