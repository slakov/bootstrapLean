import Bootstrap.SurvivorSpheres
import Bootstrap.ReadLower
import Bootstrap.CubeCover

/-! Quantitative finite version of the simultaneous sphere tests. The
numerator of the mean is computed from individual independent-child
seed marginals. Their overlap is handled by the read-four inequality. -/
namespace Bootstrap.FineLocalProbability

open Faces Bernoulli FineLocalGeometry Backward Witness ShortPath

open Classical in
noncomputable def childMass {k n ell : Nat} (a b r : Nat) (level : Site k n → Nat) (F : Site k n → Prop)
    (v w : Site k n) :=
  let j := (outwardNodes level ell w).length
  if level w=level v+1 ∧ F w then b*binomialTailWeight a b j r*(a+b)^(inputCount k n ell-(j+1)) else 0

noncomputable def meanMass {k n : Nat} (a b ell r : Nat) (level : Site k n → Nat) (F : Site k n → Prop)
    (v : Site k n) := ((neighbours v).map (childMass (ell:=ell) a b r level F v)).sum

/-- Lower tail for the actual count Z at a specified parent. -/
theorem gain_bound {k n ell : Nat} (hn : 3≤n) (hk : 0<k) (a b r goal H : Nat) (ab : 0<a+b)
    (level : Site k n → Nat) (F : Site k n → Prop) (v : Site k n) (gfit : goal≤2*k)
    (mu : 16*(goal+H)*(a+b)^(inputCount k n ell) ≤ meanMass a b ell r level F v) :
    modelWeight a b (fun bits : Node k n ell → Bool => gains level F bits r v≤goal)*2^H ≤
      (a+b)^(inputCount k n ell) := by
  classical
  let xs := neighbours v
  let N := (enumNodes k n ell).length
  let I (i : Fin xs.length) (s : Bits N) := decide (qualifies level F (fun z => s (idx z)) r v xs[i])
  let mask (i : Fin xs.length) (j : Fin N) := decide (readsChild level F v xs[i] (enumNodes k n ell)[j])
  have dep (i) : UsesOnly (mask i) (I i) := by
    intro s t agree
    apply decide_eq_decide.mpr
    apply child_local
    intro z hz; apply agree (idx z)
    change decide (readsChild level F v xs[i] (enumNodes k n ell)[idx z]) = true
    rw [idx_spec]; exact decide_eq_true hz
  have read (j : Fin N) : ones xs.length (fun i => mask i j) ≤ 4 := by
    have hh := ones_on_list (fun w => decide (readsChild level F v w (enumNodes k n ell)[j])) xs
    change ones xs.length (fun i => decide (readsChild level F v xs[i] (enumNodes k n ell)[j])) ≤ 4
    rw [hh]; simpa only [decide_eq_true_eq] using child_read_bound hn level F v (enumNodes k n ell)[j]
  have marg (i : Fin xs.length) : weight a b N (fun s => I i s=true)=childMass (ell:=ell) a b r level F v xs[i] := by
    by_cases valid : level xs[i]=level v+1 ∧ F xs[i]
    · have h := qualifying_weight (ell:=ell) hn a b r level F v xs[i] valid.1 valid.2
      simpa only [I,decide_eq_true_eq,childMass,if_pos valid] using h
    · have emp (s : Bits N) : I i s=true ↔ False := by
        simp only [I,decide_eq_true_eq]
        exact ⟨fun h => valid ⟨h.1,h.2.1⟩,False.elim⟩
      simp only [emp,weight_empty,childMass,if_neg valid]
  have exactMean : meanNumerator a b I=meanMass a b ell r level F v := by
    change (List.ofFn (fun i : Fin xs.length => weight a b N (fun s => I i s=true))).sum =
      (xs.map (childMass (ell:=ell) a b r level F v)).sum
    simp only [marg]
    apply congrArg List.sum
    apply List.ext_getElem
    · simp
    · intros; simp
  have xl : xs.length=2*k := neighbours_length v
  have ub := read_lower_rare a b N xs.length 4 goal H ab (by omega) (by decide) (by omega)
    mask I dep read (by simpa only [exactMean,N,enum_length] using mu)
  have count (s : Bits N) : successes I s=gains level F (fun z => s (idx z)) r v := by
    have hh := ones_on_list (fun w => decide (qualifies level F (fun z => s (idx z)) r v w)) xs
    simpa only [successes,I,decide_eq_true_eq] using hh
  simpa only [count,N,enum_length] using ub

theorem initial_low_weight {k n ell : Nat} (hn : 3≤n) (a b r : Nat) (level : Site k n → Nat)
    (x : Site k n) : modelWeight a b (fun bits : Node k n ell → Bool => initialSupport level bits x<r) =
    weight a b (outwardNodes level ell x).length (fun s => ones _ s<r) *
      (a+b)^(inputCount k n ell-(outwardNodes level ell x).length) := by
  let ys := outwardNodes level ell x
  let proj (i : Fin ys.length) := idx ys[i]
  have inj (i j : Fin ys.length) (h : proj i=proj j) : i=j := by
    apply Fin.ext; apply List.getElem?_inj i.isLt (source_nodup hn level ell x)
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some (idx_inj _ _ h)
  have event (s : Bits (enumNodes k n ell).length) : initialSupport level (fun z => s (idx z)) x<r ↔
      ones ys.length (fun i => s (proj i))<r := by
    change countOn (fun z => s (idx z)=true) ys < r ↔ ones ys.length (fun i => s (idx ys[i])) < r
    rw [ones_on_list (fun z => s (idx z)) ys]
  unfold modelWeight
  rw [weight_congr event,weight_projection a b _ _ proj inj (fun s => ones _ s<r),enum_length]

private theorem in_ball {k n : Nat} (hn : 3≤n) (x y : Site k n) :
    y∈ball neighbours (distance x y) x := by
  have aux {r : Nat} {v w : Site k n} (hw : TorusWalk v r w) : w∈ball neighbours r v := by
    induction hw with
    | nil v => simp [ball]
    | step adj _ ih => exact List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ ((mem_neighbours hn _ _).mpr adj),ih⟩
  exact aux (shortest_walk hn x y)

private theorem ambient_le_box {k n : Nat} (x y : Site k n) : distance x y ≤ boxDistance x y := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change cycleDistance (x 0) (y 0) + distance (fun j => x j.succ) (fun j => y j.succ) ≤
      pathGap (x 0) (y 0) + boxDistance (fun j => x j.succ) (fun j => y j.succ)
    exact Nat.add_le_add (Nat.min_le_left _ _) (ih _ _)

/-- A complete finite local estimate. The two inputs are numeric: the
explicit binomial gain mean at each tested sphere and the final ordinary
binomial lower tail at the root. Sphere tests cost at most (2k+1)^T/2^H. -/
theorem sphere_union {k n ell : Nat} (hn : 3≤n) (hk : 0<k) (a b r T H : Nat) (ab : 0<a+b)
    (F : Site k n → Prop) (root : Site k n) (hr : F root) (level : Site k n → Nat)
    (zero : level root=0) (dist : ∀ v, distance root v≤level v)
    (e : Node k n ell → Node k n ell → Prop)
    (valid : ∀ v, F v → ∀ z, z∈BaseEstimate.fullNodes ell v → e (physical ell v) z)
    (kr : k≤r) (targets : Nat → Nat) (b0 : targets 0=0)
    (width : ∀ i, i<T → targets (i+1) ≤ 2*k)
    (means : ∀ i, i<T → ∀ v, F v → level v+i+1=T →
      16*(targets (i+1)+H)*(a+b)^(inputCount k n ell) ≤ meanMass a b ell (r-targets i) level F v) :
    modelWeight a b (fun s : Node k n ell → Bool =>
      ¬Growth.faceRound e (updates F) (fun z => s z=true) k (T+1) (physical ell root)) * 2^H ≤
    weight a b (outwardNodes level ell root).length (fun s => ones _ s < r-targets T) *
      (a+b)^(inputCount k n ell-(outwardNodes level ell root).length)*2^H +
    (2*k+1)^T*(a+b)^(inputCount k n ell) := by
  let B := ball neighbours T root
  let V := Node k n ell → Bool
  let bad (v : Site k n) (s : V) := F v ∧ level v<T ∧
    gains level F s (r-targets (T-1-level v)) v < targets (T-1-level v+1)
  let fail (s : V) := ¬Growth.faceRound e (updates F) (fun z => s z=true) k (T+1) (physical ell root)
  let low (s : V) := initialSupport level s root < r-targets T
  have union : modelWeight a b fail≤modelWeight a b low+modelWeight a b (fun s => ∃ v, v∈B ∧ bad v s) := by
    apply Nat.le_trans _ (weight_union_le ..)
    apply modelWeight_mono (H:=fun s => low s ∨ ∃ v, v∈B ∧ bad v s)
    intro s h
    by_cases small : low s
    · exact Or.inl small
    right
    apply Classical.byContradiction
    intro none
    apply h
    apply sphere_tests hn level F e s root hr zero valid r T kr targets b0 _ (Nat.le_of_not_gt small)
    intro i hi v hv lev
    apply Nat.le_of_not_gt
    intro g
    have mem : v∈B := ball_mono neighbours (Nat.le_trans (dist v) (by omega)) (in_ball hn root v)
    exact none ⟨v,mem,hv,by omega,by simpa only [show T-1-level v=i by omega] using g⟩
  have each (v : Site k n) (_ : v∈B) : modelWeight a b (bad v)*2^H ≤ (a+b)^(inputCount k n ell) := by
    by_cases eligible : F v ∧ level v<T
    · let i := T-1-level v
      have small : i<T := by dsimp [i]; omega
      have cap := gain_bound hn hk a b (r-targets i) (targets (i+1)) H ab level F v (width i small)
        (means i small v eligible.1 (by dsimp [i]; omega))
      exact Nat.le_trans (Nat.mul_le_mul_right _ (modelWeight_mono (fun _ h => Nat.le_of_lt h.2.2))) cap
    · have empty (s : V) : bad v s ↔ False := ⟨fun h => eligible ⟨h.1,h.2.1⟩,False.elim⟩
      simp [modelWeight,empty]
  have united := CubeCover.model_union a b (2^H) ((a+b)^(inputCount k n ell)) B bad each
  have size := ball_size neighbours (2*k) (fun v : Site k n => Nat.le_of_eq (neighbours_length v)) T root
  apply Nat.le_trans (Nat.mul_le_mul_right _ union)
  rw [Nat.add_mul,show modelWeight a b low = _ from initial_low_weight hn a b (r-targets T) level root]
  exact Nat.add_le_add_left (Nat.le_trans united (Nat.mul_le_mul_right _ size)) _

private noncomputable def lowBin (a b n threshold : Nat) := weight a b n (fun s => ones n s < threshold)

/-- Specialization to the padded ordinary box with exterior and private
seeds. The root has exactly 2k+ℓ initial Bernoulli trials. -/
theorem box_union {k n ell : Nat} (hn : 3≤n) (hk : 0<k) (a b r T H : Nat) (ab : 0<a+b)
    (lo hi root : Site k n) (hr : rectangle lo hi root)
    (pad : ∀ v, rectangle lo hi v → BaseEstimate.HasPadding v)
    (kr : k≤r) (targets : Nat → Nat) (b0 : targets 0=0) (width : ∀ i, i<T → targets (i+1)≤2*k)
    (means : ∀ i, i<T → ∀ v, rectangle lo hi v → boxDistance root v+i+1=T →
      16*(targets (i+1)+H)*(a+b)^(inputCount k n ell) ≤
        meanMass a b ell (r-targets i) (boxDistance root) (rectangle lo hi) v) :
    modelWeight a b (fun s : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) s (T+1) (physical ell root)) * 2^H ≤
    weight a b (2*k+ell) (fun s => ones _ s < r-targets T) *
      (a+b)^(inputCount k n ell-(2*k+ell))*2^H + (2*k+1)^T*(a+b)^(inputCount k n ell) := by
  have eq := source_count (boxDistance root) ell root
  have all := box_source_count ell root root (pad root hr)
  rw [box_distance_self,Nat.add_zero] at all
  have size : (outwardNodes (boxDistance root) ell root).length = 2*k+ell := by omega
  have bound := sphere_union hn hk a b r T H ab _ root hr _ (box_distance_self root)
    (ambient_le_box root) edge (fun v hv _ hz => BaseEstimate.full_edge hn (pad v hv) hz)
    kr targets b0 width means
  change _ ≤ lowBin a b _ (r-targets T)*_*_+_ at bound
  simpa only [size] using bound

/-- On the torus every site is eligible to update. -/
theorem torus_union {k n ell : Nat} (hn : 3≤n) (hk : 0<k) (a b r T H : Nat) (ab : 0<a+b)
    (root : Site k n) (kr : k≤r) (targets : Nat → Nat) (b0 : targets 0=0)
    (width : ∀ i, i<T → targets (i+1)≤2*k)
    (means : ∀ i, i<T → ∀ v, distance root v+i+1=T →
      16*(targets (i+1)+H)*(a+b)^(inputCount k n ell) ≤
        meanMass a b ell (r-targets i) (distance root) (fun _ => True) v) :
    modelWeight a b (fun s : Node k n ell → Bool => ¬BaseEstimate.torusProcess s (T+1) (physical ell root)) * 2^H ≤
    weight a b (2*k+ell) (fun s => ones _ s < r-targets T) *
      (a+b)^(inputCount k n ell-(2*k+ell))*2^H + (2*k+1)^T*(a+b)^(inputCount k n ell) := by
  have eq := source_count (distance root) ell root
  have all := torus_source_count hn ell root root
  rw [distance_self,Nat.mul_zero,Nat.add_zero] at all
  have size : (outwardNodes (distance root) ell root).length = 2*k+ell := by omega
  have valid (v : Site k n) (_ : True) (z : Node k n ell) (hz : z∈BaseEstimate.fullNodes ell v) :
      BaseEstimate.torusEdge (physical ell v) z := by
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl,Or.inl ⟨rfl,(mem_neighbours hn _ _).mp hw⟩⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨rfl,Or.inr ⟨i.isLt,rfl⟩⟩
  have bound := sphere_union hn hk a b r T H ab (fun _ => True) root trivial _
    (distance_self root) (fun _ => Nat.le_refl _) BaseEstimate.torusEdge valid kr targets b0 width
    (fun i hi v _ => means i hi v)
  change _ ≤ lowBin a b _ (r-targets T)*_*_+_ at bound
  simpa only [size] using bound

end Bootstrap.FineLocalProbability
