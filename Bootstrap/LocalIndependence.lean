import Bootstrap.ShortPath
import Bootstrap.GridProbability
import Bootstrap.Cover

/-! Product-law factorization for events determined by disjoint input regions.
For the graph applications, bits have a vertex location, so disjointness is
a consequence of the triangle inequality for graph balls. -/

namespace Bootstrap.LocalIndependence

open Bernoulli ShortPath
variable {V : Type}

def DependsOn {k : Nat} (E : Bits k → Prop) (U : Fin k → Prop) : Prop :=
  ∀ s t, (∀ i, U i → s i = t i) → (E s ↔ E t)

def DisjointBits {k : Nat} (U W : Fin k → Prop) : Prop := ∀ i, U i → ¬ W i

private theorem tail_depends {k : Nat} {E : Bits (k+1) → Prop} {U : Fin (k+1) → Prop}
    (h : DependsOn E U) (b : Bool) :
    DependsOn (fun s => E (prepend b s)) (fun i => U i.succ) := by
  intro s t he
  apply h
  exact Fin.cases (fun _ => rfl) (fun i hi => he i hi)

private theorem drop_head {k : Nat} {E : Bits (k+1) → Prop} {U : Fin (k+1) → Prop}
    (h : DependsOn E U) (h0 : ¬ U 0) (s : Bits k) :
    E (prepend false s) ↔ E (prepend true s) :=
  h _ _ (Fin.cases (fun hi => (h0 hi).elim) (fun _ _ => rfl))

private theorem split_factor (a b T z w x y c d : Nat)
    (hz : z*T = x*c) (hw : w*T = y*d) (he : c=d ∨ x=y) :
    (b*z+a*w)*((a+b)*T) = (b*x+a*y)*(b*c+a*d) := by
  calc
    _ = (a+b)*(b*(z*T)+a*(w*T)) := by
      rw [Nat.mul_add, Nat.add_mul]
      ac_rfl
    _ = (a+b)*(b*(x*c)+a*(y*d)) := by rw [hz,hw]
    _ = _ := by
      rcases he with he | he
      · subst d
        simp only [Nat.add_mul,Nat.mul_add]
        ac_rfl
      · subst y
        simp only [Nat.add_mul,Nat.mul_add]
        ac_rfl

/-- Exact factorization with the probability denominators cleared. No
assumption on the number of seeds or positivity of their weights is needed. -/
theorem disjoint_factor {a b k : Nat} {E F : Bits k → Prop} {U W : Fin k → Prop}
    (hE : DependsOn E U) (hF : DependsOn F W) (hUW : DisjointBits U W) :
    weight a b k (fun s => E s ∧ F s) * (a+b)^k = weight a b k E * weight a b k F := by
  induction k with
  | zero =>
    by_cases he : E (fun i => Fin.elim0 i) <;> by_cases hf : F (fun i => Fin.elim0 i) <;>
      simp [weight,he,hf]
  | succ k ih =>
    simp only [weight,Nat.pow_succ]
    rw [Nat.mul_comm ((a+b)^k)]
    apply split_factor
    · exact ih (tail_depends hE false) (tail_depends hF false) (fun i => hUW i.succ)
    · exact ih (tail_depends hE true) (tail_depends hF true) (fun i => hUW i.succ)
    · by_cases h : U 0
      · exact Or.inl (weight_congr (drop_head hF (hUW 0 h)))
      · exact Or.inr (weight_congr (drop_head hE h))

private theorem all_depends {k : Nat} {S : Bits k → V → Prop} {U : V → Fin k → Prop}
    (h : ∀ x, DependsOn (fun s => S s x) (U x)) (xs : List V) :
    DependsOn (AllMarked S xs) (fun i => ∃ x ∈ xs, U x i) := by
  intro s t he
  have agree (x : V) (hx : x ∈ xs) := h x s t (fun i hi => he i ⟨x,hx,hi⟩)
  exact ⟨fun hs x hx => (agree x hx).1 (hs x hx), fun ht x hx => (agree x hx).2 (ht x hx)⟩

theorem head_factor {k a b : Nat} {S : Bits k → V → Prop} {U : V → Fin k → Prop}
    (locality : ∀ x, DependsOn (fun s => S s x) (U x)) {x : V} {xs : List V}
    (sep : ∀ y, y ∈ xs → DisjointBits (U x) (U y)) :
    weight a b k (AllMarked S (x::xs)) * (a+b)^k =
      weight a b k (fun s => S s x) * weight a b k (AllMarked S xs) := by
  have joint : weight a b k (AllMarked S (x::xs)) =
      weight a b k (fun s => S s x ∧ AllMarked S xs s) := by
    exact weight_congr (by simp [AllMarked])
  rw [joint]
  exact disjoint_factor (locality x) (all_depends locality xs)
    (fun i hi ⟨y,hy,hyi⟩ => sep y hy i hi hyi)

/-- A specified family of pairwise input-disjoint marks all occur with
probability at most `(N/M)^length` under the independent seed law. -/
theorem joint_weight_le {k a b N M : Nat} {S : Bits k → V → Prop} {U : V → Fin k → Prop}
    (locality : ∀ x, DependsOn (fun s => S s x) (U x))
    (hT : 0 < (a+b)^k)
    (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N)
    (xs : List V) (sep : xs.Pairwise (fun x y => DisjointBits (U x) (U y))) :
    weight a b k (AllMarked S xs) * M^xs.length ≤ (a+b)^k * N^xs.length := by
  induction xs with
  | nil => simpa using weight_le_total a b k (AllMarked S [])
  | cons x xs ih =>
    have hi := head_factor (a := a) (b := b) locality (List.pairwise_cons.mp sep).1
    have ht := ih (List.pairwise_cons.mp sep).2
    apply Nat.le_of_mul_le_mul_left _ hT
    simp only [List.length_cons,Nat.pow_succ]
    calc
      _ = (weight a b k (AllMarked S (x::xs))*(a+b)^k) * (M*M^xs.length) := by ac_rfl
      _ = (weight a b k (fun s => S s x)*M) * (weight a b k (AllMarked S xs)*M^xs.length) :=
        by rw [hi]; ac_rfl
      _ ≤ ((a+b)^k*N)*((a+b)^k*N^xs.length) := Nat.mul_le_mul (hsite x) ht
      _ = _ := by ac_rfl

theorem ball_symmetric (nbr : V → List V) (symm : ∀ x y, y ∈ nbr x → x ∈ nbr y)
    (r : Nat) {x y : V} (h : y ∈ ball nbr r x) : x ∈ ball nbr r y := by
  induction r generalizing x y with
  | zero => simpa [ball] using (show y = x by simpa [ball] using h).symm
  | succ r ih =>
    obtain ⟨w,hx,hy⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp hx with e | hw
    · subst w
      exact ball_mono nbr (Nat.le_succ _) (ih hy)
    · exact ball_add nbr (ih hy) (edge_mem_ball nbr 1 (by decide) (symm _ _ hw))

theorem disjoint_graph_balls (nbr : V → List V) (symm : ∀ x y, y ∈ nbr x → x ∈ nbr y)
    (t : Nat) {x y : V} (far : y ∉ ball nbr (2*t) x) (z : V) (hx : z ∈ ball nbr t x)
    (hy : z ∈ ball nbr t y) : False := by
  apply far
  simpa [Nat.two_mul] using ball_add nbr hx (ball_symmetric nbr symm t hy)

/-- Local events at sites farther than `2t` apart satisfy the independence
condition of the short-path test. Multiple input bits may share a site. -/
theorem graph_local_independent {k a b : Nat} (nbr : V → List V)
    (symm : ∀ x y, y ∈ nbr x → x ∈ nbr y) (loc : Fin k → V) (t : Nat)
    (S : Bits k → V → Prop)
    (locality : ∀ x, DependsOn (fun s => S s x) (fun i => loc i ∈ ball nbr t x)) :
    SeparatedIndependent a b nbr (2*t) S := by
  intro x xs hsep
  apply head_factor locality
  intro y hy i hx hi
  exact disjoint_graph_balls nbr symm t ((List.pairwise_cons.mp hsep).1 y hy) _ hx hi

/-- Lemma 2.3's joint probability estimate for any specified separated
family of `R`-local marks in the actual toroidal infinity-norm windows. -/
theorem torus_window_marks {a b k d n R N M : Nat} (loc : Fin k → Site d n)
    (S : Bits k → Site d n → Prop)
    (locality : ∀ x, DependsOn (fun s => S s x) (fun i => Cover.Window R x (loc i)))
    (hT : 0 < (a+b)^k) (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N)
    (xs : List (Site d n)) (sep : xs.Pairwise
      (fun x y => ∃ j, 2*R < Backward.cycleDistance (x j) (y j))) :
    weight a b k (AllMarked S xs)*M^xs.length ≤ (a+b)^k*N^xs.length := by
  apply joint_weight_le locality hT hsite xs
  apply List.Pairwise.imp _ sep
  rintro x y ⟨j,h⟩ i hi
  exact Cover.disjoint_windows_of_separated j h (loc i) hi

/-- The genuine graph-local version of the short-path test. Its only
probability hypothesis concerns a single site's chance of being marked. -/
theorem graph_local_short_path {k a b N M t aDist D : Nat} (verts : List V)
    (nbr : V → List V) (hverts : ∀ x, x ∈ verts) (hD : ∀ x, (nbr x).length ≤ D)
    (symm : ∀ x y, y ∈ nbr x → x ∈ nbr y) (ht : 0 < t)
    (ha : 0 < aDist) (hT : 0 < (a+b)^k) (hM : 0 < M)
    (branch : ((D+1)^(2*t))^4*N ≤ M) (loc : Fin k → V) (S : Bits k → V → Prop)
    (locality : ∀ x, DependsOn (fun s => S s x) (fun i => loc i ∈ ball nbr t x))
    (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N) :
    (weight a b k (fun s => FarConnection nbr (S s) (aDist-1)))^(4*(2*t))*M^aDist ≤
      (verts.length*(a+b)^k)^(4*(2*t))*N^aDist :=
  short_path_test verts nbr hverts hD (by omega) ha hT hM branch S
    (graph_local_independent nbr symm loc t S locality) hsite

/-- Bootstrap infection by time `t` is determined by the initial seed bits
within graph distance `t`. The coordinates of the bit string are the entries
of the supplied list of vertices. -/
theorem round_depends_on_ball (verts : List V) (nbr : V → List V) (adj : V → V → Prop)
    (edge : ∀ x y, adj x y → y ∈ nbr x) (threshold t : Nat) (x : V) :
    DependsOn (fun s => round adj threshold (seedsOn verts s) t x)
      (fun i => verts[i] ∈ ball nbr t x) := by
  induction t generalizing x with
  | zero =>
    intro s u he
    have same (i : Fin verts.length) (hi : verts[i] = x) :=
      he i (by simpa [ball] using hi)
    constructor
    · rintro ⟨i,hi,hs⟩
      exact ⟨i,hi,(same i hi).symm.trans hs⟩
    · rintro ⟨i,hi,hu⟩
      exact ⟨i,hi,(same i hi).trans hu⟩
  | succ t ih =>
    intro s u he
    have old := ih x s u (fun i hi => he i (ball_mono nbr (Nat.le_succ _) hi))
    have near (y : V) (hy : adj x y) :=
      ih y s u (fun i hi => he i (by
        simpa [Nat.add_comm] using ball_add nbr (edge_mem_ball nbr 1 (by decide) (edge x y hy)) hi))
    constructor
    · rintro (hx | ⟨f,hinj,hf⟩)
      · exact Or.inl (old.1 hx)
      · exact Or.inr ⟨f,hinj,fun i => ⟨(hf i).1,(near _ (hf i).1).1 (hf i).2⟩⟩
    · rintro (hx | ⟨f,hinj,hf⟩)
      · exact Or.inl (old.2 hx)
      · exact Or.inr ⟨f,hinj,fun i => ⟨(hf i).1,(near _ (hf i).1).2 (hf i).2⟩⟩

/-- Application to time-`t` survivors of the actual threshold process.
The input bits are the canonical independent seeds on the enumerated graph. -/
theorem survivor_short_path (verts : List V) (nbr : V → List V) (adj : V → V → Prop)
    (hverts : ∀ x, x ∈ verts) (edge : ∀ x y, adj x y ↔ y ∈ nbr x)
    (symm : ∀ x y, adj x y → adj y x) {a b N M t aDist D : Nat} (threshold : Nat)
    (hD : ∀ x, (nbr x).length ≤ D) (ht : 0 < t) (ha : 0 < aDist)
    (hT : 0 < (a+b)^verts.length) (hM : 0 < M) (branch : ((D+1)^(2*t))^4*N ≤ M)
    (hsite : ∀ x, weight a b verts.length
      (fun s => ¬ round adj threshold (seedsOn verts s) t x)*M ≤ (a+b)^verts.length*N) :
    (weight a b verts.length (fun s =>
      FarConnection nbr (fun x => ¬ round adj threshold (seedsOn verts s) t x) (aDist-1)))^
      (4*(2*t))*M^aDist ≤ (verts.length*(a+b)^verts.length)^(4*(2*t))*N^aDist := by
  apply graph_local_short_path verts nbr hverts hD
    (fun x y h => (edge y x).mp (symm x y ((edge x y).mpr h))) ht ha hT hM branch
    (fun i : Fin verts.length => verts[i]) _ _ hsite
  intro x s u he
  exact not_congr (round_depends_on_ball verts nbr adj (fun x y => (edge x y).mp)
    threshold t x s u he)

def tuples (vs : List V) : Nat → List (List V)
  | 0 => [[]]
  | m+1 => vs.flatMap (fun x => (tuples vs m).map (x::·))

theorem tuples_size (vs : List V) (m : Nat) : (tuples vs m).length ≤ vs.length^m := by
  induction m with
  | zero => simp [tuples]
  | succ m ih =>
    rw [Nat.pow_succ,Nat.mul_comm (vs.length^m)]
    exact length_flatMap_le vs _ _ (fun _ => by simpa using ih)

theorem mem_tuples (vs xs : List V) (mem : ∀ x, x ∈ xs → x ∈ vs) :
    xs ∈ tuples vs xs.length := by
  induction xs with
  | nil => simp [tuples]
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,mem _ (by simp),List.mem_map.mpr
      ⟨xs,ih (fun y hy => mem _ (List.mem_cons_of_mem _ hy)),rfl⟩⟩

/-- There is a family of `m` marked sites in the indicated search window
whose regions of input bits are pairwise disjoint. -/
def Packing {k : Nat} (window : List V) (m : Nat) (U : V → Fin k → Prop)
    (S : Bits k → V → Prop) (s : Bits k) : Prop :=
  ∃ xs : List V, xs.length = m ∧ (∀ x, x ∈ xs → x ∈ window) ∧
    xs.Pairwise (fun x y => DisjointBits (U x) (U y)) ∧ AllMarked S xs s

/-- The union estimate in the one-scale covering lemma. A local set with
one-site mass at most `N/M` has a disjoint family of `m` marks in a search
window with probability at most `(window.length * N / M)^m`. -/
theorem packing_weight_le {k a b N M : Nat} (window : List V) (m : Nat)
    {U : V → Fin k → Prop} {S : Bits k → V → Prop}
    (locality : ∀ x, DependsOn (fun s => S s x) (U x)) (hT : 0 < (a+b)^k)
    (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N) :
    weight a b k (Packing window m U S)*M^m ≤ (a+b)^k*(window.length*N)^m := by
  classical
  let cert (xs : List V) (s : Bits k) := xs.length = m ∧
    xs.Pairwise (fun x y => DisjointBits (U x) (U y)) ∧ AllMarked S xs s
  have cover (s : Bits k) (hs : Packing window m U S s) :
      ∃ xs ∈ tuples window m, cert xs s := by
    obtain ⟨xs,hlen,hmem,hsep,hm⟩ := hs
    exact ⟨xs,hlen ▸ mem_tuples _ _ hmem,hlen,hsep,hm⟩
  have cap (xs : List V) (_ : xs ∈ tuples window m) :
      weight a b k (cert xs)*M^m ≤ (a+b)^k*N^m := by
    by_cases h : xs.length=m ∧ xs.Pairwise (fun x y => DisjointBits (U x) (U y))
    · have hh := joint_weight_le locality hT hsite xs h.2
      rw [h.1] at hh
      exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono (fun _ hh => hh.2.2))) hh
    · have hz : weight a b k (cert xs) = 0 := by
        rw [← weight_empty a b k]
        exact weight_congr (fun _ => ⟨fun he => h ⟨he.1,he.2.1⟩,False.elim⟩)
      simp [hz]
  have hh := Nat.le_trans (Nat.mul_le_mul_right (M^m) (weight_mono cover))
    (weighted_union cert (tuples window m) _ _ cap)
  apply Nat.le_trans hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ (tuples_size window m))
  rw [Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

/-- A separated family supplied by the lifted torus rectangle construction
is an input-disjoint packing, using the actual bit location in each window. -/
theorem packing_of_torus_family {k d n R m : Nat} (loc : Fin k → Site d n)
    (window : List (Site d n)) (S : Bits k → Site d n → Prop) (s : Bits k)
    (f : Fin m → Site d n) (mem : ∀ i, f i ∈ window) (marks : ∀ i, S s (f i))
    (sep : ∀ i j, i ≠ j → ∀ z, Cover.Window R (f i) z → ¬ Cover.Window R (f j) z) :
    Packing window m (fun x i => Cover.Window R x (loc i)) S s := by
  refine ⟨List.ofFn f,List.length_ofFn,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact mem i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact fun z => sep _ _ (fun eq => Nat.ne_of_lt hij (congrArg Fin.val eq)) (loc z)
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact marks i

end Bootstrap.LocalIndependence
