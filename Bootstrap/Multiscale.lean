import Bootstrap.Cover
import Bootstrap.Rectangles
import Bootstrap.Density
import Bootstrap.LocalIndependence
import Bootstrap.Tower

/-! The stopping argument of Proposition 2.4. The retained rectangles and
the marked sets may depend on the entire seed configuration. The hypotheses
on each scale are explicit: a cover of the previous marks, properness, and
the one-rectangle-per-window separation property. -/
namespace Bootstrap.Multiscale

open Bootstrap.Bernoulli Bootstrap.Witness
open Bootstrap.Backward (neighbours distance)
open Bootstrap.Rectangles (Rectangle Inside Proper)
open Bootstrap.Cover (Window)

abbrev Layer (d n : Nat) := List (Rectangle d n)

def InLayer {d n : Nat} (L : Layer d n) (x : Site d n) : Prop :=
  ∃ R, R ∈ L ∧ Inside R x

def Touches {d n : Nat} (r : Nat) (x : Site d n) (R : Rectangle d n) : Prop :=
  ∃ y, Window r x y ∧ Inside R y

def WindowHit {d n : Nat} (r : Nat) (x : Site d n) (L : Layer d n) : Prop :=
  ∃ R, R ∈ L ∧ Touches r x R

abbrev Profile (d n J : Nat) := Fin J → Option (Rectangle d n)

def ProfileInside {d n J : Nat} (p : Profile d n J) (x : Site d n) : Prop :=
  ∃ i R, p i = some R ∧ Inside R x

def ProfileProper {d n J : Nat} (p : Profile d n J) : Prop :=
  ∀ i R, p i = some R → Proper R

/-- A sequence of retained rectangle families and unresolved mark sets.
`initial` tests every prescribed profile of at most `J` proper rectangles.
The seed set is fixed within this definition. -/
structure Stages (d n h g J : Nat) (A : Site d n → Prop) where
  layer : Fin J → Layer d n
  marksAt : Nat → Site d n → Prop
  initial : ∀ x (p : Profile d n J), ProfileProper p →
    marks neighbours (fun y => A y ∨ ProfileInside p y) d h g h x → marksAt 0 x
  cover : ∀ i : Fin J, ∀ x, marksAt i.val x → InLayer (layer i) x ∨ marksAt (i.val+1) x
  proper : ∀ i R, R ∈ layer i → Proper R
  separated : ∀ i x R S, R ∈ layer i → S ∈ layer i →
    Touches (h+1) x R → Touches (h+1) x S → R = S

variable {d n h g J : Nat} {A : Site d n → Prop}

def Stages.Forced (P : Stages d n h g J A) (x : Site d n) : Prop :=
  ∃ i, InLayer (P.layer i) x

def Stages.Terminal (P : Stages d n h g J A) : Prop := ∃ x, P.marksAt J x

def Stages.AnyHit (P : Stages d n h g J A) (x : Site d n) : Prop :=
  ∃ i, WindowHit (h+1) x (P.layer i)

private theorem coordinate_le_distance (x y : Site d n) (i : Fin d) :
    Backward.cycleDistance (x i) (y i) ≤ distance x y := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change _ ≤ Backward.cycleDistance (x 0) (y 0) + _
      omega
    · have h := ih (fun k => x k.succ) (fun k => y k.succ) j
      change _ ≤ Backward.cycleDistance (x 0) (y 0) + _
      exact Nat.le_trans h (Nat.le_add_left _ _)

theorem agree_on_graph_ball (hn : 3 ≤ n) (I I' : Site d n → Prop) (r : Nat) (x : Site d n)
    (pointwise : ∀ y, distance x y ≤ r → (I y ↔ I' y)) :
    agreesThrough neighbours I I' r x := by
  induction r generalizing x with
  | zero => exact pointwise x (by simp)
  | succ r ih =>
    refine ⟨pointwise x (by simp), ?_⟩
    intro y hy
    apply ih y
    intro z hz
    have h₁ := Backward.distance_triangle x y z
    have h₂ := Backward.neighbour_distance_one hn hy
    exact pointwise z (by omega)

theorem Stages.initial_or_terminal (P : Stages d n h g J A) (x : Site d n) :
    P.marksAt 0 x → P.Forced x ∨ P.marksAt J x := by
  intro h₀
  by_cases forced : P.Forced x
  · exact Or.inl forced
  right
  have progress (k : Nat) (hk : k ≤ J) : P.marksAt k x := by
    induction k with
    | zero => exact h₀
    | succ k ih =>
      have hkj : k < J := by omega
      rcases P.cover ⟨k,hkj⟩ x (ih (by omega)) with covered | later
      · exact False.elim (forced ⟨⟨k,hkj⟩,covered⟩)
      · exact later
  exact progress J (Nat.le_refl _)

open Classical in
private noncomputable def Stages.localProfile (P : Stages d n h g J A) (x : Site d n) :
    Profile d n J := fun i =>
  if present : WindowHit (h+1) x (P.layer i) then some (Classical.choose present) else none

private theorem Stages.local_proper (P : Stages d n h g J A) (x : Site d n) :
    ProfileProper (P.localProfile x) := by
  intro i R eq
  unfold Stages.localProfile at eq
  split at eq
  · rename_i ht
    cases eq
    exact P.proper _ _ (Classical.choose_spec ht).1
  · contradiction

private theorem Stages.trace_agrees (P : Stages d n h g J A) (x y : Site d n)
    (window : Window (h+1) x y) : P.Forced y ↔ ProfileInside (P.localProfile x) y := by
  classical
  constructor
  · rintro ⟨i,R,member,inside⟩
    have touch : Touches (h+1) x R := ⟨y,window,inside⟩
    have hit : WindowHit (h+1) x (P.layer i) := ⟨R,member,touch⟩
    have chosen := Classical.choose_spec hit
    have heq := P.separated i x (Classical.choose hit) R chosen.1 member chosen.2 touch
    exact ⟨i,R,by simp [Stages.localProfile,hit,heq],inside⟩
  · rintro ⟨i,R,chosen,inside⟩
    unfold Stages.localProfile at chosen
    split at chosen
    · rename_i hit
      cases chosen
      exact ⟨i,_,(Classical.choose_spec hit).1,inside⟩
    · contradiction

/-- If no unresolved marks remain, the process is contained in the barrier
built from the actual adaptive union of rectangles. -/
theorem Stages.stops (P : Stages d n h g J A) (hn : 3 ≤ n) (hh : 0 < h)
    (terminal : ¬ P.Terminal) (x : Site d n) (hx : closure torusAdj d A x) :
    barrier neighbours (fun y => A y ∨ P.Forced y) d h g h x := by
  refine closure_in_barrier (A := A) (N := neighbours) (fun _ ha => Or.inl ha) hh ?_ x ?_
  · intro y hy
    apply barrier_iff.mpr
    left
    right
    have agree := agree_on_graph_ball hn (fun z => A z ∨ P.Forced z)
      (fun z => A z ∨ ProfileInside (P.localProfile y) z) (h+1) y
      (fun z hz => or_congr Iff.rfl
        (P.trace_agrees y z (fun i => Nat.le_trans (coordinate_le_distance y z i) hz)))
    have h₀ := P.initial y _ (P.local_proper y) ((marks_local h y agree).mp hy)
    exact (P.initial_or_terminal y h₀).elim id (fun ht => False.elim (terminal ⟨y,ht⟩))
  · exact closure_map (adj := torusAdj) (adj' := fun v w => w ∈ neighbours v) (fun z => z) (fun _ _ he => he)
      (fun v w he => (Backward.mem_neighbours hn v w).mpr he) (fun _ ha => ha) x hx

/-- Outside the terminal failure and the window-hit event, membership in the
empty-background barrier is necessary for infection. -/
theorem Stages.infection_inclusion (P : Stages d n h g J A) (hn : 3 ≤ n) (hh : 0 < h)
    (x : Site d n) (hx : closure torusAdj d A x) :
    barrier neighbours A d h g h x ∨ P.Terminal ∨ P.AnyHit x := by
  by_cases term : P.Terminal
  · exact Or.inr (Or.inl term)
  by_cases hit : P.AnyHit x
  · exact Or.inr (Or.inr hit)
  left
  have agree := agree_on_graph_ball hn (fun z => A z ∨ P.Forced z) A h x (by
    intro z hz
    refine ⟨fun hA => ?_, Or.inl⟩
    rcases hA with ha | ⟨i,R,hr,hzR⟩
    · exact ha
    · exact False.elim (hit ⟨i,R,hr,z,
        fun j => Nat.le_trans (coordinate_le_distance x z j) (by omega),hzR⟩))
  exact (barrier_local h x agree).mp (P.stops hn hh term x hx)

private theorem weight_list_union (a b k : Nat) {V : Type} (xs : List V)
    (E : V → Bits k → Prop) (W : Nat) (bound : ∀ x, x ∈ xs → weight a b k (E x) ≤ W) :
    weight a b k (fun s => ∃ x, x ∈ xs ∧ E x s) ≤ xs.length*W := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hi := ih (fun v hv => bound v (by simp [hv]))
    have hh := bound y (by simp)
    have hu := weight_union_le a b k (E y) (fun s => ∃ v, v ∈ ys ∧ E v s)
    have hm : weight a b k (fun s => ∃ v, v ∈ y::ys ∧ E v s) ≤
        weight a b k (fun s => E y s ∨ ∃ v, v ∈ ys ∧ E v s) := by
      apply weight_mono
      rintro s ⟨v,hv,he⟩
      rcases List.mem_cons.mp hv with rfl | ht
      · exact Or.inl he
      · exact Or.inr ⟨v,ht,he⟩
    rw [List.length_cons, Nat.succ_mul]
    omega

abbrev Inputs (d n : Nat) := Bits (sites n d).length
abbrev seedSet (s : Inputs d n) := seedsOn (sites n d) s
abbrev RandomStages (d n h g J : Nat) := (s : Inputs d n) → Stages d n h g J (seedSet s)

theorem window_weight (a b : Nat) (P : RandomStages d n h g J) (x : Site d n) (W : Nat)
    (bound : ∀ i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W) :
    weight a b _ (fun s => (P s).AnyHit x) ≤ J*W := by
  let S := List.ofFn (fun i : Fin J => i)
  have hh := weight_list_union a b _ S (fun i s => WindowHit (h+1) x ((P s).layer i))
    W (fun i _ => bound i)
  have inc : weight a b _ (fun s => (P s).AnyHit x) ≤
      weight a b _ (fun s => ∃ i, i ∈ S ∧ WindowHit (h+1) x ((P s).layer i)) :=
    weight_mono fun _ ⟨i,hi⟩ => ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,hi⟩
  simpa [S] using Nat.le_trans inc hh

private theorem weight_three {k : Nat} (a b : Nat) (D E F G : Bits k → Prop)
    (inc : ∀ s, D s → E s ∨ F s ∨ G s) :
    weight a b k D ≤ weight a b k E + weight a b k F + weight a b k G := by
  have hm := weight_mono (a := a) (b := b) inc
  have h₁ := weight_union_le a b k E (fun s => F s ∨ G s)
  have h₂ := weight_union_le a b k F G
  omega

/-- The site estimate in Proposition 2.4, in integer probability numerators.
Each one-scale window error is bounded by `W`; the terminal error is `T`. -/
theorem new_infection_weight (a b : Nat) (hn : 3 ≤ n) (hh : 0 < h)
    (P : RandomStages d n h g J) (x : Site d n) (T W : Nat)
    (terminal : weight a b _ (fun s => (P s).Terminal) ≤ T)
    (window : ∀ i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W) :
    weight a b _ (newlyInfected torusAdj x) ≤
      weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)
        + T + J*W := by
  have hw := window_weight a b P x W window
  have hi := weight_three a b (newlyInfected torusAdj x)
    (fun s => barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)
    (fun s => (P s).Terminal) (fun s => (P s).AnyHit x) (by
      intro s hs
      rcases (P s).infection_inclusion hn hh x hs.1 with hb | other
      · exact Or.inl ⟨hb,hs.2⟩
      · exact Or.inr other)
  omega

/-- The global estimate before the packing step. Any selected list of sites
can witness non-filling. The terminal error is counted only once. -/
theorem fill_weight (a b : Nat) (hn : 3 ≤ n) (hh : 0 < h)
    (P : RandomStages d n h g J) (xs : List (Site d n)) (T W : Nat)
    (terminal : weight a b _ (fun s => (P s).Terminal) ≤ T)
    (window : ∀ x, x ∈ xs → ∀ i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W) :
    fillWeight (torusAdj (d := d) (n := n)) a b ≤
      weight a b _ (fun s => ∀ x, x ∈ xs → barrier neighbours (seedSet s) d h g h x)
        + T + xs.length*(J*W) := by
  have hw := weight_list_union a b _ xs (fun x s => (P s).AnyHit x) (J*W)
    (fun x hx => window_weight a b P x W (window x hx))
  have hi := weight_three a b (fillEvent torusAdj)
    (fun s => ∀ x, x ∈ xs → barrier neighbours (seedSet s) d h g h x)
    (fun s => (P s).Terminal) (fun s => ∃ x, x ∈ xs ∧ (P s).AnyHit x) (by
      intro s hf
      by_cases term : (P s).Terminal
      · exact Or.inr (Or.inl term)
      by_cases hit : ∃ x, x ∈ xs ∧ (P s).AnyHit x
      · exact Or.inr (Or.inr hit)
      left
      intro x hx
      exact ((P s).infection_inclusion hn hh x (hf x)).elim id
        (fun bad => False.elim (bad.elim term (fun hx' => hit ⟨x,hx,hx'⟩))))
  change weight a b _ (fun s => ∃ x, x ∈ xs ∧ (P s).AnyHit x) ≤ xs.length*(J*W) at hw
  unfold fillWeight
  omega

/-- The barrier at a site with no forced rectangles reads only seed bits
in the graph ball of radius `h`. -/
theorem barrier_depends (hn : 3 ≤ n) (x : Site d n) :
    LocalIndependence.DependsOn (fun s : Inputs d n => barrier neighbours (seedSet s) d h g h x)
      (fun i => distance x (sites n d)[i] ≤ h) := by
  intro s t agree
  apply barrier_local h x
  apply agree_on_graph_ball hn
  intro y hy
  constructor
  · rintro ⟨i,hi,hbit⟩
    exact ⟨i,hi,(agree i (by simpa only [hi] using hy)).symm.trans hbit⟩
  · rintro ⟨i,hi,hbit⟩
    exact ⟨i,hi,(agree i (by simpa only [hi] using hy)).trans hbit⟩

theorem fill_weight_separated_ratio (a b X Y : Nat) (hn : 3 ≤ n) (hh : 0 < h)
    (P : RandomStages d n h g J) (xs : List (Site d n)) (T W : Nat)
    (positive : 0 < (a+b)^(sites n d).length)
    (terminal : weight a b _ (fun s => (P s).Terminal) ≤ T)
    (window : ∀ x, x ∈ xs → ∀ i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W)
    (single : ∀ x : Site d n, weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x)*Y ≤
      (a+b)^(sites n d).length*X)
    (separated : xs.Pairwise (fun x y => 2*h < distance x y)) :
    fillWeight (torusAdj (d := d) (n := n)) a b * Y^xs.length ≤
      (a+b)^(sites n d).length * X^xs.length + (T + xs.length*(J*W))*Y^xs.length := by
  let S := fun s : Inputs d n => fun x => barrier neighbours (seedSet s) d h g h x
  let U := fun x => fun i : Fin (sites n d).length => distance x (sites n d)[i] ≤ h
  have disj : xs.Pairwise (fun x y => LocalIndependence.DisjointBits (U x) (U y)) := by
    apply List.Pairwise.imp _ separated
    intro x y hxy i hx hy
    have htri := Backward.distance_triangle x (sites n d)[i] y
    rw [Backward.distance_symm (sites n d)[i] y] at htri
    change distance x (sites n d)[i] ≤ h at hx
    change distance y (sites n d)[i] ≤ h at hy
    omega
  have joint := LocalIndependence.joint_weight_le (S := S) (U := U)
    (fun x => barrier_depends hn x) positive single xs disj
  change weight a b _ (fun s => ∀ x, x ∈ xs → barrier neighbours (seedSet s) d h g h x) *
    Y^xs.length ≤ (a+b)^(sites n d).length * X^xs.length at joint
  have prior := Nat.mul_le_mul_right (Y^xs.length) (fill_weight a b hn hh P xs T W terminal window)
  simp only [Nat.add_mul] at prior ⊢
  omega

/-- From a pointwise probability bound of 3/4 on the empty-background
barrier, disjoint input balls give the product term in Proposition 2.4. -/
theorem fill_weight_separated (a b : Nat) (hn : 3 ≤ n) (hh : 0 < h)
    (P : RandomStages d n h g J) (xs : List (Site d n)) (T W : Nat)
    (positive : 0 < (a+b)^(sites n d).length)
    (terminal : weight a b _ (fun s => (P s).Terminal) ≤ T)
    (window : ∀ x, x ∈ xs → ∀ i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W)
    (single : ∀ x : Site d n, weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x)*4 ≤
      (a+b)^(sites n d).length*3)
    (separated : xs.Pairwise (fun x y => 2*h < distance x y)) :
    fillWeight (torusAdj (d := d) (n := n)) a b * 4^xs.length ≤
      (a+b)^(sites n d).length * 3^xs.length + (T + xs.length*(J*W))*4^xs.length :=
  fill_weight_separated_ratio a b 3 4 hn hh P xs T W positive terminal window single separated

/-- Endpoints of walks of at most `r` steps, with multiplicity, padding
each walk with the option of staying put. -/
def endpoints (x : Site d n) : Nat → List (Site d n)
  | 0 => [x]
  | r+1 => (x :: neighbours x).flatMap (fun y => endpoints y r)

theorem endpoints_length (x : Site d n) (r : Nat) :
    (endpoints x r).length = (2*d+1)^r := by
  induction r generalizing x with
  | zero => simp [endpoints]
  | succ r ih =>
    simp only [endpoints, List.length_flatMap, ih,
      List.map_const', List.length_cons, Backward.neighbours_length, List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm]

private theorem mem_endpoints_of_walk (hn : 3 ≤ n) {x y : Site d n} {k : Nat}
    (walk : Backward.TorusWalk x k y) (r : Nat) (hk : k ≤ r) : y ∈ endpoints x r := by
  induction r generalizing k x with
  | zero =>
    have h0 : k=0 := by omega
    subst k
    cases walk
    simp [endpoints]
  | succ r ih =>
    apply List.mem_flatMap.mpr
    by_cases smaller : k ≤ r
    · exact ⟨x,by simp,ih walk smaller⟩
    · cases walk with
      | nil => omega
      | step he rest =>
        exact ⟨_, List.mem_cons.mpr (Or.inr ((Backward.mem_neighbours hn _ _).mpr he)),
          ih rest (by omega)⟩

theorem ball_subset (hn : 3 ≤ n) {x y : Site d n} {r : Nat}
    (hy : distance x y ≤ r) : y ∈ endpoints x r :=
  mem_endpoints_of_walk hn (Backward.shortest_walk hn x y) r hy

private theorem length_of_nodup_subset {V : Type} (xs ys : List V) (hd : xs.Nodup)
    (inc : ∀ y, y ∈ xs → y ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hx := inc x (by simp)
    have hh := (List.nodup_cons.mp hd).1
    have hrest := ih (ys.erase x) (List.nodup_cons.mp hd).2 (by
      intro y hy
      apply (List.mem_erase_of_ne _).mpr (inc y (by simp [hy]))
      intro he
      exact hh (he ▸ hy))
    have he := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

private theorem maximal_packing (r : Nat) (vs : List (Site d n)) :
    ∃ xs : List (Site d n), xs.Pairwise (fun x y => r < distance x y) ∧
      ∀ v, v ∈ vs → ∃ x, x ∈ xs ∧ distance x v ≤ r := by
  classical
  induction vs with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons v vs ih =>
    obtain ⟨xs,sep,covers⟩ := ih
    by_cases near : ∃ x, x ∈ xs ∧ distance x v ≤ r
    · refine ⟨xs,sep,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | ht
      · exact near
      · exact covers y ht
    · refine ⟨v::xs,List.pairwise_cons.mpr ⟨?_,sep⟩,?_⟩
      · intro x hx
        rw [Backward.distance_symm]
        by_cases h : distance x v ≤ r
        · exact False.elim (near ⟨x,hx,h⟩)
        · omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | ht
        · exact ⟨y,by simp,by simp⟩
        · obtain ⟨x,hx,hy⟩ := covers y ht
          exact ⟨x,by simp [hx],hy⟩

/-- A greedy packing in the actual torus supplies `m` sites at distance
strictly greater than `r` whenever the standard volume bound allows it. -/
theorem exists_packing (hn : 3 ≤ n) (r m : Nat) (space : m*(2*d+1)^r ≤ n^d) :
    ∃ xs : List (Site d n), xs.length = m ∧ xs.Pairwise (fun x y => r < distance x y) := by
  obtain ⟨xs,sep,covers⟩ := maximal_packing r (sites n d)
  have total := length_of_nodup_subset (sites n d) (xs.flatMap (fun x => endpoints x r))
    (sites_nodup n d) (by
      intro y hy
      obtain ⟨x,hx,hd⟩ := covers y hy
      exact List.mem_flatMap.mpr ⟨x,hx,ball_subset hn hd⟩)
  simp only [sites_length, List.length_flatMap, endpoints_length,
    List.map_const', List.sum_replicate_nat] at total
  have pos : 0 < (2*d+1)^r := Nat.pow_pos (by omega)
  have len := Nat.le_of_mul_le_mul_right (Nat.le_trans space total) pos
  exact ⟨xs.take m,by simp [Nat.min_eq_left len], sep.sublist (List.take_sublist _ _)⟩

/-- The finite global bound with the packing and its independence derived
from the graph and the product seed law. Dividing by total weight times
`4^m` gives `(3/4)^m` plus the terminal and window error probabilities. -/
theorem fill_weight_packed (a b : Nat) (hn : 3 ≤ n) (hh : 0 < h)
    (P : RandomStages d n h g J) (m T W : Nat) (space : m*(2*d+1)^(2*h) ≤ n^d)
    (positive : 0 < (a+b)^(sites n d).length)
    (terminal : weight a b _ (fun s => (P s).Terminal) ≤ T)
    (window : ∀ x i, weight a b _ (fun s => WindowHit (h+1) x ((P s).layer i)) ≤ W)
    (single : ∀ x : Site d n, weight a b _ (fun s => barrier neighbours (seedSet s) d h g h x)*4 ≤
      (a+b)^(sites n d).length*3) :
    fillWeight (torusAdj (d := d) (n := n)) a b * 4^m ≤
      (a+b)^(sites n d).length * 3^m + (T + m*(J*W))*4^m := by
  obtain ⟨xs,len,sep⟩ := exists_packing hn (2*h) m space
  simpa only [len] using fill_weight_separated a b hn hh P xs T W positive terminal
    (fun x _ i => window x i) single sep

/-- At the last scale, a uniform single-site mark bound gives the terminal
error by a union bound over all `n^d` sites. -/
theorem terminal_weight (a b : Nat) (P : RandomStages d n h g J) (B : Nat)
    (bound : ∀ x, weight a b _ (fun s => (P s).marksAt J x) ≤ B) :
    weight a b _ (fun s => (P s).Terminal) ≤ n^d*B := by
  have all := weight_list_union a b _ (sites n d) (fun x s => (P s).marksAt J x)
    B (fun x _ => bound x)
  have inc : weight a b _ (fun s => (P s).Terminal) ≤
      weight a b _ (fun s => ∃ x, x ∈ sites n d ∧ (P s).marksAt J x) :=
    weight_mono fun _ ⟨x,hx⟩ => ⟨x,mem_sites x,hx⟩
  simpa only [sites_length] using Nat.le_trans inc all

private def coordinates {n : Nat} (v : Fin n) (r : Nat) : List (Fin n) :=
  (endpoints (fun _ : Fin 1 => v) r).map (fun x => x 0)

private theorem coordinates_length {n : Nat} (v : Fin n) (r : Nat) :
    (coordinates v r).length = 3^r := by simp [coordinates, endpoints_length]

private def entry {n : Nat} (v : Fin n) (r : Nat) (i : Fin (3^r)) : Fin n :=
  (coordinates v r)[i.val]'(by rw [coordinates_length]; exact i.isLt)

private theorem entry_covers (hn : 3 ≤ n) (v w : Fin n) (r : Nat)
    (near : Backward.cycleDistance v w ≤ r) : ∃ i, entry v r i = w := by
  have h : distance (fun _ : Fin 1 => v) (fun _ : Fin 1 => w) ≤ r := by
    simpa [Backward.distance] using near
  have mem : w ∈ coordinates v r :=
    List.mem_map.mpr ⟨fun _ => w, ball_subset hn h,rfl⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨i,by simpa only [coordinates_length] using hi⟩,he⟩

private def tables {V : Type} (alphabet : List V) : (k : Nat) → List (Fin k → V)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => alphabet.flatMap fun v => (tables alphabet k).map (fun f => Fin.cases v f)

private theorem tables_length {V : Type} (alphabet : List V) (k : Nat) :
    (tables alphabet k).length = alphabet.length^k := by
  induction k with
  | zero => simp [tables]
  | succ k ih => simp [tables, List.length_flatMap, ih, List.map_const', Nat.pow_succ, Nat.mul_comm]

private theorem tables_mem {V : Type} (alphabet : List V) (all : ∀ v, v ∈ alphabet)
    (k : Nat) (f : Fin k → V) : f ∈ tables alphabet k := by
  induction k with
  | zero =>
    have eq : f = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    simp [tables,eq]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,all _,List.mem_map.mpr ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private abbrev Code (d r J : Nat) := Fin J → Option (Fin d → Bits (3^r))

private def codes (d r J : Nat) : List (Code d r J) :=
  tables (none :: (tables (tables [false,true] (3^r)) d).map some) J

private theorem codes_length (d r J : Nat) : (codes d r J).length = ((2^(3^r))^d+1)^J := by
  simp [codes,tables_length]

private theorem code_mem (c : Code d h J) : c ∈ codes d h J := by
  apply tables_mem
  intro o
  cases o with
  | none => simp
  | some f =>
    apply List.mem_cons.mpr
    right
    refine List.mem_map.mpr ⟨f,?_,rfl⟩
    apply tables_mem
    intro row
    apply tables_mem
    intro b
    cases b <;> simp

open Classical in
private noncomputable def traceCode (r : Nat) (x : Site d n) (p : Profile d n J) :
    Code d r J := fun i => (p i).map (fun R j k => decide ((R j).Contains (entry (x j) r k)))

private theorem trace_subset (hn : 3 ≤ n) (x y : Site d n) (r : Nat) (hw : Window r x y)
    {p q : Profile d n J} (eq : traceCode r x p = traceCode r x q) :
    ProfileInside p y → ProfileInside q y := by
  classical
  rintro ⟨i,R,hR,hI⟩
  have eqi := congrFun eq i
  unfold traceCode at eqi
  cases hs : q i with
  | none => simp [hs,hR] at eqi
  | some S =>
    refine ⟨i,S,hs,?_⟩
    simp only [hs,hR,Option.map_some,Option.some.injEq] at eqi
    intro j
    obtain ⟨k,hk⟩ := entry_covers hn (x j) (y j) r (hw j)
    have hc := congrFun (congrFun eqi j) k
    simpa [hk,hI j] using hc

/-- The universal initial mark `Q₀`, before any seed-dependent rectangles
are chosen. -/
def possibleLate (x : Site d n) (h g J : Nat) (s : Inputs d n) : Prop :=
  ∃ p : Profile d n J, ProfileProper p ∧
    marks neighbours (fun z => seedSet s z ∨ ProfileInside p z) d h g h x

/-- The cost of testing all deterministic local profiles is independent of
the side length. The coordinate trace alphabet has at most `3^(h+1)`
probes, a constant for each fixed depth. -/
theorem possibleLate_weight (a b : Nat) (hn : 3 ≤ n) (x : Site d n) (h g J B : Nat)
    (single : ∀ p : Profile d n J, ProfileProper p → weight a b _
      (fun s => marks neighbours (fun z => seedSet s z ∨ ProfileInside p z) d h g h x) ≤ B) :
    weight a b _ (possibleLate x h g J) ≤ ((2^(3^(h+1)))^d+1)^J * B := by
  classical
  let E := fun c : Code d (h+1) J => fun s : Inputs d n =>
    ∃ p : Profile d n J, ProfileProper p ∧ traceCode (h+1) x p = c ∧
      marks neighbours (fun z => seedSet s z ∨ ProfileInside p z) d h g h x
  have bounded (c : Code d (h+1) J) : weight a b _ (E c) ≤ B := by
    by_cases existsRep : ∃ p : Profile d n J, ProfileProper p ∧ traceCode (h+1) x p = c
    · obtain ⟨q,hq,cq⟩ := existsRep
      apply Nat.le_trans _ (single q hq)
      apply weight_mono
      rintro s ⟨p,_,cp,hm⟩
      apply (marks_local h x ?_).mp hm
      apply agree_on_graph_ball hn
      intro z hz
      refine or_congr Iff.rfl ⟨?_,?_⟩
      · exact trace_subset hn x z (h+1) (fun j => Nat.le_trans (coordinate_le_distance x z j) hz)
          (cp.trans cq.symm)
      · exact trace_subset hn x z (h+1) (fun j => Nat.le_trans (coordinate_le_distance x z j) hz)
          (cq.trans cp.symm)
    · have he : weight a b _ (E c) = 0 := by
        rw [←weight_empty a b (sites n d).length]
        apply weight_congr
        intro s
        constructor
        · rintro ⟨p,hp,cp,_⟩
          exact existsRep ⟨p,hp,cp⟩
        · exact False.elim
      omega
  have hu := weight_list_union a b _ (codes d (h+1) J) E B (fun c _ => bounded c)
  rw [codes_length] at hu
  apply Nat.le_trans _ hu
  apply weight_mono
  rintro s ⟨p,proper,late⟩
  exact ⟨traceCode (h+1) x p,code_mem _,p,proper,rfl,late⟩

/-- Although the event tests every forced profile, its dependence radius
is still `h+1` in the initial seed bits. -/
theorem possibleLate_local (hn : 3 ≤ n) (x : Site d n) (h g J : Nat) :
    LocalIndependence.DependsOn (possibleLate x h g J)
      (fun i => Window (h+1) x (sites n d)[i]) := by
  intro s t same
  have seeds_eq (z : Site d n) (hz : distance x z ≤ h+1) : seedSet s z ↔ seedSet t z := by
    have win : Window (h+1) x z := fun j => Nat.le_trans (coordinate_le_distance x z j) hz
    constructor
    · rintro ⟨i,hi,hbit⟩
      exact ⟨i,hi,(same i (by simpa only [hi] using win)).symm.trans hbit⟩
    · rintro ⟨i,hi,hbit⟩
      exact ⟨i,hi,(same i (by simpa only [hi] using win)).trans hbit⟩
  have test (p : Profile d n J) :
      marks neighbours (fun z => seedSet s z ∨ ProfileInside p z) d h g h x ↔
      marks neighbours (fun z => seedSet t z ∨ ProfileInside p z) d h g h x := by
    apply marks_local
    apply agree_on_graph_ball hn
    exact fun z hz => or_congr (seeds_eq z hz) Iff.rfl
  exact ⟨fun ⟨p,hp,late⟩ => ⟨p,hp,(test p).mp late⟩,
    fun ⟨p,hp,late⟩ => ⟨p,hp,(test p).mpr late⟩⟩

/-- Deterministic output of one scale of the covering procedure. -/
structure OneScale (d n r : Nat) (Q : Site d n → Prop) where
  retained : Layer d n
  next : Site d n → Prop
  cover : ∀ x, Q x → InLayer retained x ∨ next x
  proper : ∀ R, R ∈ retained → Proper R
  separated : ∀ x R S, R ∈ retained → S ∈ retained → Touches r x R → Touches r x S → R = S

/-- Feed only the unresolved marks into the next covering procedure. -/
def iterateMarks {r : Nat} (start : Site d n → Prop)
    (step : Nat → (Q : Site d n → Prop) → OneScale d n r Q) : Nat → Site d n → Prop
  | 0 => start
  | i+1 => (step i (iterateMarks start step i)).next

/-- Compose any sequence of one-scale covers on the original seed inputs,
starting from the universal local mark event. The cover chosen at step `i`
is allowed to inspect the full configuration. -/
def stagesFromSteps (h g J : Nat)
    (step : Inputs d n → Nat → (Q : Site d n → Prop) → OneScale d n (h+1) Q) :
    RandomStages d n h g J := by
  intro s
  let Q := iterateMarks (fun x => possibleLate x h g J s) (step s)
  exact {
    layer := fun i => (step s i (Q i)).retained
    marksAt := Q
    initial := fun _ p hp late => ⟨p,hp,late⟩
    cover := fun i => (step s i (Q i)).cover
    proper := fun i => (step s i (Q i)).proper
    separated := fun i => (step s i (Q i)).separated
  }

/-- The tower side-length budget bounds the first scale at which the torus
fits inside the terminal cutoff. Here `w` records the lower tower bounds
obtained from the growth estimates on the `L_i`. -/
theorem stopping_index (n X H : Nat) (L w : Nat → Nat) (side : n ≤ iterTower H X)
    (base : X ≤ w 0) (grow : ∀ i, i < H → 2^(w i) ≤ w (i+1))
    (cutoff : ∀ i, i ≤ H → w i ≤ 8*L i) :
    ∃ J, J ≤ H ∧ n ≤ 8*L J ∧ ∀ i, i < J → 8*L i < n := by
  have bound (i : Nat) (hi : i ≤ H) : iterTower i X ≤ w i := by
    induction i with
    | zero => exact base
    | succ i ih =>
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (ih (by omega))) (grow i (by omega))
  have reached := Nat.le_trans side (Nat.le_trans (bound H (Nat.le_refl _)) (cutoff H (Nat.le_refl _)))
  have first (k : Nat) (hk : n ≤ 8*L k) :
      ∃ J, J ≤ k ∧ n ≤ 8*L J ∧ ∀ i, i < J → 8*L i < n := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases earlier : ∃ j, j < k ∧ n ≤ 8*L j
      · obtain ⟨j,hj,hit⟩ := earlier
        obtain ⟨J,hJ,last,prev⟩ := ih j hj hit
        exact ⟨J,by omega,last,prev⟩
      · refine ⟨k,Nat.le_refl _,hk,?_⟩
        intro i hi
        by_cases cut : n ≤ 8*L i
        · exact False.elim (earlier ⟨i,hi,cut⟩)
        · omega
  exact first H reached

end Bootstrap.Multiscale
