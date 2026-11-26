import Bootstrap.Bernoulli

/-! The finite short-path test from Lemma 3.2. The graph is given by lists
of neighbours. A padded walk can wait, so `ball nbr r x` lists exactly
the vertices within graph distance `r` from `x`; multiplicities are harmless. -/

namespace Bootstrap.ShortPath

open Bootstrap.Bernoulli
variable {V : Type}

def ball (nbr : V → List V) : Nat → V → List V
  | 0, x => [x]
  | r+1, x => (x :: nbr x).flatMap (ball nbr r)

theorem self_mem_ball (nbr : V → List V) (x : V) (r : Nat) : x ∈ ball nbr r x := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact List.mem_flatMap.mpr ⟨x, by simp, ih⟩

theorem edge_mem_ball (nbr : V → List V) (r : Nat) (hr : 0 < r)
    {x y : V} (h : y ∈ nbr x) : y ∈ ball nbr r x := by
  cases r with
  | zero => omega
  | succ r => exact List.mem_flatMap.mpr ⟨y, List.mem_cons_of_mem _ h, self_mem_ball nbr y r⟩

theorem ball_add (nbr : V → List V) {r s : Nat} {x y z : V}
    (h : y ∈ ball nbr r x) (h' : z ∈ ball nbr s y) : z ∈ ball nbr (r+s) x := by
  induction r generalizing x with
  | zero =>
    have he : y = x := by simpa [ball] using h
    simpa [he] using h'
  | succ r ih =>
    obtain ⟨w, hw, hwy⟩ := List.mem_flatMap.mp h
    rw [Nat.succ_add]
    exact List.mem_flatMap.mpr ⟨w, hw, ih hwy⟩

theorem ball_mono (nbr : V → List V) {r s : Nat} (hle : r ≤ s) {x y : V}
    (h : y ∈ ball nbr r x) : y ∈ ball nbr s x := by
  have he : r + (s-r) = s := by omega
  exact he ▸ ball_add nbr h (self_mem_ball nbr y (s-r))

theorem length_flatMap_le {W : Type} (xs : List V) (f : V → List W)
    (b : Nat) (hf : ∀ x, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h := hf x
    omega

theorem ball_size (nbr : V → List V) (D : Nat) (hD : ∀ x, (nbr x).length ≤ D)
    (r : Nat) (x : V) : (ball nbr r x).length ≤ (D+1)^r := by
  induction r generalizing x with
  | zero => simp [ball]
  | succ r ih =>
    apply Nat.le_trans (length_flatMap_le (x::nbr x) _ _ ih)
    rw [Nat.pow_succ, Nat.mul_comm ((D+1)^r)]
    exact Nat.mul_le_mul_right _ (by simpa using hD x)

inductive Walk (nbr : V → List V) (S : V → Prop) : V → V → Prop where
  | stop {x} : S x → Walk nbr S x x
  | step {x y z} : S x → y ∈ nbr x → Walk nbr S y z → Walk nbr S x z

/-- A walk in the radius graph whose nonconsecutive vertices are nonadjacent. -/
inductive Induced (R : V → V → Prop) (S : V → Prop) : V → List V → V → Prop where
  | stop {x} : S x → Induced R S x [] x
  | step {x y z tail} : S x → R x y → (∀ w, w ∈ tail → ¬ R x w) →
      Induced R S y tail z → Induced R S x (y :: tail) z

private theorem splice {R : V → V → Prop} {S : V → Prop} {x y z : V} {tail : List V}
    (path : Induced R S y tail z) (hx : S x)
    (touch : ∃ w ∈ y :: tail, R x w) : ∃ suffix, Induced R S x suffix z := by
  induction path with
  | @stop y hy =>
    obtain ⟨w,hw,he⟩ := touch
    have eq : w = y := by simpa using hw
    subst w
    exact ⟨[y], .step hx he (by simp) (.stop hy)⟩
  | @step y v z rest hy hyv hsep path ih =>
    by_cases hits : ∃ w ∈ v :: rest, R x w
    · exact ih hits
    · obtain ⟨w,hw,he⟩ := touch
      rcases List.mem_cons.mp hw with e | hm
      · subst w
        exact ⟨y :: v :: rest, .step hx he
          (fun u hu hxu => hits ⟨u,hu,hxu⟩) (.step hy hyv hsep path)⟩
      · exact (hits ⟨w,hm,he⟩).elim

private theorem compress (nbr : V → List V) {r : Nat} (hr : 0 < r) {S : V → Prop}
    {x y : V} (w : Walk nbr S x y) :
    ∃ tail, Induced (fun a b => b ∈ ball nbr r a) S x tail y := by
  induction w with
  | stop h => exact ⟨[], .stop h⟩
  | @step x v z hx hxv _ ih =>
    obtain ⟨tail, path⟩ := ih
    exact splice path hx ⟨v, by simp, edge_mem_ball nbr r hr hxv⟩

private theorem path_radius (nbr : V → List V) {r : Nat} {S : V → Prop} {x y : V}
    {tail : List V} (h : Induced (fun a b => b ∈ ball nbr r a) S x tail y) :
    y ∈ ball nbr (tail.length*r) x := by
  induction h with
  | stop _ => simp [ball]
  | step _ hxy _ _ ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using ball_add nbr hxy ih

/-- All paths of the prescribed length, listed with their initial vertex. -/
def paths (nbr : V → List V) : Nat → V → List (List V)
  | 0, x => [[x]]
  | u+1, x => (nbr x).flatMap fun y => (paths nbr u y).map (x :: ·)

private theorem paths_size (nbr : V → List V) (B : Nat) (hB : ∀ x, (nbr x).length ≤ B)
    (u : Nat) (x : V) : (paths nbr u x).length ≤ B^u := by
  induction u generalizing x with
  | zero => simp [paths]
  | succ u ih =>
    apply Nat.le_trans (length_flatMap_le (nbr x) _ (B^u) (fun y => by simpa using ih y))
    simp only [Nat.pow_succ, Nat.mul_comm (B^u)]
    exact Nat.mul_le_mul_right _ (hB x)

private theorem take_in_paths (nbr : V → List V) {S : V → Prop} (u : Nat)
    {x y : V} {tail : List V} (h : Induced (fun a b => b ∈ nbr a) S x tail y)
    (hlen : u ≤ tail.length) : (x :: tail).take (u+1) ∈ paths nbr u x := by
  induction u generalizing x tail with
  | zero => simp [paths]
  | succ u ih =>
    cases h with
    | stop _ => simp at hlen
    | @step _ v _ rest _ hv _ p =>
      exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr
        ⟨_, ih p (by simpa using hlen), rfl⟩⟩

def alternate : List V → List V
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: alternate xs

private theorem alternate_mem {x : V} (l : List V) (h : x ∈ alternate l) : x ∈ l := by
  match l with
  | [] => exact h
  | [v] => exact h
  | a::b::xs =>
    rcases List.mem_cons.mp h with e | m
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (alternate_mem xs m))

private theorem alternate_length (l : List V) : (alternate l).length = (l.length+1)/2 := by
  match l with
  | [] => simp [alternate]
  | [_] => simp [alternate]
  | _::_::xs =>
    have h := alternate_length xs
    simp only [alternate,List.length_cons]
    omega

private theorem marked_prefix {R : V → V → Prop} {S : V → Prop} {x y : V}
    {tail : List V} (p : Induced R S x tail y) : ∀ v ∈ x::tail, S v := by
  induction p with
  | stop h => simpa using h
  | step hx _ _ p ih =>
    intro v hv
    rcases List.mem_cons.mp hv with e | e
    · simpa [e] using hx
    · exact ih v e

private theorem separated_prefix {R : V → V → Prop} {S : V → Prop}
    {x y : V} {tail : List V} (p : Induced R S x tail y) (u : Nat) :
    (alternate ((x::tail).take u)).Pairwise (fun a b => ¬ R a b) := by
  match u, p with
  | 0, _ => simp [alternate]
  | 1, _ => simp [alternate]
  | _+2, .stop _ => simp [alternate]
  | _+2, .step _ _ _ (.stop _) => simp [alternate]
  | j+2, .step _ _ noChord (.step hv he hrest q) =>
    simp only [List.take_succ_cons, alternate, List.pairwise_cons]
    exact ⟨fun a h => noChord a (List.mem_of_mem_take (alternate_mem _ h)),
      separated_prefix q j⟩
termination_by u

def AllMarked {k : Nat} (S : Bits k → V → Prop) (vs : List V) (s : Bits k) : Prop :=
  ∀ v, v ∈ vs → S s v

/-- One site is independent of all the other selected sites jointly whenever
the selected sites are pairwise farther apart than the dependence radius. -/
def SeparatedIndependent {k : Nat} (a b : Nat) (nbr : V → List V) (r : Nat)
    (S : Bits k → V → Prop) : Prop :=
  ∀ x xs, (x::xs).Pairwise (fun u v => v ∉ ball nbr r u) →
    weight a b k (AllMarked S (x::xs)) * (a+b)^k =
      weight a b k (fun s => S s x) * weight a b k (AllMarked S xs)

private theorem marked_weight {k a b N M : Nat} {nbr : V → List V} {r : Nat}
    {S : Bits k → V → Prop} (hT : 0 < (a+b)^k)
    (indep : SeparatedIndependent a b nbr r S)
    (hsite : ∀ x, weight a b k (fun s => S s x) * M ≤ (a+b)^k * N)
    (xs : List V) (hsep : xs.Pairwise (fun u v => v ∉ ball nbr r u)) :
    weight a b k (AllMarked S xs) * M^xs.length ≤ (a+b)^k * N^xs.length := by
  induction xs with
  | nil => simpa using weight_le_total a b k (AllMarked S [])
  | cons x xs ih =>
    have hi := indep x xs hsep
    have ht := ih (List.pairwise_cons.mp hsep).2
    apply Nat.le_of_mul_le_mul_left _ hT
    simp only [List.length_cons, Nat.pow_succ]
    calc
      _ = (weight a b k (AllMarked S (x::xs)) * (a+b)^k) * (M*M^xs.length) := by ac_rfl
      _ = (weight a b k (fun s => S s x)*M) *
          (weight a b k (AllMarked S xs)*M^xs.length) := by rw [hi]; ac_rfl
      _ ≤ ((a+b)^k*N)*((a+b)^k*N^xs.length) := Nat.mul_le_mul (hsite x) ht
      _ = _ := by ac_rfl

theorem weighted_union {W : Type} {k a b : Nat} (E : W → Bits k → Prop)
    (vs : List W) (den num : Nat)
    (cap : ∀ v, v ∈ vs → weight a b k (E v)*den ≤ num) :
    weight a b k (fun s => ∃ v ∈ vs, E v s) * den ≤ vs.length*num := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    have hr := ih (fun v hm => cap v (List.mem_cons_of_mem _ hm))
    have hl := cap x (by simp)
    have he : weight a b k (fun s => ∃ v ∈ x::xs, E v s) ≤
        weight a b k (E x) + weight a b k (fun s => ∃ v ∈ xs, E v s) := by
      apply Nat.le_trans (weight_mono (F := fun s => E x s ∨ ∃ v ∈ xs, E v s) ?_)
        (weight_union_le _ _ _ _ _)
      rintro s ⟨v,hv,hvs⟩
      rcases List.mem_cons.mp hv with eq | hm
      · exact Or.inl (eq ▸ hvs)
      · exact Or.inr ⟨v,hm,hvs⟩
    have hh := Nat.mul_le_mul_right den he
    simp only [Nat.add_mul] at hh
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-- A marked nearest-neighbour component contains two vertices at graph
distance strictly greater than `radius`; equivalently the second is outside
the padded-walk ball of that radius about the first. -/
def FarConnection (nbr : V → List V) (S : V → Prop) (radius : Nat) : Prop :=
  ∃ x y, Walk nbr S x y ∧ y ∉ ball nbr radius x


/-- The deterministic family of path prefixes searched by the short-path test. -/
def pathPool (verts : List V) (nbr : V → List V) (r u : Nat) : List (List V) :=
  verts.flatMap (paths (ball nbr r) u)

theorem pool_size (verts : List V) (nbr : V → List V) (r u D : Nat)
    (hD : ∀x, (nbr x).length≤D) :
    (pathPool verts nbr r u).length≤verts.length*(D+1)^(r*u) := by
  let hops := ball nbr r
  rw [Nat.pow_mul]
  exact length_flatMap_le verts _ _ (paths_size hops _ (ball_size nbr D hD r) u)

/-- A long marked connection yields a listed prefix and separated marked
vertices on its alternate positions, independently of the probability law. -/
theorem certificate_cover {r u : Nat} (verts : List V) (nbr : V → List V)
    (hverts : ∀x, x ∈ verts) (hr : 0<r) (_hu : 0<u) (S : V → Prop)
    (h : FarConnection nbr S ((u-1)*r)) :
    ∃ xs ∈ pathPool verts nbr r u, (alternate xs).length=(u+2)/2 ∧
      (alternate xs).Pairwise (fun x y => y ∉ ball nbr r x) ∧ ∀ v ∈ alternate xs, S v := by
  let hops := ball nbr r
  let m := (u+2)/2
  obtain ⟨x,y,walk,hfar⟩ := h
  obtain ⟨tail,hp⟩ := compress nbr hr walk
  have len : u ≤ tail.length := by
    apply Classical.byContradiction
    intro hshort
    have hs : tail.length ≤ u-1 := by omega
    exact hfar (ball_mono nbr (Nat.mul_le_mul_right r hs) (path_radius nbr hp))
  let xs := (x::tail).take (u+1)
  have ha : (alternate xs).length = m := by
    rw [alternate_length]
    simp only [xs,List.length_take,List.length_cons]
    omega
  refine ⟨xs, List.mem_flatMap.mpr ⟨x,hverts x,take_in_paths hops u hp len⟩,
    ha, separated_prefix hp (u+1), ?_⟩
  intro v hv
  exact marked_prefix hp v (List.mem_of_mem_take (alternate_mem _ hv))

/-- Finite probability form of Lemma 3.2, before taking exponentials.
For `u ≥ 1` examine a path that must make at least `u` jumps of length
at most `r`. With site probability at most `N/M`, the probability of a
far connection is at most `|F| (D+1)^(r*u) (N/M)^((u+2)/2)`.
The conclusion cross-multiplies the probabilities to use exact natural
arithmetic. The paper sets `r=2t` and `u=ceil(distance/r)`. -/
theorem short_path_bound {k a b N M r u D : Nat} (verts : List V) (nbr : V → List V)
    (hverts : ∀ x, x ∈ verts) (hD : ∀ x, (nbr x).length ≤ D)
    (hr : 0 < r) (hu : 0 < u) (hT : 0 < (a+b)^k)
    (S : Bits k → V → Prop) (hindep : SeparatedIndependent a b nbr r S)
    (hsite : ∀ x, weight a b k (fun s => S s x) * M ≤ (a+b)^k * N) :
    weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r)) * M^((u+2)/2) ≤
      (verts.length * (D+1)^(r*u)) * ((a+b)^k * N^((u+2)/2)) := by
  classical
  let hops := ball nbr r
  let pool := verts.flatMap (paths hops u)
  let m := (u+2)/2
  let cert (xs : List V) (s : Bits k) :=
    (alternate xs).length = m ∧
    (alternate xs).Pairwise (fun x y => y ∉ hops x) ∧ AllMarked S (alternate xs) s
  have size : pool.length ≤ verts.length*(D+1)^(r*u) := pool_size verts nbr r u D hD
  have cover (s : Bits k) (h : FarConnection nbr (S s) ((u-1)*r)) :
      ∃ xs ∈ pool, cert xs s := certificate_cover verts nbr hverts hr hu (S s) h
  have bound (xs : List V) (_ : xs ∈ pool) :
      weight a b k (cert xs)*M^m ≤ (a+b)^k*N^m := by
    by_cases h : (alternate xs).length = m ∧
        (alternate xs).Pairwise (fun x y => y ∉ hops x)
    · have le := Nat.mul_le_mul_right (M^m) (weight_mono (a := a) (b := b)
          (E := cert xs) (F := AllMarked S (alternate xs)) (fun _ he => he.2.2))
      have hh := marked_weight hT hindep hsite (alternate xs) h.2
      rw [h.1] at hh
      exact Nat.le_trans le hh
    · have hz : weight a b k (cert xs) = 0 := by
        rw [← weight_empty a b k]
        exact weight_congr (fun _ => ⟨fun he => h ⟨he.1, he.2.1⟩, False.elim⟩)
      simp [hz]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono cover))
    (Nat.le_trans (weighted_union cert pool _ _ bound) (Nat.mul_le_mul_right _ size))

/-- Absorb the number of paths into the site deficit. If one-site survival
is bounded by `L⁻⁴` and a jump has at most `L` choices, a connection
requiring `u` jumps has probability at most `|F| L⁻ᵘ`. This is the
integer-scale setting of the paper's substitution `L=exp(Q/4)`. -/
theorem short_path_decay {k a b L r u D : Nat} (verts : List V) (nbr : V → List V)
    (hverts : ∀ x, x ∈ verts) (hD : ∀ x, (nbr x).length ≤ D)
    (hr : 0 < r) (hu : 0 < u) (hT : 0 < (a+b)^k)
    (hL : 0 < L) (branch : (D+1)^r ≤ L)
    (S : Bits k → V → Prop) (hindep : SeparatedIndependent a b nbr r S)
    (hsite : ∀ x, weight a b k (fun s => S s x) * L^4 ≤ (a+b)^k) :
    weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r)) * L^u ≤ verts.length*(a+b)^k := by
  let W := weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r))
  let T := (a+b)^k
  let m := (u+2)/2
  have hp := short_path_bound (M := L^4) (N := 1) verts nbr hverts hD hr hu hT S hindep
    (fun x => by simpa using hsite x)
  simp only [Nat.one_pow,Nat.mul_one,← Nat.pow_mul] at hp
  have bnd : (D+1)^(r*u) ≤ L^u := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left branch _
  have he : u+u ≤ 4*m := by dsimp [m]; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hL (n := u))
  change W*L^u * L^u ≤ (verts.length*T)*L^u
  calc
    _ = W*L^(u+u) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ W*L^(4*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL he)
    _ ≤ (verts.length*(D+1)^(r*u))*T := hp
    _ ≤ (verts.length*L^u)*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bnd)
    _ = _ := by ac_rfl

/-- Arithmetic absorption of path count against the separated-site probability. -/
theorem fourth_arithmetic {W C B N M u : Nat} (hM : 0<M) (hB : 0<B)
    (hb : B^4*N≤M) (hp : W*M^((u+2)/2)≤C*(B^u*N^((u+2)/2))) :
    W^4*M^u ≤ C^4*N^u := by
  let m := (u+2)/2
  let j := 4*m-(u+u)
  have em : m*4 = u+u+j := by dsimp [j,m]; omega
  have hNM : N≤M := Nat.le_trans
    (by simpa using Nat.mul_le_mul_right N (show 1≤B^4 from Nat.pow_pos hB)) hb
  change W*M^m≤C*(B^u*N^m) at hp
  have hp4 := Nat.pow_le_pow_left hp 4
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hp4
  rw [em] at hp4
  have hB : B^(u*4) * N^u ≤ M^u := by
    rw [Nat.mul_comm u 4, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hb u
  have hN := Nat.pow_le_pow_left hNM j
  have absorb : B^(u*4) * N^(u+u+j) ≤ M^u*N^u*M^j := by
    rw [Nat.pow_add, Nat.pow_add]
    calc
      _ = ((B^(u*4)*N^u)*N^u)*N^j := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hB) hN
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hM (n := u+j))
  change W^4*M^u*M^(u+j) ≤ C^4*N^u*M^(u+j)
  calc
    _ = W^4*M^(u+u+j) := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl
    _ ≤ C^4*(B^(u*4)*N^(u+u+j)) := hp4
    _ ≤ C^4*(M^u*N^u*M^j) := Nat.mul_le_mul_left _ absorb
    _ = _ := by rw [Nat.pow_add]; ac_rfl

/-- Fourth-power form of Lemma 3.2 for every positive-denominator rational
one-site cap `N/M`. With `r=2t`, the branching hypothesis is precisely
`(D+1)^(8t) (N/M) ≤ 1`. The conclusion gives
`Pr(connection) ≤ |F| (N/M)^(u/4)`. -/
theorem short_path_decay_fourth {k a b N M r u D : Nat} (verts : List V)
    (nbr : V → List V) (hverts : ∀ x, x ∈ verts) (hD : ∀ x, (nbr x).length ≤ D)
    (hr : 0 < r) (hu : 0 < u) (hT : 0 < (a+b)^k) (hM : 0 < M)
    (branch : ((D+1)^r)^4 * N ≤ M)
    (S : Bits k → V → Prop) (hindep : SeparatedIndependent a b nbr r S)
    (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N) :
    (weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r)))^4 * M^u ≤
      (verts.length*(a+b)^k)^4 * N^u := by
  let W := weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r))
  let C := verts.length*(a+b)^k
  let B := (D+1)^r
  let m := (u+2)/2
  have hb : B^4 * N ≤ M := branch
  have bpos : 0 < B := Nat.pow_pos (by omega)
  have hp : W*M^m ≤ C*(B^u*N^m) := by
    have hh := short_path_bound verts nbr hverts hD hr hu hT S hindep hsite
    simp only [Nat.pow_mul] at hh
    exact Nat.le_trans hh (Nat.le_of_eq (by dsimp [C,B,m]; ac_rfl))
  exact fourth_arithmetic hM bpos hb hp

/-- Remove the ceiling on the number of jumps in the fourth-power estimate. -/
theorem distance_arithmetic {W C M N aDist u r : Nat} (hM : 0<M) (hNM : N≤M)
    (hlarge : aDist≤u*r) (hcross : W^4*M^u≤C^4*N^u) :
    W^(4*r)*M^aDist≤C^(4*r)*N^aDist := by
  have hp := Nat.pow_le_pow_left hcross r
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hp
  let j := u*r-aDist
  have he : u*r = aDist+j := by dsimp [j]; omega
  rw [he,Nat.pow_add,Nat.pow_add] at hp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hM (n := j))
  change W^(4*r)*M^aDist*M^j ≤ C^(4*r)*N^aDist*M^j
  calc
    _ = W^(4*r)*(M^aDist*M^j) := Nat.mul_assoc _ _ _
    _ ≤ C^(4*r)*(N^aDist*N^j) := hp
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hNM j)

/-- Lemma 3.2 for a positive integer distance `aDist` and rational cap
`N/M`. With `r=2t` the conclusion is exactly the cross-multiplied
`8t`-th power of `Pr(diameter ≥ aDist) ≤ |F| (N/M)^(aDist/(8t))`. -/
theorem short_path_test {k a b N M r aDist D : Nat} (verts : List V)
    (nbr : V → List V) (hverts : ∀ x, x ∈ verts) (hD : ∀ x, (nbr x).length ≤ D)
    (hr : 0 < r) (ha : 0 < aDist) (hT : 0 < (a+b)^k) (hM : 0 < M)
    (branch : ((D+1)^r)^4 * N ≤ M)
    (S : Bits k → V → Prop) (hindep : SeparatedIndependent a b nbr r S)
    (hsite : ∀ x, weight a b k (fun s => S s x)*M ≤ (a+b)^k*N) :
    (weight a b k (fun s => FarConnection nbr (S s) (aDist-1)))^(4*r) * M^aDist ≤
      (verts.length*(a+b)^k)^(4*r) * N^aDist := by
  let u := (aDist-1)/r+1
  have hu : 0 < u := Nat.zero_lt_succ _
  have hsmall : (u-1)*r ≤ aDist-1 := by simpa [u] using Nat.div_mul_le_self (aDist-1) r
  have hlarge : aDist ≤ u*r := by
    have hh := Nat.mod_add_div (aDist-1) r
    have hmod := Nat.mod_lt (aDist-1) hr
    dsimp [u]
    rw [Nat.succ_mul, Nat.mul_comm ((aDist-1)/r) r]
    omega
  let W := weight a b k (fun s => FarConnection nbr (S s) (aDist-1))
  let C := verts.length*(a+b)^k
  have hW : W ≤ weight a b k (fun s => FarConnection nbr (S s) ((u-1)*r)) := by
    apply weight_mono
    rintro s ⟨x,y,hp,hfar⟩
    exact ⟨x,y,hp,fun h => hfar (ball_mono nbr hsmall h)⟩
  have h := short_path_decay_fourth verts nbr hverts hD hr hu hT hM branch S hindep hsite
  have hcross : W^4*M^u ≤ C^4*N^u :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW 4)) h
  have bpos : 0 < ((D+1)^r)^4 := Nat.pow_pos (Nat.pow_pos (by omega))
  have hNM : N ≤ M := Nat.le_trans (by simpa using Nat.mul_le_mul_right N bpos) branch
  exact distance_arithmetic hM hNM hlarge hcross

end Bootstrap.ShortPath
