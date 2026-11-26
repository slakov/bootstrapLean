import Bootstrap.Binomial
import Bootstrap.Box

/-!
The independent-line calculation in equation (empty-lines). A block of `n`
independent sites represents one line. Extra independent inputs may be used
by the filling event. All weights are integer numerators, for success
probability `a / (a+b)` and failure probability `b / (a+b)`.
-/
namespace Bootstrap.Bernoulli

/-- Remove the first bit of a configuration. -/
def lineTail {k : Nat} (x : Bits (k+1)) : Bits k := fun i => x i.succ

@[simp] private theorem lineTail_prepend {k : Nat} (h : Bool) (x : Bits k) :
    lineTail (prepend h x) = x := by
  funext i
  simp [lineTail, prepend]

/-- Read a prefix of length `n`. It must contain a seed, unless one has
already been seen, and the event on the remaining sites must hold. -/
def seededBlock {r : Nat} (E : Bits r → Prop) :
    (n : Nat) → Bool → Bits (r+n) → Prop
  | 0, seen, x => seen = true ∧ E x
  | n+1, seen, x => seededBlock E n (seen || x 0) (lineTail x)

/-- A prefix with no remaining restriction contributes its full weight. -/
theorem weight_seededBlock_true (a b : Nat) {r : Nat} (E : Bits r → Prop) (n : Nat) :
    weight a b (r+n) (seededBlock E n true) = (a+b)^n * weight a b r E := by
  induction n with
  | zero =>
    have he : seededBlock E 0 true = E := by funext x; simp [seededBlock]
    rw [he]
    simp
  | succ n ih =>
    change b * weight a b (r+n) (fun x => seededBlock E n (true || prepend false x 0) (lineTail (prepend false x))) +
      a * weight a b (r+n) (fun x => seededBlock E n (true || prepend true x 0) (lineTail (prepend true x))) = _
    simp only [Bool.true_or, lineTail_prepend, ih]
    rw [Nat.pow_succ, Nat.mul_comm ((a+b)^n) (a+b), Nat.mul_assoc, Nat.add_mul]
    omega

/-- The weight discarded by the single-line test is the all-healthy prefix
weight times the weight of the suffix event. -/
theorem weight_seededBlock_complement (a b : Nat) {r : Nat} (E : Bits r → Prop) (n : Nat) :
    weight a b (r+n) (seededBlock E n false) + b^n * weight a b r E =
      (a+b)^n * weight a b r E := by
  induction n with
  | zero =>
    have he : seededBlock E 0 false = (fun _ => False) := by funext x; simp [seededBlock]
    rw [he, weight_empty]
    simp
  | succ n ih =>
    change (b * weight a b (r+n) (fun x => seededBlock E n (false || prepend false x 0) (lineTail (prepend false x))) +
      a * weight a b (r+n) (fun x => seededBlock E n (false || prepend true x 0) (lineTail (prepend true x)))) +
      b^(n+1) * weight a b r E = _
    simp only [prepend_zero, Bool.false_or, lineTail_prepend, weight_seededBlock_true]
    calc
      _ = b * (weight a b (r+n) (seededBlock E n false) + b^n * weight a b r E) +
          a * ((a+b)^n * weight a b r E) := by
            rw [Nat.mul_add, Nat.pow_succ]
            ac_rfl
      _ = _ := by
        rw [ih, Nat.pow_succ, Nat.mul_comm ((a+b)^n) (a+b), Nat.mul_assoc, Nat.add_mul]
        omega

theorem weight_seededBlock (a b : Nat) {r : Nat} (E : Bits r → Prop) (n : Nat) :
    weight a b (r+n) (seededBlock E n false) =
      ((a+b)^n - b^n) * weight a b r E := by
  have h := weight_seededBlock_complement a b E n
  rw [Nat.sub_mul]
  omega

/-- Layout with `m` disjoint lines of `n` sites and `e` other sites. -/
def lineLayout (e n : Nat) : Nat → Nat
  | 0 => e
  | m+1 => lineLayout e n m + n

theorem lineLayout_eq (e n m : Nat) : lineLayout e n m = e + n*m := by
  induction m with
  | zero => simp [lineLayout]
  | succ m ih => simp [lineLayout, ih, Nat.mul_succ, Nat.add_assoc]

/-- Each of the `m` disjoint lines contains at least one seed. -/
def allLinesSeeded (e n : Nat) : (m : Nat) → Bits (lineLayout e n m) → Prop
  | 0, _ => True
  | m+1, x => seededBlock (allLinesSeeded e n m) n false x

/-- Exact numerator of the probability that every line contains a seed. -/
theorem weight_allLinesSeeded (a b e n m : Nat) :
    weight a b (lineLayout e n m) (allLinesSeeded e n m) =
      ((a+b)^n - b^n)^m * (a+b)^e := by
  induction m with
  | zero =>
    change weight a b e (fun _ => True) = _
    rw [weight_univ]
    simp
  | succ m ih =>
    change weight a b (lineLayout e n m + n) (seededBlock (allLinesSeeded e n m) n false) = _
    rw [weight_seededBlock, ih, Nat.pow_succ]
    ac_rfl

/-- The numerator form of the empty-lines upper bound, including all auxiliary
sites. Dividing by `(a+b)^(e+n*m)` gives `(1-(b/(a+b))^n)^m`
when the total one-site weight is positive. -/
theorem empty_lines_bound (a b e n m : Nat) (fills : Bits (lineLayout e n m) → Prop)
    (hits : ∀ x, fills x → allLinesSeeded e n m x) :
    weight a b (lineLayout e n m) fills ≤ ((a+b)^n - b^n)^m * (a+b)^e := by
  rw [← weight_allLinesSeeded]
  apply weight_mono
  exact hits

/-- The untouched suffix after reading one line. -/
def afterLine {r : Nat} : (n : Nat) → Bits (r+n) → Bits r
  | 0, x => x
  | n+1, x => afterLine n (lineTail x)

/-- Read the site at an explicitly specified position in the first line. -/
def lineSite {r : Nat} : (n : Nat) → Bits (r+n) → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n+1, x, i => Fin.cases (x 0) (lineSite n (lineTail x)) i

/-- Read position `j` in line `i`. -/
def lineBit (e n : Nat) :
    (m : Nat) → Bits (lineLayout e n m) → Fin m → Fin n → Bool
  | 0, _, i, _ => Fin.elim0 i
  | m+1, x, i, j =>
    Fin.cases (lineSite n x j) (fun i => lineBit e n m (afterLine n x) i j) i

private theorem seededBlock_of_hit {r : Nat} {E : Bits r → Prop} (n : Nat)
    (seen : Bool) (x : Bits (r+n))
    (hit : seen = true ∨ ∃ i, lineSite n x i = true)
    (rest : E (afterLine n x)) : seededBlock E n seen x := by
  induction n generalizing seen with
  | zero =>
    refine ⟨?_, rest⟩
    rcases hit with h | ⟨i, _⟩
    · exact h
    · exact Fin.elim0 i
  | succ n ih =>
    apply ih (seen || x 0) (lineTail x) _ rest
    rcases hit with h | ⟨i, hi⟩
    · exact Or.inl (by simp [h])
    · revert hi
      refine Fin.cases ?_ ?_ i
      · intro h
        change x 0 = true at h
        exact Or.inl (by simp [h])
      · intro j hj
        exact Or.inr ⟨j, hj⟩

theorem allLinesSeeded_of_hit (e n m : Nat) (x : Bits (lineLayout e n m))
    (hit : ∀ i : Fin m, ∃ j, lineBit e n m x i j = true) :
    allLinesSeeded e n m x := by
  induction m with
  | zero => trivial
  | succ m ih =>
    apply seededBlock_of_hit n false x (Or.inr (hit 0))
    apply ih (afterLine n x)
    intro i
    exact hit i.succ

/-- Empty-line bound for the actual box filling event. The indexing hypothesis
identifies the bits of each indicated corner edge-line with its block. All
other vertices may depend arbitrarily on the inputs. With the full family of
parallel corner lines in dimension `d+1`, take `m = 2^d`. -/
theorem box_empty_lines_bound (a b e d n m : Nat) (hn : 0 < n)
    (corners : Fin m → Site d n) (hc : ∀ i, Box.IsCorner (corners i))
    (seeds : Bits (lineLayout e n m) → Site (d+1) n → Prop)
    (indexing : ∀ x i y, Box.OnLine (corners i) y → seeds x y →
      lineBit e n m x i (y (Fin.last d)) = true) :
    weight a b (lineLayout e n m) (fun x => Fills boxAdj (d+1) (seeds x)) ≤
      ((a+b)^n - b^n)^m * (a+b)^e := by
  apply empty_lines_bound
  intro x filled
  apply allLinesSeeded_of_hit
  intro i
  obtain ⟨y, hy, hs⟩ := Box.filling_hits_corner_lines hn (hc i) filled
  exact ⟨y (Fin.last d), indexing x i y hy hs⟩

/-- A bit recording that every site in the first line is healthy. -/
def emptyLineBit {r : Nat} : (n : Nat) → Bits (r+n) → Bool
  | 0, _ => true
  | n+1, x => if x 0 then false else emptyLineBit n (lineTail x)

private theorem weight_afterLine (a b : Nat) {r : Nat} (E : Bits r → Prop) (n : Nat) :
    weight a b (r+n) (fun x => E (afterLine n x)) = (a+b)^n * weight a b r E := by
  rw [← weight_seededBlock_true]
  apply weight_congr
  intro x
  induction n with
  | zero => simp [afterLine, seededBlock]
  | succ n ih => exact ih (lineTail x)

/-- One conditioned line contributes either its all-healthy mass or its
complement. The two suffix events may differ. -/
private theorem weight_route_line (a b : Nat) {r : Nat}
    (E F : Bits r → Prop) (n : Nat) :
    weight a b (r+n) (fun x =>
      if emptyLineBit n x then E (afterLine n x) else F (afterLine n x)) =
    b^n * weight a b r E + ((a+b)^n - b^n) * weight a b r F := by
  induction n with
  | zero => simp [emptyLineBit, afterLine]
  | succ n ih =>
    let W := (a+b)^n
    let U := b^n
    have le : U ≤ W := Nat.pow_le_pow_left (by omega : b ≤ a+b) n
    have delta : (a+b)^(n+1) - b^(n+1) = b*(W-U) + a*W := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((a+b)^n) (a+b), Nat.add_mul,
        Nat.mul_comm (b^n) b, Nat.mul_sub]
      have hle := Nat.mul_le_mul_left b le
      change a*W + b*W - b*U = b*W - b*U + a*W
      omega
    change b * weight a b (r+n) (fun x => if emptyLineBit (n+1) (prepend false x) then
      E (afterLine (n+1) (prepend false x)) else F (afterLine (n+1) (prepend false x))) +
      a * weight a b (r+n) (fun x => if emptyLineBit (n+1) (prepend true x) then
      E (afterLine (n+1) (prepend true x)) else F (afterLine (n+1) (prepend true x))) = _
    simp only [emptyLineBit, prepend_zero, Bool.false_eq_true, ↓reduceIte, afterLine,
      lineTail_prepend, ih, weight_afterLine]
    rw [delta, Nat.pow_succ]
    dsimp only [W, U]
    simp only [Nat.mul_add, Nat.add_mul]
    ac_rfl

/-- All emptiness indicators for the independent line interiors. -/
def emptyLineBits (e n : Nat) : (m : Nat) → Bits (lineLayout e n m) → Bits m
  | 0, _ => fun i => Fin.elim0 i
  | m+1, x => prepend (emptyLineBit n x) (emptyLineBits e n m (afterLine n x))

/-- Exact product law of the emptiness indicators. In the Poisson proposition,
after exposing corner bits, use `n` equal to the interior length and `m` equal
to the number of lines whose two endpoints are healthy. -/
theorem weight_emptyLineBits (a b e n m : Nat) (E : Bits m → Prop) :
    weight a b (lineLayout e n m) (fun x => E (emptyLineBits e n m x)) =
      weight (b^n) ((a+b)^n-b^n) m E * (a+b)^e := by
  induction m with
  | zero =>
    by_cases h : E (fun i => Fin.elim0 i)
    · simp [emptyLineBits, lineLayout, h, weight]
    · simp [emptyLineBits, lineLayout, h, weight]
  | succ m ih =>
    let yes := fun s : Bits (lineLayout e n m) => E (prepend true (emptyLineBits e n m s))
    let no := fun s : Bits (lineLayout e n m) => E (prepend false (emptyLineBits e n m s))
    have heq : (fun x => E (emptyLineBits e n (m+1) x)) =
        (fun x => if emptyLineBit n x then yes (afterLine n x) else no (afterLine n x)) := by
      funext x
      cases h : emptyLineBit n x <;> simp [emptyLineBits, h, yes, no]
    rw [heq]
    change weight a b (lineLayout e n m + n) (fun x => if emptyLineBit n x then yes (afterLine n x) else no (afterLine n x)) = _
    rw [weight_route_line a b yes no n]
    dsimp only [yes, no]
    rw [ih (fun s => E (prepend true s)), ih (fun s => E (prepend false s))]
    change _ = (_ * weight (b^n) ((a+b)^n-b^n) m (fun s => E (prepend false s)) +
      _ * weight (b^n) ((a+b)^n-b^n) m (fun s => E (prepend true s))) * (a+b)^e
    rw [Nat.add_mul]
    ac_rfl

/-- Binary label of the endpoint choices. Zero is the lower side. -/
def cornerLabel {n : Nat} : (d : Nat) → Site d n → Fin (2^d)
  | 0, _ => ⟨0, by decide⟩
  | d+1, c =>
    let i := cornerLabel d (fun j => c j.succ)
    ⟨if (c 0).val = 0 then i.val else i.val + 2^d, by
      have hi := i.isLt
      rw [Nat.pow_succ]
      split <;> omega⟩

/-- Construct the selected endpoint of each coordinate from a binary label. -/
def cornerOfLabel (n : Nat) (hn : 2 ≤ n) : (d : Nat) → Fin (2^d) → Site d n
  | 0, _ => fun i => Fin.elim0 i
  | d+1, i =>
    if h : i.val < 2^d then
      Fin.cases ⟨0, by omega⟩ (cornerOfLabel n hn d ⟨i.val, h⟩)
    else
      Fin.cases ⟨n-1, by omega⟩ (cornerOfLabel n hn d ⟨i.val - 2^d, by
        have hi : i.val < 2^d*2 := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_succ 2 d)
        omega⟩)

theorem cornerOfLabel_isCorner (n : Nat) (hn : 2 ≤ n) (d : Nat) (i : Fin (2^d)) :
    Box.IsCorner (cornerOfLabel n hn d i) := by
  induction d with
  | zero => intro j; exact Fin.elim0 j
  | succ d ih =>
    intro j
    by_cases h : i.val < 2^d
    · simp only [cornerOfLabel, dif_pos h]
      exact Fin.cases (Or.inl rfl) (ih ⟨i.val, h⟩) j
    · simp only [cornerOfLabel, dif_neg h]
      refine Fin.cases (Or.inr ?_) (ih _) j
      change n-1+1 = n
      omega

theorem cornerLabel_inverse (n : Nat) (hn : 2 ≤ n) (d : Nat) (i : Fin (2^d)) :
    cornerLabel d (cornerOfLabel n hn d i) = i := by
  induction d with
  | zero =>
    apply Fin.ext
    have hi := i.isLt
    change i.val < 1 at hi
    change 0 = i.val
    omega
  | succ d ih =>
    apply Fin.ext
    by_cases h : i.val < 2^d
    · simp [cornerOfLabel, cornerLabel, h, ih]
    · have hpos : n-1 ≠ 0 := by omega
      simp [cornerOfLabel, cornerLabel, h, hpos, ih, Nat.sub_add_cancel (Nat.le_of_not_gt h)]

open Classical in
/-- Give all `2^d` parallel corner lines fresh independent seed bits. All
other vertices may use any seed function. -/
noncomputable def cornerLineSeeds {d n e : Nat}
    (outside : Bits (lineLayout e n (2^d)) → Site (d+1) n → Prop)
    (x : Bits (lineLayout e n (2^d))) (y : Site (d+1) n) : Prop :=
  let c : Site d n := fun j => y j.castSucc
  if Box.IsCorner c then lineBit e n (2^d) x (cornerLabel d c) (y (Fin.last d)) = true
  else outside x y

/-- The `2^d` parallel edge-lines of the `(d+1)`-dimensional box give
the exact finite upper bound even when the other sites use arbitrary inputs. -/
theorem parallel_corner_line_bound (a b e d n : Nat) (hn : 2 ≤ n)
    (outside : Bits (lineLayout e n (2^d)) → Site (d+1) n → Prop) :
    weight a b (lineLayout e n (2^d)) (fun x => Fills boxAdj (d+1) (cornerLineSeeds outside x)) ≤
      ((a+b)^n - b^n)^(2^d) * (a+b)^e := by
  apply box_empty_lines_bound a b e d n (2^d) (by omega)
    (cornerOfLabel n hn d) (cornerOfLabel_isCorner n hn d)
  intro x i y hline hs
  have heq : (fun j : Fin d => y j.castSucc) = cornerOfLabel n hn d i := funext hline
  simpa [cornerLineSeeds, heq, cornerOfLabel_isCorner, cornerLabel_inverse] using hs

/-! ### Endpoint counts after exposing the corners -/

/-- An infection bit must be zero at every selected position of the mask. -/
def healthyMask : (k : Nat) → Bits k → Bits k → Prop
  | 0, _, _ => True
  | k+1, mask, x => (mask 0 = false ∨ x 0 = false) ∧
      healthyMask k (lineTail mask) (lineTail x)

theorem weight_healthyMask (a b k : Nat) (mask : Bits k) :
    weight a b k (healthyMask k mask) =
      b^(ones k mask) * (a+b)^(k-ones k mask) := by
  induction k with
  | zero => simp [healthyMask, weight, ones]
  | succ k ih =>
    let m := lineTail mask
    have hm := ones_le m
    cases h : mask 0 with
    | false =>
      have hf : (fun s => healthyMask (k+1) mask (prepend false s)) = healthyMask k m := by
        funext s
        simp [healthyMask, h, m]
      have ht : (fun s => healthyMask (k+1) mask (prepend true s)) = healthyMask k m := by
        funext s
        simp [healthyMask, h, m]
      have he : ones (k+1) mask = ones k m := by simp [ones, h, m] <;> rfl
      change b*weight a b k (fun s => healthyMask (k+1) mask (prepend false s)) +
          a*weight a b k (fun s => healthyMask (k+1) mask (prepend true s)) = _
      rw [hf, ht, he, ih, show k+1-ones k m = (k-ones k m)+1 by omega,
        Nat.pow_succ, ← Nat.add_mul, Nat.add_comm b a]
      ac_rfl
    | true =>
      have hf : (fun s => healthyMask (k+1) mask (prepend false s)) = healthyMask k m := by
        funext s
        simp [healthyMask, h, m]
      have ht : (fun s => healthyMask (k+1) mask (prepend true s)) = (fun _ => False) := by
        funext s
        simp [healthyMask, h]
      have he : ones (k+1) mask = ones k m + 1 := by simp [ones, h, m, Nat.add_comm] <;> rfl
      change b*weight a b k (fun s => healthyMask (k+1) mask (prepend false s)) +
          a*weight a b k (fun s => healthyMask (k+1) mask (prepend true s)) = _
      rw [hf, ht, weight_empty, Nat.mul_zero, Nat.add_zero, he, ih, Nat.pow_succ,
        show k+1-(ones k m+1) = k-ones k m by omega]
      ac_rfl

def unionMask (u v : Bits k) : Bits k := fun i => u i || v i

private theorem healthyMask_union (k : Nat) (u v x : Bits k) :
    healthyMask k (unionMask u v) x ↔ healthyMask k u x ∧ healthyMask k v x := by
  induction k with
  | zero => simp [healthyMask]
  | succ k ih =>
    have ht : lineTail (unionMask u v) = unionMask (lineTail u) (lineTail v) := rfl
    simp only [healthyMask, ht, ih]
    cases hu : u 0 <;> cases hv : v 0 <;> cases hx : x 0 <;> simp [unionMask, hu, hv]

private def sumOver {V : Type} : List V → (V → Nat) → Nat
  | [], _ => 0
  | v::vs, f => f v + sumOver vs f

private theorem sumOver_mul {V : Type} (vs : List V) (f : V → Nat) (w : Nat) :
    sumOver vs f * w = sumOver vs (fun v => f v*w) := by
  induction vs with
  | nil => simp [sumOver]
  | cons v vs ih => simp [sumOver, Nat.add_mul, ih]

private theorem sumOver_add {V : Type} (vs : List V) (f g : V → Nat) :
    sumOver vs (fun v => f v + g v) = sumOver vs f + sumOver vs g := by
  induction vs with
  | nil => simp [sumOver]
  | cons v vs ih => simp only [sumOver, ih]; omega

private theorem sumOver_le {V : Type} (vs : List V) (f g : V → Nat)
    (h : ∀ v, v ∈ vs → f v ≤ g v) : sumOver vs f ≤ sumOver vs g := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    exact Nat.add_le_add (h v (by simp)) (ih (fun w hw => h w (by simp [hw])))

private theorem sumOver_const {V : Type} (vs : List V) (w : Nat) :
    sumOver vs (fun _ => w) = vs.length*w := by
  induction vs with
  | nil => simp [sumOver]
  | cons v vs ih => simp [sumOver, ih, Nat.succ_mul, Nat.add_comm]

/-- Numerator of the expectation of a natural-valued random variable. -/
def weightedValue (a b : Nat) : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | k+1, f => b*weightedValue a b k (fun s => f (prepend false s)) +
      a*weightedValue a b k (fun s => f (prepend true s))

private theorem weightedValue_sum (a b k : Nat) {V : Type} (vs : List V) (f : V → Bits k → Nat) :
    weightedValue a b k (fun s => sumOver vs (fun v => f v s)) =
      sumOver vs (fun v => weightedValue a b k (f v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [weightedValue, ih]
    rw [Nat.mul_comm b, sumOver_mul, Nat.mul_comm a, sumOver_mul, ← sumOver_add]
    congr 1
    funext v
    ac_rfl

open Classical in
theorem weightedValue_indicator (a b k : Nat) (E : Bits k → Prop) :
    weightedValue a b k (fun s => if E s then 1 else 0) = weight a b k E := by
  induction k with
  | zero => rfl
  | succ k ih => simp [weightedValue, weight, ih]

open Classical in
noncomputable def survivorCount (vs : List (Bits k)) (s : Bits k) : Nat :=
  sumOver vs fun mask => if healthyMask k mask s then 1 else 0

/-- The exact expectation numerator for the number of healthy endpoint pairs.
Each mask selects the two endpoints of one edge. Dividing by `(a+b)^k`
gives `vs.length * q^2` for `q=b/(a+b)`. -/
theorem endpoint_count_mean (a b k : Nat) (vs : List (Bits k))
    (two : ∀ v, v ∈ vs → ones k v = 2) :
    weightedValue a b k (survivorCount vs) = vs.length * (b^2*(a+b)^(k-2)) := by
  classical
  unfold survivorCount
  rw [weightedValue_sum, ← sumOver_const]
  apply Nat.le_antisymm <;> apply sumOver_le <;> intro v hv <;>
    rw [weightedValue_indicator, weight_healthyMask, two v hv] <;> exact Nat.le_refl _

private theorem sumOver_square {V : Type} (vs : List V) (f : V → Nat) :
    sumOver vs f * sumOver vs f =
      sumOver vs (fun u => sumOver vs (fun v => f u * f v)) := by
  rw [sumOver_mul]
  congr 1
  funext u
  rw [Nat.mul_comm, sumOver_mul]
  congr 1
  funext v
  exact Nat.mul_comm _ _

private theorem endpoint_count_second (a b k : Nat) (vs : List (Bits k)) :
    weightedValue a b k (fun s => survivorCount vs s * survivorCount vs s) =
      sumOver vs (fun u => sumOver vs (fun v => weight a b k (healthyMask k (unionMask u v)))) := by
  classical
  have he : (fun s => survivorCount vs s * survivorCount vs s) =
      (fun s => sumOver vs (fun u => sumOver vs (fun v =>
        if healthyMask k (unionMask u v) s then 1 else 0))) := by
    funext s
    unfold survivorCount
    rw [sumOver_square]
    congr 1
    funext u
    congr 1
    funext v
    rw [healthyMask_union]
    by_cases hu : healthyMask k u s <;> by_cases hv : healthyMask k v s <;> simp [hu, hv]
  rw [he]
  simp only [weightedValue_sum, weightedValue_indicator]

/-- For masks of size two this counts ordered partners sharing an endpoint,
including the mask itself. -/
def dependentPartners (vs : List (Bits k)) (u : Bits k) : Nat :=
  sumOver vs (fun v => if ones k (unionMask u v) = 4 then 0 else 1)

private theorem joint_endpoint_upper (a b k : Nat) (u v : Bits k) :
    weight a b k (healthyMask k (unionMask u v)) * (a+b)^k ≤
      (b^2*(a+b)^(k-2)) * (b^2*(a+b)^(k-2)) +
      (if ones k (unionMask u v)=4 then 0 else 1) * ((a+b)^k * (a+b)^k) := by
  by_cases h : ones k (unionMask u v) = 4
  · have hk := ones_le (unionMask u v)
    rw [h] at hk
    rw [weight_healthyMask, h]
    simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
    apply Nat.le_of_eq
    have ht : (a+b)^(k-4) * (a+b)^k = (a+b)^(k-2) * (a+b)^(k-2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, show (k-4)+k=(k-2)+(k-2) by omega]
    rw [Nat.mul_assoc, ht, show b^4=b^2*b^2 from Nat.pow_add b 2 2]
    ac_rfl
  · have hw := Nat.mul_le_mul_right ((a+b)^k) (weight_le_total a b k (healthyMask k (unionMask u v)))
    simp only [h, ↓reduceIte, Nat.one_mul]
    omega

/-- Integer form of the dependency bound `Var(Y) ≤ D N`, where `N` counts
the endpoint pairs and at most `D` pairs (including itself) intersect any
specified pair. On the `d`-cube one can take `D=2d-1`. -/
theorem endpoint_count_variance_le (a b k D : Nat) (vs : List (Bits k))
    (two : ∀ v, v ∈ vs → ones k v = 2)
    (degree : ∀ v, v ∈ vs → dependentPartners vs v ≤ D) :
    weightedValue a b k (fun s => survivorCount vs s * survivorCount vs s) * (a+b)^k ≤
    weightedValue a b k (survivorCount vs) * weightedValue a b k (survivorCount vs) +
      vs.length * D * ((a+b)^k * (a+b)^k) := by
  let T := (a+b)^k
  let M := b^2*(a+b)^(k-2)
  have row (u : Bits k) (hu : u ∈ vs) :
      sumOver vs (fun v => weight a b k (healthyMask k (unionMask u v)) * T) ≤
        vs.length*(M*M) + D*(T*T) := by
    calc
      _ ≤ sumOver vs (fun v => M*M +
            (if ones k (unionMask u v) = 4 then 0 else 1)*(T*T)) :=
        sumOver_le vs _ _ (fun v _ => joint_endpoint_upper a b k u v)
      _ = vs.length*(M*M) + dependentPartners vs u * (T*T) := by
        rw [sumOver_add, sumOver_const, ← sumOver_mul] <;> rfl
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ (degree u hu)) _
  rw [endpoint_count_second, endpoint_count_mean a b k vs two]
  simp only [sumOver_mul]
  calc
    _ ≤ sumOver vs (fun _ => vs.length*(M*M) + D*(T*T)) := sumOver_le vs _ _ row
    _ = _ := by
      rw [sumOver_const, Nat.mul_add]
      dsimp only [M,T]
      ac_rfl

end Bootstrap.Bernoulli
