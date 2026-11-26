import Bootstrap.Bernoulli
import Bootstrap.Backward
import Bootstrap.CanonicalLines
import Bootstrap.LoadBound
import Bootstrap.Tilt
import Bootstrap.Absorb

/-!
# A finite Chernoff bound for overlapping witness leaves

A leaf tests a set of independent Bernoulli bits. For a specified family of
leaves, count each bit with its incidence multiplicity. If every leaf meets
its threshold, the resulting weighted sum meets the sum of the thresholds.
Its exponential moment factors over the original independent bits, even
when the leaf events are dependent. All inequalities below are integer
inequalities for rational densities and rational tilts.
-/

namespace Bootstrap.Concentration

open Bootstrap.Bernoulli

def total : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, w => w 0 + total k (fun i => w i.succ)

def score : (k : Nat) → (Fin k → Nat) → Bits k → Nat
  | 0, _, _ => 0
  | k + 1, w, s => (if s 0 then w 0 else 0) + score k (fun i => w i.succ) (fun i => s i.succ)

def moment (a b t u : Nat) : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 1
  | k + 1, w => (b * u^(w 0) + a * t^(w 0)) * moment a b t u k (fun i => w i.succ)

private def integral (a b : Nat) : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f (fun i => Fin.elim0 i)
  | k+1, f => b * integral a b k (fun s => f (prepend false s)) +
                a * integral a b k (fun s => f (prepend true s))

private theorem integral_mul (a b k c : Nat) (f : Bits k → Nat) :
    integral a b k (fun s => c * f s) = c * integral a b k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [integral, ih, Nat.mul_add]
    ac_rfl

private theorem markov (a b k c : Nat) (E : Bits k → Prop) (f : Bits k → Nat)
    (h : ∀ s, E s → c ≤ f s) : weight a b k E * c ≤ integral a b k f := by
  classical
  induction k with
  | zero =>
    let s : Bits 0 := fun i => Fin.elim0 i
    by_cases he : E s
    · simpa [integral, weight, s, he] using h s he
    · change (if E s then 1 else 0) * c ≤ f s
      simp [he]
  | succ k ih =>
    have hF := ih (fun s => E (prepend false s)) (fun s => f (prepend false s))
      (fun s => h (prepend false s))
    have hT := ih (fun s => E (prepend true s)) (fun s => f (prepend true s))
      (fun s => h (prepend true s))
    simp only [weight, integral, Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left b hF) (Nat.mul_le_mul_left a hT)

theorem score_le_total (k : Nat) (w : Fin k → Nat) (s : Bits k) : score k w s ≤ total k w := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have ht := ih (fun i => w i.succ) (fun i => s i.succ)
    simp only [total, score]
    split <;> omega

private def tilt (t u : Nat) : (k : Nat) → (Fin k → Nat) → Bits k → Nat
  | 0, _, _ => 1
  | k+1, w, s => (if s 0 then t else u)^(w 0) * tilt t u k (fun i => w i.succ) (fun i => s i.succ)

private theorem integral_tilt (a b t u k : Nat) (w : Fin k → Nat) :
    integral a b k (tilt t u k w) = moment a b t u k w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [integral, tilt, prepend_zero, prepend_succ, Bool.false_eq_true, ↓reduceIte,
      integral_mul, ih, moment, Nat.add_mul, Nat.mul_assoc]

private theorem tilt_eq (t u k : Nat) (w : Fin k → Nat) (s : Bits k) :
    tilt t u k w s = t^(score k w s) * u^(total k w - score k w s) := by
  induction k with
  | zero => simp [tilt, score, total]
  | succ k ih =>
    let v := fun i : Fin k => w i.succ
    let z := fun i : Fin k => s i.succ
    have hs := score_le_total k v z
    cases h : s 0 with
    | false =>
      change (if s 0 then t else u)^(w 0) * tilt t u k v z =
        t^((if s 0 then w 0 else 0) + score k v z) *
        u^(w 0 + total k v - ((if s 0 then w 0 else 0) + score k v z))
      simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      rw [show w 0 + total k v - score k v z = w 0 + (total k v - score k v z) by omega, Nat.pow_add]
      ac_rfl
    | true =>
      change (if s 0 then t else u)^(w 0) * tilt t u k v z =
        t^((if s 0 then w 0 else 0) + score k v z) *
        u^(w 0 + total k v - ((if s 0 then w 0 else 0) + score k v z))
      simp only [h, ↓reduceIte, ih]
      rw [show w 0 + total k v - (w 0 + score k v z) = total k v - score k v z by omega,
        Nat.pow_add]
      ac_rfl

private theorem tilt_monotone {t u r j m : Nat} (hut : u ≤ t) (hr : r ≤ j) (hj : j ≤ m) :
    t^r * u^(m-r) ≤ t^j * u^(m-j) := by
  rw [show m-r = (j-r)+(m-j) by omega, Nat.pow_add]
  have hm := Nat.mul_le_mul_left (t^r)
    (Nat.mul_le_mul_right (u^(m-j)) (Nat.pow_le_pow_left hut (j-r)))
  calc
    _ ≤ t^r * (t^(j-r) * u^(m-j)) := hm
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_add, show r+(j-r) = j by omega]

/-- Exponential Markov bound with tilt t/u. Dividing both sides by
(a+b)^k yields the normalized probability inequality. -/
theorem weighted_chernoff (a b t u k r : Nat) (w : Fin k → Nat) (E : Bits k → Prop)
    (hut : u ≤ t) (excess : ∀ s, E s → r ≤ score k w s) :
    weight a b k E * (t^r * u^(total k w - r)) ≤ moment a b t u k w := by
  rw [← integral_tilt]
  apply markov
  intro s he
  rw [tilt_eq]
  exact tilt_monotone hut (excess s he) (score_le_total k w s)

def rowWeight {V : Type u} {k : Nat} (readsBit : V → Fin k → Bool) (v : V) (i : Fin k) :
    Nat := if readsBit v i then 1 else 0

def loads {V : Type u} {k : Nat} (readsBit : V → Fin k → Bool) :
    List V → Fin k → Nat
  | [], _ => 0
  | v :: vs, i => rowWeight readsBit v i + loads readsBit vs i

private theorem score_add (k : Nat) (v w : Fin k → Nat) (s : Bits k) :
    score k (fun i => v i+w i) s = score k v s + score k w s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [score, ih]
    split <;> omega

def required {V : Type u} (r : V → Nat) : List V → Nat
  | [] => 0
  | v :: vs => r v + required r vs

theorem joint_excess {V : Type u} {k : Nat} (readsBit : V → Fin k → Bool)
    (r : V → Nat) (vs : List V) (s : Bits k)
    (h : ∀ v, v ∈ vs → r v ≤ score k (rowWeight readsBit v) s) :
    required r vs ≤ score k (loads readsBit vs) s := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    have hh := h v (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    change r v + required r vs ≤ score k (fun i => rowWeight readsBit v i + loads readsBit vs i) s
    rw [score_add]
    exact Nat.add_le_add hh ht

/-- Joint upper bound for overlapping thresholds, with each bit charged its
actual multiplicity. The list of tested leaves and their thresholds may be
arbitrary. -/
theorem joint_threshold_bound {V : Type u} (a b t u k : Nat) (readsBit : V → Fin k → Bool)
    (r : V → Nat) (vs : List V) (hut : u ≤ t) :
    weight a b k (fun s => ∀ v, v ∈ vs → r v ≤ score k (rowWeight readsBit v) s) *
      (t^(required r vs) * u^(total k (loads readsBit vs) - required r vs)) ≤
        moment a b t u k (loads readsBit vs) :=
  weighted_chernoff _ _ _ _ _ _ _ _ hut (joint_excess readsBit r vs)


theorem total_le_capacity (k cap : Nat) (w : Fin k → Nat) (h : ∀ i, w i ≤ cap) :
    total k w ≤ k * cap := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have ht := ih (fun i => w i.succ) (fun i => h i.succ)
    have hh := h 0
    simp only [total, Nat.succ_mul]
    omega

theorem moment_load_bound (a b t u k cap : Nat) (w : Fin k → Nat)
    (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t) (bound : ∀ i, w i ≤ cap) :
    (moment a b t u k w)^cap ≤
      (a+b)^(k*cap-total k w) * (b*u^cap+a*t^cap)^(total k w) := by
  induction k with
  | zero => simp [moment, total]
  | succ k ih =>
    let v : Fin k → Nat := fun i => w i.succ
    have htail : ∀ i, v i ≤ cap := fun i => bound i.succ
    have ht := ih v htail
    have hh := bitMoment_load a b u t cap (w 0) hab hu hut (bound 0)
    have hsum := total_le_capacity k cap v htail
    have hz : (cap-w 0) + (k*cap-total k v) = (k+1)*cap - (w 0+total k v) := by
      have h0 := bound 0
      rw [Nat.succ_mul]
      omega
    change ((b*u^(w 0) + a*t^(w 0)) * moment a b t u k v)^cap ≤ _
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul hh ht)
    apply Nat.le_of_eq
    change _ = (a+b)^((k+1)*cap-(w 0+total k v)) * (b*u^cap+a*t^cap)^(w 0+total k v)
    rw [← hz, Nat.pow_add, Nat.pow_add]
    ac_rfl

/-- Read-cap Chernoff bound for a family of threshold events. The exponent
uses the total incidence count, so empty columns and nonuniform row sizes
do not weaken the estimate. -/
theorem joint_read_bound {V : Type u} (a b t u k cap : Nat) (p : V → Fin k → Bool)
    (r : V → Nat) (vs : List V) (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t)
    (hcap : ∀ i, loads p vs i ≤ cap) :
    (weight a b k (fun s => ∀ v, v ∈ vs → r v ≤ score k (rowWeight p v) s) *
      (t^(required r vs) * u^(total k (loads p vs) - required r vs)))^cap ≤
      (a+b)^(k*cap-total k (loads p vs)) * (b*u^cap+a*t^cap)^(total k (loads p vs)) :=
  Nat.le_trans (Nat.pow_le_pow_left (joint_threshold_bound a b t u k p r vs hut) cap)
    (moment_load_bound a b t u k cap (loads p vs) hab hu hut hcap)

open Bootstrap.Witness Bootstrap.Backward

private def mass {V : Type u} (f : V → Nat) : List V → Nat
  | [] => 0
  | x :: xs => f x + mass f xs

private theorem mass_add {V : Type u} (f g : V → Nat) (xs : List V) :
    mass (fun x => f x + g x) xs = mass f xs + mass g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass, ih]; omega

private theorem mass_indicator {V : Type u} (P : V → Prop) (xs : List V) :
    (by classical exact mass (fun x => if P x then 1 else 0) xs) = countOn P xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, countOn, ih]

private theorem transpose {V : Type u} {W : Type v} (R : V → W → Prop)
    (xs : List V) (ys : List W) :
    mass (fun x => countOn (R x) ys) xs = mass (fun y => countOn (fun x => R x y) xs) ys := by
  classical
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa [mass, countOn] using ih
  | cons x xs ih =>
    simp only [mass, countOn]
    rw [mass_add, mass_indicator, ih]

private theorem mass_at_least {V : Type u} (xs : List V) (f : V → Nat) (m : Nat)
    (h : ∀ x, x ∈ xs → m ≤ f x) : m * xs.length ≤ mass f xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [mass, List.length_cons, Nat.mul_succ]
    omega

private theorem mass_at_most {V : Type u} (xs : List V) (f : V → Nat) (m : Nat)
    (h : ∀ x, x ∈ xs → f x ≤ m) : mass f xs ≤ m * xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [mass, List.length_cons, Nat.mul_succ]
    omega

/-- Counting incidences by rows and columns. -/
theorem incidence_lower {V : Type u} {W : Type v} (R : V → W → Prop) (xs : List V) (ys : List W)
    (u cap : Nat) (hrow : ∀ x, x ∈ xs → u ≤ countOn (R x) ys)
    (hcol : ∀ y, y ∈ ys → countOn (fun x => R x y) xs ≤ cap) :
    u * xs.length ≤ cap * ys.length := by
  calc
    _ ≤ mass (fun x => countOn (R x) ys) xs := mass_at_least _ _ _ hrow
    _ = _ := transpose R xs ys
    _ ≤ _ := mass_at_most _ _ _ hcol

theorem transfer_count {V : Type u} (v : V) {P Q : V → Prop} {xs ys : List V}
    (hx : xs.Nodup) (h : ∀ z, z ∈ xs → P z → z ∈ ys ∧ Q z) :
    countOn P xs ≤ countOn Q ys := by
  have hw := (hasSupport_iff_countOn (N := fun _ => xs) (P := P) (n := countOn P xs)
    (x := v) hx).mpr (Nat.le_refl _)
  obtain ⟨f, hi, hf⟩ := hw
  exact support_le_countOn (N := fun _ => ys) (P := Q) (x := v)
    ⟨f, hi, fun i => h _ (hf i).1 (hf i).2⟩

private noncomputable def pick {V : Type u} (xs : List V) (P : V → Prop) : List V := by
  classical
  exact xs.filter (fun x => decide (P x))

private theorem mem_pick {V : Type u} {xs : List V} {P : V → Prop} {x : V} :
    x ∈ pick xs P ↔ x ∈ xs ∧ P x := by classical simp [pick]

private theorem pick_length {V : Type u} (xs : List V) (P : V → Prop) :
    (pick xs P).length = countOn P xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hp : P x <;> simp_all [pick, countOn] <;> omega

private theorem pick_nodup {V : Type u} {xs : List V} {P : V → Prop} (h : xs.Nodup) :
    (pick xs P).Nodup := by
  classical
  exact List.Nodup.sublist List.filter_sublist h

/-- The sphere on which depth-two leaves can lie. -/
noncomputable def sphereTwo {d n : Nat} (root : Site d n) : List (Site d n) :=
  pick (sites n d) (fun z => distance root z = 2)

theorem mem_sphereTwo {d n : Nat} {root z : Site d n} :
    z ∈ sphereTwo root ↔ distance root z = 2 := by
  simp only [sphereTwo, mem_pick, mem_sites, true_and]

theorem sphereTwo_nodup {d n : Nat} (root : Site d n) : (sphereTwo root).Nodup :=
  pick_nodup (sites_nodup n d)

/-- At depth two, an outward witness produces at least (g-4)^2/4 distinct
marked leaves on the second sphere. The certificate may depend on the bits. -/
theorem torus_two_generations {d n g : Nat} (hn : 3 ≤ n) (root : Site d n)
    (I : Site d n → Prop) (he : marks neighbours I d 2 g 2 root) :
    ∃ leaves : List (Site d n), leaves.Sublist (sphereTwo root) ∧ leaves.Nodup ∧
      (g-4)*(g-4) ≤ 4*leaves.length ∧
      ∀ z, z ∈ leaves → distance root z = 2 ∧
        outward neighbours I (distance root) d 2 g 4 0 z := by
  let W := outward neighbours I (distance root) d 2 g 4
  let C := pick (neighbours root) (fun y => distance root y = distance root root + 1 ∧ W 1 y)
  let L := pick (sphereTwo root) (fun z => W 0 z)
  have hc (y) (hy : y ∈ C) : y ∈ neighbours root ∧ distance root y = 1 ∧ W 1 y := by
    simpa only [C, mem_pick, distance_self] using hy
  have hl (z) (hz : z ∈ L) : distance root z = 2 ∧ W 0 z :=
    ⟨mem_sphereTwo.mp (mem_pick.mp hz).1, (mem_pick.mp hz).2⟩
  have hcN : C.Nodup := pick_nodup (neighbours_nodup hn root)
  have hroot := torus_outward hn root I 2 (Nat.le_refl _) he
  have hcard : g-4 ≤ C.length := by
    rw [show C.length = _ from pick_length _ _]
    exact hroot
  have hrows (y) (hy : y ∈ C) : g-4 ≤ countOn (fun z => z ∈ neighbours y) L := by
    have hys := hc y hy
    have hw := hys.2.2
    change g-4 ≤ countOn (fun z => distance root z = distance root y+1 ∧ W 0 z) (neighbours y) at hw
    apply Nat.le_trans hw
    apply transfer_count y (neighbours_nodup hn y)
    intro z hz hp
    exact ⟨mem_pick.mpr ⟨mem_sphereTwo.mpr (by have := hys.2.1; have := hp.1; omega), hp.2⟩, hz⟩
  have hcols (z) (hz : z ∈ L) : countOn (fun y => z ∈ neighbours y) C ≤ 4 := by
    have hdist := (hl z hz).1
    have hb := torus_backward hn root z
    apply Nat.le_trans (transfer_count (Q := fun y => distance root y ≠ distance root z+1)
      (ys := neighbours z) z hcN ?_)
    · omega
    · intro y hy hadj
      have hdist' := (hc y hy).2.1
      exact ⟨(mem_neighbours hn z y).mpr (torusAdj_symm ((mem_neighbours hn y z).mp hadj)), by omega⟩
  refine ⟨L, List.filter_sublist, pick_nodup (sphereTwo_nodup root), ?_, hl⟩
  exact Nat.le_trans (Nat.mul_le_mul_left (g-4) hcard)
    (incidence_lower (fun y z => z ∈ neighbours y) C L (g-4) 4 hrows hcols)


/-- Unforced bits in outward neighbours of the leaf z. -/
def liveInput {d n : Nat} (root : Site d n) (F : Site d n → Prop) (z y : Site d n) : Prop :=
  y ∈ neighbours z ∧ distance root y = distance root z + 1 ∧ ¬ F y

noncomputable def gridReads {d n : Nat} (root : Site d n) (F : Site d n → Prop)
    (z : Site d n) (i : Fin (sites n d).length) : Bool := by
  classical
  exact decide (liveInput root F z (sites n d)[i])

noncomputable def leafDemand {d n : Nat} (F : Site d n → Prop) (g : Nat) (z : Site d n) : Nat :=
  d - 2*g - 4 - countOn F (neighbours z)

private theorem list_score {V : Type u} (xs : List V) (p q : V → Bool) :
    score xs.length (fun i => if p xs[i] then 1 else 0) (fun i => q xs[i]) =
      countOn (fun y => p y = true ∧ q y = true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [score, countOn, hp, hq] <;> exact ih

private theorem index_site {d n : Nat} (i : Fin (sites n d).length) :
    siteIndex (sites n d)[i] = i := by
  let j := siteIndex (sites n d)[i]
  have he : (sites n d)[j] = (sites n d)[i] := siteIndex_spec _
  apply Fin.ext
  apply List.getElem?_inj j.isLt (sites_nodup n d)
  rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem i.isLt]
  exact congrArg some he

private theorem grid_score_eq {d n : Nat} (s : Bits (sites n d).length) (root z : Site d n)
    (F : Site d n → Prop) :
    score (sites n d).length (rowWeight (gridReads root F) z) s =
      countOn (fun y => liveInput root F z y ∧ seedsOn (sites n d) s y) (sites n d) := by
  classical
  let p := fun y => decide (liveInput root F z y)
  let q := fun y => s (siteIndex y)
  have h := list_score (sites n d) p q
  have hr : (fun i : Fin (sites n d).length => q (sites n d)[i]) = s := by
    funext i; exact congrArg s (index_site i)
  rw [hr] at h
  apply Eq.trans h
  apply countOn_congr
  intro y _
  simp [p, q, seedsOn_iff_siteIndex]

/-- Dropping forced neighbours in a marked leaf leaves an explicit threshold
on canonical iid site bits. The demand uses the actual forced degree of z. -/
theorem leaf_requires_score {d n g : Nat} (hn : 3 ≤ n) (root z : Site d n)
    (F : Site d n → Prop) (s : Bits (sites n d).length)
    (hz : outward neighbours (fun y => seedsOn (sites n d) s y ∨ F y)
      (distance root) d 2 g 4 0 z) :
    leafDemand F g z ≤ score (sites n d).length (rowWeight (gridReads root F) z) s := by
  classical
  rw [grid_score_eq]
  let A := seedsOn (sites n d) s
  let P := fun y => distance root y = distance root z + 1 ∧ (A y ∨ F y)
  let Q := fun y => distance root y = distance root z + 1 ∧ ¬ F y ∧ A y
  have h0 : d-2*g-4 ≤ countOn P (neighbours z) := hz.2
  have hc := countOn_cover (P := P) (Q := F) (R := Q) (fun y hy => by
    by_cases hf : F y
    · exact Or.inl hf
    · exact Or.inr ⟨hy.1, hf, hy.2.resolve_right hf⟩) (neighbours z)
  have ht := transfer_count (Q := fun y => liveInput root F z y ∧ A y)
    (ys := sites n d) z (neighbours_nodup hn z) (P := Q)
    (fun y hy h => ⟨mem_sites _, ⟨hy, h.1, h.2.1⟩, h.2.2⟩)
  change d-2*g-4-countOn F (neighbours z) ≤ countOn (fun y => liveInput root F z y ∧ A y) _
  omega

private theorem loads_eq_count {V : Type u} {k : Nat} (p : V → Fin k → Bool)
    (xs : List V) (i : Fin k) : loads p xs i = countOn (fun x => p x i = true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x i <;> simp [loads, rowWeight, countOn, h, ih]

/-- A bit just beyond the second sphere supplies at most six distinct
second-sphere leaf thresholds. -/
theorem grid_load_six {d n : Nat} (hn : 3 ≤ n) (root : Site d n) (F : Site d n → Prop)
    (xs : List (Site d n)) (hx : xs.Nodup) (sphere : ∀ x, x ∈ xs → distance root x = 2)
    (i : Fin (sites n d).length) : loads (gridReads root F) xs i ≤ 6 := by
  classical
  let y := (sites n d)[i]
  rw [loads_eq_count]
  have eqCount : countOn (fun x => gridReads root F x i = true) xs =
      countOn (fun x => liveInput root F x y) xs := by
    apply countOn_congr; intro x _; simp [gridReads, y]
  rw [eqCount]
  by_cases h3 : distance root y = 3
  · have hm := transfer_count (P := fun x => liveInput root F x y)
      (Q := fun x => distance root x ≠ distance root y + 1) (ys := neighbours y) y hx
      (fun x hmem h => by
        have hs := sphere x hmem
        exact ⟨(mem_neighbours hn y x).mpr (torusAdj_symm ((mem_neighbours hn x y).mp h.1)),
          by omega⟩)
    have hb := torus_backward hn root y
    omega
  · have hzero : ∀ x, x ∈ xs → (liveInput root F x y ↔ False) := by
      intro x hmem
      have hl := sphere x hmem
      constructor
      · intro he; have := he.2.1; omega
      · intro he; exact he.elim
    rw [countOn_congr xs hzero]
    have hz (zs : List (Site d n)) : countOn (fun _ : Site d n => False) zs = 0 := by
      induction zs with
      | nil => rfl
      | cons z zs ih => simp [countOn, ih]
    rw [hz]
    decide

/-- Direct read-six concentration of fixed second-sphere leaf tests under
the canonical product law of the torus. This remains valid for unequal
forced degrees and nonconstant numbers of inputs per leaf. -/
private theorem fixed_leaf_read_bound {d n g : Nat} (hn : 3 ≤ n) (root : Site d n)
    (F : Site d n → Prop) (xs : List (Site d n)) (cap : ∀ i, loads (gridReads root F) xs i ≤ 6) (a b t u : Nat)
    (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t) :
    let k := (sites n d).length
    let w := loads (gridReads root F) xs
    let r := required (leafDemand F g) xs
    (weight a b k (fun s => ∀ z, z ∈ xs → outward neighbours
      (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z) *
      (t^r * u^(total k w-r)))^6 ≤
        (a+b)^(k*6-total k w) * (b*u^6+a*t^6)^(total k w) := by
  dsimp only
  apply Nat.le_trans _ (joint_read_bound a b t u _ 6 (gridReads root F) (leafDemand F g) xs
    hab hu hut cap)
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_right
  exact weight_mono (fun s hs z hmem => leaf_requires_score hn root z F s (hs z hmem))


theorem torus_fixed_leaf_probability {d n g : Nat} (hn : 3 ≤ n) (root : Site d n)
    (F : Site d n → Prop) (xs : List (Site d n)) (hx : xs.Nodup)
    (sphere : ∀ x, x ∈ xs → distance root x = 2) (a b t u : Nat)
    (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t) :
    let k := (sites n d).length
    let w := loads (gridReads root F) xs
    let r := required (leafDemand F g) xs
    (weight a b k (fun s => ∀ z, z ∈ xs → outward neighbours
      (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z) *
      (t^r * u^(total k w-r)))^6 ≤
        (a+b)^(k*6-total k w) * (b*u^6+a*t^6)^(total k w) :=
  fixed_leaf_read_bound hn root F xs (grid_load_six hn root F xs hx sphere) a b t u hab hu hut

theorem count_true {V : Type u} (xs : List V) :
    countOn (fun _ => True) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countOn, ih] <;> omega

private theorem two_walk {d n : Nat} {root z : Site d n} (hn : 3 ≤ n) (hz : distance root z = 2) :
    z ∈ (neighbours root).flatMap neighbours := by
  have hw : TorusWalk root 2 z := hz ▸ shortest_walk hn root z
  cases hw with
  | step he hw =>
    cases hw with
    | step he' hw =>
      cases hw
      exact List.mem_flatMap.mpr ⟨_, (mem_neighbours hn _ _).mpr he, (mem_neighbours hn _ _).mpr he'⟩

theorem sphereTwo_length {d n : Nat} (hn : 3 ≤ n) (root : Site d n) :
    (sphereTwo root).length ≤ (2*d)*(2*d) := by
  have hc := transfer_count (P := fun _ => True) (Q := fun _ => True)
    (ys := (neighbours root).flatMap neighbours) root (sphereTwo_nodup root)
    (fun z hz _ => ⟨two_walk hn (mem_sphereTwo.mp hz), trivial⟩)
  have lengths (xs : List (Site d n)) : (xs.flatMap neighbours).length = (2*d)*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, neighbours_length, ih, List.length_cons, Nat.mul_succ]
      omega
  simpa only [count_true, lengths, neighbours_length] using hc

private def subfamilies {V : Type u} : List V → List (List V)
  | [] => [[]]
  | x::xs => subfamilies xs ++ (subfamilies xs).map (fun ys => x :: ys)

private theorem mem_subfamilies {V : Type u} (xs ys : List V) :
    ys ∈ subfamilies xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subfamilies]
  | cons x xs ih =>
    simp only [subfamilies, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨zs, hz, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨zs, he.symm, hz⟩
    · rintro (h | ⟨zs, he, hz⟩)
      · exact Or.inl h
      · exact Or.inr ⟨zs, hz, he.symm⟩

private theorem length_subfamilies {V : Type u} (xs : List V) :
    (subfamilies xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [subfamilies, ih, Nat.pow_succ] <;> omega

private theorem union_budget {V : Type u} (a b k upper : Nat) (xs : List V)
    (E : V → Bits k → Prop) (h : ∀ x, x ∈ xs → weight a b k (E x) ≤ upper) :
    weight a b k (fun s => ∃ x, x ∈ xs ∧ E x s) ≤ xs.length*upper := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have he (s : Bits k) : (∃ y, y ∈ x::xs ∧ E y s) ↔ (E x s ∨ ∃ y, y ∈ xs ∧ E y s) := by
      constructor
      · rintro ⟨y, hy, hEy⟩
        rcases List.mem_cons.mp hy with eq | hmem
        · exact Or.inl (eq ▸ hEy)
        · exact Or.inr ⟨y, hmem, hEy⟩
      · rintro (hEx | ⟨y, hmem, hEy⟩)
        · exact ⟨x, by simp, hEx⟩
        · exact ⟨y, by simp [hmem], hEy⟩
    rw [weight_congr he]
    have hh := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hs := weight_union_le a b k (E x) (fun s => ∃ y, y ∈ xs ∧ E y s)
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- A finite, computable-arithmetic criterion for the probability of E₂.
Only lists of at least (g-4)^2/4 leaves enter the scalar moment condition.
The entropy cost of choosing the leaves is at most 2^((2d)^2). -/
theorem torus_two_generation_probability {d n g : Nat} (hn : 3 ≤ n) (root : Site d n)
    (F : Site d n → Prop) (a b t u upper : Nat)
    (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t)
    (numeric : ∀ xs : List (Site d n), xs.Sublist (sphereTwo root) → (g-4)*(g-4) ≤ 4*xs.length →
      let k := (sites n d).length
      let w := loads (gridReads root F) xs
      let r := required (leafDemand F g) xs
      (a+b)^(k*6-total k w) * (b*u^6+a*t^6)^(total k w) <
        ((upper+1) * (t^r * u^(total k w-r)))^6) :
    weight a b (sites n d).length (fun s => marks neighbours
      (fun y => seedsOn (sites n d) s y ∨ F y) d 2 g 2 root) ≤ 2^((2*d)*(2*d))*upper := by
  let k := (sites n d).length
  let Leaf := fun (xs : List (Site d n)) (s : Bits k) => ∀ z, z ∈ xs → outward neighbours
    (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z
  let E := fun xs s => (g-4)*(g-4) ≤ 4*xs.length ∧ Leaf xs s
  let candidates := subfamilies (sphereTwo root)
  have incl : ∀ (s : Bits k), marks neighbours (fun y => seedsOn (sites n d) s y ∨ F y) d 2 g 2 root →
      ∃ xs, xs ∈ candidates ∧ E xs s := by
    intro s hm
    obtain ⟨xs, hs, _, hcard, sites⟩ := torus_two_generations hn root _ hm
    exact ⟨xs, (mem_subfamilies _ _).mpr hs, hcard, fun z hz => (sites z hz).2⟩
  have one (xs : List (Site d n)) (hc : xs ∈ candidates) : weight a b k (E xs) ≤ upper := by
    by_cases hcard : (g-4)*(g-4) ≤ 4*xs.length
    · have hs := (mem_subfamilies _ _).mp hc
      have hleaf := torus_fixed_leaf_probability (g := g) hn root F xs
        (hs.nodup (sphereTwo_nodup root)) (fun z hz => mem_sphereTwo.mp (hs.subset hz)) a b t u hab hu hut
      have hcheck := numeric xs hs hcard
      let w := loads (gridReads root F) xs
      let r := required (leafDemand F g) xs
      let scale := t^r * u^(total k w-r)
      have hbound : weight a b k (Leaf xs) ≤ upper := by
        apply Nat.le_of_not_gt
        intro hg
        have he := Nat.pow_le_pow_left (Nat.mul_le_mul_right scale (show upper+1 ≤ weight a b k (Leaf xs) by omega)) 6
        exact Nat.not_lt_of_ge (Nat.le_trans he hleaf) hcheck
      exact Nat.le_trans (weight_mono (fun _ hy => hy.2)) hbound
    · have hh (s : Bits k) : E xs s ↔ False := ⟨fun he => hcard he.1, False.elim⟩
      simp only [weight_congr hh, weight_empty, Nat.zero_le]
  have hcand := Nat.pow_le_pow_right (by decide : 0 < 2) (sphereTwo_length hn root)
  have hh := union_budget a b k upper candidates E one
  rw [show candidates.length = 2^(sphereTwo root).length from length_subfamilies _] at hh
  exact Nat.le_trans (weight_mono incl) (Nat.le_trans hh (Nat.mul_le_mul_right _ hcand))


private theorem list_total {V : Type u} (xs : List V) (p : V → Bool) :
    total xs.length (fun i => if p xs[i] then 1 else 0) = countOn (fun y => p y = true) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hp : p x <;> simp [total, countOn, hp] <;> exact ih

private theorem complementary_counts {V : Type u} (P : V → Prop) (xs : List V) :
    countOn (fun y => ¬ P y) xs + countOn P xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [countOn, hx] <;> omega

theorem total_add (k : Nat) (v w : Fin k → Nat) :
    total k (fun i => v i + w i) = total k v + total k w := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [total, ih]; omega

private theorem total_zero (k : Nat) : total k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [total, ih]

/-- The number of usable, unforced bits in a leaf, plus its forced degree,
is at most 2d. -/
theorem grid_leaf_inputs {d n : Nat} (root z : Site d n) (F : Site d n → Prop) :
    total (sites n d).length (rowWeight (gridReads root F) z) + countOn F (neighbours z) ≤ 2*d := by
  classical
  let p := fun y => decide (liveInput root F z y)
  have eqm : total (sites n d).length (rowWeight (gridReads root F) z) =
      countOn (fun y => liveInput root F z y) (sites n d) := by
    apply Eq.trans (list_total (sites n d) p)
    apply countOn_congr
    intro y _
    simp [p]
  rw [eqm]
  have le := transfer_count (P := fun y => liveInput root F z y)
    (Q := fun y => ¬ F y) (ys := neighbours z) z (sites_nodup n d)
    (fun _ _ h => ⟨h.1, h.2.2⟩)
  calc
    _ ≤ countOn (fun y => ¬ F y) (neighbours z) + countOn F (neighbours z) :=
      Nat.add_le_add_right le _
    _ = _ := (complementary_counts F _).trans (neighbours_length z)

/-- Rational form of the paper's mean deficit after the h=2, b=4 losses.
The integer `gap` is measured in units of 1/(a+b). -/
theorem leaf_excess {d n g : Nat} (root z : Site d n) (F : Site d n → Prop)
    (a b H gap : Nat) (hF : countOn F (neighbours z) ≤ H)
    (hd : a*(2*d) + b*H + (a+b)*(2*g+4) + gap ≤ (a+b)*d) :
    a * total (sites n d).length (rowWeight (gridReads root F) z) + gap ≤ (a+b)*(leafDemand F g z) := by
  let f := countOn F (neighbours z)
  let m := total (sites n d).length (rowWeight (gridReads root F) z)
  let r := leafDemand F g z
  have hc : m+f ≤ 2*d := grid_leaf_inputs root z F
  have hr : d ≤ r+(2*g+4)+f := by dsimp [r, f, leafDemand]; omega
  have l1 := Nat.mul_le_mul_left a hc
  have l2 : b*f ≤ b*H := Nat.mul_le_mul_left b hF
  have l3 := Nat.mul_le_mul_left (a+b) hr
  simp only [Nat.mul_add, Nat.add_mul] at l1 l3 hd
  change a*m + gap ≤ (a+b)*r
  rw [Nat.add_mul]
  omega

theorem collective_leaf_excess {d n g : Nat} (root : Site d n) (F : Site d n → Prop)
    (xs : List (Site d n)) (a b H gap : Nat) (hF : ∀ z, z ∈ xs → countOn F (neighbours z) ≤ H)
    (hd : a*(2*d) + b*H + (a+b)*(2*g+4) + gap ≤ (a+b)*d) :
    a * total (sites n d).length (loads (gridReads root F) xs) + gap * xs.length ≤
      (a+b)*required (leafDemand F g) xs := by
  induction xs with
  | nil => simp [loads, required, total_zero]
  | cons z xs ih =>
    have hh := leaf_excess root z F a b H gap (hF z (by simp)) hd
    have ht := ih (fun y hy => hF y (by simp [hy]))
    let p := gridReads root F
    change a * total _ (fun i => rowWeight p z i + loads p xs i) + gap*(xs.length+1) ≤
      (a+b)*(leafDemand F g z + required (leafDemand F g) xs)
    rw [total_add, Nat.mul_add, Nat.mul_succ, Nat.mul_add]
    dsimp only [p]
    omega

theorem total_leaf_inputs {d n : Nat} (root : Site d n) (F : Site d n → Prop)
    (xs : List (Site d n)) :
    total (sites n d).length (loads (gridReads root F) xs) ≤ (2*d)*xs.length := by
  induction xs with
  | nil => simp [loads, total_zero]
  | cons z xs ih =>
    have hh := grid_leaf_inputs root z F
    change total _ (fun i => rowWeight (gridReads root F) z i + loads (gridReads root F) xs i) ≤
      (2*d)*(xs.length+1)
    rw [total_add, Nat.mul_succ]
    omega


/-- A single scalar moment certificate converts the Chernoff inequality
to geometric suppression in the excess B*r - A*L. -/
theorem slope_cancel {W Z T U M K L r A B c : Nat}
    (hU : 0 < U) (hUT : U ≤ T) (hAB : A ≤ B) (hLK : L ≤ K) (hrL : r ≤ L)
    (hc : A*L+c ≤ B*r)
    (main : W*T^r*U^(L-r) ≤ Z^(K-L)*M^L)
    (certificate : M^B ≤ Z^B*T^A*U^(B-A)) :
    W^B*T^c ≤ Z^(K*B)*U^c := by
  let j := B*r - A*L
  have hj : c ≤ j := by dsimp [j]; omega
  have heA : j+A*L = r*B := by dsimp [j]; rw [Nat.mul_comm r B]; omega
  have heU : j + (L-r)*B = (B-A)*L := by
    have h1 : (B-A)*L + A*L = B*L := by rw [← Nat.add_mul, Nat.sub_add_cancel hAB]
    have h2 : (L-r)*B+r*B = B*L := by rw [← Nat.add_mul, Nat.sub_add_cancel hrL, Nat.mul_comm]
    omega
  have heZ : (K-L)*B+B*L=K*B := by rw [Nat.mul_comm B L, ← Nat.add_mul, Nat.sub_add_cancel hLK]
  let common := T^(A*L) * U^((L-r)*B)
  have hmain : (W^B*T^j)*common ≤ (Z^(K*B)*U^j)*common := by
    calc
      _ = (W*T^r*U^(L-r))^B := by
        dsimp [common]
        simp only [Nat.mul_pow, ← Nat.pow_mul]
        rw [← heA, Nat.pow_add]; ac_rfl
      _ ≤ (Z^(K-L)*M^L)^B := Nat.pow_le_pow_left main B
      _ = Z^((K-L)*B)*(M^B)^L := by
        simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm L B]
      _ ≤ Z^((K-L)*B)*(Z^B*T^A*U^(B-A))^L :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left certificate L)
      _ = _ := by
        dsimp [common]
        simp only [Nat.mul_pow, ← Nat.pow_mul]
        rw [← heU, ← heZ, Nat.pow_add, Nat.pow_add]
        ac_rfl
  have hT : 0 < T := Nat.lt_of_lt_of_le hU hUT
  have hbig := Nat.le_of_mul_le_mul_right hmain
    (Nat.mul_pos (Nat.pow_pos hT) (Nat.pow_pos hU))
  apply Nat.le_of_mul_le_mul_right (c := U^(j-c)) _ (Nat.pow_pos hU)
  calc
    W^B*T^c*U^(j-c) ≤ W^B*T^c*T^(j-c) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hUT _)
    _ = W^B*T^j := by rw [Nat.mul_assoc, ← Nat.pow_add, show c+(j-c)=j by omega]
    _ ≤ Z^(K*B)*U^j := hbig
    _ = Z^(K*B)*U^c*U^(j-c) := by rw [Nat.mul_assoc, ← Nat.pow_add, show c+(j-c)=j by omega]

/-- Geometric form of the fixed-family probability bound. The slope
certificate compares one read-six moment with one rational tilted slope.
Its size is independent of the number of sites and leaves. -/
private theorem leaf_geometric_of_read_cap {d n g : Nat} (hn : 3 ≤ n) (root : Site d n) (F : Site d n → Prop)
    (xs : List (Site d n)) (cap : ∀ i, loads (gridReads root F) xs i ≤ 6)
    (a b t u A B c : Nat) (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t)
    (hB : 0 < B) (hAB : A ≤ B)
    (tilted : (b*u^6+a*t^6)^B ≤ (a+b)^B*(t^6)^A*(u^6)^(B-A))
    (gap : A * total (sites n d).length (loads (gridReads root F) xs) + c ≤
      B * required (leafDemand F g) xs) :
    let k := (sites n d).length
    let W := weight a b k (fun s => ∀ z, z ∈ xs → outward neighbours
      (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z)
    (W^6)^B*(t^6)^c ≤ (a+b)^((k*6)*B)*(u^6)^c := by
  let k := (sites n d).length
  let r := required (leafDemand F g) xs
  let w := loads (gridReads root F) xs
  let L := total k w
  let E := fun (s : Bits k) => ∀ z, z ∈ xs → outward neighbours
    (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z
  let W := weight a b k E
  change (W^6)^B*(t^6)^c ≤ (a+b)^((k*6)*B)*(u^6)^c
  by_cases hrl : r ≤ L
  · have main := fixed_leaf_read_bound (g := g) hn root F xs cap a b t u hab hu hut
    change (W * (t^r * u^(L-r)))^6 ≤ _ at main
    apply slope_cancel (A := A) (M := b*u^6+a*t^6) (r := r) (L := L)
      (Nat.pow_pos hu) (Nat.pow_le_pow_left hut _) hAB (total_le_capacity k 6 w cap) hrl gap _ tilted
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm r 6, Nat.mul_comm (L-r) 6,
      Nat.mul_assoc] using main
  · have hempty (s : Bits k) : E s ↔ False := by
      constructor
      · intro he
        have hsum := joint_excess (gridReads root F) (leafDemand F g) xs s
          (fun z hz => leaf_requires_score hn root z F s (he z hz))
        exact hrl (Nat.le_trans hsum (score_le_total k w s))
      · exact False.elim
    have hW : W = 0 := (weight_congr hempty).trans (weight_empty _ _ _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
    simp [hW, Nat.pow_succ]


theorem torus_leaf_geometric {d n g : Nat} (hn : 3 ≤ n) (root : Site d n) (F : Site d n → Prop)
    (xs : List (Site d n)) (hx : xs.Nodup) (sphere : ∀ x, x ∈ xs → distance root x = 2)
    (a b t u A B c : Nat) (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t)
    (hB : 0 < B) (hAB : A ≤ B)
    (tilted : (b*u^6+a*t^6)^B ≤ (a+b)^B*(t^6)^A*(u^6)^(B-A))
    (gap : A * total (sites n d).length (loads (gridReads root F) xs) + c ≤
      B * required (leafDemand F g) xs) :
    let k := (sites n d).length
    let W := weight a b k (fun s => ∀ z, z ∈ xs → outward neighbours
      (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z)
    (W^6)^B*(t^6)^c ≤ (a+b)^((k*6)*B)*(u^6)^c :=
  leaf_geometric_of_read_cap hn root F xs (grid_load_six hn root F xs hx sphere)
    a b t u A B c hab hu hut hB hAB tilted gap

/-- Changing slope from a/Z to A/B costs (Z*A-a*B) per input. -/
private theorem slope_gap {a Z A B L r d ell gap c : Nat} (hZ : 0 < Z) (hA : a*B ≤ Z*A)
    (hm : a*L + gap*ell ≤ Z*r) (hL : L ≤ (2*d)*ell)
    (hc : (Z*A-a*B)*(2*d) + Z*c ≤ B*gap) : A*L + c*ell ≤ B*r := by
  let D := Z*A-a*B
  have hp : Z*A = a*B+D := by dsimp [D]; omega
  apply Nat.le_of_mul_le_mul_left (c := Z) _ hZ
  calc
    Z*(A*L+c*ell) = (Z*A)*L+(Z*c)*ell := by simp only [Nat.mul_add, Nat.mul_assoc]
    _ = (a*B)*L+D*L+(Z*c)*ell := by rw [hp, Nat.add_mul]
    _ ≤ (a*B)*L+D*((2*d)*ell)+(Z*c)*ell :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left D hL) _) _
    _ = (a*B)*L+(D*(2*d)+Z*c)*ell := by simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    _ ≤ (a*B)*L+(B*gap)*ell := Nat.add_le_add_left (Nat.mul_le_mul_right ell hc) _
    _ = B*(a*L+gap*ell) := by rw [Nat.mul_add]; ac_rfl
    _ ≤ B*(Z*r) := Nat.mul_le_mul_left B hm
    _ = Z*(B*r) := by ac_rfl

private theorem finite_envelope {V : Type u} (xs : List V) (w : V → Nat) (P : Nat → Prop)
    (h0 : P 0) (h : ∀ x, x ∈ xs → P (w x)) :
    ∃ m, P m ∧ ∀ x, x ∈ xs → w x ≤ m := by
  induction xs with
  | nil => exact ⟨0, h0, by simp⟩
  | cons x xs ih =>
    obtain ⟨m, hP, hM⟩ := ih (fun y hy => h y (by simp [hy]))
    by_cases he : w x ≤ m
    · refine ⟨m, hP, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq | hmem
      · exact eq ▸ he
      · exact hM y hmem
    · refine ⟨w x, h x (by simp), ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq | hmem
      · exact eq ▸ Nat.le_refl _
      · exact Nat.le_trans (hM y hmem) (by omega)

/-- Geometric bound for E₂. For normalized probabilities the right-hand
side gives a factor 2^((2d)^2), while the suppression is (u/t)^(C/B).
The forced-degree assumption is only required outside the forced set. -/
theorem torus_two_generation_geometric {d n g : Nat} (hn : 3 ≤ n) (root : Site d n)
    (F : Site d n → Prop) (a b t u A B H gap c C : Nat)
    (hab : 0 < a+b) (hu : 0 < u) (hut : u ≤ t) (hB : 0 < B) (hAB : A ≤ B)
    (hA : a*B ≤ (a+b)*A) (hF : ∀ z, ¬ F z → countOn F (neighbours z) ≤ H)
    (hd : a*(2*d)+b*H+(a+b)*(2*g+4)+gap ≤ (a+b)*d)
    (hm : ((a+b)*A-a*B)*(2*d)+(a+b)*c ≤ B*gap)
    (hC : 4*C ≤ c*((g-4)*(g-4)))
    (tilted : (b*u^6+a*t^6)^B ≤ (a+b)^B*(t^6)^A*(u^6)^(B-A)) :
    let k := (sites n d).length
    let W := weight a b k (fun s => marks neighbours (fun y => seedsOn (sites n d) s y ∨ F y) d 2 g 2 root)
    (W^6)^B*(t^6)^C ≤ ((2^((2*d)*(2*d)))^6)^B * ((a+b)^((k*6)*B)*(u^6)^C) := by
  classical
  let k := (sites n d).length
  let Leaf := fun (xs : List (Site d n)) (s : Bits k) => ∀ z, z ∈ xs → outward neighbours
    (fun y => seedsOn (sites n d) s y ∨ F y) (distance root) d 2 g 4 0 z
  let E := fun xs s => (g-4)*(g-4) ≤ 4*xs.length ∧ Leaf xs s
  let candidates := subfamilies (sphereTwo root)
  let P := fun W : Nat => (W^6)^B*(t^6)^C ≤ (a+b)^((k*6)*B)*(u^6)^C
  have P0 : P 0 := by
    obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
    simp [P, he, Nat.pow_succ]
  have incl : ∀ (s : Bits k), marks neighbours (fun y => seedsOn (sites n d) s y ∨ F y) d 2 g 2 root →
      ∃ xs, xs ∈ candidates ∧ E xs s := by
    intro s he
    obtain ⟨xs, hsub, _, hsize, hbits⟩ := torus_two_generations hn root _ he
    exact ⟨xs, (mem_subfamilies _ _).mpr hsub, hsize, fun z hz => (hbits z hz).2⟩
  have fixed (xs : List (Site d n)) (hmem : xs ∈ candidates) : P (weight a b k (E xs)) := by
    by_cases good : (g-4)*(g-4) ≤ 4*xs.length ∧ ∀ z, z ∈ xs → ¬ F z
    · have hs := (mem_subfamilies _ _).mp hmem
      have hmean := collective_leaf_excess root F xs a b H gap (fun z hz => hF z (good.2 z hz)) hd
      have hc := slope_gap hab hA hmean (total_leaf_inputs root F xs) hm
      have hl : C ≤ c*xs.length := by
        apply Nat.le_of_mul_le_mul_left (c := 4) _ (by decide)
        calc
          _ ≤ _ := hC
          _ ≤ c*(4*xs.length) := Nat.mul_le_mul_left c good.1
          _ = _ := by ac_rfl
      have hleaf := torus_leaf_geometric (g := g) hn root F xs (hs.nodup (sphereTwo_nodup root))
        (fun z hz => mem_sphereTwo.mp (hs.subset hz)) a b t u A B C hab hu hut hB hAB tilted
        (Nat.le_trans (Nat.add_le_add_left hl _) hc)
      have he : weight a b k (E xs) ≤ weight a b k (Leaf xs) := weight_mono (fun _ hh => hh.2)
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left he 6) B)) hleaf
    · have hem (s : Bits k) : E xs s ↔ False := by
        constructor
        · intro he
          exact good ⟨he.1, fun z hz hf => (he.2 z hz).1 (Or.inr hf)⟩
        · exact False.elim
      have he0 := (weight_congr (a := a) (b := b) hem).trans (weight_empty _ _ _)
      rw [he0]
      exact P0
  obtain ⟨m, hP, hall⟩ := finite_envelope candidates (fun xs => weight a b k (E xs)) P P0 fixed
  have union := union_budget a b k m candidates E hall
  rw [show candidates.length = 2^(sphereTwo root).length from length_subfamilies _] at union
  let entropy := 2^((2*d)*(2*d))
  let W := weight a b k (fun s => marks neighbours (fun y => seedsOn (sites n d) s y ∨ F y) d 2 g 2 root)
  have hW : W ≤ entropy*m := Nat.le_trans (weight_mono incl) (Nat.le_trans union
    (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 2) (sphereTwo_length hn root))))
  change (W^6)^B*(t^6)^C ≤ (entropy^6)^B * ((a+b)^((k*6)*B)*(u^6)^C)
  calc
    _ ≤ ((entropy*m)^6)^B*(t^6)^C := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hW 6) B)
    _ = (entropy^6)^B*((m^6)^B*(t^6)^C) := by simp only [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hP

/-- In the linear-deficit regime a fixed rational tilt works for every d,n
and forced set. With d ≤ K*s, the entropy exponent is quadratic in s and
the suppression exponent is cubic in s. -/
theorem rational_cubic_geometric (a b K : Nat) (hb : 0 < b) :
    ∃ u B : Nat, 0 < u ∧ 0 < B ∧ ∀ d n g H s : Nat, 3 ≤ n → d ≤ K*s → 2*s ≤ g-4 →
    a*(2*d)+b*H+(a+b)*(2*g+4)+s ≤ (a+b)*d →
    ∀ (root : Site d n) (F : Site d n → Prop), (∀ z, ¬ F z → countOn F (neighbours z) ≤ H) →
    let k := (sites n d).length
    let W := weight a b k (fun bits => marks neighbours (fun y => seedsOn (sites n d) bits y ∨ F y) d 2 g 2 root)
    (W^6)^B*((u+1)^6)^(s^3) ≤ ((2^((2*d)*(2*d)))^6)^B*((a+b)^((k*6)*B)*(u^6)^(s^3)) := by
  let Z := a+b
  let J := 2*K+1
  let B := Z*J
  let A := a*J+1
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hJ : 0 < J := by dsimp [J]; omega
  have hB : 0 < B := Nat.mul_pos hZ hJ
  have hAB : A ≤ B := by
    have hh := Nat.mul_pos hb hJ
    dsimp [B, A, Z]
    rw [Nat.add_mul]
    omega
  have hAZ : (a+b)*A = a*B+Z := by
    change Z*(a*J+1)=a*(Z*J)+Z
    rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  have hA : a*B < (a+b)*A := by rw [hAZ]; omega
  obtain ⟨u, hu, cert⟩ := Bootstrap.Tilt.exists_improving_tilt a b 6 B A (by decide) hAB hA
  refine ⟨u, B, hu, hB, ?_⟩
  intro d n g H s hn hd hg hbudget root F hF
  have hm : ((a+b)*A-a*B)*(2*d)+(a+b)*s ≤ B*s := by
    rw [hAZ, Nat.add_sub_cancel_left]
    change Z*(2*d)+Z*s ≤ (Z*J)*s
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    change 2*d+s ≤ (2*K+1)*s
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hc : 4*(s^3) ≤ s*((g-4)*(g-4)) := by
    calc
      _ = s*((2*s)*(2*s)) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hg hg)
  apply torus_two_generation_geometric (g := g) hn root F a b (u+1) u A B H s s (s^3)
    hZ hu (by omega) hB hAB (Nat.le_of_lt hA) hF hbudget hm hc
  exact Nat.le_of_lt (by simpa only [← Nat.pow_mul] using cert)


/-- Exponentially small probability of E₂, on the cubic scale. -/
theorem rational_cubic (a b K : Nat) (hb : 0 < b) :
    ∃ c s₀ : Nat, 0 < c ∧ ∀ d n g H s : Nat, s₀ ≤ s → 3 ≤ n → d ≤ K*s → 2*s ≤ g-4 →
    a*(2*d)+b*H+(a+b)*(2*g+4)+s ≤ (a+b)*d →
    ∀ (root : Site d n) (F : Site d n → Prop), (∀ z, ¬ F z → countOn F (neighbours z) ≤ H) →
    let k := (sites n d).length
    2^(s^3/c)*weight a b k (fun bits => marks neighbours
      (fun y => seedsOn (sites n d) bits y ∨ F y) d 2 g 2 root) ≤ (a+b)^k := by
  obtain ⟨u, B, hu, hB, tilt⟩ := rational_cubic_geometric a b K hb
  obtain ⟨c, s₀, hc, absorb⟩ := Bootstrap.Absorb.absorb_cubic u B K hu hB
  refine ⟨c, s₀, hc, ?_⟩
  intro d n g H s hs hn hd hg hbudget root F hF
  apply absorb s d _ (a+b) _ hs hd
  simpa only [← Nat.pow_mul, Nat.mul_assoc] using tilt d n g H s hn hd hg hbudget root F hF

private theorem empty_forced_eq {V : Type u} (A : V → Prop) :
    (fun y => A y ∨ (fun _ : V => False) y) = A := by funext y; simp

private theorem zero_count {V : Type u} (xs : List V) : countOn (fun _ => False) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [countOn, ih]

/-- For a single leaf the same tilted slope already yields a linear
suppression exponent, without enumerating possible witnesses. -/
private theorem empty_leaf_geometric {d n g : Nat} (hn : 3 ≤ n) (z : Site d n)
    (a b t u A B gap c : Nat) (hab : 0<a+b) (hu : 0<u) (hut : u≤t)
    (hB : 0<B) (hAB : A≤B) (hA : a*B≤(a+b)*A)
    (hmean : a*(2*d)+(a+b)*(2*g+4)+gap ≤ (a+b)*d)
    (hm : ((a+b)*A-a*B)*(2*d)+(a+b)*c ≤ B*gap)
    (htilt : (b*u^6+a*t^6)^B ≤ (a+b)^B*(t^6)^A*(u^6)^(B-A)) :
    let k := (sites n d).length
    let W := weight a b k (fun bits => marks neighbours (seedsOn (sites n d) bits) d 2 g 0 z)
    (W^6)^B*(t^6)^c ≤ (a+b)^((k*6)*B)*(u^6)^c := by
  let F := fun _ : Site d n => False
  let k := (sites n d).length
  let p := gridReads z F
  let R := required (leafDemand F g) [z]
  let L := total k (loads p [z])
  have cap : ∀ i, loads p [z] i ≤ 6 := by
    intro i
    simp only [loads, rowWeight, Nat.add_zero]
    split <;> decide
  have hnum := collective_leaf_excess (g := g) z F [z] a b 0 gap
    (fun y _ => by simp [F, zero_count]) (by simpa using hmean)
  have hgap := slope_gap hab hA hnum (total_leaf_inputs z F [z]) hm
  have hleaf := leaf_geometric_of_read_cap (g := g) hn z F [z] cap a b t u A B c hab hu hut hB hAB
    htilt (by simpa using hgap)
  let E := fun (bits : Bits k) => marks neighbours (seedsOn (sites n d) bits) d 2 g 0 z
  let GE := fun bits : Bits k => ∀ x, x ∈ [z] → outward neighbours
    (fun y => seedsOn (sites n d) bits y ∨ F y) (distance z) d 2 g 4 0 x
  have forward : ∀ bits, E bits → GE bits := by
    intro bits he x hx
    have hx' : x = z := by simpa using hx
    subst x
    dsimp [F]
    rw [empty_forced_eq]
    exact torus_outward (h := 2) hn z _ 0 (by decide) he
  have he := weight_mono (a := a) (b := b) forward
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left he 6) B)) hleaf

private theorem positive_count_exists {V : Type u} (P : V → Prop) (xs : List V)
    (h : 0 < countOn P xs) : ∃ y, y ∈ xs ∧ P y := by
  induction xs with
  | nil => simp [countOn] at h
  | cons y ys ih =>
    by_cases hp : P y
    · exact ⟨y, by simp, hp⟩
    · obtain ⟨z, hz, he⟩ := ih (by simpa [countOn, hp] using h)
      exact ⟨z, by simp [hz], he⟩

/-- Only a first mark at the root or one of its neighbours can contribute
to B(∅) outside the initial seeds when h=2. -/
private theorem barrier_requires_near_mark {V : Type u} (N : V → List V) (A : V → Prop)
    (d g : Nat) (z : V) (h : barrier N A d 2 g 2 z ∧ ¬ A z) :
    ∃ y, y ∈ z :: N z ∧ marks N A d 2 g 0 y := by
  rcases h with ⟨(hA | h0) | h1, hn⟩
  · exact (hn hA).elim
  · exact ⟨z, by simp, h0⟩
  · change g < countOn (marks N A d 2 g 0) (N z) at h1
    obtain ⟨y, hy, hm⟩ := positive_count_exists _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h1)
    exact ⟨y, by simp [hy], hm⟩

/-- Uniform empty-background estimate before absorbing the factor 2d+1. -/
theorem rational_barrier_geometric (a b K : Nat) (hb : 0<b) :
    ∃ u B : Nat, 0 < u ∧ 0 < B ∧ ∀ d n g s : Nat, 3 ≤ n → d ≤ K*s →
    a*(2*d)+(a+b)*(2*g+4)+s ≤ (a+b)*d → ∀ z : Site d n,
    let k := (sites n d).length
    let W := weight a b k (fun bits => barrier neighbours (seedsOn (sites n d) bits) d 2 g 2 z ∧
      ¬ seedsOn (sites n d) bits z)
    (W^6)^B*((u+1)^6)^s ≤ ((2*d+1)^6)^B*((a+b)^((k*6)*B)*(u^6)^s) := by
  let Z := a+b
  let J := 2*K+1
  let A := a*J+1
  let B := Z*J
  have hZ : 0 < Z := by dsimp [Z]; omega
  have hJ : 0 < J := by dsimp [J]; omega
  have hB : 0 < B := Nat.mul_pos hZ hJ
  have hAB : A ≤ B := by
    have hh := Nat.mul_pos hb hJ
    dsimp [B,A,Z]; rw [Nat.add_mul]; omega
  have hAZ : (a+b)*A=a*B+Z := by change Z*(a*J+1)=a*(Z*J)+Z; rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  have hA : a*B < (a+b)*A := by rw [hAZ]; omega
  obtain ⟨u, hu, cert⟩ := Bootstrap.Tilt.exists_improving_tilt a b 6 B A (by decide) hAB hA
  refine ⟨u,B,hu,hB,?_⟩
  intro d n g s hn hd hmean z
  have hm : ((a+b)*A-a*B)*(2*d)+(a+b)*s ≤ B*s := by
    rw [hAZ, Nat.add_sub_cancel_left]
    change Z*(2*d)+Z*s ≤ (Z*J)*s
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    change 2*d+s ≤ (2*K+1)*s
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  let k := (sites n d).length
  let E := fun y (bits : Bits k) => marks neighbours (seedsOn (sites n d) bits) d 2 g 0 y
  let P := fun w : Nat => (w^6)^B*((u+1)^6)^s ≤ (a+b)^((k*6)*B)*(u^6)^s
  have h0 : P 0 := by
    obtain ⟨j, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hB)
    simp [P, he, Nat.pow_succ]
  have each (y : Site d n) (_ : y ∈ z::neighbours z) : P (weight a b k (E y)) := by
    apply empty_leaf_geometric hn y a b (u+1) u A B s s hZ hu (by omega) hB hAB
      (Nat.le_of_lt hA) hmean hm
    exact Nat.le_of_lt (by simpa only [← Nat.pow_mul] using cert)
  obtain ⟨m,hP,hall⟩ := finite_envelope (z::neighbours z) (fun y => weight a b k (E y)) P h0 each
  have incl (bits : Bits k) := barrier_requires_near_mark neighbours (seedsOn (sites n d) bits) d g z
  have H := Nat.le_trans (weight_mono (a := a) (b := b) incl) (union_budget a b k m _ E hall)
  simp only [List.length_cons, neighbours_length] at H
  let W := weight a b k (fun bits => barrier neighbours (seedsOn (sites n d) bits) d 2 g 2 z ∧ ¬seedsOn (sites n d) bits z)
  change (W^6)^B*((u+1)^6)^s ≤ _
  calc
    _ ≤ (((2*d+1)*m)^6)^B*((u+1)^6)^s := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left H 6) B)
    _ = ((2*d+1)^6)^B*((m^6)^B*((u+1)^6)^s) := by simp only [Nat.mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hP


theorem rational_barrier (a b K : Nat) (hb : 0 < b) :
    ∃ c s₀ : Nat, 0 < c ∧ ∀ d n g s : Nat, s₀ ≤ s → 3 ≤ n → d ≤ K*s →
    a*(2*d)+(a+b)*(2*g+4)+s ≤ (a+b)*d → ∀ z : Site d n,
    let k := (sites n d).length
    2^(s/c)*weight a b k (fun bits => barrier neighbours (seedsOn (sites n d) bits) d 2 g 2 z ∧
      ¬ seedsOn (sites n d) bits z) ≤ (a+b)^k := by
  obtain ⟨u,B,hu,hB,tilt⟩ := rational_barrier_geometric a b K hb
  obtain ⟨c,s₀,hc,absorb⟩ := Bootstrap.Absorb.absorb_linear u B K hu hB
  refine ⟨c,s₀,hc,?_⟩
  intro d n g s hs hn hd hmean z
  apply absorb s d _ (a+b) _ hs hd
  simpa only [← Nat.pow_mul, Nat.mul_assoc] using tilt d n g s hn hd hmean z

private theorem shrink_exponent {X K Y c : Nat} (hK : 0<K) (hc : 0<c) (h : X ≤ K*Y) :
    X/(K*c) ≤ Y/c := by
  apply (Nat.le_div_iff_mul_le hc).mpr
  apply Nat.le_of_mul_le_mul_left (c := K) _ hK
  calc
    _ = (K*c)*(X/(K*c)) := by ac_rfl
    _ ≤ X := Nat.mul_div_le _ _
    _ ≤ _ := h

/-- Both conclusions of the linear-deficit lemma for rational p=a/(a+b)
and rational positive ε=e/f. The weight denominator is (a+b)^(n^d).
The constants and the dimension threshold are uniform in side, site and
deterministic forced set. -/
theorem linear_deficit (a b e f : Nat) (hb : 0 < b) (he : 0 < e) (hf : 0 < f) :
    ∃ c₃ c₁ d₀ : Nat, 0<c₃ ∧ 0<c₁ ∧ ∀ d n H : Nat, d₀ ≤ d → 3 ≤ n →
    f*(a*(2*d)+b*H)+e*((a+b)*d) ≤ f*((a+b)*d) →
    ∀ (root : Site d n) (F : Site d n → Prop), (∀ z, ¬F z → countOn F (neighbours z) ≤ H) →
      let g := (e*d)/(8*f)
      let N := (sites n d).length
      (2^(d^3/c₃)*weight a b N (fun bits => marks neighbours
        (fun y => seedsOn (sites n d) bits y ∨ F y) d 2 g 2 root) ≤ (a+b)^N) ∧
      (2^(d/c₁)*weight a b N (fun bits => barrier neighbours (seedsOn (sites n d) bits) d 2 g 2 root ∧
        ¬ seedsOn (sites n d) bits root) ≤ (a+b)^N) := by
  let T := 32*f
  let K := 2*T
  have hT : 0<T := Nat.mul_pos (by decide) hf
  have hK : 0<K := Nat.mul_pos (by decide) hT
  have hZ : 0<a+b := by omega
  obtain ⟨c,s3,hc,cubic⟩ := rational_cubic a b K hb
  obtain ⟨c',s1,hc',linear⟩ := rational_barrier a b K hb
  let cutoff := max s3 (max s1 2)
  refine ⟨K^3*c,K*c',T*cutoff,Nat.mul_pos (Nat.pow_pos hK) hc,Nat.mul_pos hK hc',?_⟩
  intro d n H hd hn hdef root F hF
  let s := (e*d)/T
  let g := (e*d)/(8*f)
  have hdprod : d ≤ e*d := by simpa using Nat.mul_le_mul_right d (show 1≤e by omega)
  have hsMin : cutoff ≤ s := (Nat.le_div_iff_mul_le hT).mpr (by simpa [Nat.mul_comm cutoff T] using Nat.le_trans hd hdprod)
  have hs3 : s3 ≤ s := Nat.le_trans (Nat.le_max_left _ _) hsMin
  have hs1 : s1 ≤ s := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hsMin
  have hs2 : 2 ≤ s := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hsMin
  have hds : d ≤ K*s := by
    have hlt : e*d < T*(s+1) := by
      rw [Nat.mul_comm T (s+1)]; apply (Nat.div_lt_iff_lt_mul hT).mp; exact Nat.lt_succ_self s
    have hle : s+1 ≤ 2*s := by omega
    calc
      _ ≤ e*d := hdprod
      _ ≤ T*(s+1) := Nat.le_of_lt hlt
      _ ≤ T*(2*s) := Nat.mul_le_mul_left _ hle
      _ = K*s := by dsimp [K]; ac_rfl
  have hg4 : 4*s ≤ g := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<8) hf)).mpr
    calc
      _ = T*s := by dsimp [T]; grind
      _ ≤ e*d := Nat.mul_div_le _ _
  have hg : 2*s ≤ g-4 := by omega
  have hinside : 2*g+4+s ≤ 8*g := by omega
  have hsize : (8*f)*g ≤ e*d := Nat.mul_div_le _ _
  have hcost : f*((a+b)*(2*g+4)+s) ≤ e*((a+b)*d) := by
    have hh : s ≤ (a+b)*s := by simpa using Nat.mul_le_mul_right s (show 1≤a+b by omega)
    calc
      _ ≤ f*((a+b)*(2*g+4)+(a+b)*s) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hh _)
      _ = (a+b)*(f*(2*g+4+s)) := by rw [← Nat.mul_add]; ac_rfl
      _ ≤ (a+b)*(f*(8*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hinside)
      _ = (a+b)*((8*f)*g) := by ac_rfl
      _ ≤ (a+b)*(e*d) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ac_rfl
  have hbudget : a*(2*d)+b*H+(a+b)*(2*g+4)+s ≤ (a+b)*d := by
    apply Nat.le_of_mul_le_mul_left (c := f) _ hf
    have hh := Nat.le_trans (Nat.add_le_add_left hcost (f*(a*(2*d)+b*H))) hdef
    simpa only [Nat.mul_add, Nat.add_assoc] using hh
  have hbase : a*(2*d)+(a+b)*(2*g+4)+s ≤ (a+b)*d := by omega
  have H3 := cubic d n g H s hs3 hn hds hg hbudget root F hF
  have H1 := linear d n g s hs1 hn hds hbase root
  have pow3 := Nat.pow_le_pow_left hds 3
  rw [Nat.mul_pow] at pow3
  have ch3 := Nat.pow_le_pow_right (by decide : 0<2) (shrink_exponent (Nat.pow_pos hK) hc pow3)
  have ch1 := Nat.pow_le_pow_right (by decide : 0<2) (shrink_exponent hK hc' hds)
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ ch3) H3, Nat.le_trans (Nat.mul_le_mul_right _ ch1) H1⟩

end Bootstrap.Concentration
