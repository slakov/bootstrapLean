import Bootstrap.Concentration
import Bootstrap.Faces
import Bootstrap.FaceMaximum
import Bootstrap.FaceSurvival
import Bootstrap.Binomial

/-!
# One-round estimates for the sparse-threshold base

A physical site in the padded box sees both directions in each of the k
coordinates, also at the boundary of the active rectangle. The ℓ private
seeds at the site give another ℓ distinct independent trials.
-/
namespace Bootstrap.BaseEstimate

open Bernoulli Witness Backward Concentration Faces

def flip {m : Nat} (s : Bits m) : Bits m := fun i => !(s i)

theorem flip_interchange (a b m : Nat) (E : Bits m → Prop) :
    weight a b m (fun s => E (flip s)) = weight b a m E := by
  classical
  induction m with
  | zero =>
    let z : Bits 0 := fun i => Fin.elim0 i
    have he : flip z = z := by funext i; exact Fin.elim0 i
    change (if E (flip z) then 1 else 0) = if E z then 1 else 0
    rw [he]
  | succ m ih =>
    have hf (x : Bool) (s : Bits m) : flip (prepend x s) = prepend (!x) (flip s) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    simp only [weight,hf,Bool.not_false,Bool.not_true]
    rw [ih (fun s => E (prepend true s)), ih (fun s => E (prepend false s)), Nat.add_comm]

theorem ones_flip (m : Nat) (s : Bits m) : ones m (flip s) = m - ones m s := by
  have add (k : Nat) (bits : Bits k) : ones k (fun i => !(bits i)) + ones k bits = k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hh := ih (fun i => bits i.succ)
      cases hx : bits 0 <;> simp [ones,hx] <;> omega
  have hh := add m s
  change ones m (fun i => !(s i)) = m - ones m s
  omega

private theorem total_one (m : Nat) : total m (fun _ => 1) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total,ih]; omega

private theorem score_one (m : Nat) (s : Bits m) : score m (fun _ => 1) s = ones m s := by
  induction m with
  | zero => rfl
  | succ m ih => simp [score,ones,ih]

private theorem moment_one (a b t u m : Nat) :
    moment a b t u m (fun _ => 1) = (b*u+a*t)^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [moment, ih, Nat.pow_succ, Nat.mul_comm]

private theorem binomial_geometry (a b K : Nat) (ha : 0<a) :
    ∃ u B : Nat, 0<u ∧ 0<B ∧ ∀ m r s, m ≤ K*s → (a+b)*r+s ≤ a*m →
      let W := weight a b m (fun bits => ones m bits < r)
      W^B*(u+1)^s ≤ (a+b)^(m*B)*u^s := by
  let Z := a+b
  let J := K+1
  let A := b*J+1
  let B := Z*J
  have hZ : 0<Z := by dsimp [Z]; omega
  have hJ : 0<J := by dsimp [J]; omega
  have hB : 0<B := Nat.mul_pos hZ hJ
  have hAB : A ≤ B := by
    have hh := Nat.mul_pos ha hJ
    dsimp [A,B,Z]; rw [Nat.add_mul]; omega
  have hid : (b+a)*A=b*B+Z := by
    rw [Nat.add_comm b a]; change Z*(b*J+1)=b*(Z*J)+Z
    rw [Nat.mul_add, Nat.mul_one]; ac_rfl
  have hgap : b*B < (b+a)*A := by rw [hid]; omega
  obtain ⟨u,hu,cert⟩ := Bootstrap.Tilt.exists_improving_tilt b a 1 B A (by decide) hAB hgap
  refine ⟨u,B,hu,hB,?_⟩
  intro m r s hm hmean
  let R := m-r
  let W := weight a b m (fun bits => ones m bits < r)
  let W' := weight b a m (fun bits => R ≤ ones m bits)
  have hr : r ≤ m := by
    apply Nat.le_of_mul_le_mul_left (c := Z) _ hZ
    have hb := Nat.mul_le_mul_right m (show a≤Z by dsimp[Z]; omega)
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hmean) hb
  have hR : R ≤ m := Nat.sub_le _ _
  have h2 : b*m+s ≤ Z*R := by
    have he : Z*R+Z*r=Z*m := by rw [← Nat.mul_add]; dsimp [R]; rw [Nat.sub_add_cancel hr]
    change Z*r+s ≤ a*m at hmean
    have hzm : Z*m=a*m+b*m := Nat.add_mul _ _ _
    omega
  have hs : A*m+s≤B*R := by
    have hh := Nat.mul_le_mul_left J h2
    calc
      _ = (J*(b*m))+(m+s) := by dsimp [A]; rw [Nat.add_mul,Nat.one_mul]; ac_rfl
      _ ≤ J*(b*m)+(K*s+s) := Nat.add_le_add_left (Nat.add_le_add_right hm _) _
      _ = J*(b*m+s) := by dsimp [J]; rw [Nat.mul_add, Nat.add_mul K 1 s,Nat.one_mul]
      _ ≤ _ := by simpa only [B, Nat.mul_comm J Z, Nat.mul_assoc, Nat.mul_left_comm] using hh
  have hW : W ≤ W' := by
    rw [show W' = weight a b m (fun bits => R ≤ ones m (flip bits)) from (flip_interchange a b m _).symm]
    apply weight_mono
    intro bits hh; change ones m bits < r at hh
    rw [ones_flip]; dsimp [R]; omega
  have hmoment := weighted_chernoff b a (u+1) u m R (fun _ => 1)
    (fun bits => R ≤ ones m bits) (by omega) (fun bits hh => by simpa only [score_one] using hh)
  have main : W'*(u+1)^R*u^(m-R) ≤ (b+a)^(m-m)*(a*u+b*(u+1))^m := by
    simpa only [W', total_one, moment_one, Nat.sub_self, Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using hmoment
  have geom := slope_cancel (c := s) hu (by omega : u≤u+1) hAB (Nat.le_refl m) hR hs main
    (show (a*u+b*(u+1))^B ≤ (b+a)^B*(u+1)^A*u^(B-A) by simpa using Nat.le_of_lt cert)
  change W^B*(u+1)^s ≤ _
  have hg := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW B)) geom
  simpa only [Nat.add_comm b a] using hg

/-- Independent bits with a linear excess over the requested support have
an exponentially small one-round failure probability. The statement is
uniform over the number of trials and threshold. -/
theorem binomial_lower_exponential (a b K : Nat) (ha : 0 < a) :
    ∃ c : Nat, 0<c ∧ ∀ m r s : Nat, m≤K*s → (a+b)*r+s≤a*m →
      2^(s/c)*weight a b m (fun bits => ones m bits < r) ≤ (a+b)^m := by
  obtain ⟨u,B,hu,hB,H⟩ := binomial_geometry a b K ha
  obtain ⟨A,hA,boost⟩ := Bernoulli.amplify_blocks u (u+1) 2 (by omega) (by decide)
  refine ⟨A*B, Nat.mul_pos hA hB, ?_⟩
  intro m r s hm hmean
  let W := weight a b m (fun bits => ones m bits < r)
  let e := s/(A*B)
  have hrate : e*B ≤ s/A := (Nat.le_div_iff_mul_le hA).mpr (by
    have hh := Nat.mul_div_le s (A*B)
    change (s/(A*B))*B*A ≤ s
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : s/(A*B)*B*A=(A*B)*(s/(A*B)))) hh)
  have hpow := Nat.le_trans (Nat.mul_le_mul_right (u^s)
    (Nat.pow_le_pow_right (by decide : 0<2) hrate)) (boost s)
  have hc := Nat.le_trans (Nat.mul_le_mul_left (W^B) hpow) (H m r s hm hmean)
  have lhs : W^B*(2^(e*B)*u^s) = (2^e*W)^B*u^s := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
  rw [lhs, Nat.pow_mul] at hc
  have hh := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hu)
  change 2^e*W ≤ (a+b)^m
  apply Nat.le_of_not_gt
  intro hbad
  exact Nat.not_lt_of_ge hh (Nat.pow_lt_pow_left hbad (Nat.ne_of_gt hB))


/-- All 2k physical neighbours are available when the grid has a one-site
padding in every coordinate. -/
def HasPadding {k n : Nat} (x : Site k n) : Prop :=
  ∀ i, 0 < (x i).val ∧ (x i).val+1 < n

private theorem interior_edge {k n : Nat} {x y : Site k n} (h : HasPadding x)
    (he : torusAdj x y) : boxAdj x y := by
  rcases he with hbox | ⟨i, _, _, hw⟩
  · exact hbox
  · have boundary := h i; rcases hw with ⟨hu,_⟩ | ⟨_,hu⟩ <;> omega

def privateNodes {k n : Nat} (ell : Nat) (x : Site k n) : List (Node k n ell) :=
  List.ofFn fun i : Fin ell => (i.castSucc, x)

def fullNodes {k n : Nat} (ell : Nat) (x : Site k n) : List (Node k n ell) :=
  ((neighbours x).map (physical ell)) ++ privateNodes ell x

private theorem list_nodup_inj {V : Type} {m : Nat} (f : Fin m → V)
    (inj : ∀ i j, f i = f j → i = j) : (List.ofFn f).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    constructor
    · rintro hh
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hh
      exact Fin.succ_ne_zero _ (inj _ _ hi)
    · exact ih _ (fun i j h => Fin.succ_inj.mp (inj _ _ h))

theorem private_length {k n : Nat} (ell : Nat) (x : Site k n) : (privateNodes ell x).length = ell :=
  List.length_ofFn

theorem full_length {k n : Nat} (ell : Nat) (x : Site k n) : (fullNodes ell x).length = 2*k+ell := by
  simp [fullNodes, private_length, neighbours_length]

theorem private_nodup {k n : Nat} (ell : Nat) (x : Site k n) : (privateNodes ell x).Nodup := by
  apply list_nodup_inj; intro i j he
  exact Fin.ext (congrArg (fun z : Node k n ell => z.1.val) he)

theorem full_nodup {k n : Nat} (hn : 3≤n) (ell : Nat) (x : Site k n) : (fullNodes ell x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,private_nodup ell x,?_⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun hn he => hn (congrArg Prod.snd he)) (neighbours_nodup hn x)
  · intro f hf g hg he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    have hh := congrArg (fun z : Node k n ell => z.1.val) he
    change ell=i.val at hh
    omega

private theorem private_edge {k n ell : Nat} {x : Site k n} {y : Node k n ell} (hy : y ∈ privateNodes ell x) :
    edge (physical ell x) y := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨rfl, Or.inr ⟨i.isLt,rfl⟩⟩

theorem full_edge {k n ell : Nat} {x : Site k n} (hn : 3≤n) (pad : HasPadding x)
    {y : Node k n ell} (hy : y ∈ fullNodes ell x) : edge (physical ell x) y := by
  rcases List.mem_append.mp hy with hf | hpriv
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    exact ⟨rfl, Or.inl ⟨rfl, interior_edge pad ((mem_neighbours hn x z).mp hz)⟩⟩
  · exact private_edge hpriv

private theorem list_ones {V : Type} (f : V → Bool) (xs : List V) :
    countOn (fun x => f x = true) xs = ones xs.length (fun i => f xs[i]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : f x <;> simp [countOn,ones,he] <;> exact ih

private theorem trial_projection {k n ell r : Nat} (E : (Node k n ell → Bool) → Prop)
    (xs : List (Node k n ell)) (hd : xs.Nodup)
    (hmon : ∀ bits, E bits → ones xs.length (fun i => bits xs[i]) < r) (a b : Nat) :
    modelWeight a b E ≤ weight a b xs.length (fun s => ones xs.length s < r)*
      (a+b)^(inputCount k n ell-xs.length) := by
  let f := fun i : Fin xs.length => idx xs[i]
  have inj : ∀ i j, f i = f j → i = j := by
    intro i j he
    have hz := Faces.idx_inj xs[i] xs[j] he
    apply Fin.ext; apply List.getElem?_inj i.isLt hd
    rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
    exact congrArg some hz
  let A := fun s : Bits xs.length => ones xs.length s < r
  unfold modelWeight
  have hh := weight_mono (a := a) (b := b) (fun s => hmon (fun y => s (idx y)))
  have eq := weight_projection a b xs.length _ f inj A
  exact Nat.le_trans hh (Nat.le_of_eq (eq.trans (by rw [enum_length])))

/-- A specified list of distinct supporting bits always supplies a
binomial upper bound on one-round survival. It can consist entirely of
private inputs, or it can include active and frozen physical neighbours. -/
theorem face_local_trials {k n ell : Nat} (F : Site k n → Prop) {x : Site k n}
    (hx : F x) (xs : List (Node k n ell)) (hd : xs.Nodup)
    (valid : ∀ z, z ∈ xs → edge (physical ell x) z) (a b : Nat) :
    modelWeight a b (fun bits : Node k n ell → Bool => ¬ faceProcess F bits 1 (physical ell x)) ≤
      weight a b xs.length (fun s => ones xs.length s < k) * (a+b)^(inputCount k n ell-xs.length) := by
  apply trial_projection _ xs hd _ a b
  intro bits hfail
  apply Nat.lt_of_not_ge
  intro he
  rw [← list_ones] at he
  obtain ⟨w,hi,h⟩ := (hasSupport_iff_countOn (N := fun _ => xs)
    (x := physical ell x) (P := fun z => bits z = true) hd).mpr he
  exact hfail (Or.inr ⟨⟨rfl,hx⟩,w,hi,fun i => ⟨valid _ (h i).1, (h i).2⟩⟩)

private theorem sample_length_le {k n ell : Nat} (x : Site k n) (xs : List (Node k n ell)) (hd : xs.Nodup) :
    xs.length ≤ inputCount k n ell := by
  have ht := transfer_count (P := fun _ => True) (Q := fun _ => True) (xs := xs)
    (ys := enumNodes k n ell) (physical ell x) hd (fun z _ _ => ⟨mem_enum z,trivial⟩)
  simpa only [count_true, enum_length] using ht

/-- Uniform one-round failure bound with an explicit list of unused or
frozen supporting vertices. -/
private theorem local_trial_exponential (a b K : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell s (F : Site k n → Prop) (x : Site k n), F x →
    ∀ xs : List (Node k n ell), xs.Nodup → (∀ z, z ∈ xs → edge (physical ell x) z) →
    xs.length ≤ K*s → (a+b)*k+s ≤ a*xs.length →
      2^(s/c)*modelWeight a b (fun bits => ¬ faceProcess F bits 1 (physical ell x)) ≤ (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := binomial_lower_exponential a b K ha
  refine ⟨c,hc,?_⟩
  intro k n ell s F x hx xs hxs valid hm he
  have oneStep := face_local_trials F hx xs hxs valid a b
  have fail := H xs.length k s hm he
  have hlen := sample_length_le x xs hxs
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(s/c)) oneStep
    _ = (2^(s/c)*weight a b xs.length (fun s => ones xs.length s < k))*
        (a+b)^(inputCount k n ell-xs.length) := by ac_rfl
    _ ≤ (a+b)^xs.length*(a+b)^(inputCount k n ell-xs.length) := Nat.mul_le_mul_right _ fail
    _ = _ := by rw [← Nat.pow_add, show xs.length+(inputCount k n ell-xs.length)=inputCount k n ell by omega]

/-- The first-round estimate in the negative-deficit base of Proposition
3.6. The bound includes corners and edges of the active box as long as
the ambient grid contains their exterior seed layer. -/
theorem box_one_round (a b K : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell s, 3 ≤ n → 2*k+ell ≤ K*s → (a+b)*k+s ≤ a*(2*k+ell) →
    ∀ (F : Site k n → Prop) (x : Site k n), F x → HasPadding x →
      2^(s/c)*modelWeight a b (fun bits => ¬ faceProcess F bits 1 (physical ell x)) ≤ (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := local_trial_exponential a b K ha
  exact ⟨c,hc,fun k n ell s hn hm he F x hx pad => H k n ell s F x hx (fullNodes ell x)
    (full_nodup hn ell x) (fun _ => full_edge hn pad)
    (by simpa only [full_length] using hm) (by simpa only [full_length] using he)⟩

/-- Private bits alone suffice when their mean exceeds k by a linear amount. -/
theorem private_one_round (a b K : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell s, ell ≤ K*s → (a+b)*k+s ≤ a*ell →
    ∀ (F : Site k n → Prop) (x : Site k n), F x →
      2^(s/c)*modelWeight a b (fun bits => ¬ faceProcess F bits 1 (physical ell x)) ≤ (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := local_trial_exponential a b K ha
  exact ⟨c,hc,fun k n ell s hm he F x hx => H k n ell s F x hx (privateNodes ell x)
    (private_nodup ell x) (fun _ => private_edge)
    (by simpa only [private_length] using hm) (by simpa only [private_length] using he)⟩


/-- On the torus, only the physical adjacency changes in the exterior-seed
model. Private bits continue to support their own physical site. -/
def torusEdge {k n ell : Nat} (x y : Node k n ell) : Prop :=
  x.1.val=ell ∧ ((y.1.val=ell ∧ torusAdj x.2 y.2) ∨ (y.1.val<ell ∧ x.2=y.2))

def torusProcess {k n ell : Nat} (bits : Node k n ell → Bool) :=
  Growth.faceRound torusEdge (updates (fun _ : Site k n => True)) (fun x => bits x = true) k

theorem torus_one_round (a b K : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell s, 3≤n → 2*k+ell ≤ K*s → (a+b)*k+s ≤ a*(2*k+ell) →
    ∀ x : Site k n, 2^(s/c)*modelWeight a b
      (fun bits : Node k n ell → Bool => ¬ torusProcess bits 1 (physical ell x)) ≤ (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := binomial_lower_exponential a b K ha
  refine ⟨c,hc,?_⟩
  intro k n ell s hn hm he x
  let xs := fullNodes ell x
  have xsN := full_nodup hn ell x
  have edgeOK (y) (hy : y ∈ xs) : torusEdge (physical ell x) y := by
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, Or.inl ⟨rfl, (mem_neighbours hn x z).mp hz⟩⟩
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨rfl, Or.inr ⟨i.isLt,rfl⟩⟩
  have low (bits : Node k n ell → Bool) (hh : ¬torusProcess bits 1 (physical ell x)) :
      ones xs.length (fun i => bits xs[i]) < k := by
    apply Nat.lt_of_not_ge; intro h
    rw [← list_ones] at h
    obtain ⟨w,hi,hw⟩ := (hasSupport_iff_countOn (N := fun _ => xs)
      (x := physical ell x) (P := fun z => bits z = true) xsN).mpr h
    exact hh (Or.inr ⟨⟨rfl,trivial⟩,w,hi,fun i => ⟨edgeOK _ (hw i).1,(hw i).2⟩⟩)
  have hp := trial_projection _ xs xsN low a b
  have hlen := sample_length_le x xs xsN
  have hbin := H (2*k+ell) k s hm he
  rw [← full_length ell x] at hbin
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(s/c)) hp
    _ = (2^(s/c)*weight a b xs.length (fun t => ones xs.length t<k))*
      (a+b)^(inputCount k n ell-xs.length) := by ac_rfl
    _ ≤ (a+b)^xs.length*(a+b)^(inputCount k n ell-xs.length) := Nat.mul_le_mul_right _ hbin
    _ = _ := by rw [← Nat.pow_add, show xs.length+(inputCount k n ell-xs.length)=inputCount k n ell by omega]

/-- The mean support exceeds k by a fixed positive fraction of k+ℓ.
The integer f specifies the desired excess (k+ℓ)/(f*(a+b)). -/
theorem independent_box_base (a b f : Nat) (ha : 0<a) (hf : 0<f) :
    ∃ c, 0<c ∧ ∀ k n ell, 3≤n →
    f*((a+b)*k)+(k+ell) ≤ f*(a*(2*k+ell)) → ∀ (F : Site k n → Prop) (x : Site k n),
    F x → HasPadding x → 2^((k+ell)/c)*modelWeight a b
      (fun bits => ¬faceProcess F bits 1 (physical ell x)) ≤ (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := box_one_round a b (2*f) ha
  refine ⟨f*c,Nat.mul_pos hf hc,?_⟩
  intro k n ell hn h F x hx pad
  let s := a*(2*k+ell)-(a+b)*k
  have hz : (a+b)*k ≤ a*(2*k+ell) := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h) hf
  have hs : (a+b)*k+s=a*(2*k+ell) := by dsimp [s]; omega
  have hfS : k+ell ≤ f*s := by rw [← hs,Nat.mul_add] at h; omega
  have hm : 2*k+ell ≤ (2*f)*s := by rw [Nat.mul_assoc]; omega
  have raw := H k n ell s hn hm (Nat.le_of_eq hs) F x hx pad
  have hd : (k+ell)/(f*c) ≤ s/c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    apply Nat.le_of_mul_le_mul_left (c := f) _ hf
    calc
      _ = (f*c)*((k+ell)/(f*c)) := by ac_rfl
      _ ≤ _ := Nat.mul_div_le _ _
      _ ≤ _ := hfS
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)) raw

/-- The paper's small-k condition k ≤ p²(k+ℓ)/100 leaves a linear excess
even if all physical neighbours are ignored. -/
theorem private_sparse_wide (a b : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell, 25*k*(a+b)^2 ≤ a^2*(k+ell) →
    ∀ (F : Site k n → Prop) (x : Site k n), F x →
      2^((k+ell)/c)*modelWeight a b (fun bits => ¬faceProcess F bits 1 (physical ell x)) ≤
        (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,H⟩ := private_one_round a b 2 ha
  refine ⟨2*c,Nat.mul_pos (by decide) hc,?_⟩
  intro k n ell h F x hx
  let Z := a+b
  let S := k+ell
  have hZ : 0<Z := by dsimp[Z]; omega
  have haZ : a≤Z := by dsimp[Z]; omega
  have hthin : (25*Z)*k ≤ a*S := by
    apply Nat.le_of_mul_le_mul_left (c := Z) _ hZ
    calc
      _ = 25*k*(a+b)^2 := by dsimp[Z]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
      _ ≤ _ := h
      _ = a*(a*S) := by dsimp[S]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ haZ
  have hthin' : 4*(Z*k) ≤ a*S := Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 4≤25))
    (by simpa only [Nat.mul_assoc] using hthin)
  let gap := a*ell-Z*k
  have haS : a*S=a*k+a*ell := Nat.mul_add _ _ _
  have hsmall := Nat.mul_le_mul_right k haZ
  have hS : S ≤ a*S := by simpa using Nat.mul_le_mul_right S (show 1≤a by omega)
  have hgap : S ≤ 2*gap := by dsimp[gap]; omega
  have hxgap : Z*k+gap ≤ a*ell := by dsimp[gap]; omega
  have hel : ell ≤ 2*gap := Nat.le_trans (by dsimp[S]; omega) hgap
  have raw := H k n ell gap hel hxgap F x hx
  have hd : S/(2*c) ≤ gap/c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    have he := Nat.mul_div_le S (2*c)
    have eq : (2*c)*(S/(2*c)) = 2*(S/(2*c)*c) := by ac_rfl
    rw [eq] at he; omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd)) raw


theorem private_sparse (a b : Nat) (ha : 0<a) :
    ∃ c, 0<c ∧ ∀ k n ell, 100*k*(a+b)^2 ≤ a^2*(k+ell) →
    ∀ (F : Site k n → Prop) (x : Site k n), F x →
      2^((k+ell)/c)*modelWeight a b (fun bits => ¬faceProcess F bits 1 (physical ell x)) ≤
        (a+b)^(inputCount k n ell) := by
  obtain ⟨c,hc,apply⟩ := private_sparse_wide a b ha
  refine ⟨c,hc,?_⟩
  intro k n ell narrow
  exact apply k n ell (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 25*k≤100*k)) narrow)

/-- The volume factor of a linear-side rectangle is absorbed in its
diameter exponent. The resulting base side may be any sufficiently large
m ≥ D. The per-site exponent is floor(S/c). -/
private theorem absorb_rectangle (c t : Nat) (hc : 0<c) (ht : 0<t) :
    ∃ s₀ m₀, ∀ S k D m n : Nat, s₀≤S → m₀≤m → k≤S → D≤m → 0<n → n≤2*m+2 →
      (((2*k+1)^(2*t))^4 ≤ 2^(S/c)) ∧
      (∀ W Z : Nat, W^(8*t)*(2^(S/c))^(m-1) ≤ (n^k*Z)^(8*t) → W*2^(100*D) ≤ Z) := by
  let L := 8*t
  have hL : 0<L := Nat.mul_pos (by decide) ht
  have hLc : 0<L*c := Nat.mul_pos hL hc
  obtain ⟨sb,branch⟩ := Bootstrap.Absorb.linear_le_two_pow 2 (L*c) hLc
  let M := 8*L*c
  have hM : 0<M := Nat.mul_pos (Nat.mul_pos (by decide) hL) hc
  obtain ⟨mb,volume⟩ := Bootstrap.Absorb.linear_le_two_pow 3 M hM
  refine ⟨max sb (c*(400*L)),max mb 2,?_⟩
  intro S k D m n hs hm hk hD hn hnm
  let h := S/c
  let e := m/M
  have h0 : 400*L ≤ h := (Nat.le_div_iff_mul_le hc).mpr (by
    have he := Nat.le_trans (Nat.le_max_right _ _) hs
    simpa only [Nat.mul_comm c] using he)
  have hpos : 1≤h := Nat.le_trans (by omega : 1≤400*L) h0
  have hmb : 2 ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
  have hge : M*e ≤ m := Nat.mul_div_le _ _
  have sCap : S ≤ 2*c*h := by
    have hh : S < (h+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self h)
    calc
      _ ≤ (h+1)*c := Nat.le_of_lt hh
      _ ≤ (2*h)*c := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ac_rfl
  have hb := branch S (Nat.le_trans (Nat.le_max_left _ _) hs)
  have hnb := volume m (Nat.le_trans (Nat.le_max_left _ _) hm)
  have hnm' : n ≤ 2^e := Nat.le_trans (by omega : n≤3*m+1) hnb
  have branchExp : (S/(L*c))*L ≤ h := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    calc
      _ = (L*c)*(S/(L*c)) := by ac_rfl
      _ ≤ _ := Nat.mul_div_le _ _
  constructor
  · calc
      _ = (2*k+1)^L := by dsimp [L]; rw [← Nat.pow_mul]; congr 1; omega
      _ ≤ (2^(S/(L*c)))^L := Nat.pow_le_pow_left (Nat.le_trans (by omega) hb) L
      _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) branchExp
  · intro W Z raw
    have hlog : 4*((e*k)*L) ≤ h*m := by
      calc
        _ ≤ 4*((e*(2*c*h))*L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans hk sCap)))
        _ = h*(M*e) := by dsimp [M]; grind
        _ ≤ _ := Nat.mul_le_mul_left _ hge
    have h100 : 4*(100*D*L) ≤ h*m := by
      calc
        _ = (400*L)*D := by grind
        _ ≤ _ := Nat.mul_le_mul h0 hD
    have hw : m ≤ 2*(m-1) := by omega
    have hwidth := Nat.mul_le_mul_left h hw
    have eWidth : h*(2*(m-1))=2*(h*(m-1)) := by ac_rfl
    rw [eWidth] at hwidth
    have heq : (100*D+e*k)*L ≤ h*(m-1) := by rw [Nat.add_mul]; omega
    have cap : (2^(100*D)*n^k)^L ≤ (2^h)^(m-1) := by
      calc
        _ ≤ (2^(100*D)*(2^e)^k)^L :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnm' _)) _
        _ = 2^((100*D+e*k)*L) := by rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_mul]
        _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) heq
    have H := Nat.le_trans (Nat.mul_le_mul_left (W^L) cap) raw
    have J : (W*2^(100*D))^L*(n^k)^L ≤ Z^L*(n^k)^L := by
      calc
        _ = W^L*(2^(100*D)*n^k)^L := by simp only [Nat.mul_pow]; ac_rfl
        _ ≤ (n^k*Z)^L := H
        _ = _ := by rw [Nat.mul_pow, Nat.mul_comm]
    have final := Nat.le_of_mul_le_mul_right J (Nat.pow_pos (Nat.pow_pos hn))
    apply Nat.le_of_not_gt
    intro he
    exact Nat.not_lt_of_ge final (Nat.pow_lt_pow_left he (Nat.ne_of_gt hL))

/-- The local-to-base step of Lemma 3.5, for any fixed observation time and
exponential one-site estimate. The hypotheses concern each physical site of
each actual padded rectangular process. -/
theorem maxFailure_of_local (c t : Nat) (hc : 0<c) (ht : 0<t) :
    ∃ s₀ m₀, ∀ a b k ell D m T : Nat, 0<a+b → s₀≤k+ell → m₀≤m → D≤m →
      (ell+1)*(2*m+2)^k ≤ T →
      (∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
        2^((k+ell)/c)*modelWeight a b (fun bits => ¬faceProcess (activeWidths w) bits t (physical ell x)) ≤
          (a+b)^inputCount k (paddedLength w) ell) →
      maxFailure a b k ell m T * 2^(100*D) ≤ (a+b)^T := by
  obtain ⟨ss,mm,absorb⟩ := absorb_rectangle c t hc ht
  refine ⟨ss,max mm 2,?_⟩
  intro a b k ell D m T hab hs hm hD hT localTest
  have hm2 : 2≤m := Nat.le_trans (Nat.le_max_right _ _) hm
  apply maxFailure_mul_le
  intro w
  let n := paddedLength w
  have hmin : m+2≤n := by dsimp [n,paddedLength]; split <;> omega
  have hmax : n≤2*m+2 := by dsimp [n,paddedLength]; split <;> omega
  have padding (i : Fin k) : m+(w i).val+1 < n := by
    dsimp [n,paddedLength]; split
    · rename_i all; have hz := all i; omega
    · have hi := (w i).isLt; omega
  let lo : Site k n := fun _ => ⟨1,by omega⟩
  let hi : Site k n := fun i => ⟨m+(w i).val,by have := padding i; omega⟩
  have width (i : Fin k) : (lo i).val+(m-1) ≤ (hi i).val := by dsimp [lo,hi]; omega
  have full : rectangle lo hi = activeWidths w := rfl
  have hA := absorb (k+ell) k D m n hs (Nat.le_trans (Nat.le_max_left _ _) hm) (by omega) hD (by omega) hmax
  have both := FaceSurvival.failure_bound (ell := ell) (a := a) (b := b) (t := t) (w := m-1)
    (N := 1) (M := 2^((k+ell)/c)) lo hi BlockGrowth.box_degree ht (by omega) width
    hab (Nat.two_pow_pos _) (by simpa using hA.1)
    (fun x hx => by
      rw [full] at hx ⊢
      simpa only [Nat.mul_one,Nat.mul_comm (modelWeight a b _)] using localTest w x hx)
  rw [full] at both
  simp only [Nat.one_pow,Nat.mul_one] at both
  let W := rectWeight a b ell n w
  have bound := hA.2 W ((a+b)^inputCount k n ell) both
  have fits := Nat.le_trans (normalizer_fits w ell) hT
  change W*(a+b)^(T-inputCount k n ell)*2^(100*D) ≤ (a+b)^T
  calc
    _ = (W*2^(100*D))*(a+b)^(T-inputCount k n ell) := by ac_rfl
    _ ≤ (a+b)^inputCount k n ell*(a+b)^(T-inputCount k n ell) := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [← Nat.pow_add,Nat.add_sub_of_le fits]

theorem width_has_padding {k m : Nat} (w : Fin k → Fin (m+1))
    (x : Site k (paddedLength w)) (hx : activeWidths w x) : HasPadding x := by
  intro i
  have hbound : m+(w i).val+1 < paddedLength w := by
    unfold paddedLength; split
    · rename_i h; have := h i; omega
    · have := (w i).isLt; omega
  have h := hx i
  exact ⟨h.1,by omega⟩

/-- Above the base line by a fixed rational margin, the actual rectangular
maximum satisfies the starting hypothesis of the multiscale face growth.
This includes every sufficiently large k+ℓ; dimension D and side m may
grow independently subject to m ≥ D. -/
theorem negative_deficit_base (a b f : Nat) (ha : 0<a) (hf : 0<f) :
    ∃ s₀ m₀, ∀ k ell D m T : Nat, s₀≤k+ell → m₀≤m → D≤m →
    f*((a+b)*k)+(k+ell) ≤ f*(a*(2*k+ell)) → (ell+1)*(2*m+2)^k ≤ T →
    maxFailure a b k ell m T * 2^(100*D) ≤ (a+b)^T := by
  obtain ⟨c,hc,one⟩ := independent_box_base a b f ha hf
  obtain ⟨s₀,m₀,finish⟩ := maxFailure_of_local c 1 hc (by decide)
  refine ⟨s₀,max 2 m₀,?_⟩
  intro k ell D m T hs hm hd hmean hT
  apply finish a b k ell D m T (by omega) hs (Nat.le_trans (Nat.le_max_right _ _) hm) hd hT
  intro w x hx
  have hmin : m+2≤paddedLength w := by unfold paddedLength; split <;> omega
  have h2 : 2≤m := Nat.le_trans (Nat.le_max_left _ _) hm
  exact one k _ ell (by omega) hmean _ x hx (width_has_padding w x hx)

theorem small_dimension_base (a b : Nat) (ha : 0<a) :
    ∃ s₀ m₀, ∀ k ell D m T : Nat, s₀≤k+ell → m₀≤m → D≤m →
    100*k*(a+b)^2 ≤ a^2*(k+ell) → (ell+1)*(2*m+2)^k ≤ T →
    maxFailure a b k ell m T * 2^(100*D) ≤ (a+b)^T := by
  obtain ⟨c,hc,one⟩ := private_sparse a b ha
  obtain ⟨s₀,m₀,finish⟩ := maxFailure_of_local c 1 hc (by decide)
  exact ⟨s₀,m₀,fun k ell D m T hs hm hd hsmall hT =>
    finish a b k ell D m T (by omega) hs hm hd hT (fun w x hx => one k _ ell hsmall _ x hx)⟩

end Bootstrap.BaseEstimate
