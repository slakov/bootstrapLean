import Bootstrap.TwoRounds
import Bootstrap.FaceSurvival

/-! The two-round estimate at p=1/2 for padded boxes M(k,ℓ).
Only the physical seed bits are used; private bits can only add infections. -/
namespace Bootstrap.FaceTwoRounds

open Faces Bernoulli Witness Backward TwoRounds

def Padded {k n : Nat} (F : Site k n → Prop) := ∀ y, F y → ∀ i, 0 < (y i).val ∧ (y i).val+1<n

private theorem padded_adj {k n : Nat} {y z : Site k n} (hy : ∀ i, 0 < (y i).val ∧ (y i).val+1<n)
    (he : torusAdj y z) : boxAdj y z := by
  rcases he with hb | ⟨i,_,_,he⟩
  · exact hb
  · have hi := hy i
    rcases he with he | he <;> omega

noncomputable def inPlane {k n : Nat} (F : Site k n → Prop) (x : Site k n) :=
  countOn F (neighbours x)

theorem one_inward_per_axis {k n : Nat} (hn : 3 ≤ n) {lo hi x : Site k n}
    (wide : ∀ i, (lo i).val < (hi i).val) (hx : rectangle lo hi x) :
    k ≤ inPlane (rectangle lo hi) x := by
  let val (i : Fin k) : Fin n := if h : (x i).val < (hi i).val
    then ⟨(x i).val+1,by have := (hi i).isLt; omega⟩
    else ⟨(x i).val-1,by have := (x i).isLt; omega⟩
  let f (i j : Fin k) := if i=j then val i else x j
  have diff (i : Fin k) : val i ≠ x i := by
    intro h
    have he := congrArg Fin.val h
    have b := hx i
    have hw := wide i
    by_cases ha : (x i).val < (hi i).val <;> simp [val,ha] at he <;> omega
  have hin (i : Fin k) : rectangle lo hi (f i) := by
    intro j
    by_cases he : i=j
    · subst j
      have h := hx i
      have w := wide i
      by_cases ha : (x i).val < (hi i).val <;> simp [f,val,ha] <;> omega
    · simpa [f,he] using hx j
  have hops (i : Fin k) : f i ∈ neighbours x := by
    apply (mem_neighbours hn _ _).mpr
    apply Or.inl
    refine ⟨i,fun j hj => by simp [f,Ne.symm hj],?_⟩
    have h := hx i
    have w := wide i
    by_cases ha : (x i).val < (hi i).val <;> simp [f,val,ha] <;> omega
  apply support_le_countOn (N:=neighbours)
  refine ⟨f,?_,fun i => ⟨hops i,hin i⟩⟩
  intro i j he
  apply Classical.byContradiction
  intro hij
  exact diff i (by simpa [f,Ne.symm hij] using congrFun he i)

open Classical in
private noncomputable def selected {k n : Nat} (F : Site k n → Prop) (x : Site k n) :=
  (neighbours x).filter (fun y => decide (F y))

open Classical in
private theorem count_filtered {V : Type} (F Q : V → Prop) (vs : List V) :
    countOn Q (vs.filter (fun v => decide (F v))) = countOn (fun v => F v ∧ Q v) vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih => by_cases h : F x <;> simp [h,countOn,ih]

private theorem selected_len {k n : Nat} (F : Site k n → Prop) (x : Site k n) :
    (selected F x).length = inPlane F x := by
  classical
  have gen (vs : List (Site k n)) : (vs.filter (fun y => decide (F y))).length = countOn F vs := by
    induction vs with
    | nil => rfl
    | cons y ys ih => by_cases h : F y <;> simp [h,countOn,ih] <;> omega
  exact gen _

private theorem enough_by_two {k n ell : Nat} (hn : 3 ≤ n) (F : Site k n → Prop) (pad : Padded F)
    (s : Node k n ell → Bool) (x : Site k n) (hx : F x)
    (hM : 7*k ≤ 8*countOn (fun y => s (physical ell y)=true) (neighbours x))
    (hQ : k ≤ 8*countOn (fun y => F y ∧ qualifies x (fun z => s (physical ell z)=true) y)
      (neighbours x)) : faceProcess F s 2 (physical ell x) := by
  let A (y : Site k n) := s (physical ell y)=true
  have old (y : Site k n) (h : A y) : faceProcess F s 1 (physical ell y) := Or.inl h
  have fresh (y : Site k n) (h : F y ∧ qualifies x A y) : faceProcess F s 1 (physical ell y) := by
    rcases h.2.1 with hy | ⟨f,hi,hf⟩
    · exact old y hy
    · refine Or.inr ⟨⟨rfl,h.1⟩,fun i => physical ell (f i),fun i j e => hi i j (congrArg Prod.snd e),?_⟩
      exact fun i => ⟨⟨rfl,Or.inl ⟨rfl,padded_adj (pad _ h.1) (hf i).1.1⟩⟩,(hf i).2⟩
  let T (y : Site k n) := faceProcess F s 1 (physical ell y)
  have hh := count_disjoint (P:=A) (Q:=fun y => F y ∧ qualifies x A y) (T:=T)
    old fresh (fun _ h => h.2.2) (neighbours x)
  change 7*k ≤ 8*countOn A (neighbours x) at hM
  change k ≤ 8*countOn (fun y => F y ∧ qualifies x A y) (neighbours x) at hQ
  have hs := (hasSupport_iff_countOn (N:=neighbours) (x:=x) (neighbours_nodup hn x)).2
    (show k ≤ countOn T (neighbours x) by omega)
  obtain ⟨f,hi,hf⟩ := hs
  refine Or.inr ⟨⟨rfl,hx⟩,fun i => physical ell (f i),fun i j e => hi i j (congrArg Prod.snd e),?_⟩
  exact fun i => ⟨⟨rfl,Or.inl ⟨rfl,padded_adj (pad _ hx) ((mem_neighbours hn _ _).mp (hf i).1)⟩⟩,(hf i).2⟩

private theorem selected_few {k n : Nat} (hn : 3 ≤ n) (hk : 0<k) (F : Site k n → Prop)
    (x : Site k n) (many : k ≤ inPlane F x) :
    2^k * (weight 1 1 (sites n k).length (fun s =>
      8*countOn (fun y => F y ∧ qualifies x (seedsOn _ s) y) (neighbours x)<k))^80 ≤
    (2^(sites n k).length)^80 := by
  classical
  let ys := selected F x
  have within (i : Fin ys.length) : ys[i] ∈ neighbours x :=
    (List.mem_filter.mp (List.getElem_mem i.isLt (l:=ys))).1
  let f (i : Fin ys.length) := Classical.choose (List.mem_iff_get.mp (within i))
  have get (i : Fin ys.length) : (neighbours x)[f i]=ys[i] := Classical.choose_spec (List.mem_iff_get.mp (within i))
  let I (i : Fin ys.length) := indicator x (f i)
  let A (i : Fin ys.length) := mask x (f i)
  have lb : k ≤ ys.length := by simpa [ys,selected_len] using many
  have read (j : Fin (sites n k).length) : ones ys.length (fun i => A i j) ≤ 5 := by
    let z := (sites n k)[j]
    have he : (fun i => A i j) = (fun i : Fin ys.length => decide (readsBit x ys[i] z)) := by
      funext i; simp only [A,mask,get,z]
    rw [he,ones_on_list (fun y => decide (readsBit x y z)) ys]
    simp only [decide_eq_true_eq]
    rw [show ys=selected F x by rfl,selected,count_filtered]
    apply Nat.le_trans (countOn_mono (fun _ h => h.2) _)
    exact Nat.le_trans (reads_at_most_four hn x z) (by decide)
  have tail := quarter_read_five 1 1 (sites n k).length ys.length (k/8) (by decide) (by omega)
    A I (fun i => uses_only x (f i)) read (fun i => by
      simpa only [I,indicator,decide_eq_true_eq,get] using
        Nat.le_of_eq (qualifying_quarter hn hk (within i)).symm)
  have incl (s : Bits (sites n k).length)
      (hs : 8*countOn (fun y => F y ∧ qualifies x (seedsOn _ s) y) (neighbours x)<k) :
      successes I s ≤ k/8 := by
    have he : (fun i => I i s) = (fun i : Fin ys.length => decide (qualifies x (seedsOn _ s) ys[i])) := by
      funext i; simp only [I,indicator,get]
    unfold successes
    rw [he,ones_on_list (fun y => decide (qualifies x (seedsOn _ s) y)) ys]
    simp only [decide_eq_true_eq]
    rw [show ys=selected F x by rfl,selected,count_filtered]
    omega
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) lb)
    (Nat.pow_le_pow_left (weight_mono incl) 80)) tail

/-- The physical coordinates retain exactly the ordinary grid product law inside
the model with private bits. -/
theorem physical_projection {k n ell : Nat} (a b : Nat) (E : (Site k n → Bool) → Prop) :
    modelWeight a b (fun s : Node k n ell → Bool => E (fun x => s (physical ell x))) =
      weight a b (sites n k).length (fun s => E (fun x => s (siteIndex x))) *
        (a+b)^(inputCount k n ell - n^k) := by
  let xs := sites n k
  let nodes := enumNodes k n ell
  let f (i : Fin xs.length) := idx (physical ell xs[i])
  have inj (i j : Fin xs.length) (h : f i=f j) : i=j := by
    have hh := congrArg Prod.snd (idx_inj _ _ h)
    apply Fin.ext
    apply List.getElem?_inj i.isLt (sites_nodup n k)
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
    exact congrArg some hh
  let EE (s : Bits xs.length) := E (fun x => s (siteIndex x))
  have he (s : Bits nodes.length) :
      E (fun x => s (idx (physical ell x))) ↔ EE (fun i => s (f i)) := by
    have hfun : (fun x => s (idx (physical ell x))) =
        (fun x => s (f (siteIndex x))) := by
      funext x
      exact congrArg (fun y => s (idx (physical ell y))) (siteIndex_spec x).symm
    exact congrArg E hfun |> Iff.of_eq
  unfold modelWeight
  rw [weight_congr he,weight_projection a b xs.length nodes.length f inj EE]
  simp only [EE,xs,nodes,enum_length,sites_length]

private def bad {k n : Nat} (F A : Site k n → Prop) (x : Site k n) : Prop :=
  8*countOn A (neighbours x)<7*k ∨ 8*countOn (fun y => F y ∧ qualifies x A y) (neighbours x)<k

private theorem bad_weight {k n : Nat} (hn : 3≤n) (hk : 0<k) (F : Site k n → Prop)
    (x : Site k n) (many : k ≤ inPlane F x) :
    weight 1 1 (sites n k).length (fun s => bad F (fun y => s (siteIndex y)=true) x)*2^(k/80) ≤
      2*2^(sites n k).length := by
  let K := (sites n k).length
  have he (s : Bits K) : (fun y => s (siteIndex y)=true) = seedsOn (sites n k) s := by
    funext y
    exact propext (seedsOn_iff_siteIndex y s).symm
  have hh := weight_union_le 1 1 K (fun s => 8*countOn (seedsOn (sites n k) s) (neighbours x)<7*k)
    (fun s => 8*countOn (fun y => F y ∧ qualifies x (seedsOn (sites n k) s) y) (neighbours x)<k)
  have hp := unpower (few_initial hn x)
  have hq := unpower (selected_few hn hk F x many)
  simp only [he,bad]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hh)
  rw [Nat.add_mul]
  simpa only [K,Nat.two_mul] using Nat.add_le_add hp hq

/-- In every properly padded box whose sides have at least two sites, an active
site survives two rounds at density 1/2 with probability at most
`2 * 2^(-floor(k/80))`, uniformly in the number of private bits. -/
theorem face_survival {k n ell : Nat} (hn : 3≤n) (hk : 0<k) (lo hi : Site k n)
    (wide : ∀ i, (lo i).val < (hi i).val) (pad : Padded (rectangle lo hi))
    (x : Site k n) (hx : rectangle lo hi x) :
    modelWeight 1 1 (fun s : Node k n ell → Bool => ¬ faceProcess (rectangle lo hi) s 2 (physical ell x)) *
      2^(k/80) ≤ 2*2^(inputCount k n ell) := by
  let F := rectangle lo hi
  let K := (sites n k).length
  let L := inputCount k n ell
  let E (p : Site k n → Bool) := bad F (fun y => p y=true) x
  have incl (s : Node k n ell → Bool) (hs : ¬ faceProcess F s 2 (physical ell x)) :
      E (fun y => s (physical ell y)) := by
    by_cases hm : 8*countOn (fun y => s (physical ell y)=true) (neighbours x)<7*k
    · exact Or.inl hm
    · apply Or.inr
      apply Classical.byContradiction
      intro hq
      exact hs (enough_by_two hn F pad s x hx (Nat.le_of_not_lt hm) (Nat.le_of_not_lt hq))
  have hp := modelWeight_mono (a:=1) (b:=1) incl
  rw [physical_projection] at hp
  apply Nat.le_trans (Nat.mul_le_mul_right _ hp)
  have hbad := bad_weight hn hk F x (one_inward_per_axis hn wide hx)
  have hs : n^k ≤ inputCount k n ell := by
    unfold inputCount
    simpa using Nat.mul_le_mul_right (n^k) (show 1≤ell+1 by omega)
  calc
    _ = (weight 1 1 K (fun s => E (fun x => s (siteIndex x))) * 2^(k/80)) * 2^(L-n^k) := by
      change (weight 1 1 K _ * 2^(L-n^k))*2^(k/80) = _
      ac_rfl
    _ ≤ (2*2^K)*2^(L-n^k) := Nat.mul_le_mul_right _ hbad
    _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add,show K+(L-n^k)=L by dsimp [K,L]; rw [sites_length]; omega]

private theorem ambient_bound (m n : Nat) (hm : 655360 ≤ m) (hn : n≤2*m+2) :
    n ≤ 2^(m/20480) := by
  have growth (i : Nat) : 40960*(33+i)+2 ≤ 2^(32+i) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show 32+(i+1)=(32+i)+1 by omega,Nat.pow_succ]
      omega
  let q := m/20480
  have hq : 32≤q := by dsimp [q]; omega
  have hh := growth (q-32)
  rw [show 33+(q-32)=q+1 by omega,show 32+(q-32)=q by omega] at hh
  exact Nat.le_trans (by dsimp [q]; omega) hh

/-- High-dimensional cell bound, uniform over all side lengths from m to 2m
and over all private channels. The constants are absolute and explicit. -/
theorem high_dimensional_face {k n ell m : Nat} (hk : 286720≤k) (hm : 655360≤m)
    (hn : 3≤n) (ambient : n≤2*m+2) (lo hi : Site k n) (pad : Padded (rectangle lo hi))
    (wide : ∀ i, (lo i).val+(m-1)≤(hi i).val) :
    modelWeight 1 1 (fun s : Node k n ell → Bool => ¬succeeds (rectangle lo hi) s) *
      2^((k/5120)*(m-1)) ≤ 2^(inputCount k n ell) := by
  let W := modelWeight 1 1 (fun s : Node k n ell → Bool => ¬succeeds (rectangle lo hi) s)
  let T := 2^(inputCount k n ell)
  let h := m-1
  let K := k/80
  let c := k/320
  let u := k/5120
  let q := m/20480
  have rate : ((2*k+1)^(2*2))^4*2 ≤ 2^K := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (show 0<2*k+1 by omega)
      (by decide : (2*2)*4 ≤ 112))) (polynomial_absorbed k hk)
  have hh : W^16*(2^K)^h ≤ (n^k*T)^16*2^h :=
    FaceSurvival.failure_bound lo hi BlockGrowth.box_degree (by decide : 0<2)
      (by dsimp [h]; omega) wide (by decide : 0<1+1) (Nat.pow_pos (by decide : 0<2)) rate
      (fun x hx => by
        rw [Nat.mul_comm _ 2]
        exact face_survival hn (by omega) lo hi (fun i => by have hh := wide i; omega) pad x hx)
  have kcost : k ≤ 640*c := by dsimp [c]; omega
  have mcost : 10240*q ≤ h := by dsimp [q,h]; omega
  have costexp : q*(k*16) ≤ c*h := by
    calc
      _ ≤ q*((640*c)*16) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ kcost)
      _ = c*(10240*q) := by rw [show 10240=640*16 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ mcost
  have vol : (n^k)^16 ≤ 2^(c*h) := by
    rw [← Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left (ambient_bound m n hm ambient) _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) costexp
  have ecoeff : u*16+c+1 ≤ K := by dsimp [u,c,K]; omega
  have absorb : (2^(u*h))^16 * ((n^k)^16*2^h) ≤ (2^K)^h := calc
    _ ≤ (2^(u*h))^16 * (2^(c*h)*2^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ vol)
    _ = 2^((u*16+c+1)*h) := by
      simp only [← Nat.pow_mul,← Nat.pow_add,Nat.add_mul,Nat.one_mul]
      congr 1
      rw [Nat.mul_right_comm u h 16]; omega
    _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ecoeff)
  change W*2^(u*h) ≤ T
  apply (Nat.pow_le_pow_iff_left (n:=16) (by decide)).mp
  apply Nat.le_of_mul_le_mul_right (c:=(n^k)^16*2^h) _ (Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (by decide)))
  calc
    _ = W^16*((2^(u*h))^16*((n^k)^16*2^h)) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ W^16*(2^K)^h := Nat.mul_le_mul_left _ absorb
    _ ≤ _ := hh
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

/-- In the notation of the preprint, g_{k,ℓ}(m) is at most
2^(-(k/5120 rounded down)(m−1)) in all sufficiently high dimensions. -/
theorem high_dimensional_max {k ell m T : Nat} (hk : 286720≤k) (hm : 655360≤m)
    (hT : (ell+1)*(2*m+2)^k ≤ T) :
    maxFailure 1 1 k ell m T * 2^((k/5120)*(m-1)) ≤ 2^T := by
  classical
  apply maxFailure_mul_le
  intro w
  let n := paddedLength w
  have hsize : m+2≤n ∧ n≤2*m+2 := by dsimp [n,paddedLength]; split <;> omega
  have hw (i : Fin k) : m+(w i).val+1<n := by
    dsimp only [n,paddedLength]
    split
    next hall => rw [hall i]; omega
    next => have hi := (w i).isLt; omega
  let lo : Site k n := fun _ => ⟨1, by omega⟩
  let hi : Site k n := fun i => ⟨m+(w i).val,by have hh := hw i; omega⟩
  have hrect : rectangle lo hi = activeWidths w := rfl
  have hh := high_dimensional_face (ell:=ell) hk hm (by omega : 3≤n) hsize.2 lo hi
    (fun y hy i => by
      obtain ⟨h₁,h₂⟩ := hy i
      change 1 ≤ (y i).val at h₁
      change (y i).val ≤ m+(w i).val at h₂
      have h := hw i
      omega)
    (fun i => by dsimp [lo,hi]; omega)
  let W := modelWeight 1 1 (fun s : Node k n ell → Bool => ¬ succeeds (activeWidths w) s)
  let p := inputCount k n ell
  have fits : p ≤ T := Nat.le_trans (normalizer_fits w ell) hT
  change (W*2^(T-p))*2^((k/5120)*(m-1)) ≤ _
  calc
    _ = (W*2^((k/5120)*(m-1)))*2^(T-p) := by ac_rfl
    _ ≤ 2^p*2^(T-p) := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [← Nat.pow_add,show p+(T-p)=T by omega]

private theorem choose_le_pow (d j : Nat) : choose d j ≤ 2^d := by
  induction d generalizing j with
  | zero => cases j <;> simp [choose]
  | succ d ih =>
    cases j with
    | zero => exact Nat.pow_pos (by decide)
    | succ j =>
      have h := Nat.add_le_add (ih (j+1)) (ih j)
      simpa only [choose,Nat.pow_succ,Nat.mul_two] using h

private theorem sum_uniform (f : Nat → Nat) (m c B : Nat)
    (h : ∀ j, 0<j → j≤m → f j*c ≤ B) : positiveSum f m*c ≤ m*B := by
  induction m with
  | zero => simp [positiveSum]
  | succ m ih =>
    rw [positiveSum,Nat.add_mul,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj he => h j hj (by omega))) (h _ (by omega) (by omega))

theorem summed_cells_mass {d Z e : Nat} (g : Nat → Nat)
    (cap : ∀ j, 0<j → j≤d → g j*2^(e+3*d) ≤ Z) :
    positiveSum (fun j => choose d j*2^(d-j)*g j) d * 2^e ≤ Z := by
  have h (j : Nat) (hj : 0<j) (hle : j≤d) :
      (choose d j*2^(d-j)*g j)*2^(e+3*d) ≤ 2^(2*d)*Z := by
    have hc : choose d j*2^(d-j) ≤ 2^(2*d) := by
      rw [Nat.two_mul,Nat.pow_add]
      exact Nat.mul_le_mul (choose_le_pow d j) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hc (cap j hj hle)
  let S := positiveSum (fun j => choose d j*2^(d-j)*g j) d
  have hs : S*2^(e+3*d) ≤ d*(2^(2*d)*Z) := sum_uniform _ _ _ _ h
  have hd : d≤2^d := Nat.le_of_lt (Nat.lt_two_pow_self (n:=d))
  have ht := Nat.le_trans hs (Nat.mul_le_mul_right _ hd)
  apply Nat.le_of_mul_le_mul_right (c:=2^(3*d)) _ (Nat.pow_pos (by decide))
  change S*2^e*2^(3*d) ≤ Z*2^(3*d)
  calc
    _ = S*2^(e+3*d) := by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ 2^d*(2^(2*d)*Z) := ht
    _ = _ := by rw [← Nat.mul_assoc,← Nat.pow_add,show d+2*d=3*d by omega,Nat.mul_comm]

private theorem summed_cells {d T e : Nat} (g : Nat → Nat)
    (cap : ∀ j, 0<j → j≤d → g j*2^(e+3*d) ≤ 2^T) :
    positiveSum (fun j => choose d j*2^(d-j)*g j) d * 2^e ≤ 2^T := summed_cells_mass g cap

/-- The sum in Lemma 3.1 restricted to dimensions j≥K. This applies at
every fixed linear aspect ratio by increasing K until its stated inequality
holds. The magnified failure weights use the common exponent T. -/
theorem high_cell_contribution (d m K e T : Nat) (hK : 286720≤K) (hm : 655360≤m)
    (scale : e+3*d ≤ (K/5120)*(m-1)) (hT : (2*m+2)^d ≤ T) :
    positiveSum (fun j => choose d j * 2^(d-j) *
      (if K≤j then maxFailure 1 1 j 0 m T else 0)) d * 2^e ≤ 2^T := by
  apply summed_cells
  intro j hj hd
  by_cases h : K≤j
  · rw [if_pos h]
    have rate := Nat.le_trans scale (Nat.mul_le_mul_right (m-1) (Nat.div_le_div_right h))
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) rate))
      (high_dimensional_max (Nat.le_trans hK h) hm (by simpa using
        (Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<2*m+2) hd) hT)))
  · simp [h]

/-- At p=1/2 only the finite list j=1,...,286719 is needed to control every
ordinary box of side n≥d+3. A decay bound 2^(-5d) for these small-dimensional
face maxima yields whole-box failure ≤4^(-d). -/
theorem box_failure_from_small_faces {d n : Nat} (hn : d+3≤n) (hm : 655360≤n-2)
    (smallFaces : ∀ j, 0<j → j<286720 → j≤d →
      maxFailure 1 1 j 0 (n-2) ((2*(n-2)+2)^d) * 2^(5*d) ≤ 2^((2*(n-2)+2)^d)) :
    weight 1 1 (sites n d).length (fun s => ¬fillEvent boxAdj s) * 4^d ≤ 2^(n^d) := by
  let m := n-2
  let T := (2*m+2)^d
  let W := weight 1 1 (sites n d).length (fun s => ¬fillEvent boxAdj s)
  have hT : n^d ≤ T := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  have cap (j : Nat) (hj : 0<j) (hle : j≤d) :
      maxFailure 1 1 j 0 m T * 2^(2*d+3*d) ≤ 2^T := by
    rw [show 2*d+3*d=5*d by omega]
    by_cases h : j<286720
    · exact smallFaces j hj h hle
    · have hj' : 5 ≤ j/5120 := by omega
      have md : d≤m-1 := by dsimp [m]; omega
      have more := Nat.mul_le_mul hj' md
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) more))
        (high_dimensional_max (by omega) hm (by
          simpa only [Nat.zero_add,Nat.one_mul] using Nat.pow_le_pow_right (n:=2*m+2) (by omega) hle))
  have grouped := summed_cells _ cap
  have raw := boundary_face_maximum d n 1 1 (by omega)
  have hh := Nat.le_trans (Nat.mul_le_mul_right (2^(2*d)) raw) grouped
  apply Nat.le_of_mul_le_mul_right (c:=2^(T-n^d)) _ (Nat.pow_pos (by decide))
  calc
    _ = (W*2^(T-n^d))*2^(2*d) := by rw [show 4=2^2 by decide,← Nat.pow_mul]; ac_rfl
    _ ≤ 2^T := hh
    _ = _ := by rw [← Nat.pow_add,show n^d+(T-n^d)=T by omega]

end Bootstrap.FaceTwoRounds
