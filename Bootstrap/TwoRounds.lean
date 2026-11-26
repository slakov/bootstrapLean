import Bootstrap.FirstRound
import Bootstrap.ReadChernoff
import Bootstrap.TorusSurvival

/-! The two-round test at density 1/2 on the actual torus. -/
namespace Bootstrap.TwoRounds

open Backward Bernoulli Witness

def otherAdj {d n : Nat} (x y z : Site d n) := torusAdj y z ∧ z ≠ x

/-- y is healthy and has enough initially infected neighbours excluding x. -/
def qualifies {d n : Nat} (x : Site d n) (A : Site d n → Prop) (y : Site d n) : Prop :=
  round (otherAdj x) d A 1 y ∧ ¬ A y

private theorem qual_round {d n : Nat} (x : Site d n) (A : Site d n → Prop) {y : Site d n}
    (h : qualifies x A y) : round torusAdj d A 1 y := by
  rcases h.1 with old | ⟨f,hi,hf⟩
  · exact Or.inl old
  · exact Or.inr ⟨f,hi,fun i => ⟨(hf i).1.1,(hf i).2⟩⟩

theorem count_disjoint {V : Type} {P Q T : V → Prop}
    (hP : ∀ x, P x → T x) (hQ : ∀ x, Q x → T x) (hd : ∀ x, Q x → ¬ P x) (xs : List V) :
    countOn P xs + countOn Q xs ≤ countOn T xs := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih =>
    have hpq := hd x
    have hpt := hP x
    have hqt := hQ x
    by_cases hp : P x <;> by_cases hq : Q x <;> by_cases ht : T x <;>
      simp_all [countOn] <;> omega

/-- The new neighbours and the original seeds supply disjoint support. -/
theorem infected_by_two {d n : Nat} (hn : 3 ≤ n) (x : Site d n) (A : Site d n → Prop)
    (hM : 7*d ≤ 8*countOn A (neighbours x))
    (hQ : d ≤ 8*countOn (qualifies x A) (neighbours x)) : round torusAdj d A 2 x := by
  apply Or.inr
  have h := count_disjoint (T := round torusAdj d A 1) (fun _ => Or.inl)
    (fun _ => qual_round x A) (fun _ h => h.2) (neighbours x)
  change countOn A (neighbours x) + countOn (qualifies x A) (neighbours x) ≤ countOn (round torusAdj d A 1) (neighbours x) at h
  have hsup := (hasSupport_iff_countOn (N := neighbours) (x := x) (neighbours_nodup hn x)).2
    (show d ≤ countOn (round torusAdj d A 1) (neighbours x) by omega)
  obtain ⟨f,hi,hf⟩ := hsup
  exact ⟨f,hi,fun i => ⟨(mem_neighbours hn _ _).mp (hf i).1,(hf i).2⟩⟩

def readsBit {d n : Nat} (x y z : Site d n) : Prop :=
  z=y ∨ (z≠x ∧ torusAdj y z)

private theorem read_near {d n : Nat} (hn : 3 ≤ n) {x y z : Site d n} (h : readsBit x y z) :
    distance z y ≤ 1 := by
  rcases h with e | ⟨_,adj⟩
  · simp [e]
  · simp [neighbour_distance_one hn ((mem_neighbours hn z y).mpr (torusAdj_symm adj))]

/-- At radius one and two, the backward bound counts even the test
vertex itself. In particular four readers suffice for the paper's bound of five. -/
theorem reads_at_most_four {d n : Nat} (hn : 3 ≤ n) (x z : Site d n) :
    countOn (fun y => readsBit x y z) (neighbours x) ≤ 4 := by
  by_cases same : z=x
  · subst z
    have h0 := countOn_congr (I := fun y => readsBit x y x) (J := fun _ => False)
      (neighbours x) (fun y hy => ⟨fun h => h.elim
        (fun e => torusAdj_irrefl x (e.symm ▸ (mem_neighbours hn x y).mp hy))
        (fun h => h.1 rfl),False.elim⟩)
    rw [h0]
    have gen (vs : List (Site d n)) : countOn (fun _ => False) vs = 0 := by
      induction vs with | nil => rfl | cons a vs ih => simpa [countOn] using ih
    simp [gen]
  · have hpos : distance z x ≠ 0 := fun e => same (distance_zero_eq z x e)
    by_cases hsmall : distance z x ≤ 2
    · have le := countOn_mono (P := fun y => readsBit x y z)
        (Q := fun y => distance z y ≠ distance z x+1)
        (fun y hy => by have hh := read_near hn hy; omega) (neighbours x)
      have hb := torus_backward hn z x
      omega
    · have zz := countOn_congr (I := fun y => readsBit x y z) (J := fun _ => False)
        (neighbours x) (fun y hy => ⟨fun h => by
          have hm := read_near hn h
          have ht := distance_triangle z y x
          have he := neighbour_distance_one hn hy
          rw [distance_symm y x] at ht
          omega,False.elim⟩)
      rw [zz]
      have gen (vs : List (Site d n)) : countOn (fun _ => False) vs = 0 := by
        induction vs with | nil => rfl | cons a vs ih => simpa [countOn] using ih
      simp [gen]

private theorem flip_ones (k : Nat) (s : Bits k) :
    ones k (fun i => !(s i)) + ones k s = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := ih (fun i => s i.succ)
    cases h : s 0 <;> simp [ones,h] <;> omega

private theorem weight_flip (k : Nat) (E : Bits k → Prop) :
    weight 1 1 k (fun s => E (fun i => !(s i))) = weight 1 1 k E := by
  induction k with
  | zero =>
    apply weight_congr
    intro s
    have he : (fun i => !(s i)) = s := funext (fun i => Fin.elim0 i)
    rw [he]
  | succ k ih =>
    have he (b : Bool) (s : Bits k) : (fun i => !(prepend b s i)) =
        prepend (!b) (fun i => !(s i)) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [weight,he,Bool.not_false,Bool.not_true,Nat.one_mul]
    rw [ih (fun s => E (prepend true s)), ih (fun s => E (prepend false s)),Nat.add_comm]

theorem fair_odd_majority (d : Nat) (hd : 0 < d) :
    2 * binomialTailWeight 1 1 (2*d-1) d = 2^(2*d-1) := by
  let k := 2*d-1
  let E (s : Bits k) := d ≤ ones k s
  have hh : weight 1 1 k (fun s => ¬ E s) = weight 1 1 k E := by
    rw [← weight_flip k E]
    apply weight_congr
    intro s
    have hf := flip_ones k s
    dsimp [E,k] at *
    omega
  have ht := weight_add_compl 1 1 k E
  rw [hh] at ht
  change 2 * weight 1 1 k E = 2^k
  simpa [Nat.two_mul] using ht

private theorem dimension_bound (d n : Nat) (hn : 2 ≤ n) : 2*d ≤ n^d := by
  cases d with
  | zero => simp
  | succ d =>
    have h : d+1 ≤ n^d := Nat.le_trans (by have := Nat.lt_two_pow_self (n := d); omega)
      (Nat.pow_le_pow_left hn d)
    simpa [Nat.pow_succ,Nat.mul_comm n] using Nat.mul_le_mul hn h

/-- Exactly a quarter of Bernoulli(1/2) inputs qualify each neighbour. -/
theorem qualifying_quarter {d n : Nat} (hn : 3 ≤ n) (hd : 0 < d) {x y : Site d n}
    (hy : y ∈ neighbours x) :
    4 * weight 1 1 (sites n d).length (fun s => qualifies x (seedsOn (sites n d) s) y) =
      2^(sites n d).length := by
  classical
  let ns := (neighbours y).erase x
  have xmem := (mem_neighbours hn y x).mpr (torusAdj_symm ((mem_neighbours hn x y).mp hy))
  have len : ns.length = 2*d-1 := by simpa [ns,neighbours_length] using List.length_erase_of_mem xmem
  have hmem (z : Site d n) : z ∈ ns ↔ otherAdj x y z := by
    rw [List.Nodup.mem_erase_iff (neighbours_nodup hn y),mem_neighbours hn y z]
    exact and_comm
  have hf := firstRoundWeight_eq (otherAdj x) d y ns hmem (List.Nodup.erase _ (neighbours_nodup hn y))
    (fun e => torusAdj_irrefl y ((hmem y).mp e).1) 1 1
  change 4 * firstRoundWeight (otherAdj x) d y 1 1 = _
  rw [hf,len,Nat.one_mul]
  have htail := fair_odd_majority d hd
  have hdim := dimension_bound d n (by omega)
  rw [sites_length]
  change 4*(binomialTailWeight 1 1 (2*d-1) d * 2^(n^d-(2*d-1+1))) = _
  calc
    _ = (2*(2*binomialTailWeight 1 1 (2*d-1) d))*2^(n^d-(2*d-1+1)) := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
    _ = _ := by
      rw [htail,← Nat.pow_succ',← Nat.pow_add]
      congr 1
      omega

open Classical in
noncomputable def mask {d n : Nat} (x : Site d n) (i : Fin (neighbours x).length) :
    Bits (sites n d).length :=
  fun j => decide (readsBit x (neighbours x)[i] (sites n d)[j])

open Classical in
noncomputable def indicator {d n : Nat} (x : Site d n) (i : Fin (neighbours x).length)
    (s : Bits (sites n d).length) :=
  decide (qualifies x (seedsOn (sites n d) s) (neighbours x)[i])

theorem read_bound {d n : Nat} (hn : 3 ≤ n) (x : Site d n) (j : Fin (sites n d).length) :
    ones (neighbours x).length (fun i => mask x i j) ≤ 5 := by
  classical
  rw [show (fun i => mask x i j) =
      (fun i : Fin (neighbours x).length => decide (readsBit x (neighbours x)[i] (sites n d)[j])) by rfl,
    ones_on_list (fun y => decide (readsBit x y (sites n d)[j])) (neighbours x)]
  simp only [decide_eq_true_eq]
  exact Nat.le_trans (reads_at_most_four hn _ _) (by decide)

theorem uses_only {d n : Nat} (x : Site d n) (i : Fin (neighbours x).length) :
    UsesOnly (mask x i) (indicator x i) := by
  classical
  intro s t hagrees
  let y := (neighbours x)[i]
  have same (z : Site d n) (hz : readsBit x y z) :
      seedsOn (sites n d) s z ↔ seedsOn (sites n d) t z := by
    rw [seedsOn_iff_siteIndex,seedsOn_iff_siteIndex,hagrees (siteIndex z) (by
      change decide (readsBit x y (sites n d)[siteIndex z]) = true
      exact decide_eq_true (by rw [siteIndex_spec]; exact hz))]
  have q (p₁ p₂ : Site d n → Prop) (h : ∀ z, readsBit x y z → (p₁ z ↔ p₂ z))
      (hq : qualifies x p₁ y) : qualifies x p₂ y := by
    obtain ⟨hround,hh⟩ := hq
    refine ⟨?_,fun hy => hh ((h y (Or.inl rfl)).2 hy)⟩
    rcases hround with hp | ⟨f,hi,hf⟩
    · exact (hh hp).elim
    · exact Or.inr ⟨f,hi,fun j => ⟨(hf j).1,(h _ (Or.inr ⟨(hf j).1.2,(hf j).1.1⟩)).1 (hf j).2⟩⟩
  have he : qualifies x (seedsOn _ s) y ↔ qualifies x (seedsOn _ t) y :=
    ⟨q _ _ same,q _ _ (fun z hz => (same z hz).symm)⟩
  simp only [indicator]
  exact decide_eq_decide.mpr he

private theorem successes_eq {d n : Nat} (x : Site d n) (s : Bits (sites n d).length) :
    successes (indicator x) s = countOn (qualifies x (seedsOn (sites n d) s)) (neighbours x) := by
  classical
  simpa only [successes,indicator,decide_eq_true_eq] using
    ones_on_list (fun y => decide (qualifies x (seedsOn (sites n d) s) y)) (neighbours x)

/-- The read-five lower tail after substituting the actual torus masks
and exact quarter marginals. -/
theorem few_qualifiers {d n : Nat} (hn : 3 ≤ n) (hd : 0 < d) (x : Site d n) :
    2^(2*d) * (weight 1 1 (sites n d).length (fun s =>
      8*countOn (qualifies x (seedsOn (sites n d) s)) (neighbours x) < d))^80 ≤
      (2^(sites n d).length)^80 := by
  classical
  let cutoff := d/8
  have hh := quarter_read_five 1 1 (sites n d).length (neighbours x).length cutoff
    (by decide) (by rw [neighbours_length]; dsimp [cutoff]; omega)
    (mask x) (indicator x) (uses_only x) (read_bound hn x) (fun i => by
      simpa only [indicator,decide_eq_true_eq] using
        (Nat.le_of_eq (qualifying_quarter hn hd (List.getElem_mem i.isLt (l := neighbours x))).symm))
  rw [← neighbours_length x]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (weight_mono ?_) 80)) hh
  intro s hs
  rw [successes_eq]
  dsimp only [cutoff]
  omega

private theorem scaled_expect (m k : Nat) (f : Bits k → Nat) :
    weightedValue 1 1 k (fun s => m*f s) = m*weightedValue 1 1 k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [weightedValue,ih,Nat.one_mul,Nat.mul_add]

private theorem tilted_moment (k : Nat) : weightedValue 1 1 k (atom 3 4 k) = 7^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [weightedValue,Nat.one_mul]
    change weightedValue 1 1 k (fun s => 4*atom 3 4 k s) +
      weightedValue 1 1 k (fun s => 3*atom 3 4 k s) = 7^(k+1)
    rw [scaled_expect,scaled_expect,ih,Nat.pow_succ]
    omega

private theorem fair_initial_tail (d : Nat) :
    2^d * (weight 1 1 (2*d) (fun s => 8*ones (2*d) s < 7*d))^80 ≤ (2^(2*d))^80 := by
  let r := (7*d)/8
  let H := weight 1 1 (2*d) (fun s => 8*ones (2*d) s < 7*d)
  let z := 3^r*4^(2*d-r)
  have hb : H*z ≤ 7^(2*d) := by
    rw [← tilted_moment]
    apply weighted_markov
    intro s hs
    rw [atom_eq]
    apply tilt_down (by decide)
    · dsimp [r] at *
      omega
    · dsimp [r]
      omega
  let G := 3^70*4^90
  have rise : G^d ≤ z^80 := by
    have h := tilt_down (l := 160*d) (t := 3) (u := 4) (r := 70*d) (z := 80*r)
      (by decide) (by dsimp [r]; omega) (by omega)
    rw [show 160*d-70*d=90*d by omega,show 160*d-80*r=80*(2*d-r) by dsimp [r]; omega] at h
    simp only [G,z,Nat.mul_pow,← Nat.pow_mul]
    simpa only [Nat.mul_comm 80 r,Nat.mul_comm 80 (2*d-r)] using h
  have hp := Nat.pow_le_pow_left hb 80
  rw [Nat.mul_pow] at hp
  have coarse : H^80*G^d ≤ (7^160)^d := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ rise)
    apply Nat.le_trans hp (Nat.le_of_eq ?_)
    simp only [← Nat.pow_mul]
    congr 1
    omega
  have num : 2*(7^160) ≤ (2^160)*G := by decide
  change 2^d*H^80 ≤ (2^(2*d))^80
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=d) (by decide : 0<G))
  calc
    _ = 2^d*(H^80*G^d) := by ac_rfl
    _ ≤ 2^d*(7^160)^d := Nat.mul_le_mul_left _ coarse
    _ = (2*7^160)^d := (Nat.mul_pow ..).symm
    _ ≤ ((2^160)*G)^d := Nat.pow_le_pow_left num d
    _ = _ := by
      rw [Nat.mul_pow]
      simp only [← Nat.pow_mul]
      congr 2 <;> omega

/-- Bound for the other exceptional event, the initial support below 7d/8. -/
theorem few_initial {d n : Nat} (hn : 3 ≤ n) (x : Site d n) :
    2^d * (weight 1 1 (sites n d).length (fun s =>
      8*countOn (seedsOn (sites n d) s) (neighbours x) < 7*d))^80 ≤
      (2^(sites n d).length)^80 := by
  let L := (neighbours x).length
  let K := (sites n d).length
  let f (i : Fin L) := siteIndex (neighbours x)[i]
  let E (u : Bits L) := 8 * ones L u < 7*d
  have same (s : Bits K) : ones L (fun i => s (f i)) = countOn (seedsOn _ s) (neighbours x) := by
    apply (ones_on_list (fun y => s (siteIndex y)) (neighbours x)).trans
    exact countOn_congr _ (fun y _ => (seedsOn_iff_siteIndex y s).symm)
  have hp := weight_projection 1 1 L K f (sample_indices_injective _ (neighbours_nodup hn x)) E
  have eq : weight 1 1 K (fun s => 8*countOn (seedsOn _ s) (neighbours x)<7*d) =
      weight 1 1 L E * 2^(K-L) := by
    rw [← hp]
    exact weight_congr (by intro s; dsimp [E]; rw [same])
  have lens : L=2*d := neighbours_length x
  have size : L≤K := by dsimp [K]; rw [sites_length,lens]; exact dimension_bound d n (by omega)
  have hloc : 2^d*(weight 1 1 L E)^80 ≤ (2^L)^80 := by
    unfold E
    rw [lens]
    exact fair_initial_tail d
  change 2^d * (weight 1 1 K _)^80 ≤ (2^K)^80
  rw [eq,Nat.mul_pow,← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hloc)
  apply Nat.le_of_eq
  rw [← Nat.mul_pow,← Nat.pow_add,show L+(K-L)=K by omega]

theorem unpower {d X W : Nat} (h : 2^d*X^80 ≤ W^80) : X*2^(d/80) ≤ W := by
  apply (Nat.pow_le_pow_iff_left (n := 80) (by decide)).mp
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm (X^80)]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.div_mul_le_self d 80))) h

/-- Every site of every torus of side at least three at p=1/2 has two-round
survival probability at most `2 * 2^(-floor(d/80))`. -/
theorem survival_by_two {d n : Nat} (hn : 3 ≤ n) (hd : 0 < d) (x : Site d n) :
    weight 1 1 (sites n d).length (fun s => ¬round torusAdj d (seedsOn _ s) 2 x) *
      2^(d/80) ≤ 2*2^(sites n d).length := by
  let K := (sites n d).length
  let P (s : Bits K) := 8*countOn (seedsOn _ s) (neighbours x) < 7*d
  let Q (s : Bits K) := 8*countOn (qualifies x (seedsOn _ s)) (neighbours x) < d
  have incl (s : Bits K) (hs : ¬ round torusAdj d (seedsOn _ s) 2 x) : P s ∨ Q s := by
    by_cases hm : P s
    · exact Or.inl hm
    · apply Or.inr
      apply Classical.byContradiction
      intro hq
      exact hs (infected_by_two hn x _ (Nat.le_of_not_lt hm) (Nat.le_of_not_lt hq))
  have hp := unpower (few_initial hn x)
  have hq := unpower (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show d≤2*d by omega))) (few_qualifiers hn hd x))
  have hu := Nat.le_trans (weight_mono (a:=1) (b:=1) incl) (weight_union_le 1 1 K P Q)
  apply Nat.le_trans (Nat.mul_le_mul_right _ hu)
  rw [Nat.add_mul]
  change weight 1 1 K P * 2^(d/80) ≤ 2^K at hp
  change weight 1 1 K Q * 2^(d/80) ≤ 2^K at hq
  change weight 1 1 K P * 2^(d/80) + weight 1 1 K Q * 2^(d/80) ≤ 2*2^K
  omega

theorem polynomial_absorbed (d : Nat) (hd : 286720 ≤ d) :
    (2*d+1)^112*2 ≤ 2^(d/80) := by
  have growth (k : Nat) : 17920*(33+k)+1 ≤ 2^(31+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 31+(k+1)=(31+k)+1 by omega,Nat.pow_succ]
      omega
  let m := d/8960
  have hm : 32 ≤ m := by dsimp [m]; omega
  have hstart := growth (m-32)
  have he₁ : 33+(m-32)=m+1 := by omega
  have he₂ : 31+(m-32)=m-1 := by omega
  rw [he₁,he₂] at hstart
  have bnd : 2*d+1 ≤ 2^(m-1) := Nat.le_trans (by dsimp [m]; omega) hstart
  calc
    _ ≤ (2^(m-1))^112*2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bnd _)
    _ = 2^((m-1)*112+1) := by rw [Nat.pow_succ 2 ((m-1)*112),Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [m]; omega)

/-- At density 1/2 the torus fails with probability at most `4^(-d)`,
uniformly in the side `n≥3` for every `d≥286720`. This proves the torus
assertion at density 1/2 from Proposition 3.6, with an explicit cutoff. -/
theorem torus_half_failure {d n : Nat} (hd : 286720 ≤ d) (hn : 3 ≤ n) :
    weight 1 1 (sites n d).length (fun s => ¬fillEvent torusAdj s) * 4^d ≤ 2^(n^d) := by
  let W := weight 1 1 (sites n d).length (fun s => ¬fillEvent torusAdj s)
  let T := 2^(n^d)
  let B := 2*d+1
  let M := B^112
  let R := TorusSurvival.diameterBound d n
  have hp : 0 < B := by dsimp [B]; omega
  have site (x : Site d n) :
      weight 1 1 (sites n d).length (fun s => ¬round torusAdj d (seedsOn _ s) 2 x)*M ≤
        2^(sites n d).length := by
    let H := weight 1 1 (sites n d).length (fun s => ¬round torusAdj d (seedsOn _ s) 2 x)
    have hz := survival_by_two hn (by omega) x
    have hmore := Nat.le_trans (Nat.mul_le_mul_left H (polynomial_absorbed d hd)) hz
    apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
    exact Nat.le_trans (Nat.le_of_eq (by dsimp only [H,B,M]; ac_rfl)) hmore
  have hh : W^16*M^R ≤ (n^d*T)^16 := by
    have bound := TorusSurvival.torus_path_bound 1 1 d n 2 1 M hn (by decide)
      (by decide) (Nat.pow_pos hp) (by
        rw [Nat.mul_one,← Nat.pow_mul]
        exact Nat.pow_le_pow_right hp (by decide : (2*2)*4 ≤ 112))
      (fun x => by simpa only [Nat.mul_one] using site x)
    simpa only [Nat.one_pow,Nat.mul_one] using bound
  have dr : d ≤ 2*R := by
    have h := Nat.le_max_left ((d+1)/2) (n/2)
    dsimp [R,TorusSurvival.diameterBound]
    omega
  have cost : n^d*4^d ≤ B^(7*R) := by
    have c₁ := TorusSurvival.volume_cost d n (by omega) hn
    have c₂ : 2^d ≤ B^(2*R) := Nat.le_trans (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
      (Nat.pow_le_pow_right hp dr)
    calc
      _ = (n^d*2^d)*2^d := by rw [show 4=2*2 by decide,Nat.mul_pow,Nat.mul_assoc]
      _ ≤ B^(5*R)*B^(2*R) := Nat.mul_le_mul c₁ c₂
      _ = _ := by rw [← Nat.pow_add]; congr 1 <;> omega
  have hcost : (n^d*4^d)^16 ≤ M^R := by
    apply Nat.le_trans (Nat.pow_le_pow_left cost 16)
    dsimp only [M]
    rw [← Nat.pow_mul,← Nat.pow_mul,show 7*R*16=112*R by omega]
    exact Nat.le_refl _
  have h := Nat.le_trans (Nat.mul_le_mul_left (W^16) hcost) hh
  change W*4^d ≤ T
  apply (Nat.pow_le_pow_iff_left (n:=16) (by decide)).mp
  apply Nat.le_of_mul_le_mul_right (c := (n^d)^16) _ (Nat.pow_pos (Nat.pow_pos (by omega)))
  calc
    _ = W^16*((n^d*4^d)^16) := by simp only [Nat.mul_pow]; ac_rfl
    _ ≤ (n^d*T)^16 := h
    _ = _ := by rw [Nat.mul_pow,Nat.mul_comm]

end Bootstrap.TwoRounds
