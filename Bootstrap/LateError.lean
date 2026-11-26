import Bootstrap.AdjacentProbability
import Bootstrap.Multiscale

/-! Finite error for summing the adjacent-pair contributions in Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward

def AfterOne {d n : Nat} (A : Site d n → Prop) (x : Site d n) : Prop :=
  closure torusAdj d A x ∧ ¬round torusAdj d A 1 x

/-- Exceptional event that the component cannot be covered by two sites. -/
def LargeComponent {d n : Nat} (A : Site d n → Prop) (x : Site d n) : Prop :=
  ¬ ∃ xs : List (Site d n), xs.length ≤ 2 ∧ ∀ y, Joined A x y → y ∈ xs

private theorem count_pos {V : Type} (P : V → Prop) (xs : List V) :
    0<countOn P xs ↔ ∃ y, y∈xs ∧ P y := by
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih =>
    by_cases hx : P x
    · simp [countOn,hx,List.mem_cons]
      omega
    · simp only [countOn,hx,↓reduceIte,Nat.zero_add,ih,List.mem_cons]
      grind

private theorem pair_joined {d n : Nat} (hn : 3≤n) {A : Site d n → Prop} {x y : Site d n}
    (hp : PairEvent A x y) : Joined A x y := by
  have ht := pair_infects_round_two hn hp
  exact .step (.root ⟨⟨2,ht.1⟩,hp.2.1⟩) hp.1
    ⟨⟨1,Or.inr ((torus_support_iff_count hn A y).mpr hp.2.2.2.2)⟩,hp.2.2.1⟩

private theorem pair_unique {d n : Nat} (hn : 3≤n) {A : Site d n → Prop} {x y z : Site d n}
    (small : ¬LargeComponent A x) (hy : PairEvent A x y) (hz : PairEvent A x z) : z=y := by
  classical
  obtain ⟨xs,hcap,inside⟩ := Classical.byContradiction (fun h=>small h)
  have hx := pair_infects_round_two hn hy
  have xx:= inside x (.root ⟨⟨2,hx.1⟩,hy.2.1⟩)
  have yy:= inside y (pair_joined hn hy)
  have zz:= inside z (pair_joined hn hz)
  have yx : y≠x := fun h=>torusAdj_irrefl x (h ▸ hy.1)
  have zx : z≠x := fun h=>torusAdj_irrefl x (h ▸ hz.1)
  cases xs with
  | nil => simp at xx
  | cons a xs =>
    cases xs with
    | nil => simp_all
    | cons b xs =>
      cases xs with
      | nil => simp only [List.mem_cons,List.not_mem_nil,or_false] at xx yy zz; grind
      | cons c xs => simp [List.length_cons] at hcap

private theorem expected_pairs {d n : Nat} (x : Site d n) (a b P : Nat)
    (uniform : ∀ y∈neighbours x, weight a b (sites n d).length
      (fun s=>PairEvent (seedsOn (sites n d) s) x y) = P) :
    moment a b (sites n d).length (fun s=>countOn (PairEvent (seedsOn (sites n d) s) x)
      (neighbours x)) = 2*d*P := by
  classical
  have gen (vs : List (Site d n)) (h : ∀ y∈vs, weight a b (sites n d).length
      (fun s=>PairEvent (seedsOn (sites n d) s) x y) = P) :
      moment a b (sites n d).length (fun s=>countOn (PairEvent (seedsOn (sites n d) s) x)
        vs) = vs.length*P := by
    induction vs with
    | nil => simp [countOn]
    | cons y ys ih =>
      simp only [countOn,moment_add,←weight_eq_moment,h y (by simp),List.length_cons,Nat.succ_mul,
        ih (fun z hz=>h z (List.mem_cons_of_mem y hz)),Nat.add_comm P]
  rw [gen _ uniform,neighbours_length]

/-- Two-sided finite error, before the exceptional-event estimate. Here
`P` is the exact mass of any one oriented edge, supplied by
`adjacent_pair_weight`. The upper error is at most the weight of a
three-or-more-site component. The lower error is at most its weight
times the number of possible neighbours. -/
theorem late_pair_error {d n : Nat} (hn : 3≤n) (x : Site d n) (a b P : Nat)
    (uniform : ∀ y, torusAdj x y → weight a b (sites n d).length
       (fun s=>PairEvent (seedsOn (sites n d) s) x y)=P) :
    let W := weight a b (sites n d).length
    let L := W (fun s=>AfterOne (seedsOn (sites n d) s) x)
    let B := W (fun s=>LargeComponent (seedsOn (sites n d) s) x)
    L ≤ 2*d*P + B ∧ 2*d*P ≤ L + 2*d*B := by
  classical
  let k := (sites n d).length
  let L (s : Bits k) := AfterOne (seedsOn (sites n d) s) x
  let B (s : Bits k) := LargeComponent (seedsOn (sites n d) s) x
  let C (s : Bits k) := countOn (PairEvent (seedsOn (sites n d) s) x) (neighbours x)
  have mean : moment a b k C=2*d*P := expected_pairs x a b P (fun y hy=>uniform y ((mem_neighbours hn x y).mp hy))
  have first (s : Bits k) : (if L s then 1 else 0) ≤ C s + (if B s then 1 else 0) := by
    by_cases h : L s
    · by_cases big : B s
      · simp [h,big]
      · obtain ⟨vs,cap,inside⟩:= Classical.byContradiction (fun hv=>big hv)
        obtain ⟨y,hp⟩ := late_implies_pair hn x h vs cap inside
        have pos : 0<C s := (count_pos _ _).mpr ⟨y,(mem_neighbours hn x y).mpr hp.1,hp⟩
        simpa [h,big] using pos
    · simp [h]
  have second (s : Bits k) : C s ≤ (if L s then 1 else 0) + (2*d)*(if B s then 1 else 0) := by
    by_cases big : B s
    · have h := countOn_mono (P:=PairEvent (seedsOn (sites n d) s) x) (Q:=fun _=>True)
        (fun _ _=>trivial) (neighbours x)
      rw [Concentration.count_true,neighbours_length] at h
      simp only [big,↓reduceIte,Nat.mul_one]
      exact Nat.le_trans h (Nat.le_add_left _ _)
    · by_cases pos : 0<C s
      · obtain ⟨y,_,hp⟩ := (count_pos _ _).mp pos
        have uniq := Concentration.transfer_count x (P:=PairEvent (seedsOn (sites n d) s) x)
          (Q:=fun _=>True) (ys:=[y]) (neighbours_nodup hn x)
          (fun z _ hz=>⟨by simp [pair_unique hn big hp hz],trivial⟩)
        have ht := pair_infects_round_two hn hp
        have late : L s := ⟨⟨2,ht.1⟩,ht.2⟩
        simpa [late,big,Concentration.count_true] using uniq
      · have z : C s=0 := by omega
        simp [z]
  have lo:=moment_mono (a:=a) (b:=b) first
  have hi:=moment_mono (a:=a) (b:=b) second
  rw [moment_add,mean,←weight_eq_moment,←weight_eq_moment] at lo
  rw [moment_add,mean,moment_const_mul,←weight_eq_moment,←weight_eq_moment] at hi
  exact ⟨lo,hi⟩

/-- Numerator for an oriented adjacent-pair contribution under the full
canonical seed law. -/
noncomputable def edgeTerm (a b n d : Nat) :=
  let tau : Nat := if n=3 then 1 else 0
  let m := 2*d-1-tau
  b^2 * weightedValue a b tau (fun s=>pairPrivateWeight a b d m (ones tau s)) *
    (a+b)^(n^d-(tau+m+m+2))

/-- The actual torus masses in the two-sided error bound. All three weights
have the same denominator `(a+b)^(n^d)`. -/
theorem canonical_late_pair_error {d n : Nat} (hn : 3≤n) (x : Site d n) (a b : Nat) :
    let W := weight a b (sites n d).length
    let L := W (fun s=>AfterOne (seedsOn (sites n d) s) x)
    let B := W (fun s=>LargeComponent (seedsOn (sites n d) s) x)
    let T := 2*d*edgeTerm a b n d
    L ≤ T + B ∧ T ≤ L + 2*d*B :=
  late_pair_error hn x a b _ (fun _ hy=>adjacent_pair_weight a b hn hy)

open Classical in
/-- All near-threshold sites in the enlarged ball around the observation site. -/
noncomputable def nearCentres {d n : Nat} (x : Site d n) (A : Site d n → Prop) (G R : Nat) :=
  (sites n d).filter (fun z=>decide (distance x z≤R ∧ d-G≤countOn A (neighbours z)))

/-- Failure of the radius-`r` covering property restricted to the component. -/
def Uncovered {d n : Nat} (x : Site d n) (A : Site d n → Prop) (G R r : Nat) : Prop :=
  ∃ z, Joined A x z ∧ distance x z≤R ∧
    ¬ ∃ c, d-G≤countOn A (neighbours c) ∧ distance z c≤r

/-- A large component requires one of the two local exceptional events in
the manuscript. -/
theorem large_requires_exception {d n : Nat} (hn : 3≤n) (x : Site d n)
    (A : Site d n → Prop) (r G : Nat) (hG : 2≤G) (big : LargeComponent A x) :
    let R := (2*r+1)*2
    Uncovered x A G R r ∨ 2 < (nearCentres x A G (R+r)).length := by
  classical
  let R := (2*r+1)*2
  let vs := nearCentres x A G (R+r)
  have mem (z) : z ∈ vs ↔ distance x z≤R+r ∧ d-G≤countOn A (neighbours z) := by
    simp [vs,nearCentres,mem_sites]
  by_cases h : Uncovered x A G R r
  · exact Or.inl h
  · apply Or.inr
    apply Nat.lt_of_not_ge
    intro cap
    apply big
    have cover (z) (hz : Joined A x z) (length : distance x z≤R) :
        ∃ c, c∈vs ∧ distance z c≤r := by
      obtain ⟨c,hc,rad⟩ := Classical.byContradiction (fun no=>h ⟨z,hz,length,no⟩)
      have hh := distance_triangle x z c
      exact ⟨c,(mem c).mpr ⟨by omega,hc⟩,rad⟩
    exact ⟨vs,cap,fun y hy=>(component_in_centres hn hG x vs cap cover
      (fun z hr hc=>(mem z).mpr ⟨by change distance x z<R at hr; omega,hc⟩) y hy).2⟩

/-- Error in terms of uncovered configurations and the third near-threshold
site in the enlarged ball. -/
theorem local_error_weight {d n : Nat} (hn : 3≤n) (x : Site d n) (a b r G : Nat) (hG : 2≤G) :
    let A := seedsOn (sites n d)
    let W := weight a b (sites n d).length
    let R := (2*r+1)*2
    W (fun s=>LargeComponent (A s) x) ≤ W (fun s=>Uncovered x (A s) G R r) +
      W (fun s=>2 < (nearCentres x (A s) G (R+r)).length) :=
  Nat.le_trans (weight_mono (fun _ h=>large_requires_exception hn x _ r G hG h)) (weight_union_le _ _ _ _ _)

private theorem mark_near_centre {d n h g : Nat} (hn : 3≤n) (A : Site d n → Prop)
    (i : Nat) (z : Site d n) (m : marks neighbours A d h g i z) :
    ∃ c, d-h*g≤countOn A (neighbours c) ∧ distance z c≤i := by
  induction i generalizing z with
  | zero => exact ⟨z,m.2,by simp⟩
  | succ i ih =>
    obtain ⟨y,hy,hm⟩ := (count_pos _ _).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) m)
    obtain ⟨c,hc,rad⟩ := ih y hm
    have step := neighbour_distance_one hn hy
    have tri := distance_triangle z y c
    exact ⟨c,hc,by omega⟩

/-- The uncovered event is contained in the terminal failure and the union
of window hits in the observation ball, exactly as used in Proposition 2.5. -/
theorem stages_uncovered {d n h g J R : Nat} (hn : 3≤n) (hh : 0<h)
    {A : Site d n → Prop} (S : Multiscale.Stages d n h g J A) (x : Site d n)
    (bad : Uncovered x A (h*g) R (h-1)) :
    S.Terminal ∨ ∃ z, distance x z≤R ∧ S.AnyHit z := by
  obtain ⟨z,hz,hr,none⟩ := bad
  have new := joined_new hz
  rcases S.infection_inclusion hn hh z new.1 with barrier | terminal | hit
  · obtain ⟨i,hi,m⟩ := (barrier_iff.mp barrier).resolve_left new.2
    obtain ⟨c,hc,rad⟩ := mark_near_centre hn A i z m
    exact False.elim (none ⟨c,hc,by omega⟩)
  · exact Or.inl terminal
  · exact Or.inr ⟨z,hr,hit⟩

end Bootstrap.LateInfections
