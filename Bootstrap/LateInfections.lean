import Bootstrap.Concentration
import Bootstrap.Box

/-! Localization of the component of new infections in Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Witness Backward

def New {d n : Nat} (A : Site d n → Prop) (x : Site d n) :=
  closure torusAdj d A x ∧ ¬ A x

/-- Reachability restricted to the component of newly infected sites. -/
inductive Joined {d n : Nat} (A : Site d n → Prop) (x : Site d n) : Site d n → Prop
  | root : New A x → Joined A x x
  | step : Joined A x y → torusAdj y z → New A z → Joined A x z

theorem joined_new {d n : Nat} {A : Site d n → Prop} {x y : Site d n}
    (h : Joined A x y) : New A y := by cases h <;> assumption

private theorem crosses_radius {d n : Nat} (hn : 3≤n) {A : Site d n → Prop}
    {x y : Site d n} (path : Joined A x y) (j : Nat) (dist : j≤distance x y) :
    ∃ z, Joined A x z ∧ distance x z=j := by
  induction path with
  | root hs =>
    refine ⟨x,.root hs,?_⟩
    simp at dist
    simpa using dist.symm
  | @step u v tail edge new ih =>
    by_cases hj : j≤distance x u
    · exact ih hj
    · refine ⟨v,.step tail edge new,?_⟩
      have hh := distance_triangle x u v
      have he := neighbour_distance_one hn ((mem_neighbours hn u v).mpr edge)
      omega

/-- A path reaching radius `(2a+1)M` visits all `M+1` radii
`0,2a+1,...,(2a+1)M`. Radius-`a` balls covering those sites need
distinct centres. Here `centres` may list all marked sites in the enlarged
ball, whether or not they belong to the component. -/
theorem component_stays_inside {d n a M : Nat} (hn : 3≤n) {A : Site d n → Prop}
    (x : Site d n) (centres : List (Site d n)) (cap : centres.length≤M)
    (cover : ∀ z, Joined A x z → distance x z≤(2*a+1)*M →
      ∃ c, c ∈ centres ∧ distance z c≤a) :
    ∀ y, Joined A x y → distance x y < (2*a+1)*M := by
  classical
  intro y hy
  apply Nat.lt_of_not_ge
  intro reaches
  let B := 2*a+1
  have pick (i : Fin (M+1)) : ∃ j : Fin centres.length,
      ∃ z, distance x z=B*i.val ∧ distance z centres[j]≤a := by
    have hrad : B*i.val≤B*M := Nat.mul_le_mul_left _ (by have := i.isLt; omega)
    obtain ⟨z,hz,dd⟩ := crosses_radius hn hy (B*i.val) (Nat.le_trans hrad reaches)
    obtain ⟨v,hv,hh⟩ := cover z hz (by rw [dd]; exact hrad)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
    exact ⟨j,z,dd,show distance z (centres.get j)≤a from hj.symm ▸ hh⟩
  let index := fun i => Classical.choose (pick i)
  let slot := fun i => (index i).castLE cap
  apply Box.no_injection_succ M slot
  intro i j he
  have eqidx : index i=index j := Fin.ext (congrArg (fun q : Fin M => q.val) he)
  obtain ⟨v,vd,vc⟩ := Classical.choose_spec (pick i)
  obtain ⟨w,wd,wc⟩ := Classical.choose_spec (pick j)
  change distance v centres[index i]≤a at vc
  change distance w centres[index j]≤a at wc
  rw [← eqidx] at wc
  let c := centres[index i]
  have dvw := distance_triangle x v w
  have dwv := distance_triangle x w v
  have dv := distance_triangle v c w
  have dw := distance_triangle w c v
  have cv : distance c v≤a := by rw [distance_symm]; exact vc
  have cw : distance c w≤a := by rw [distance_symm]; exact wc
  change distance v c≤a at vc
  change distance w c≤a at wc
  apply Fin.ext
  by_cases hij : i.val<j.val
  · have h := Nat.mul_le_mul_left B (show i.val+1≤j.val by omega)
    rw [Nat.mul_succ] at h
    dsimp only [B] at *
    omega
  · by_cases hji : j.val<i.val
    · have h := Nat.mul_le_mul_left B (show j.val+1≤i.val by omega)
      rw [Nat.mul_succ] at h
      dsimp only [B] at *
      omega
    · omega

/-- Under the local good event all new infections in the component are
themselves near-threshold sites, and the component contains at most the
listed `M` sites. -/
theorem component_in_centres {d n a M G : Nat} (hn : 3≤n) (hG : M≤G)
    {A : Site d n → Prop} (x : Site d n) (centres : List (Site d n)) (cap : centres.length≤M)
    (cover : ∀ z, Joined A x z → distance x z≤(2*a+1)*M →
      ∃ c, c ∈ centres ∧ distance z c≤a)
    (listed : ∀ z, distance x z < (2*a+1)*M →
      d-G≤countOn A (neighbours z) → z ∈ centres) :
    ∀ y, Joined A x y → d-G≤countOn A (neighbours y) ∧ y ∈ centres := by
  have loc := component_stays_inside hn x centres cap cover
  have inductionBound (t : Nat) : ∀ y, Joined A x y → round torusAdj d A t y →
      d-G≤countOn A (neighbours y) ∧ y∈centres := by
    induction t with
    | zero => intro y hy seed; exact False.elim ((joined_new hy).2 seed)
    | succ t ih =>
      intro y hy step
      rcases step with prev | support
      · exact ih y hy prev
      · let D := fun z=>round torusAdj d A t z ∧ ¬A z
        have num := (torus_support_iff_count hn (round torusAdj d A t) y).mp support
        have split := countOn_cover (P:=round torusAdj d A t) (Q:=A) (R:=D)
          (fun z hz=>by by_cases h : A z; exact .inl h; exact .inr ⟨hz,h⟩) (neighbours y)
        have few := Concentration.transfer_count y (P:=D) (Q:=fun _=>True)
          (ys:=centres) (neighbours_nodup hn y) (fun z hz hd => by
            have hnew : New A z := ⟨⟨t,hd.1⟩,hd.2⟩
            have path := Joined.step hy ((mem_neighbours hn y z).mp hz) hnew
            exact ⟨(ih z path hd.1).2,trivial⟩)
        rw [Concentration.count_true] at few
        have thresh : d-G ≤ countOn A (neighbours y) := by omega
        exact ⟨thresh,listed y (loc y hy) thresh⟩
  intro y hy
  obtain ⟨t,ht⟩ := (joined_new hy).1
  exact inductionBound t y hy ht

private theorem component_has_first {d n : Nat} {A : Site d n → Prop}
    {x : Site d n} (hx : New A x) :
    ∃ y, Joined A x y ∧ round torusAdj d A 1 y := by
  have early (t : Nat) : ∀ z, Joined A x z → round torusAdj d A t z →
      ∃ y, Joined A x y ∧ round torusAdj d A 1 y := by
    induction t with
    | zero => intro z hz seed; exact False.elim ((joined_new hz).2 seed)
    | succ t ih =>
      intro z hz hstep
      rcases hstep with prev | support
      · exact ih z hz prev
      · by_cases h : ∃ v, torusAdj z v ∧ round torusAdj d A t v ∧ ¬A v
        · obtain ⟨v,hv,hprev,healthy⟩ := h
          exact ih v (.step hz hv ⟨⟨t,hprev⟩,healthy⟩) hprev
        · obtain ⟨f,inj,all⟩ := support
          refine ⟨z,hz,Or.inr ⟨f,inj,fun j=>⟨(all j).1,?_⟩⟩⟩
          apply Classical.byContradiction
          intro notseed
          exact h ⟨f j,(all j).1,(all j).2,notseed⟩
  obtain ⟨t,ht⟩ := hx.1
  exact early t x (.root hx) ht

private theorem two_members {V : Type} (xs : List V) (cap : xs.length≤2)
    {x y z : V} (hx : x ∈ xs) (hy : y ∈ xs) (hz : z ∈ xs) (hne : y≠x) : z=x ∨ z=y := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    cases xs with
    | nil => simp_all
    | cons b xs =>
      cases xs with
      | nil => simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz; grind
      | cons c xs => simp [List.length_cons] at cap

private theorem support_at_some_time {d n : Nat} {A : Site d n → Prop}
    {x : Site d n} (hx : New A x) : ∃ t, HasSupport torusAdj (round torusAdj d A t) d x := by
  obtain ⟨⟨t,hr⟩,notseed⟩ := hx
  induction t with
  | zero => exact False.elim (notseed hr)
  | succ t ih =>
    rcases hr with prev | support
    · exact ih prev
    · exact ⟨t,support⟩

/-- The two-site event contributing to the leading post-first-round density.
The first site starts with exactly `d-1` seed neighbours and the second
with at least `d`. Both centres must initially be healthy. -/
def PairEvent {d n : Nat} (A : Site d n → Prop) (x y : Site d n) : Prop :=
  torusAdj x y ∧ ¬A x ∧ ¬A y ∧ countOn A (neighbours x)+1=d ∧ d≤countOn A (neighbours y)

/-- On the good two-centre event a late infection must be caused by an
adjacent first-round infection. -/
theorem late_implies_pair {d n : Nat} (hn : 3≤n) {A : Site d n → Prop}
    (x : Site d n) (late : closure torusAdj d A x ∧ ¬round torusAdj d A 1 x)
    (xs : List (Site d n)) (cap : xs.length≤2) (inside : ∀ z, Joined A x z → z∈xs) :
    ∃ y, PairEvent A x y := by
  have hx : New A x := ⟨late.1,fun h=>late.2 (Or.inl h)⟩
  obtain ⟨y,hy,first⟩ := component_has_first hx
  have hne : y≠x := fun h=>late.2 (h ▸ first)
  have ys := (joined_new hy).2
  have only (z : Site d n) (hz : Joined A x z) : z=x ∨ z=y :=
    two_members xs cap (inside x (.root hx)) (inside y hy) (inside z hz) hne
  have yd : d≤countOn A (neighbours y) :=
    (torus_support_iff_count hn A y).mp (first.resolve_left ys)
  obtain ⟨t,support⟩ := support_at_some_time hx
  have old (z) (edge : torusAdj x z) (prev : round torusAdj d A t z) : A z ∨ z=y := by
    by_cases seed : A z
    · exact .inl seed
    · have znew : New A z := ⟨⟨t,prev⟩,seed⟩
      have same := only z (.step (.root hx) edge znew)
      have hdiff : z≠x := fun e=>torusAdj_irrefl x (e ▸ edge)
      exact .inr (same.resolve_left hdiff)
  have adj : torusAdj x y := by
    apply Classical.byContradiction
    intro nope
    obtain ⟨f,inj,all⟩ := support
    exact late.2 (Or.inr ⟨f,inj,fun j=>⟨(all j).1,
      (old _ (all j).1 (all j).2).resolve_right (fun e=>nope (e ▸ (all j).1))⟩⟩)
  have small : countOn A (neighbours x)<d := Nat.lt_of_not_ge (fun h=>
    late.2 (Or.inr ((torus_support_iff_count hn A x).mpr h)))
  have inc := countOn_cover (P:=round torusAdj d A t) (Q:=A)
    (R:=fun z=>torusAdj x z ∧ z=y ∨ ¬torusAdj x z)
    (fun z prev=>by by_cases hz : torusAdj x z
                    · exact (old z hz prev).imp_right (fun e=>Or.inl ⟨hz,e⟩)
                    · exact Or.inr (Or.inr hz)) (neighbours x)
  have one := Concentration.transfer_count x
    (P:=fun z=>torusAdj x z ∧ z=y ∨ ¬torusAdj x z) (Q:=fun _=>True)
    (ys:=[y]) (neighbours_nodup hn x) (fun z hz hp=>by
      have eq := (hp.resolve_right (fun notadj=>notadj ((mem_neighbours hn x z).mp hz))).2
      exact ⟨by simp [eq],trivial⟩)
  rw [Concentration.count_true] at one
  have must := (torus_support_iff_count hn _ x).mp support
  have degree : countOn A (neighbours x)+1=d := by
    change _ ≤ 1 at one
    omega
  exact ⟨y,adj,hx.2,ys,degree,yd⟩

theorem gain_of_extra {V : Type} (P : V → Prop) (y : V) (xs : List V)
    (hy : y∈xs) (none : ¬P y) :
    countOn P xs+1 ≤ countOn (fun z=>P z ∨ z=y) xs := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    by_cases he : x=y
    · subst x
      have h := countOn_mono (P:=P) (Q:=fun z=>P z ∨ z=y) (fun _ q=>Or.inl q) xs
      simp [countOn,none]; omega
    · have ht := ih ((List.mem_cons.mp hy).resolve_left (Ne.symm he))
      by_cases hp : P x <;> simp [countOn,he,hp] <;> omega

/-- Every contributing pair infects the first site exactly in round two,
independently of the state elsewhere. -/
theorem pair_infects_round_two {d n : Nat} (hn : 3≤n) {A : Site d n → Prop}
    {x y : Site d n} (pair : PairEvent A x y) :
    round torusAdj d A 2 x ∧ ¬round torusAdj d A 1 x := by
  obtain ⟨edge,hx,hy,dx,dy⟩ := pair
  have y1 : round torusAdj d A 1 y := Or.inr ((torus_support_iff_count hn A y).mpr dy)
  have gain := gain_of_extra A y (neighbours x) ((mem_neighbours hn x y).mpr edge) hy
  have h := countOn_mono (P:=fun z=>A z ∨ z=y) (Q:=round torusAdj d A 1)
    (fun z hp=>hp.elim (fun seed=>Or.inl seed) (fun eq=>eq.symm ▸ y1)) (neighbours x)
  refine ⟨Or.inr ((torus_support_iff_count hn (round torusAdj d A 1) x).mpr (Nat.le_trans (Nat.le_of_eq dx.symm) (Nat.le_trans gain h))),?_⟩
  intro infected
  have hd := (torus_support_iff_count hn A x).mp (infected.resolve_left hx)
  omega

end Bootstrap.LateInfections
