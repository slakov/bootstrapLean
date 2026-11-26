import Bootstrap.BlockGrowth
import Bootstrap.CubeCover

/-! The ordinary fixed-dimensional box. An internally seeded translated cube
has exactly the bare-box law, including when it touches the ambient boundary.
A sufficiently small failure probability at one cube size yields an
exponential bound for every larger rectangle of bounded aspect ratio. -/
namespace Bootstrap.InternalTail

open Faces Bernoulli BlockGrowth

/-- The lower corner is zero-based, and the upper endpoint is excluded. -/
def cube {k N : Nat} (o : Fin k → Nat) (m : Nat) (x : Site k N) : Prop :=
  ∀ i, o i ≤ (x i).val ∧ (x i).val < o i+m

def place {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (x : Site k m) : Site k N := fun i => ⟨o i+(x i).val,by have := fit i; have := (x i).isLt; omega⟩

theorem place_inj {k N m : Nat} {o : Fin k → Nat} {fit : ∀ i, o i+m ≤ N}
    {x y : Site k m} (e : place o fit x = place o fit y) : x=y := by
  funext i; apply Fin.ext
  have h := congrArg (fun v : Site k N => (v i).val) e
  change o i+(x i).val=o i+(y i).val at h; omega

private theorem place_inside {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (x : Site k m) : cube o m (place o fit x) := by
  intro i; change o i ≤ o i + _ ∧ o i + _ < o i+m
  have := (x i).isLt; omega

theorem cube_range {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (x : Site k N) : cube o m x ↔ ∃ y, place o fit y=x := by
  constructor
  · intro hx
    let y : Site k m := fun i => ⟨(x i).val-o i,by have := hx i; omega⟩
    refine ⟨y,funext fun i => Fin.ext ?_⟩
    change o i+((x i).val-o i) = (x i).val
    have := hx i; omega
  · rintro ⟨y,rfl⟩; exact place_inside o fit y

private theorem place_adj {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (x y : Site k m) : boxAdj (place o fit x) (place o fit y) ↔ boxAdj x y := by
  constructor
  · rintro ⟨i,same,step⟩
    refine ⟨i,fun j hj => Fin.ext ?_,?_⟩
    · have h := congrArg Fin.val (same j hj)
      change o j+(x j).val=o j+(y j).val at h; omega
    · dsimp only [place] at step; omega
  · rintro ⟨i,same,step⟩
    refine ⟨i,fun j hj => Fin.ext ?_,?_⟩
    · simp only [place,same j hj]
    · dsimp only [place]; omega

private theorem channel_eq (x y : Fin (0+1)) : x=y := Fin.ext (by have := x.isLt; have := y.isLt; omega)

private theorem phys_eta {k N : Nat} (z : Node k N 0) : physical 0 z.2=z :=
  Prod.ext (channel_eq _ _) rfl

/-- Every round of a cropped process agrees with the bare box on its image.
No site outside this image is reached. -/
theorem cube_round {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (s : Node k N 0 → Bool) (t : Nat) (z : Node k N 0) :
    faceProcess (cube o m) (insideBits (cube o m) s) t z ↔
      ∃ x, place o fit x=z.2 ∧ round boxAdj k (fun y => s (physical 0 (place o fit y))=true) t x := by
  let F : Site k N → Prop := cube o m
  let map := place o fit
  let A := fun y => s (physical 0 (map y))=true
  change faceProcess F (insideBits F s) t z ↔ ∃ x, map x=z.2 ∧ round boxAdj k A t x
  induction t generalizing z with
  | zero =>
    change insideBits F s z=true ↔ ∃ x, map x=z.2 ∧ A x
    constructor
    · intro h
      by_cases hz : F z.2
      · obtain ⟨x,hx⟩ := (cube_range o fit z.2).mp hz
        refine ⟨x,hx,?_⟩
        change s (physical 0 (place o fit x))=true
        simpa [hx,phys_eta,insideBits,hz] using (show s z=true by simpa [insideBits,hz] using h)
      · simp [insideBits,hz] at h
    · rintro ⟨x,hx,ha⟩
      have hz : F z.2 := (cube_range o fit z.2).mpr ⟨x,hx⟩
      change s (physical 0 (map x))=true at ha
      simpa only [insideBits,if_pos hz,hx,phys_eta] using ha
  | succ t ih =>
    constructor
    · rintro (old | ⟨⟨_,active⟩,f,inj,supp⟩)
      · obtain ⟨x,hx,hit⟩ := (ih _).mp old
        exact ⟨x,hx,Or.inl hit⟩
      · obtain ⟨x,hx⟩ := (cube_range o fit z.2).mp active
        let y (i : Fin k) := Classical.choose ((ih _).mp (supp i).2)
        have hy (i : Fin k) := Classical.choose_spec ((ih _).mp (supp i).2)
        refine ⟨x,hx,Or.inr ⟨y,?_,?_⟩⟩
        · intro i j h; apply inj
          exact Prod.ext (channel_eq _ _) ((hy i).1.symm.trans ((congrArg map h).trans (hy j).1))
        · intro i
          refine ⟨(place_adj o fit _ _).mp ?_,(hy i).2⟩
          change boxAdj (place o fit x) (map (y i))
          rw [hx,(hy i).1]
          rcases (supp i).1.2 with ⟨_,adj⟩ | ⟨bad,_⟩
          · exact adj
          · omega
    · rintro ⟨x,hx,old | ⟨f,inj,supp⟩⟩
      · exact Or.inl ((ih _).mpr ⟨x,hx,old⟩)
      · have hz : z.1.val=0 := by have := z.1.isLt; omega
        refine Or.inr ⟨⟨hz,(cube_range o fit _).mpr ⟨x,hx⟩⟩,
          fun i => physical 0 (map (f i)),fun i j e => inj i j (place_inj (fit := fit) (congrArg Prod.snd e)),?_⟩
        intro i
        refine ⟨⟨hz,Or.inl ⟨rfl,?_⟩⟩,(ih _).mpr ⟨f i,rfl,(supp i).2⟩⟩
        change boxAdj z.2 (map (f i))
        rw [←hx]; exact (place_adj o fit _ _).mpr (supp i).1

theorem cube_spans {k N m : Nat} (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N)
    (s : Node k N 0 → Bool) :
    internallySpans (cube o m) s ↔ Fills boxAdj k (fun x => s (physical 0 (place o fit x))=true) := by
  constructor
  · intro hf x
    obtain ⟨t,ht⟩ := hf (place o fit x) (place_inside o fit x)
    obtain ⟨y,hy,hit⟩ := (cube_round o fit s t _).mp ht
    exact ⟨t,place_inj hy ▸ hit⟩
  · intro hf z hz
    obtain ⟨x,hx⟩ := (cube_range o fit z).mp hz
    obtain ⟨t,hit⟩ := hf x
    exact ⟨t,(cube_round o fit s t _).mpr ⟨x,hx,hit⟩⟩

noncomputable def bareFailure (a b k m : Nat) :=
  weight a b (sites m k).length (fun s => ¬fillEvent (boxAdj (d:=k) (n:=m)) s)

theorem bare_partition (a b k m : Nat) :
    fillWeight (boxAdj (d:=k) (n:=m)) a b + bareFailure a b k m = (a+b)^(m^k) := by
  simpa only [fillWeight,bareFailure,sites_length] using
    weight_add_compl a b (sites m k).length (fillEvent boxAdj)

theorem cube_law {k N m : Nat} (a b : Nat) (o : Fin k → Nat) (fit : ∀ i, o i+m ≤ N) :
    modelWeight a b (fun s : Node k N 0 → Bool => ¬internallySpans (cube o m) s) =
      bareFailure a b k m * (a+b)^(N^k-m^k) := by
  let E (s : Node k m 0 → Bool) := ¬Fills boxAdj k (fun x => s (physical 0 x)=true)
  let map (z : Node k m 0) := physical 0 (place o fit z.2)
  have event : (fun s : Node k N 0 → Bool => ¬internallySpans (cube o m) s) =
      fun s => E (fun z => s (map z)) := by
    funext s; exact propext (not_congr (cube_spans o fit s))
  have idlaw := cell_input_law (d:=k) (k:=k) (n:=m) (ell:=0) a b Prod.snd
    (fun _ _ h => Prod.ext (channel_eq _ _) h) E
  have eq : bareFailure a b k m = modelWeight a b E := by
    unfold bareFailure
    rw [weight_congr (E := fun s => ¬fillEvent (boxAdj (d:=k) (n:=m)) s)
      (F := fun s => E (fun z => s (siteIndex z.2))) (fun s => not_congr (by
        change Fills boxAdj k (seedsOn (sites m k) s) ↔ Fills boxAdj k (fun x => s (siteIndex x)=true)
        have he : seedsOn (sites m k) s = fun x => s (siteIndex x)=true :=
          funext fun x => propext (seedsOn_iff_siteIndex x s)
        rw [he]))]
    simpa [inputCount] using idlaw
  rw [event,model_projection a b map (fun _ _ h => Prod.ext (channel_eq _ _)
    (place_inj (fit := fit) (congrArg Prod.snd h))) E,eq]
  simp [inputCount]

/-- One-scale failure bounds, uniform over all ordinary translated
rectangles with side lengths in the indicated interval. -/
def RareAt (a b k m C : Nat) : Prop :=
  ∀ {N : Nat} (lo hi : Site k N), (∀ i, m ≤ (hi i).val+1-(lo i).val) →
    (∀ i, (hi i).val+1-(lo i).val ≤ 2*m) →
    modelWeight a b (fun s : Node k N 0 → Bool => ¬internallySpans (rectangle lo hi) s) * C ≤
      (a+b)^(N^k)

/-- All translated ordinary rectangles of widths in `[m,2m]` inherit the
bare-cube failure estimate with a factor `2^k` by the corner covering. -/
theorem rareAt_from_cube {a b k m C : Nat} (hm : 0 < m)
    (base : bareFailure a b k m * (2^k*C) ≤ (a+b)^(m^k)) : RareAt a b k m C := by
  intro N lo hi lower upper
  let G := rectangle lo hi
  let o (c : Site k 2) (i : Fin k) :=
    if (c i).val = 0 then (lo i).val else (hi i).val+1-m
  have fit (c : Site k 2) (i : Fin k) : o c i+m ≤ N := by
    have h := lower i; have := (hi i).isLt
    dsimp only [o]; split <;> omega
  let F (c : Site k 2) : Site k N → Prop := cube (o c) m
  have subset (c : Site k 2) (x : Site k N) (hx : F c x) : G x := by
    intro i
    have hr := hx i; have hl := lower i
    change o c i ≤ (x i).val ∧ (x i).val < o c i+m at hr
    change (lo i).val ≤ (x i).val ∧ (x i).val ≤ (hi i).val
    dsimp only [o] at hr; split at hr <;> omega
  have cover (x : Site k N) (hx : G x) : ∃ c, F c x := by
    let c (i : Fin k) : Fin 2 := if (x i).val < (lo i).val+m then 0 else 1
    refine ⟨c,fun i => ?_⟩
    have hr := hx i; have hl := lower i; have hb := upper i
    change o c i ≤ (x i).val ∧ (x i).val < o c i+m
    by_cases h : (x i).val < (lo i).val+m <;> simp [o,c,h] <;> omega
  let E (c : Site k 2) (s : Node k N 0 → Bool) := ¬internallySpans (F c) s
  have incl : modelWeight a b (fun s : Node k N 0 → Bool => ¬internallySpans G s) ≤
      modelWeight a b (fun s => ∃ c, c ∈ sites 2 k ∧ E c s) := by
    apply modelWeight_mono
    intro s miss
    apply Classical.byContradiction
    intro none
    apply miss
    intro x hx
    obtain ⟨c,hc⟩ := cover x hx
    have pass : internallySpans (F c) s := Classical.byContradiction (fun h => none ⟨c,mem_sites _,h⟩)
    obtain ⟨t,ht⟩ := pass x hc
    exact ⟨t,faceRound_active_mono (subset c) _ t _ (seed_mono_round _ _ _ (crop_seed_mono (subset c) s) t _ ht)⟩
  let W := bareFailure a b k m * (a+b)^(N^k-m^k)
  have individual (c : Site k 2) : modelWeight a b (E c) = W := cube_law a b (o c) (fit c)
  have bound := CubeCover.model_union a b 1 W (sites 2 k) E (fun c _ => by simp [individual])
  simp only [Nat.mul_one,sites_length] at bound
  have size : m^k ≤ N^k := by
    cases k with
    | zero => simp
    | succ k =>
      have h := fit (fun _ => 0) 0
      exact Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (2^k * W) * C := Nat.mul_le_mul_right C (Nat.le_trans incl bound)
    _ = (bareFailure a b k m * (2^k*C)) * (a+b)^(N^k-m^k) := by dsimp [W]; ac_rfl
    _ ≤ (a+b)^(m^k) * (a+b)^(N^k-m^k) := Nat.mul_le_mul_right _ base
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le size]

/-- The ordinary fixed-dimensional exponential upgrade from a single
small-probability scale. Its scale does not depend on the ambient grid. -/
theorem exponential_at {a b k m n D : Nat} (mass : 0 < a+b) (hm : 0 < m) (hn : m ≤ n)
    (hk : k ≤ D) (base : RareAt a b k m (2^(100*D))) :
    RareAt a b k n (2^(5*D*(n/m+1))) := by
  intro N lo hi low high
  let p : Grid k N m (2*n/m) := {
    lo := lo, hi := hi, positive := hm, minWidth := fun i => Nat.le_trans hn (low i),
    indexBound := fun i => Nat.div_le_div_right (high i) }
  have small (v : Site k (2*n/m)) : modelWeight a b (fun s : Node k N 0 → Bool =>
      ¬internallySpans (p.block v) s)*2^(100*D) ≤ (a+b)^inputCount k N 0 := by
    by_cases hv : p.valid v
    · rw [p.is_rectangle v hv]
      simpa only [inputCount,Nat.zero_add,Nat.one_mul] using base (p.lower v hv) (p.upper v hv)
        (fun i => (p.sides v hv i).2.2.1) (fun i => (p.sides v hv i).2.2.2)
    · have empty (x : Site k N) (hx : p.block v x) : False := by
        apply hv; intro i
        have eq := congrArg Fin.val (congrFun hx.2 i)
        have hi := p.count_pos i
        dsimp only [Grid.owner] at eq; omega
      have miss (s : Node k N 0 → Bool) : ¬internallySpans (p.block v) s ↔ False :=
        ⟨fun bad => bad (fun x hx => False.elim (empty x hx)),False.elim⟩
      simp [modelWeight,miss]
  have raw := p.internal_tail a b D (n/m) mass hk ((Nat.le_div_iff_mul_le hm).mpr (by simpa using hn))
    (quotient_cap hm) (fun i => Nat.div_le_div_right (low i)) small
  simpa only [inputCount,Nat.zero_add,Nat.one_mul] using raw

theorem exponential_from_cube {a b k m n D : Nat} (mass : 0 < a+b) (hm : 0<m) (hn : m≤n)
    (hk : k ≤ D) (base : bareFailure a b k m * (2^k * 2^(100*D)) ≤ (a+b)^(m^k)) :
    RareAt a b k n (2^(5*D*(n/m+1))) :=
  exponential_at mass hm hn hk (rareAt_from_cube hm base)

/-- A uniform rectangle bound specializes to the ordinary unpadded cube. -/
theorem bare_of_rareAt {a b k m C : Nat} (hm : 0<m) (rare : RareAt a b k m C) :
    bareFailure a b k m * C ≤ (a+b)^(m^k) := by
  let lo : Site k m := fun _ => ⟨0,hm⟩
  let hi : Site k m := fun _ => ⟨m-1,by omega⟩
  have eq : rectangle lo hi = @cube k m (fun _ => 0) m := by
    funext x; apply propext
    constructor <;> intro h i <;> have := (x i).isLt <;> dsimp [lo,hi] <;> omega
  have bound := rare lo hi (fun i => by dsimp [lo,hi]; omega) (fun i => by dsimp [lo,hi]; omega)
  have law := cube_law (k:=k) (N:=m) (m:=m) a b (fun _ => 0) (by simp)
  rw [eq,law] at bound
  simpa using bound

theorem half_of_rareAt {a b k m C : Nat} (hab : 0<a+b) (hm : 0<m)
    (hC : 2≤C) (rare : RareAt a b k m C) : AtLeastHalf (boxAdj (d:=k) (n:=m)) a b := by
  have h := Nat.le_trans (Nat.mul_le_mul_left _ hC) (bare_of_rareAt hm rare)
  have part := bare_partition a b k m
  refine ⟨hab,?_⟩
  rw [sites_length]; omega

/-- At threshold zero each site in a zero-dimensional rectangle activates
at time one, for every initial sample. -/
theorem zero_rare (a b m C : Nat) : RareAt a b 0 m C := by
  intro N lo hi _ _
  have pass (s : Node 0 N 0 → Bool) : internallySpans (rectangle lo hi) s :=
    fun x hx => ⟨1,Or.inr ⟨⟨rfl,hx⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  simp [modelWeight,pass]

end Bootstrap.InternalTail
