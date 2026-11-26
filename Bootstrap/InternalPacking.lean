import Bootstrap.InternalTail
import Bootstrap.CandidateCubes

/-! Internally spanning nuclei use only physical bits in their own cubes.
They can be transferred into M(k,ℓ) even when the parent retains private bits
and infected exterior neighbours. -/
namespace Bootstrap.InternalPacking

open InternalTail Faces Bernoulli BlockGrowth CandidateCubes BoxSchedule LocalIndependence ShortPath

private theorem node_eq {k N : Nat} {x y : Node k N 0} (e : x.2=y.2) : x=y :=
  Prod.ext (Fin.ext (by have := x.1.isLt; have := y.1.isLt; omega)) e

theorem internal_reaches {k N ell : Nat} {F G : Site k N → Prop}
    (subset : ∀x,F x→G x) (bits : Node k N ell → Bool)
    (pass : internallySpans F (fun z => bits (physical ell z.2))) :
    ∀ x, F x → Reached G bits x := by
  let src := insideBits F (fun z => bits (physical ell z.2))
  have lift (t : Nat) (z : Node k N 0) (hit : faceProcess F src t z) :
      faceProcess G bits t (physical ell z.2) := by
    induction t generalizing z with
    | zero =>
      change src z = true at hit
      by_cases hz : F z.2
      · simpa only [src,insideBits,if_pos hz] using hit
      · simp [src,insideBits,hz] at hit
    | succ t ih =>
      rcases hit with old | ⟨active,f,inj,hs⟩
      · exact Or.inl (ih _ old)
      · refine Or.inr ⟨⟨rfl,subset _ active.2⟩,fun i => physical ell (f i).2,
          fun i j e => inj i j (node_eq (congrArg (fun z : Node k N ell => z.2) e)),?_⟩
        intro i
        refine ⟨⟨rfl,Or.inl ⟨rfl,?_⟩⟩,ih _ (hs i).2⟩
        rcases (hs i).1.2 with ⟨_,adj⟩ | ⟨bad,_⟩
        · exact adj
        · omega
  intro x hx
  obtain ⟨t,ht⟩ := pass x hx
  exact ⟨t,lift t (physical 0 x) ht⟩

/-- Exact failure law for an ordinary candidate drawn from the physical
bits of an arbitrary M(k,ℓ) sample. -/
theorem marginal {k N m ell : Nat} (P : Plan k N m) (a b : Nat) :
    modelWeight a b (fun s : Node k N ell → Bool =>
      ¬internallySpans P.nucleus (fun z => s (physical ell z.2))) =
    bareFailure a b k m * (a+b)^(inputCount k N ell - m^k) := by
  let o := fun i => (P.I i).anchor
  have fit (i : Fin k) : o i+m ≤ N := by
    have := P.fits i; have := P.paddedHi i; dsimp only [o]; omega
  have first := model_projection (k:=k) (n:=N) (ell:=0) a b (fun z => physical ell z.2)
    (fun x y e => node_eq (congrArg (fun z : Node k N ell => z.2) e)) (fun s => ¬internallySpans P.nucleus s)
  rw [first,show P.nucleus = cube o m from rfl,cube_law (k:=k) a b o fit,Nat.mul_assoc,←Nat.pow_add]
  congr 2
  have nfit : m^k ≤ N^k := by
    cases k with
    | zero => simp
    | succ k => have h := fit 0; exact Nat.pow_le_pow_left (by omega) _
  have sfit : N^k ≤ inputCount k N ell := by
    unfold inputCount; rw [Nat.succ_mul]; omega
  simp [inputCount] at *; omega

/-- The probability that none of the `q` independent, internally tested
cubes spans is at most `2⁻ᑫ`. This applies directly to `along_first`. -/
theorem all_internal_fail {k N m q ell : Nat} {F : Site (k+1) N → Prop}
    (Q : Packing (k+1) N m q F) (a b : Nat) (half : AtLeastHalf (boxAdj (d:=k+1) (n:=m)) a b) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ∀ u,
      ¬internallySpans (Q.plan u).nucleus (fun z => s (physical ell z.2))) * 2^q ≤
      (a+b)^inputCount (k+1) N ell := by
  let nodes := enumNodes (k+1) N ell
  let S (s : Bits nodes.length) (u : Fin q) :=
    ¬internallySpans (Q.plan u).nucleus (fun z => s (idx (physical ell z.2)))
  let U (u : Fin q) (i : Fin nodes.length) := (Q.plan u).nucleus nodes[i].2
  have loc (u : Fin q) : DependsOn (fun s => S s u) (U u) := by
    intro s t eq
    apply not_congr
    have he : insideBits (Q.plan u).nucleus (fun z => s (idx (physical ell z.2))) =
        insideBits (Q.plan u).nucleus (fun z => t (idx (physical ell z.2))) := by
      funext z
      by_cases hz : (Q.plan u).nucleus z.2
      · simp only [insideBits,if_pos hz]
        exact eq _ (by simpa only [U,nodes,idx_spec] using hz)
      · simp [insideBits,hz]
    unfold internallySpans
    rw [he]
  have small (u : Fin q) : weight a b nodes.length (fun s => S s u)*2 ≤ (a+b)^nodes.length*1 := by
    let P := Q.plan u
    have h := half.2
    rw [sites_length] at h
    have hbare : bareFailure a b (k+1) m*2 ≤ (a+b)^(m^(k+1)) := by
      have := bare_partition a b (k+1) m; omega
    have fit := P.fits 0; have pad := P.paddedHi 0
    have vol : m^(k+1) ≤ inputCount (k+1) N ell := Nat.le_trans
      (Nat.pow_le_pow_left (by omega : m≤N) _) (by unfold inputCount; rw [Nat.succ_mul]; omega)
    change modelWeight a b (fun s : Node (k+1) N ell → Bool =>
      ¬internallySpans P.nucleus (fun z => s (physical ell z.2))) * 2 ≤ _
    rw [marginal]
    calc
      _ = (bareFailure a b (k+1) m * 2) * (a+b)^(inputCount (k+1) N ell - m^(k+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hbare
      _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le vol]; simp [nodes,enum_length]
  have nd : (List.finRange q).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    have h := congrArg Fin.val eq
    simp [List.finRange] at h; omega
  have sep := nd.imp (fun {u v} h => (show DisjointBits (U u) (U v) from
    fun i hu => Q.separate u v h nodes[i].2 hu))
  have bound := joint_weight_le loc (Nat.pow_pos half.1) small (List.finRange q) sep
  have he (s : Bits nodes.length) : (∀ u, S s u) ↔ AllMarked S (List.finRange q) s :=
    ⟨fun h i _ => h i,fun h i => h i (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  change weight a b nodes.length (fun s => ∀ u, S s u) * 2^q ≤ _
  rw [weight_congr he]
  simpa only [List.length_finRange,Nat.one_pow,Nat.mul_one,nodes,enum_length] using bound

end Bootstrap.InternalPacking
