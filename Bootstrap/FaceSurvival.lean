import Bootstrap.BlockGrowth

/-! The short-path estimate for M(k,ℓ) with private and exterior seeds. -/
namespace Bootstrap.FaceSurvival

open Faces Bernoulli Backward ShortPath LocalIndependence

private noncomputable abbrev inputs {k n ell : Nat} (s : Bits (enumNodes k n ell).length) (x : Node k n ell) :=
  s (idx x)

/-- After t updates a model node depends only on bits whose *spatial* location
lies in its radius-t ball. The private channels are included at their owner's site. -/
theorem model_local {k n ell : Nat} (F : Site k n → Prop) (t : Nat) (x : Node k n ell) :
    DependsOn (fun s => faceProcess F (inputs s) t x)
      (fun i => (enumNodes k n ell)[i].2 ∈ ball boxNeighbours t x.2) := by
  induction t generalizing x with
  | zero =>
    intro s u he
    have hloc : (enumNodes k n ell)[idx x].2 ∈ ball boxNeighbours 0 x.2 := by
      rw [idx_spec]; exact self_mem_ball _ _ _
    exact congrArg (·=true) (he _ hloc) |> Iff.of_eq
  | succ t ih =>
    intro s u he
    have old := ih x s u (fun i hi => he i (ball_mono _ (Nat.le_succ _) hi))
    have adj (y : Node k n ell) (hxy : edge x y) :
        faceProcess F (inputs s) t y ↔ faceProcess F (inputs u) t y := by
      apply ih y s u
      intro i hi
      apply he
      rcases hxy.2 with ⟨_,hedge⟩ | ⟨_,hsame⟩
      · simpa [Nat.add_comm] using ball_add boxNeighbours (edge_mem_ball boxNeighbours 1
          (by decide) ((mem_boxNeighbours _ _).mpr hedge)) hi
      · rw [hsame]
        exact ball_mono _ (Nat.le_succ _) hi
    constructor
    · rintro (hold | ⟨hactive,f,hinj,hf⟩)
      · exact Or.inl (old.1 hold)
      · exact Or.inr ⟨hactive,f,hinj,fun i => ⟨(hf i).1,(adj _ (hf i).1).1 (hf i).2⟩⟩
    · rintro (hold | ⟨hactive,f,hinj,hf⟩)
      · exact Or.inl (old.2 hold)
      · exact Or.inr ⟨hactive,f,hinj,fun i => ⟨(hf i).1,(adj _ (hf i).1).2 (hf i).2⟩⟩

private theorem coordinate_ball {k n : Nat} (r : Nat) {x y : Site k n}
    (h : y ∈ ball boxNeighbours r x) (i : Fin k) : (y i).val ≤ (x i).val+r := by
  induction r generalizing x y with
  | zero =>
    have e : y=x := by simpa [ball] using h
    simp [e]
  | succ r ih =>
    obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp h
    have tail := ih hy
    rcases List.mem_cons.mp hz with e | hedge
    · subst z; omega
    · obtain ⟨j,hother,hstep⟩ := (mem_boxNeighbours _ _).mp hedge
      by_cases he : i=j
      · subst j; omega
      · have heq := congrArg Fin.val (hother i he); omega

/-- A permanently healthy crossing yields a long walk in the time-t survivors
inside the rectangle. The distance threshold is its shortest side minus one. -/
theorem failure_far {k n ell : Nat} (lo hi : Site k n) (w t : Nat) (hw : 0<w)
    (wide : ∀ i, (lo i).val+w ≤ (hi i).val) (s : Node k n ell → Bool)
    (hf : ¬ succeeds (rectangle lo hi) s) : FarConnection boxNeighbours
      (fun x => rectangle lo hi x ∧ ¬ faceProcess (rectangle lo hi) s t (physical ell x)) (w-1) := by
  obtain ⟨j,x,y,hx,hy,path⟩ := BlockGrowth.failed_rectangle_crosses lo hi s hf
  refine ⟨x,y,?_,?_⟩
  · clear hx hy
    induction path with
    | stop h => exact .stop ⟨h.1, fun ht => h.2 ⟨t,ht⟩⟩
    | step h he _ ih => exact .step ⟨h.1,fun ht => h.2 ⟨t,ht⟩⟩ he ih
  · intro hm
    have hg := coordinate_ball (w-1) hm j
    rw [hx,hy] at hg
    have hh := wide j
    omega

/-- From a uniform single-site bound N/M to the failure probability of any
particular rectangle in a padded ambient grid. The spatial cost is n^k and
private channels do not increase the degree or the dependence radius. -/
theorem failure_bound {k n ell t w a b N M D : Nat} (lo hi : Site k n)
    (hD : ∀ x : Site k n, (boxNeighbours x).length ≤ D) (ht : 0<t) (hw : 0<w)
    (wide : ∀ i, (lo i).val+w ≤ (hi i).val) (hab : 0<a+b) (hM : 0<M)
    (branch : ((D+1)^(2*t))^4*N ≤ M)
    (single : ∀ x, rectangle lo hi x → modelWeight a b
      (fun s => ¬ faceProcess (rectangle lo hi) s t (physical ell x))*M ≤ (a+b)^(inputCount k n ell)*N) :
    (modelWeight a b (fun s : Node k n ell → Bool => ¬ succeeds (rectangle lo hi) s))^(8*t)*M^w ≤
      (n^k*(a+b)^(inputCount k n ell))^(8*t)*N^w := by
  classical
  let S := fun (s : Bits (enumNodes k n ell).length) (x : Site k n) =>
    rectangle lo hi x ∧ ¬ faceProcess (rectangle lo hi) (inputs s) t (physical ell x)
  have hloc (x : Site k n) :
      DependsOn (fun s => S s x) (fun i => (enumNodes k n ell)[i].2 ∈ ball boxNeighbours t x) := by
    intro s u he
    exact and_congr_right (fun _ => not_congr (model_local (rectangle lo hi) t (physical ell x) s u he))
  have hsite (x : Site k n) : weight a b (enumNodes k n ell).length (fun s => S s x)*M ≤
      (a+b)^(enumNodes k n ell).length*N := by
    by_cases hx : rectangle lo hi x
    · have hh := single x hx
      unfold modelWeight at hh
      simpa only [S, hx,true_and,inputs,enum_length] using hh
    · have hz : weight a b (enumNodes k n ell).length (fun s => S s x)=0 := by
        rw [← weight_empty a b (enumNodes k n ell).length]
        exact weight_congr (fun _ => by simp [S,hx])
      simp [hz]
  have hh := graph_local_short_path (sites n k) boxNeighbours mem_sites hD
    (fun x y h => (mem_boxNeighbours y x).mpr (boxAdj_symm ((mem_boxNeighbours x y).mp h)))
    ht hw (Nat.pow_pos hab) hM branch (fun i => (enumNodes k n ell)[i].2) S hloc hsite
  have bound := weight_mono (a:=a) (b:=b)
      (fun s => failure_far lo hi w t hw wide (inputs s : Node k n ell → Bool))
  have le := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound (4*(2*t)))) hh
  simpa only [modelWeight,enum_length,sites_length,show 4*(2*t)=8*t by omega] using le

end Bootstrap.FaceSurvival
