import Bootstrap.PeriodicCover
import Bootstrap.LocalIndependence

/-! The finite one-scale probability bounds for the torus in Lemma 2.3.
Numerators are iid Bernoulli weights with common mass `(a+b)^k`. -/
namespace Bootstrap.Cover.Periodic

open Bootstrap.Cover Bootstrap.Bernoulli Bootstrap.LocalIndependence

private def offset {n : Nat} (r : Nat) (a : Fin n) (i : Fin (2*r+1)) : Fin n :=
  let z := if i.val ≤ r then a.val+i.val else a.val+n-(i.val-r)
  ⟨z%n,Nat.mod_lt _ (by have := a.isLt; omega)⟩

private theorem offsets_cover {n r : Nat} {a b : Fin n} (h : Backward.cycleDistance a b ≤ r) :
    ∃ i, offset r a i = b := by
  have ha := a.isLt
  have hb := b.isLt
  have plus (j : Nat) (hj : j ≤ r) (eq : (a.val+j)%n=b.val) :
      ∃ i, offset r a i = b := by
    refine ⟨⟨j,by omega⟩,Fin.ext ?_⟩
    simpa only [offset,if_pos hj] using eq
  have minus (j : Nat) (hp : 0 < j) (hj : j ≤ r) (eq : (a.val+n-j)%n=b.val) :
      ∃ i, offset r a i = b := by
    refine ⟨⟨r+j,by omega⟩,Fin.ext ?_⟩
    simpa only [offset,if_neg (by omega : ¬r+j ≤ r),Nat.add_sub_cancel_left] using eq
  simp only [Backward.cycleDistance] at h
  by_cases h₁ : a.val ≤ b.val
  · by_cases h₂ : b.val-a.val ≤ r
    · apply plus (b.val-a.val) h₂
      rw [Nat.add_sub_of_le h₁,Nat.mod_eq_of_lt hb]
    · apply minus (n-(b.val-a.val)) (by omega) (by omega)
      rw [show a.val+n-(n-(b.val-a.val)) = b.val by omega,Nat.mod_eq_of_lt hb]
  · by_cases h₂ : a.val-b.val ≤ r
    · apply minus (a.val-b.val) (by omega) h₂
      rw [show a.val+n-(a.val-b.val) = b.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]
    · apply plus (n-(a.val-b.val)) (by omega)
      rw [show a.val+(n-(a.val-b.val)) = b.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hb]

/-- An enumeration of a torus window. Periodic coincidences may be repeated. -/
def windowSites {d n : Nat} (r : Nat) (x : Site d n) : List (Site d n) :=
  (sites (2*r+1) d).map (fun z i => offset r (x i) (z i))

theorem windowSites_length {d n : Nat} (r : Nat) (x : Site d n) :
    (windowSites r x).length = (2*r+1)^d := by simp [windowSites,sites_length]

theorem mem_windowSites {d n r : Nat} {x y : Site d n} (h : Window r x y) :
    y ∈ windowSites r x := by
  have coord (i : Fin d) := offsets_cover (h i)
  exact List.mem_map.mpr ⟨fun i => Classical.choose (coord i),mem_sites _,
    funext (fun i => Classical.choose_spec (coord i))⟩

private theorem window_add {d n r s : Nat} {x y z : Site d n}
    (hxy : Window r x y) (hyz : Window s y z) : Window (r+s) x z := by
  intro i
  exact Nat.le_trans (Backward.cycleDistance_triangle ..) (Nat.add_le_add (hxy i) (hyz i))

theorem rare_is_local {d n t R L k : Nat} (loc : Fin k → Site d n)
    (marks : Bits k → List (Site d n))
    (locality : ∀ y, DependsOn (fun s => y ∈ marks s) (fun i => Window R y (loc i)))
    (x : Site d n) : DependsOn (fun s => Rare t R L (marks s) x)
      (fun i => Window (3*L+R) x (loc i)) := by
  intro s u he
  have transfer (v w : Bits k) (agree : ∀ i, Window (3*L+R) x (loc i) → v i = w i)
      (h : Rare t R L (marks v) x) : Rare t R L (marks w) x := by
    obtain ⟨f,hf,sep⟩ := h
    refine ⟨f,?_,sep⟩
    intro j
    have near := (hf j).2
    exact ⟨(locality (f j) v w (fun i hi => agree i (window_add near hi))).mp (hf j).1,near⟩
  exact ⟨transfer s u he,transfer u s (fun i hi => (he i hi).symm)⟩

/-- The one-scale rare-set union bound, with the exponent and neighbourhood
volume of the paper. No independence assumption on overlapping windows. -/
theorem rare_weight_le {d n t R L k a b N M : Nat} (loc : Fin k → Site d n)
    (marks : Bits k → List (Site d n))
    (locality : ∀ y, DependsOn (fun s => y ∈ marks s) (fun i => Window R y (loc i)))
    (hT : 0 < (a+b)^k) (hsite : ∀ y, weight a b k (fun s => y ∈ marks s)*M ≤ (a+b)^k*N)
    (x : Site d n) :
    weight a b k (fun s => Rare t R L (marks s) x)*M^(witnessCount L (4*R+2*t+1)) ≤
      (a+b)^k*((6*L+1)^d*N)^(witnessCount L (4*R+2*t+1)) := by
  let w := windowSites (3*L) x
  let m := witnessCount L (4*R+2*t+1)
  let S := fun (s : Bits k) (y : Site d n) => y ∈ marks s
  let U := fun y i => Window R y (loc i)
  have hin (s : Bits k) (h : Rare t R L (marks s) x) : Packing w m U S s := by
    obtain ⟨f,hf,sep⟩ := h
    exact packing_of_torus_family loc w S s f (fun j => mem_windowSites (hf j).2)
      (fun j => (hf j).1) sep
  have h := Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono (a := a) (b := b) hin))
    (packing_weight_le w m locality hT hsite)
  simpa only [w,windowSites_length,show 2*(3*L)=6*L by omega,m] using h


private theorem tree_mark {d t : Nat} {D : Rect d} {P : Point d → Prop}
    (tree : Merged t P D) : ∃ p, P p ∧ Inside D p := by
  induction tree with
  | single x hx => exact ⟨x,hx,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
  | merge _ _ _ hleft _ =>
    obtain ⟨p,hp,hin⟩ := hleft
    refine ⟨p,hp,?_⟩
    intro i
    exact ⟨Nat.le_trans (Nat.min_le_left ..) (hin i).1,
      Nat.le_trans (hin i).2 (Nat.le_max_left ..)⟩

def Hits {d n : Nat} (hn : 0 < n) (t : Nat) (x : Site d n) (keep : List (Rect d)) : Prop :=
  ∃ D ∈ keep, ∃ y, Window t x y ∧ Contains hn D y

theorem hit_forces_mark {d n t L : Nat} {hn : 0 < n} (hnL : 8*L < n)
    {marks : List (Site d n)} {keep discard : List (Rect d)}
    (cover : TorusCover hn t L marks keep discard) (x : Site d n) (hit : Hits hn t x keep) :
    ∃ y, y ∈ marks ∧ Window (L+t) x y := by
  obtain ⟨D,hd,y,near,p,hp,rfl⟩ := hit
  obtain ⟨tree,short⟩ := cover.retained D hd
  obtain ⟨q,hq,hinside⟩ := tree_mark tree
  have window := chart_window hn (proj hn D.lo) (D := D) (w := L)
    (fun i => by have := short i; omega) (by omega) hp hinside
  rw [chart_eq_proj hn hp,chart_eq_proj hn hinside] at window
  exact ⟨proj hn q,hq,Nat.add_comm t L ▸ window_add near window⟩

/-- The random choice of the retained rectangles needs no locality.
A hit of the test window forces an original mark within radius `L+t`. -/
theorem hit_weight_le {d n t L k a b N M : Nat} {hn : 0 < n} (hnL : 8*L < n)
    (marks : Bits k → List (Site d n)) (keep discard : Bits k → List (Rect d))
    (cover : ∀ s, TorusCover hn t L (marks s) (keep s) (discard s))
    (hsite : ∀ y, weight a b k (fun s => y ∈ marks s)*M ≤ (a+b)^k*N)
    (x : Site d n) :
    weight a b k (fun s => Hits hn t x (keep s))*M ≤ (2*L+2*t+1)^d*((a+b)^k*N) := by
  let w := windowSites (L+t) x
  have forces (s : Bits k) (h : Hits hn t x (keep s)) : ∃ y ∈ w, y ∈ marks s := by
    obtain ⟨q,hq,near⟩ := hit_forces_mark hnL (cover s) x h
    exact ⟨q,mem_windowSites near,hq⟩
  have bound := ShortPath.weighted_union (fun y (s : Bits k) => y ∈ marks s) w M
    ((a+b)^k*N) (fun y _ => hsite y)
  have h := Nat.le_trans (Nat.mul_le_mul_right M (weight_mono (a := a) (b := b) forces)) bound
  simpa only [w,windowSites_length,Nat.mul_add] using h

/-- All finite-geometry, locality, and probability conclusions of a single
covering scale. The deterministic and probability statements refer to the
same selected random rectangles. -/
theorem one_scale {d n t R L k a b N M : Nat} (hnL : 8*L < n) (ht : 2*t ≤ L) (hL : 1 < L)
    (loc : Fin k → Site d n) (marks : Bits k → List (Site d n))
    (locality : ∀ y, DependsOn (fun s => y ∈ marks s) (fun i => Window R y (loc i)))
    (hT : 0 < (a+b)^k) (hsite : ∀ y, weight a b k (fun s => y ∈ marks s)*M ≤ (a+b)^k*N) :
    ∃ keep : Bits k → List (Rect d),
      (∀ s, ∀ D ∈ keep s, Short L D) ∧
      (∀ s A, A ∈ keep s → ∀ B, B ∈ keep s → A ≠ B → ¬Mergeable n (2*t) A B) ∧
      (∀ s, ∀ x ∈ marks s, InFamily (Contains (n := n) (by omega)) (keep s) x ∨ Rare t R L (marks s) x) ∧
      (∀ x, DependsOn (fun s => Rare t R L (marks s) x)
        (fun i => Window (3*L+R) x (loc i))) ∧
      (∀ x, weight a b k (fun s => Rare t R L (marks s) x)*M^(witnessCount L (4*R+2*t+1)) ≤
        (a+b)^k*((6*L+1)^d*N)^(witnessCount L (4*R+2*t+1))) ∧
      (∀ x, weight a b k (fun s => Hits (n := n) (by omega) t x (keep s))*M ≤
        (2*L+2*t+1)^d*((a+b)^k*N)) := by
  have hn : 0 < n := by omega
  have existsCover (s : Bits k) := torus_merge_cover hn t L hL (marks s)
  let keep s := Classical.choose (existsCover s)
  let discard s := Classical.choose (Classical.choose_spec (existsCover s))
  have cover (s : Bits k) : TorusCover hn t L (marks s) (keep s) (discard s) :=
    Classical.choose_spec (Classical.choose_spec (existsCover s))
  refine ⟨keep,fun s D hd => ((cover s).retained D hd).2,fun s => (cover s).separated,?_,
    rare_is_local loc marks locality,rare_weight_le loc marks locality hT hsite,
    hit_weight_le hnL marks keep discard cover hsite⟩
  intro s x hx
  rcases (cover s).covered x hx with kept | ⟨D,hd,hin⟩
  · exact Or.inl kept
  · exact Or.inr (discarded_is_rare hnL ht (by omega) _ (cover s) _ hd _ hin)


/-- Integer version of the exponential side scale. Logarithmic rarity
`K` counts bits, so the exponential here has base two. -/
def dyadicSide (K d : Nat) := 2^(K/(16*d))

theorem volume_budget {K d : Nat} (hd : 16 ≤ d) (hK : d*d ≤ K) :
    (6*dyadicSide K d+1)^d * 2^(K/2) ≤ 2^K := by
  let h := K/(16*d)
  have hdK : 16*d ≤ K := Nat.le_trans (Nat.mul_le_mul_right d hd) hK
  have hdH : 16*(h*d) ≤ K := by
    have hh := Nat.mul_div_le K (16*d)
    calc
      _ = (16*d)*h := by ac_rfl
      _ ≤ K := hh
  have hexp : (h+3)*d + K/2 ≤ K := by rw [Nat.add_mul]; omega
  have hv : 6*dyadicSide K d+1 ≤ 2^(h+3) := by
    change 6*2^h+1 ≤ 2^(h+3)
    rw [Nat.pow_add]
    have hp := Nat.two_pow_pos h
    omega
  calc
    _ ≤ (2^(h+3))^d * 2^(K/2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv d)
    _ = 2^((h+3)*d + K/2) := by rw [Nat.pow_add 2 ((h+3)*d) (K/2),Nat.pow_mul 2 (h+3) d]
    _ ≤ 2^K := Nat.pow_le_pow_right (by decide) hexp

theorem packing_exponent {K R t L s : Nat} (hK : 14 ≤ K)
    (hs : 0 < s) (hsL : s*s ≤ L) (ht : t ≤ s) (hR : R ≤ s) :
    s ≤ (K/2) * witnessCount L (4*R+2*t+1) := by
  let C := 4*R+2*t+1
  let m := witnessCount L C
  have hC : 0 < C := by dsimp [C]; omega
  have h₁ : L ≤ m*C := by
    have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((L-1)/C)) hC
    change L-1 < ((L-1)/C+1)*C at h
    change L ≤ ((L-1)/C+1)*C
    omega
  have h₂ : C ≤ 7*s := by dsimp only [C]; omega
  have h₃ : s*s ≤ (7*m)*s := by
    calc
      _ ≤ L := hsL
      _ ≤ m*C := h₁
      _ ≤ m*(7*s) := Nat.mul_le_mul_left m h₂
      _ = (7*m)*s := by ac_rfl
  exact Nat.le_trans (Nat.le_of_mul_le_mul_right h₃ hs)
    (Nat.mul_le_mul_right m (by omega : 7 ≤ K/2))

theorem clear_factor {w T growth cost improved : Nat} (h : w*cost ≤ T*growth)
    (room : growth*improved ≤ cost) (hg : 0 < growth) : w*improved ≤ T := by
  apply Nat.le_of_mul_le_mul_right _ hg
  calc
    _ = w*(growth*improved) := by ac_rfl
    _ ≤ w*cost := Nat.mul_le_mul_left w room
    _ ≤ T*growth := h

/-- Rarity improves from `2⁻ᴷ` to `2⁻ˢ` in one step, for any integer `s`
with `R,t ≤ s` and `s² ≤ L`; in particular take the integer part of `√L`.
Retained windows cost at most `2⁻⁽ᴷ/²⁾`. -/
theorem one_scale_dyadic {d n t R k a b K s : Nat} (hd : 16 ≤ d) (hK : d*d ≤ K)
    (hnL : 8*dyadicSide K d < n) (h₂t : 2*t ≤ dyadicSide K d) (hs : 0 < s)
    (hsL : s*s ≤ dyadicSide K d) (ht : t ≤ s) (hR : R ≤ s)
    (loc : Fin k → Site d n) (marks : Bits k → List (Site d n))
    (locality : ∀ y, DependsOn (fun u => y ∈ marks u) (fun i => Window R y (loc i)))
    (hT : 0 < (a+b)^k) (hsite : ∀ y, weight a b k (fun u => y ∈ marks u)*2^K ≤ (a+b)^k) :
    let L := dyadicSide K d
    ∃ keep : Bits k → List (Rect d),
      (∀ u, ∀ D ∈ keep u, Short L D) ∧
      (∀ u A, A ∈ keep u → ∀ B, B ∈ keep u → A ≠ B → ¬Mergeable n (2*t) A B) ∧
      (∀ u, ∀ x ∈ marks u, InFamily (Contains (n := n) (by omega)) (keep u) x ∨
        Rare t R L (marks u) x) ∧
      (∀ x, DependsOn (fun u => Rare t R L (marks u) x) (fun i => Window (3*L+R) x (loc i))) ∧
      (∀ x, weight a b k (fun u => Rare t R L (marks u) x)*2^s ≤ (a+b)^k) ∧
      (∀ x, weight a b k (fun u => Hits (n := n) (by omega) t x (keep u))*2^(K/2) ≤ (a+b)^k) := by
  let L := dyadicSide K d
  have hdK : 16*d ≤ K := Nat.le_trans (Nat.mul_le_mul_right d hd) hK
  have hexp : 1 ≤ K/(16*d) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hdK)
  have hL : 1 < L := by
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) hexp
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1) hp
  obtain ⟨keep,small,separate,cover,loc',rare,hit⟩ := one_scale
    (N := 1) (M := 2^K) hnL h₂t hL loc marks locality hT (by simpa using hsite)
  refine ⟨keep,small,separate,cover,loc',?_,?_⟩
  · intro x
    let m := witnessCount L (4*R+2*t+1)
    let vol := (6*L+1)^d
    have step : weight a b k (fun u => Rare t R L (marks u) x)*(2^K)^m ≤ (a+b)^k*vol^m := by
      simpa only [Nat.mul_one,L,m,vol] using rare x
    apply clear_factor step _ (Nat.pow_pos (Nat.pow_pos (by dsimp [L]; omega)))
    have he := packing_exponent (K := K) (by omega) hs hsL ht hR
    calc
      _ ≤ vol^m * 2^((K/2)*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
      _ = (vol*2^(K/2))^m := by rw [Nat.mul_pow,Nat.pow_mul]
      _ ≤ (2^K)^m := Nat.pow_le_pow_left (volume_budget hd hK) _
  · intro x
    let v := (2*L+2*t+1)^d
    have step : weight a b k (fun u => Hits (n := n) (by omega) t x (keep u))*2^K ≤
        (a+b)^k*v := by simpa only [Nat.mul_one,Nat.mul_comm,v,L] using hit x
    apply clear_factor step _ (Nat.pow_pos (by omega))
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (by dsimp only [L]; omega : 2*L+2*t+1 ≤ 6*L+1) d)) (volume_budget hd hK)

end Bootstrap.Cover.Periodic
