import Bootstrap.SubcriticalDensity
import Bootstrap.DensityLimit

/-! Theorem 1.3 at rational density. All exponential estimates are expressed
as integer comparisons after clearing the exact probability denominator. -/
namespace Bootstrap

open Bernoulli

theorem subcritical_bounds (g : GridKind) (a b e f : Nat) (hab : a ≤ b)
    (hb : 0<b) (he : 0<e) (hf : 0<f) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ SubcriticalBounds g a b e f c₃ c₁ D := by
  cases g with
  | torus => exact SubcriticalDensity.rational_torus_density a b e f hab hb he hf
  | box =>
    apply subcritical_box_of_torus a b e f hb he
    exact SubcriticalDensity.rational_torus_density a b e (2*f) hab hb he (by omega)

/-- A rational separator between the eventual upper bound on H(n)/d and
the inverse curve (b−a)/b, corresponding to density a/(a+b). -/
def StrictHeightGap (a b : Nat) (n : Nat → Nat) : Prop :=
  ∃ u v D : Nat, 0<v ∧ a*v+b*u < b*v ∧ ∀ d, D ≤ d → v*height (n d) ≤ u*d

theorem gap_gives_deficit {a b u v d n : Nat} (gt : a*v+b*u < b*v)
    (ratio : v*height n ≤ u*d) : HeightDeficit a b 1 (v*(a+b)) d n := by
  have h₁ := Nat.mul_le_mul_left b ratio
  have h₂ := Nat.mul_le_mul_right d (show a*v+b*u+1 ≤ b*v from gt)
  have h₃ : v*(a*(2*d)+b*height n)+d ≤ v*((a+b)*d) := by
    have hrewrite : v*(a*(2*d)+b*height n) = a*v*d+a*v*d+b*(v*height n) := by grind
    rw [hrewrite]
    have hR : v*((a+b)*d) = a*v*d+b*v*d := by grind
    rw [hR, Nat.mul_assoc b v]
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc b u, Nat.mul_assoc b v] at h₂
    omega
  unfold HeightDeficit
  have hfinal := Nat.mul_le_mul_left (a+b) h₃
  rw [Nat.mul_add] at hfinal
  simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hfinal

/-- The exponential estimates and Markov bound in the final-density theorem. -/
theorem final_density (g : GridKind) (a b : Nat) (hp : 0<a) (hab : a<b)
    (n : Nat → Nat) (hn : ∀ d, (match g with | .box => 2 | .torus => 3) ≤ n d)
    (gap : StrictHeightGap a b n) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ ∀ d, D ≤ d →
      let k := (sites (n d) d).length
      let adj := g.adj d (n d)
      let cnt := eventCount (newlyInfected adj) (sites (n d) d)
      (2^(d^3/c₃)*fillWeight adj a b ≤ (a+b)^k) ∧
      (2^(d/c₁)*moment a b k cnt ≤ (n d)^d*(a+b)^k) ∧
      ∀ j, 2^(d/c₁)*weight a b k (fun x => (n d)^d ≤ j*cnt x) ≤ j*(a+b)^k := by
  obtain ⟨u,v,D₀,hv,hsep,hgap⟩ := gap
  obtain ⟨c₃,c₁,D,hc₃,hc₁,hB⟩ := subcritical_bounds g a b 1 (v*(a+b))
    (by omega) (by omega) (by decide) (Nat.mul_pos hv (by omega))
  refine ⟨c₃,c₁,max D D₀,hc₃,hc₁,?_⟩
  intro d hd
  obtain ⟨fill, site⟩ := hB d (n d) (by omega) (hn d) (gap_gives_deficit hsep (hgap d (by omega)))
  have hpos : 0 < n d := by
    cases g with
    | box => have hh : 2 ≤ n d := hn d; omega
    | torus => have hh : 3 ≤ n d := hn d; omega
  have hmoment (j : Nat) := density_fraction_bounds _ a b j _ hpos site
  exact ⟨fill, (hmoment 1).1, fun j => (hmoment j).2⟩

/-- For every positive rational tolerance and probability error there is a
dimension after which the probability of exceeding the tolerance is smaller
than the error. Reciprocals of positive integers suffice for both tests. -/
theorem final_density_in_probability (g : GridKind) (a b : Nat) (hp : 0<a) (hab : a<b)
    (n : Nat → Nat) (hn : ∀ d, (match g with | .box => 2 | .torus => 3) ≤ n d)
    (gap : StrictHeightGap a b n) (j L : Nat) (hj : 0<j) :
    ∃ D, ∀ d, D ≤ d →
      L * weight a b (sites (n d) d).length
        (fun x => (n d)^d ≤ j*eventCount (newlyInfected (g.adj d (n d))) (sites (n d) d) x) <
        (a+b)^(sites (n d) d).length := by
  obtain ⟨_,c,D,_,hc,h⟩ := final_density g a b hp hab n hn gap
  refine ⟨max D (c*(j*(L+1))), ?_⟩
  intro d hd
  have htest := (h d (by omega)).2.2 j
  have hm : j*(L+1) ≤ d/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have hpowers (t : Nat) : t ≤ 2^t := by
    induction t with
    | zero => decide
    | succ t ih => have hpos := Nat.two_pow_pos t; rw [Nat.pow_succ, Nat.mul_two]; omega
  have hfactor := Nat.le_trans hm (hpowers _)
  let W := weight a b (sites (n d) d).length
    (fun x => (n d)^d ≤ j*eventCount (newlyInfected (g.adj d (n d))) (sites (n d) d) x)
  let Z := (a+b)^(sites (n d) d).length
  change 2^(d/c)*W ≤ j*Z at htest
  change L*W < Z
  have hlin := Nat.le_trans (Nat.mul_le_mul_right W hfactor) htest
  rw [Nat.mul_assoc] at hlin
  have hh := Nat.le_of_mul_le_mul_left hlin hj
  have hz : 0 < Z := Nat.pow_pos (by omega : 0 < a+b)
  by_cases he : W = 0
  · simpa [he] using hz
  · rw [Nat.succ_mul] at hh
    omega

end Bootstrap
