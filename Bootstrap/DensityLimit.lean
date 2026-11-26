import Bootstrap.BoxDensity
import Bootstrap.Transition

namespace Bootstrap

open Bernoulli

/-- A sequence has a fixed linear gap below the inverse tower curve. -/
def HeightDeficit (a b e f d n : Nat) : Prop :=
  f*(a*(2*d)+b*height n)+e*((a+b)*d) ≤ f*((a+b)*d)

def SubcriticalBounds (g : GridKind) (a b e f c₃ c₁ D : Nat) : Prop :=
  ∀ d n, D ≤ d → (match g with | .box => 2 | .torus => 3) ≤ n → HeightDeficit a b e f d n →
    (2^(d^3/c₃)*fillWeight (g.adj d n) a b ≤ (a+b)^(sites n d).length) ∧
    ∀ x : Site d n, 2^(d/c₁)*weight a b (sites n d).length (newlyInfected (g.adj d n) x) ≤
      (a+b)^(sites n d).length

private theorem weaken_deficit (a b e f d n : Nat) (h : HeightDeficit a b e f d n) :
    HeightDeficit a b e (2*f) d n := by
  unfold HeightDeficit at *
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

private theorem deficit_two_three (a b e f d : Nat) (hb : 0<b) (he : 0<e)
    (hd : 2*f*b ≤ d) (h : HeightDeficit a b e f d 2) :
    HeightDeficit a b e (2*f) d 3 := by
  unfold HeightDeficit at *
  have h₂ : height 2 = 1 := by decide
  have h₃ : height 3 = 2 := by decide
  rw [h₂, Nat.mul_one] at h
  rw [h₃, Nat.mul_two]
  have positive : d ≤ e*((a+b)*d) := by
    have hz : 1 ≤ a+b := by omega
    have h₁ := Nat.mul_le_mul_right d hz
    have h₂' := Nat.mul_le_mul_right ((a+b)*d) he
    simpa only [Nat.one_mul] using Nat.le_trans (by simpa only [Nat.one_mul] using h₁) h₂'
  have hcost : 2*(f*b) ≤ e*((a+b)*d) := by rw [← Nat.mul_assoc]; omega
  simp only [Nat.mul_add] at h ⊢
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Transfer both exponential conclusions to ordinary boxes. This uses a
three-site-side torus to dominate the two-site-side box. -/
theorem subcritical_box_of_torus (a b e f : Nat) (hb : 0<b) (he : 0<e)
    (torus : ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ SubcriticalBounds .torus a b e (2*f) c₃ c₁ D) :
    ∃ c₃ c₁ D, 0<c₃ ∧ 0<c₁ ∧ SubcriticalBounds .box a b e f c₃ c₁ D := by
  obtain ⟨c₃,c₁,D,hc₃,hc₁,ht⟩ := torus
  obtain ⟨D₂,h₂⟩ := binary_box_filling_small a b hb
  refine ⟨c₃,c₁,max D (max (D₂+1) (2*f*b)),hc₃,hc₁,?_⟩
  intro d n hd hn hgap
  change 2 ≤ n at hn
  by_cases hside : 3 ≤ n
  · obtain ⟨hf, hs⟩ := ht d n (by omega) hside (weaken_deficit _ _ _ _ _ _ hgap)
    constructor
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (box_weight_le_torus d n a b)) hf
    · intro x
      have h' : weight a b (sites n d).length (newlyInfected boxAdj x) ≤
          weight a b (sites n d).length (newlyInfected torusAdj x) := weight_mono (fun s hx =>
            ⟨box_to_torus (fun _ h => h) x hx.1,hx.2⟩)
      exact Nat.le_trans (Nat.mul_le_mul_left _ h') (hs x)
  · have hn' : n = 2 := by omega
    subst n
    have hgap' := deficit_two_three _ _ _ _ _ hb he (by omega) hgap
    obtain ⟨_, hs⟩ := ht d 3 (by omega) (by decide) hgap'
    constructor
    · cases d with
      | zero => omega
      | succ d =>
        have hf := h₂ d (by omega)
        have hx := Nat.div_le_self ((d+1)^3) c₃
        rw [sites_length]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hx)) hf
    · intro x
      rw [show (a+b)^(sites 2 d).length = (a+b)^(2^d) by rw [sites_length]]
      apply newlyInfected_box_bound (m := 3) (by decide) a b _ (by omega) x
      have h := hs (embedSide (by decide : 2 ≤ 3) x)
      rw [show (a+b)^(sites 3 d).length = (a+b)^(3^d) by rw [sites_length]] at h
      exact h

theorem density_fraction_bounds {d n : Nat} (adj : Site d n → Site d n → Prop)
    (a b j r : Nat) (hn : 0<n)
    (site : ∀ x, 2^r*weight a b (sites n d).length (newlyInfected adj x) ≤
      (a+b)^(sites n d).length) :
    2^r*moment a b (sites n d).length (eventCount (newlyInfected adj) (sites n d)) ≤
        n^d*(a+b)^(sites n d).length ∧
    2^r*weight a b (sites n d).length
      (fun s => n^d ≤ j*eventCount (newlyInfected adj) (sites n d) s) ≤ j*(a+b)^(sites n d).length := by
  let k := (sites n d).length
  let count := eventCount (newlyInfected adj) (sites n d)
  let mass := (a+b)^k
  have hfirst := expected_count_le a b k (mass/2^r) (newlyInfected adj) (sites n d) (fun x _ =>
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa only [Nat.mul_comm (2^r)] using site x))
  have hden := Nat.mul_div_le mass (2^r)
  have upper : 2^r*moment a b k count ≤ n^d*mass := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hfirst)
    rw [sites_length]
    calc
      _ = n^d*(2^r*(mass/2^r)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hden
  refine ⟨upper, ?_⟩
  have H := markov a b k (n^d) (fun s => j*count s)
  rw [moment_const_mul] at H
  have hh := Nat.le_trans (Nat.mul_le_mul_left (2^r) H)
    (show 2^r*(j*moment a b k count) ≤ n^d*(j*mass) by
      calc
        _ = j*(2^r*moment a b k count) := by ac_rfl
        _ ≤ j*(n^d*mass) := Nat.mul_le_mul_left j upper
        _ = _ := by ac_rfl)
  apply Nat.le_of_mul_le_mul_left (c := n^d) _ (Nat.pow_pos hn)
  calc
    _ = 2^r*(n^d*weight a b k (fun s => n^d ≤ j*count s)) := by ac_rfl
    _ ≤ _ := hh

end Bootstrap
