import Bootstrap.CompensatedGain
import Bootstrap.GainScales
import Bootstrap.FineTorus

/-! Local filling at the compensated logarithmic threshold, Lemma 4.4. -/
namespace Bootstrap.FineLocal
open Bernoulli Faces FineScale FineSchedule GainPopulation FineLocalOutcome

def margin (K : Nat) := 2*cost K+24

theorem gain (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b r, S≤s → s=k+ell → s≤K*k →
    0<a → a≤b → a+b≤K*a →
    ((a+b)*r-a*(2*k+ell))^2≤a*b*(2*k+ell)*(L s-margin K) →
    GainCondition a b k ell r (A s) (L s) := by
  obtain ⟨D,analytic⟩ := GainScales.eventual K (margin K) hK
  obtain ⟨P,pops⟩ := GainPopulation.eventual K hK
  obtain ⟨E,deduct⟩ := condition_of_likelihood K hK
  obtain ⟨B,units⟩ := unit_dominates 1 0
  refine ⟨D+P+E+B+1,?_⟩
  intro s k ell a b r hs sz dim ha ab den start
  have coarse := Nat.le_trans start (Nat.mul_le_mul_left _ (Nat.sub_le (L s) (margin K)))
  have hA : 0<A s := by have h := units s (by omega); simp [A] at *; omega
  apply deduct s k ell a b r (by omega) sz dim ha ab den coarse
  intro z hz M upper depleted
  have sc := analytic s k ell a b r (by omega) sz dim ha ab den coarse z M hz upper depleted
  have pc := pops s k ell a b r (by omega) sz dim ha ab den coarse z M upper depleted
  have u : 1≤GainScales.u s := by simp [GainScales.u]
  have dep : 2*k+ell≤M+GainScales.u s-1 := by simp [GainScales.u]; omega
  have rm := sc.room
  exact CompensatedGain.likelihood (2*k+ell) M a b r s z (GainScales.u s) K
    ha (by omega) (by omega) hK upper pc.positive pc.complement pc.high u hA sc.comparable dep
    (by change 2*(margin K+4*z)≤L s; omega) sc.scale start sc.error sc.lost sc.upper sc.lower sc.cubic

/-- Both the toroidal and the exterior-seed box process have small
one-site survival probability by the prescribed number of rounds. -/
theorem local_filling (K : Nat) (hK : 0<K) : ∃ S, ∀ s k ell a b, S≤s → s=k+ell → s≤K*k →
    0<a → a≤b → a+b≤K*a →
    ((a+b)*k-a*(2*k+ell))^2 ≤ a*b*(2*k+ell)*(L s-margin K) →
    let t := stages (L s)+1
    t≤height s+3 ∧ t≤((L s).log2+1).log2+7 ∧
    (∀ n, 3≤n → ∀ x : Site k n,
      modelWeight a b (fun bits : Node k n ell → Bool => ¬BaseEstimate.torusProcess bits t (physical ell x))*
        2^errorExponent s≤(a+b)^inputCount k n ell) ∧
    (∀ n, 3≤n → ∀ lo hi x : Site k n, (∀ i, (lo i).val<(hi i).val) → rectangle lo hi x →
      (∀ y, rectangle lo hi y → BaseEstimate.HasPadding y) →
      modelWeight a b (fun bits : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) bits t (physical ell x))*
        2^errorExponent s≤(a+b)^inputCount k n ell) := by
  obtain ⟨S,budget⟩ := gain K hK
  obtain ⟨D,test⟩ := weak_local K hK
  refine ⟨S+D,?_⟩
  intro s k ell a b hs sz dim ha ab den start
  have coarse := Nat.le_trans start (Nat.mul_le_mul_left _ (Nat.sub_le (L s) (margin K)))
  exact test s k ell a b k (by omega) sz dim ha (by omega) den (Nat.le_refl _) coarse
    (budget s k ell a b k (by omega) sz dim ha ab den start)

/-- With excess above the mean, the variance Np(1-p) equals
p times the sum of s and that excess. Hence the simpler printed base
condition in terms of ps suffices. -/
theorem simpler_test {k ell s a b l : Nat} (sz : s=k+ell)
    (h : ((a+b)*k-a*(2*k+ell))^2≤a*(a+b)*s*l) :
    ((a+b)*k-a*(2*k+ell))^2≤a*b*(2*k+ell)*l := by
  by_cases low : (a+b)*k≤a*(2*k+ell)
  · rw [Nat.sub_eq_zero_of_le low]; simp
  · have eq : b*(2*k+ell) = (a+b)*s + (b*k-a*s) := by
      have term : a*s≤b*k := by dsimp only at *; subst s; grind
      have sub := Nat.sub_add_cancel term
      subst s; grind
    have cap : (a+b)*s≤b*(2*k+ell) := by rw [eq]; omega
    apply Nat.le_trans h
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right l (Nat.mul_le_mul_left a cap)

end Bootstrap.FineLocal
