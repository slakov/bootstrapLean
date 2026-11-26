import Bootstrap.NucleusProbability
import Bootstrap.GeometricUnion

/-! The complete growth test from a given nucleus has a small failure
probability, uniformly in the size of the containing rectangle. -/
namespace Bootstrap.BoxSchedule
open Faces Bernoulli GeometricUnion

/-- At each step there are at most d faces. If individual tests fail with
probability at most 2^(-⌊s/B⌋), the failure probability of the entire
schedule is at most 2 B d · 2^(-⌊m/B⌋). -/
theorem schedule_union {a b K d : Nat} (B m last : Nat) (hB : 0<B)
    (live : Nat → Fin d → Prop) (stop : ∀ s i, live s i → s<last)
    (pass : ∀ s, m≤s → ∀ i, live s i → Bits K → Prop)
    (small : ∀ s, (hs : m≤s) → ∀ i, (hg : live s i) →
      weight a b K (fun x => ¬pass s hs i hg x)*2^(s/B) ≤ (a+b)^K) :
    weight a b K (fun x => ¬∀ s, (hs : m≤s) → ∀ i, (hg : live s i) → pass s hs i hg x)
      *2^(m/B) ≤ 2*(B*(d*(a+b)^K)) := by
  classical
  let E := fun s (x : Bits K) => ∃ (hs : m ≤ s) (i : Fin d) (hg : live s i), ¬pass s hs i hg x
  have sub : weight a b K (fun x => ¬∀ s, (hs : m≤s) → ∀ i, (hg : live s i) → pass s hs i hg x)
      ≤ weight a b K (fun x => ∃ s, m≤s ∧ s<last ∧ E s x) := by
    apply weight_mono
    intro x h
    have ex : ∃ s, E s x := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro s hs i hg
      exact Classical.byContradiction (fun hp => hn ⟨s,hs,i,hg,hp⟩)
    obtain ⟨s,hs,i,hg,hp⟩ := ex
    exact ⟨s,hs,stop s i hg,hs,i,hg,hp⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ sub)
  apply across_times E B m last _ hB
  intro s hs _
  let F := fun j (x : Bits K) => ∃ (hj : j<d) (hg : live s ⟨j,hj⟩), ¬pass s hs ⟨j,hj⟩ hg x
  have eq (x : Bits K) : E s x ↔ ∃ j, j<d ∧ F j x :=
    ⟨fun ⟨_,i,hg,hp⟩ => ⟨i.val,i.isLt,i.isLt,hg,hp⟩,fun ⟨j,hj,_,hg,hp⟩ => ⟨hs,⟨j,hj⟩,hg,hp⟩⟩
  rw [weight_congr eq]
  apply union_lt _ d _ _ (Nat.two_pow_pos _)
  intro j hj
  by_cases hg : live s ⟨j,hj⟩
  · have e (x : Bits K) : F j x ↔ ¬pass s hs ⟨j,hj⟩ hg x :=
      ⟨fun ⟨_,_,hx⟩ => hx,fun hx => ⟨hj,hg,hx⟩⟩
    rw [weight_congr e]; exact small s hs _ hg
  · have e (x : Bits K) : F j x ↔ False := ⟨fun hh => hg hh.choose_spec.choose,False.elim⟩
    rw [weight_congr e]; simp

theorem Plan.failure_bound {k N m ell : Nat} (P : Plan (k+1) N m)
    (a b R L D T : Nat) (mass : 0<a+b) (hR : 0<R) (Rm : R≤m) (RL : R≤L)
    (bounds : ∀ i, L ≤ (P.I i).size ∧ (P.I i).size ≤ 2*L)
    (dim : k≤D) (hD : 0<D)
    (big : inputCount (k+1) N ell ≤ T) (canon : (ell+2)*(2*L+2)^k ≤ T)
    (base : maxFailure a b k (ell+1) R T*2^(100*D) ≤ (a+b)^T) :
    modelWeight a b (fun bits : Node (k+1) N ell → Bool => ¬P.allTests bits) *
      2^(m/(2*R)) ≤ 2*((2*R)*((k+1)*(a+b)^inputCount (k+1) N ell)) := by
  let K := inputCount (k+1) N ell
  have Npos : 2≤N := by have := P.paddedHi 0; omega
  have cnt : inputCount k N (ell+1) ≤ K := by
    unfold K inputCount; rw [Nat.pow_succ]
    have h : ell+1+1 ≤ (ell+1)*N := Nat.le_trans (by omega : _ ≤ (ell+1)*2) (Nat.mul_le_mul_left _ Npos)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (by ac_rfl))
  unfold modelWeight Plan.allTests
  rw [←enum_length (k+1) N ell]
  apply schedule_union (2*R) m (2*L) (by omega)
    (fun s i => s<(P.I i).size) (fun s i hg => Nat.lt_of_lt_of_le hg (bounds i).2)
  intro s hms i live
  have hs := Nat.lt_of_lt_of_le P.positive hms
  let r := min s L
  have grow : R≤r := by dsimp [r]; omega
  have norm : (ell+2)*(2*r+2)^k ≤ T := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [r]; omega) _)) canon
  have ma := P.test_le_max (ell := ell) a b L s T hs (by omega) bounds i live cnt big norm
  have tail := BlockGrowth.maxFailure_block_tail a b k (ell+1) R r D T mass hR grow dim norm base
  have pos : 0<2*R := by omega
  have cond : s/(2*R) ≤ r/R := by
    apply Nat.le_div_iff_mul_le hR |>.2
    have hlim := Nat.div_mul_le_self s (2*R)
    have hr : s < 2*L := Nat.lt_of_lt_of_le live (bounds i).2
    rw [show s/(2*R)*(2*R) = 2*(s/(2*R)*R) by ac_rfl] at hlim
    dsimp [r]; omega
  have exponent : s/(2*R) ≤ 5*D*(r/R+1) := Nat.le_trans cond
    (Nat.le_trans (Nat.le_succ _) (by simpa using (Nat.mul_le_mul_right (r/R+1) (by omega : 1 ≤ 5*D))))
  have bound := Nat.le_trans (Nat.mul_le_mul ma (Nat.pow_le_pow_right (by decide : 0<2) exponent)) tail
  let w := modelWeight a b (fun bits : Node (k+1) N ell → Bool => ¬P.test hs i live bits)
  change (w*(a+b)^(T-K))*2^(s/(2*R)) ≤ (a+b)^T at bound
  have hz : (a+b)^T = (a+b)^K*(a+b)^(T-K) := by rw [←Nat.pow_add,Nat.add_sub_of_le big]
  rw [hz,show w*(a+b)^(T-K)*2^(s/(2*R)) = (w*2^(s/(2*R)))*(a+b)^(T-K) by ac_rfl] at bound
  change w * 2^(s/(2*R)) ≤ (a+b)^(enumNodes (k+1) N ell).length
  rw [enum_length]
  exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos mass)

end Bootstrap.BoxSchedule
