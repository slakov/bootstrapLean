import Bootstrap.SurvivorSpheres
import Bootstrap.OptimizedChernoff

/-! Probability amplification following Lemma 4.4. The incidence bound on the
terminal sphere forces many survivors at time t, each determined by its
actual radius-t Bernoulli input neighbourhood. -/
namespace Bootstrap.SurvivorAmplification

open Bernoulli Backward ShortPath Witness SurvivorSpheres

noncomputable def survivorWeight {d n : Nat} (a b t : Nat) (x : Site d n) :=
  weight a b (sites n d).length (fun s => ¬round torusAdj d (seedsOn (sites n d) s) t x)

private theorem length_count {V : Type} (F : V→Prop) (xs : List V) [DecidablePred F] :
    (xs.filter (fun z => decide (F z))).length = countOn F xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : F x <;> simp [h,countOn,ih] <;> omega

/-- Upper read-tail estimate for any integer number r of forced survivors.
For r the ceiling of d^u/(4^u u!), the strict inequality on r−1 holds. -/
theorem amplify {d n : Nat} (hn : 3≤n) (a b t u r B : Nat) (ab : 0<a+b) (hr : 0<r)
    (small : 4*u≤d) (threshold : (r-1)*(4^u*factorial u)<d^u) (root : Site d n)
    (localBound : ∀ x : Site d n, survivorWeight a b t x ≤ B) :
    (survivorWeight a b (t+u) root)^((2*d+1)^t) * (r*(a+b)^(n^d))^r ≤
      ((a+b)^(n^d))^((2*d+1)^t)*(16*((2*d)^u*B))^r := by
  classical
  let xs := sphere root u
  let vs := sites n d
  let K := (2*d+1)^t
  let mask (i : Fin xs.length) (j : Fin vs.length) := decide (vs[j]∈ball neighbours t xs[i])
  let I (i : Fin xs.length) (s : Bits vs.length) := decide (¬round torusAdj d (seedsOn vs s) t xs[i])
  have symm (v w : Site d n) (he : w∈neighbours v) : v∈neighbours w :=
    (mem_neighbours hn _ _).mpr (torusAdj_symm ((mem_neighbours hn _ _).mp he))
  have dep (i) : UsesOnly (mask i) (I i) := by
    intro s s' agree
    apply decide_eq_decide.mpr; apply not_congr
    apply LocalIndependence.round_depends_on_ball vs neighbours torusAdj (fun x y => (mem_neighbours hn x y).mpr)
    exact fun j hj => agree j (decide_eq_true hj)
  have read (j : Fin vs.length) : ones xs.length (fun i => mask i j) ≤ K := by
    have cnt := ones_on_list (fun x => decide (vs[j] ∈ ball neighbours t x)) xs
    change ones xs.length (fun i => decide (vs[j] ∈ ball neighbours t xs[i])) ≤ K
    rw [cnt]; simp only [decide_eq_true_eq]
    apply Nat.le_trans (Concentration.transfer_count vs[j] (Q:=fun _ => True)
      (ys:=ball neighbours t vs[j]) (sphere_nodup root u)
      (fun x _ hx => ⟨LocalIndependence.ball_symmetric neighbours symm t hx,trivial⟩))
    rw [Concentration.count_true]
    exact ball_size neighbours _ (fun x => Nat.le_of_eq (neighbours_length x)) _ _
  have marginal (i : Fin xs.length) : weight a b vs.length (fun s => I i s=true) ≤ B := by
    simpa only [I,decide_eq_true_eq] using localBound xs[i]
  have kap : 0<K := Nat.pow_pos (by omega)
  have upper := read_k_upper_uniform a b vs.length xs.length K r B ab kap hr mask I dep read marginal
  have sub : survivorWeight a b (t+u) root ≤ weight a b vs.length (fun s => r≤successes I s) := by
    apply weight_mono
    intro s surv
    let A := seedsOn vs s
    have hits := expansion hn A root u t small surv
    have card : r≤(survivors A root u t).length := by
      apply Nat.le_of_not_gt
      intro short
      have low := Nat.mul_le_mul_right (4^u*factorial u)
        (show (survivors A root u t).length≤r-1 by omega)
      rw [Nat.mul_comm (survivors A root u t).length] at low
      omega
    have lit := length_count (fun x => ¬round torusAdj d A t x) xs
    have he := ones_on_list (fun x => decide (¬round torusAdj d A t x)) xs
    change r≤ones xs.length (fun i => decide (¬round torusAdj d A t xs[i]))
    rw [he]; simp only [decide_eq_true_eq]; exact Nat.le_trans card (Nat.le_of_eq lit)
  rw [←sites_length n d]
  change _ ≤ ((a+b)^vs.length)^K*(16*((2*d)^u*B))^r
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left sub K)) (Nat.le_trans upper _)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 16
    (Nat.mul_le_mul_right B (sphere_size hn root u))) r)

/-- If the one-site survival probability at time t is at most 2^-Q, then
the post-lemma bound gains exponent H*r/(2d+1)^t whenever
16(2d)^u 2^H ≤ r 2^Q. -/
theorem dyadic {d n : Nat} (hn : 3≤n) (a b t u r H Q : Nat) (ab : 0<a+b) (hr : 0<r)
    (small : 4*u≤d) (threshold : (r-1)*(4^u*factorial u)<d^u) (root : Site d n)
    (compare : 16*(2*d)^u*2^H ≤ r*2^Q)
    (localBound : ∀ x : Site d n, survivorWeight a b t x*2^Q ≤ (a+b)^(n^d)) :
    (survivorWeight a b (t+u) root)^((2*d+1)^t) * 2^(H*r) ≤ ((a+b)^(n^d))^((2*d+1)^t) := by
  let W := (a+b)^(n^d)
  let B := W/2^Q
  let K := (2*d+1)^t
  let X := survivorWeight a b (t+u) root
  have total : 0<W := Nat.pow_pos ab
  have ub := amplify hn a b t u r B ab hr small threshold root (fun x =>
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (localBound x))
  have bnd : 16*((2*d)^u*B)*2^H ≤ r*W := by
    calc
      _ = (16*(2*d)^u*2^H)*B := by ac_rfl
      _ ≤ (r*2^Q)*B := Nat.mul_le_mul_right _ compare
      _ = r*(B*2^Q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have pos := Nat.pow_pos (Nat.mul_pos hr total) (n:=r)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (X^K*(r*W)^r)*(2^H)^r := by rw [←Nat.pow_mul]; dsimp only [X,K,W]; ac_rfl
    _ ≤ (W^K*(16*((2*d)^u*B))^r)*(2^H)^r := Nat.mul_le_mul_right _ ub
    _ = W^K*(16*((2*d)^u*B)*2^H)^r := by rw [Nat.mul_pow (16*((2*d)^u*B)) (2^H)]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bnd r)

end Bootstrap.SurvivorAmplification
