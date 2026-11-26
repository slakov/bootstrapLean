import Bootstrap.CoverProbability
import Bootstrap.FineInversion

/-! Lemma 2.3 at the supplied integer side L, without changing the base
or rounding L to a power of two. Its hypothesis B L^(16d)≤T is the
log-free form implied by B/T≤exp(-K), L=floor(exp(K/(16d))). -/
namespace Bootstrap.Cover.Periodic
open Bernoulli LocalIndependence Multiscale FineInversion

theorem one_scale_at_side {d n t R L k a b B : Nat} (hd : 2≤d) (hl : 8≤L)
    (hn : 8*L<n) (time : t^2≤L) (radius : R^2≤L)
    (loc : Fin k→Site d n) (marks : Bits k→List (Site d n))
    (locality : ∀ y, DependsOn (fun s=>y∈marks s) (fun i=>Window R y (loc i)))
    (positive : 0<(a+b)^k) (marg : ∀ y, weight a b k (fun s=>y∈marks s)≤B)
    (scale : B*L^(16*d)≤(a+b)^k) :
    let T := (a+b)^k
    ∃ keep : Bits k→List (Rect d),
      (∀ s, ∀ D ∈ keep s, Short L D) ∧
      (∀ s A, A∈keep s → ∀ C, C∈keep s → A≠C → ¬Mergeable n (2*t) A C) ∧
      (∀ s, ∀ x∈marks s, InFamily (Contains (n:=n) (by omega)) (keep s) x ∨ Rare t R L (marks s) x) ∧
      (∀ x, DependsOn (fun s=>Rare t R L (marks s) x) (fun i=>Window (3*L+R) x (loc i))) ∧
      (∀ x, weight a b k (fun s=>Rare t R L (marks s) x)*4^(root L+1)≤T) ∧
      (∀ x, (weight a b k (fun s=>Hits (n:=n) (by omega) t x (keep s)))^2≤B*T) := by
  intro T
  let v := (6*L+1)^d
  let w := witnessCount L (4*R+2*t+1)
  let z := root L
  have wp : 0<w := Nat.succ_pos _
  have zp : 0<z := root_le_iff.mpr (by change 1≤L; omega)
  have tL : 2*t≤L := by
    by_cases t2 : 2≤t
    · exact Nat.le_trans (Nat.mul_le_mul_right t t2) (by simpa [Nat.pow_two] using time)
    · omega
  have vol : v≤L^(2*d) := by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have h := Nat.mul_le_mul_right L (show 7≤L by omega)
    rw [Nat.pow_two]; omega
  have den : v^2*B≤T := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left vol 2))
    apply Nat.le_trans _ scale
    rw [←Nat.pow_mul,Nat.mul_comm _ B]
    exact Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) (by omega))
  have eight : v*B*4^8≤T := calc
    _ = B*(v*4^8) := by ac_rfl
    _ ≤ B*(L^(2*d)*L^(14*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul vol
      (Nat.le_trans (Nat.pow_le_pow_left (by omega : 4≤L) _) (Nat.pow_le_pow_right (by omega) (by omega))))
    _ = B*L^(16*d) := by rw [←Nat.pow_add]; congr 2; omega
    _ ≤ T := scale
  have cost : z+1≤8*w := by
    have pack := packing_exponent (K:=14) (by decide) zp
      (by simpa only [Nat.pow_two] using (root_spec L).1) (root_le_iff.mpr time) (root_le_iff.mpr radius)
    change z≤7*w at pack; omega
  obtain ⟨keep,short,sep,cover,lcl,rare,hit⟩ := one_scale (k:=k) (a:=a) (b:=b) (N:=B) (M:=T) hn tL
    (by omega) loc marks locality positive (fun y=>Nat.le_trans (Nat.mul_le_mul_right T (marg y)) (Nat.le_of_eq (Nat.mul_comm ..)))
  refine ⟨keep,short,sep,cover,lcl,?_,?_⟩
  · intro x
    let W := weight a b k (fun s=>Rare t R L (marks s) x)
    have step : W*T^w≤T*(v*B)^w := rare x
    apply Nat.le_of_mul_le_mul_right (c:=T^w) _ (Nat.pow_pos positive)
    calc
      _ = (W*T^w)*4^(z+1) := by ac_rfl
      _ ≤ (T*(v*B)^w)*(4^8)^w := Nat.mul_le_mul step (by rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) cost)
      _ = T*(v*B*4^8)^w := by rw [Nat.mul_pow (v*B)]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left T (Nat.pow_le_pow_left eight w)
  · intro x
    let W := weight a b k (fun s=>Hits (n:=n) (by omega) t x (keep s))
    have first : W*T≤(2*L+2*t+1)^d*(T*B) := hit x
    have lim : W≤v*B := by
      apply Nat.le_of_mul_le_mul_right _ positive
      apply Nat.le_trans first
      apply Nat.le_trans (Nat.mul_le_mul_right (T*B) (Nat.pow_le_pow_left (by omega : 2*L+2*t+1≤6*L+1) _))
      exact Nat.le_of_eq (by change v*(T*B)=v*B*T; ac_rfl)
    calc
      _ ≤ (v*B)^2 := Nat.pow_le_pow_left lim _
      _ = B*(v^2*B) := by rw [Nat.pow_two,Nat.pow_two]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left B den

end Bootstrap.Cover.Periodic
