import Bootstrap.FineSchedule
import Bootstrap.BinomialDeviation

/-! The refined local bootstrap estimate reduced entirely to scalar binomial
probabilities and arithmetic. Each dimension, private count, box and torus
uses the same gain schedule. -/
namespace Bootstrap.FineLocalOutcome

open Bernoulli Faces FineSchedule FineLocalGeometry FineLocalProbability Backward Witness

/-- The numerical gain condition of Lemma 4.4 over all possible numbers
M of outward and private trials on one eligible site. -/
def GainCondition (a b k ell r A L : Nat) :=
  ∀ z, z≤cap L → ∀ M, M≤2*k+ell → 2*k+ell≤M+2*stages L →
    32*A*2^z*(a+b)^(M+1) ≤ (k-2*stages L)*(b*binomialTailWeight a b M (r-A*z))

private theorem node_room {k n ell : Nat} (hn : 3≤n) (level : Site k n→Nat) (v : Site k n) :
    (outwardNodes level ell v).length+1≤inputCount k n ell := by
  classical
  let ys := outwardNodes level ell v
  have absent : physical ell v∉ys := by
    intro h; have bad := of_decide_eq_true (List.mem_filter.mp h).2
    change outwardBit level v (physical ell v) at bad
    simp [outwardBit,physical] at bad
  have uniq := List.nodup_cons.mpr ⟨absent,source_nodup hn level ell v⟩
  have le := Concentration.transfer_count (physical ell v) (P:=fun _ => True) (Q:=fun _ => True)
    (ys:=enumNodes k n ell) uniq (fun z _ _ => ⟨mem_enum z,trivial⟩)
  simpa only [Concentration.count_true,List.length_cons,ys,enum_length] using le

private theorem scaled_marginal {k n ell : Nat} (hn : 3≤n) (level : Site k n→Nat) (F : Site k n→Prop)
    (a b r A L z : Nat) (vz : z≤cap L) (v w : Site k n) (hw : level w=level v+1) (fw : F w)
    (large : 2*k+ell ≤ (outwardNodes level ell w).length+2*stages L)
    (numeric : GainCondition a b k ell r A L) :
    32*A*2^z*(a+b)^(inputCount k n ell) ≤
      (k-2*stages L)*childMass (ell:=ell) a b (r-A*z) level F v w := by
  let M := (outwardNodes level ell w).length
  let N := inputCount k n ell
  have fit : M+1≤N := node_room hn level w
  have size := source_count level ell w
  have law := numeric z vz M (by dsimp [M]; omega) large
  simp only [childMass,if_pos (And.intro hw fw)]
  calc
    _ = (32*A*2^z*(a+b)^(M+1))*(a+b)^(N-(M+1)) := by rw [Nat.mul_assoc (32*A*2^z),←Nat.pow_add,Nat.add_sub_of_le fit]
    _ ≤ ((k-2*stages L)*(b*binomialTailWeight a b M (r-A*z)))*(a+b)^(N-(M+1)) := Nat.mul_le_mul_right _ law
    _ = _ := by dsimp only [M,N]; ac_rfl

/-- Quadratic deviation and the union cost collapse into one dyadic tail. -/
private theorem finish {a b W N A r L H w Z : Nat} (hb : 0<b) (hw : 0<w)
    (fit : r≤N) (below : (a+b)*((Z-A*L^2)+2*w)≤a*r) (slope : 2*(H+1)*r≤w*w)
    (D : Nat) (overhead : D*2^(H+1)≤2^A)
    (bound : W*2^A≤lowerMass a b r (Z-A*L^2)*(a+b)^(N-r)*2^A+D*(a+b)^N) :
    W*2^H≤(a+b)^N := by
  have low := quadratic_lower a b r (Z-A*L^2) w (H+1) hb hw below slope
  have ordinary : lowerMass a b r (Z-A*L^2)*(a+b)^(N-r)*2^(H+1)≤(a+b)^N := by
    rw [Nat.mul_right_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ low)
    rw [←Nat.pow_add,Nat.add_sub_of_le fit]; exact Nat.le_refl _
  have h := Nat.mul_le_mul_right (2^(H+1)) bound
  rw [Nat.add_mul] at h
  have h₁ := Nat.mul_le_mul_right (2^A) ordinary
  have h₂ := Nat.mul_le_mul_right ((a+b)^N) overhead
  rw [Nat.mul_right_comm (lowerMass a b r (Z-A*L^2)*(a+b)^(N-r))] at h₁
  rw [Nat.mul_right_comm D] at h₂
  have merged := Nat.le_trans h (Nat.add_le_add h₁ h₂)
  apply Nat.le_of_mul_le_mul_right (c:=2^A*2) _ (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
  calc
    _ = W*2^A*2^(H+1) := by rw [Nat.pow_succ 2 H]; ac_rfl
    _ ≤ _ := merged
    _ = _ := by rw [Nat.mul_two,Nat.mul_add]; ac_rfl

/-- The weak-local conclusion on all padded rectangles with sides at least
two, from a single numerical binomial gain bound independent of the site. -/
theorem box {k n ell : Nat} (hn : 3≤n) (a b r A L H w : Nat) (hb : 0<b)
    (hL : 4≤L) (room : 2*stages L<k) (fit : A*L^2≤2*k) (kr : k≤r)
    (gain : GainCondition a b k ell r A L)
    (hw : 0<w) (below : (a+b)*((r-A*L^2)+2*w)≤a*(2*k+ell)) (slope : 2*(H+1)*(2*k+ell)≤w*w)
    (overhead : (2*k+1)^stages L * 2^(H+1) ≤ 2^A) (lo hi root : Site k n)
    (wide : ∀ i, (lo i).val<(hi i).val) (hr : rectangle lo hi root)
    (pad : ∀ v, rectangle lo hi v → BaseEstimate.HasPadding v) :
    modelWeight a b (fun s : Node k n ell → Bool => ¬faceProcess (rectangle lo hi) s (stages L+1) (physical ell root)) *
      2^H ≤ (a+b)^(inputCount k n ell) := by
  let N := inputCount k n ell
  have capRoom : 2*k+ell≤N := by
    have h₁ := box_source_count ell root root (pad root hr)
    simp only [box_distance_self,Nat.add_zero] at h₁
    have h₂ := node_room (ell:=ell) hn (boxDistance root) root
    change _+1≤N at h₂; omega
  apply finish hb hw capRoom below slope _ overhead
  have z : targets A L 0=0 := by simp [targets,stages,theta]
  have bound := box_union (ell:=ell) hn (by omega) a b r (stages L) A (by omega) lo hi root hr pad
    kr (targets A L) z (fun i _ => targets_fit A L k hL fit _) (by
      intro i it v fv lev
      have can := box_candidates hn lo hi root v wide fv (pad v fv)
      apply scheduled_means a b r A L (k-2*stages L) (by omega) (boxDistance root) (rectangle lo hi) v
        (by omega) _ i it
      intro z hz y _ ly fy
      have sup := box_source_count ell root y (pad y fy)
      exact scaled_marginal hn _ _ a b r A L z hz v y ly fy (by omega) gain)
  simpa only [targets, Nat.lt_irrefl,if_false] using bound

/-- The same scalar conditions give the one-site torus estimate. -/
theorem torus {k n ell : Nat} (hn : 3≤n) (a b r A L H w : Nat) (hb : 0<b)
    (hL : 4≤L) (room : 2*stages L<k) (fit : A*L^2≤2*k) (kr : k≤r)
    (gain : GainCondition a b k ell r A L)
    (hw : 0<w) (below : (a+b)*((r-A*L^2)+2*w)≤a*(2*k+ell)) (slope : 2*(H+1)*(2*k+ell)≤w*w)
    (overhead : (2*k+1)^stages L * 2^(H+1) ≤ 2^A) (root : Site k n) :
    modelWeight a b (fun s : Node k n ell → Bool => ¬BaseEstimate.torusProcess s (stages L+1) (physical ell root)) *
      2^H ≤ (a+b)^(inputCount k n ell) := by
  let N := inputCount k n ell
  have capRoom : 2*k+ell≤N := by
    have h₁ := torus_source_count hn ell root root
    simp only [distance_self,Nat.mul_zero,Nat.add_zero] at h₁
    have h₂ := node_room (ell:=ell) hn (distance root) root
    change _+1≤N at h₂; omega
  apply finish hb hw capRoom below slope _ overhead
  have z : targets A L 0=0 := by simp [targets,stages,theta]
  have bound := torus_union (ell:=ell) hn (by omega) a b r (stages L) A (by omega) root
    kr (targets A L) z (fun i _ => targets_fit A L k hL fit _) (by
      intro i it v lev
      have can := torus_candidates hn root v
      apply scheduled_means a b r A L (k-2*stages L) (by omega) (distance root) (fun _ => True) v
        (by change k-2*stages L ≤ countOn (fun w => distance root w=distance root v+1 ∧ True) (neighbours v); omega) _ i it
      intro z hz y _ ly fy
      have sup := torus_source_count hn ell root y
      exact scaled_marginal hn _ _ a b r A L z hz v y ly fy (by omega) gain)
  simpa only [targets,Nat.lt_irrefl,if_false] using bound

end Bootstrap.FineLocalOutcome
