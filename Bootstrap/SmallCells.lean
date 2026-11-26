import Bootstrap.UniformLower
import Bootstrap.FaceMaximum
import Bootstrap.Absorb
import Bootstrap.FixedRate

/-! Fixed-dimensional cells of a large box. A strict rate gap absorbs both
the factor 2^d for the corners and the polynomial number of free axes. -/
namespace Bootstrap.SmallCells
open Faces Bernoulli

private theorem perturb {w V : Nat} (hv : 0<V) (s : Nat) :
    (w*V+1)^(s+1) ≤ (w*V)^(s+1) + (s+1)*((w+1)*V)^s := by
  let x := w*V
  let y := (w+1)*V
  have hxy : x+1 ≤ y := by dsimp [x,y]; rw [Nat.succ_mul]; omega
  induction s with
  | zero => simp
  | succ s ih =>
    change (x+1)^(s+1+1) ≤ x^(s+1+1)+(s+1+1)*y^(s+1)
    have step := Nat.mul_le_mul_right x ih
    change (x+1)^(s+1)*x ≤ (x^(s+1)+(s+1)*y^s)*x at step
    rw [Nat.add_mul] at step
    have tail : ((s+1)*y^s)*x ≤ (s+1)*y^(s+1) := by
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have term := Nat.pow_le_pow_left hxy (s+1)
    rw [Nat.pow_succ (x+1),Nat.mul_succ,Nat.pow_succ x, Nat.succ_mul (s+1)]
    omega

private theorem separator {w z s t : Nat} (hs : 0<s) (gap : 2^t*w^s < z^s) :
    ∃ A B, 0<A ∧ A<B ∧ w*B<z*A ∧ 2^t*A^s<B^s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
  let V := 2^t*((u+1)*(w+1)^u)+1
  have hV : 0<V := by dsimp [V]; omega
  let A := w*V+1
  let B := z*V
  have gain : 2^t*((u+1)*(w+1)^u) < V := by dsimp [V]; omega
  have err : 2^t * ((u+1)*((w+1)*V)^u) < V^(u+1) := by
    rw [Nat.mul_pow,Nat.pow_succ]
    calc _ = (2^t*((u+1)*(w+1)^u))*V^u := by ac_rfl
         _ < V*V^u := Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos hV)
         _ = _ := Nat.mul_comm _ _
  have main := Nat.mul_le_mul_left (2^t) (perturb (w:=w) hV u)
  change 2^t*(w*V+1)^(u+1) ≤ 2^t*((w*V)^(u+1)+(u+1)*((w+1)*V)^u) at main
  rw [Nat.mul_add (2^t) ((w*V)^(u+1)),Nat.mul_pow w V] at main
  have base := Nat.mul_le_mul_right (V^(u+1)) (show 2^t*w^(u+1)+1 ≤ z^(u+1) from gap)
  rw [Nat.succ_mul,Nat.mul_assoc] at base
  have enough : 2^t*A^(u+1)<B^(u+1) := by
    dsimp only [A,B]; rw [Nat.mul_pow]; omega
  have ratio : A<B := by
    by_cases hh : A<B
    · exact hh
    have h : B≤A := by omega
    have wrong := Nat.pow_le_pow_left h (u+1)
    have tpos := Nat.two_pow_pos t
    have incr := Nat.mul_le_mul_right (A^(u+1)) (show 1≤2^t by omega)
    simp only [Nat.one_mul] at incr; omega
  have zz : 0<z := by
    by_cases hz : z=0
    · simp [hz] at gap
    · omega
  refine ⟨A,B,by dsimp [A]; omega,ratio,?_,enough⟩
  change w*(z*V)<z*(w*V+1); rw [Nat.mul_succ z (w*V)]
  have e : w*(z*V)=z*(w*V) := by ac_rfl
  omega

private theorem poly_budget (C K H : Nat) (hH : 0<H) :
    ∃ D, ∀ d, D≤d → C*(d+1)^K ≤ 2^(d/H) := by
  obtain ⟨S,bound⟩ := Absorb.linear_le_two_pow 1 (H*(K+1)) (Nat.mul_pos hH (by omega))
  refine ⟨max S C,?_⟩
  intro d hd
  let q := d/(H*(K+1))
  have hq : d+1≤2^q := by simpa [q] using bound d (by omega)
  have fit : q*(K+1) ≤ d/H := (Nat.le_div_iff_mul_le hH).mpr (by
    have h := Nat.div_mul_le_self d (H*(K+1))
    calc _ = q*(H*(K+1)) := by ac_rfl
         _ ≤ _ := h)
  calc _ ≤ (d+1)^(K+1) := by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
       _ ≤ (2^q)^(K+1) := Nat.pow_le_pow_left hq _
       _ = 2^(q*(K+1)) := (Nat.pow_mul ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (by decide) fit

/-- The `+2` permits the slope condition on the original side when the
tested interior has side `m`. -/
private theorem scalar {A B s t : Nat} (hA : 0<A) (hAB : A<B) (ht : 0<t)
    (gap : 2^t*A^s < B^s) (C K : Nat) : ∃ D, ∀ d m, D≤d → s*d ≤ t*(m+2) →
    (C*(d+1)^K)*2^d*A^m ≤ B^m := by
  obtain ⟨H,hH,boost⟩ := amplify_blocks (2^t*A^s) (B^s) (2^t) gap (Nat.two_pow_pos _)
  obtain ⟨D,poly⟩ := poly_budget (C*B^2) K H hH
  refine ⟨D,?_⟩
  intro d m hd slope
  let L := t*(m+2)-s*d
  have ext : s*d+L=t*(m+2) := Nat.add_sub_of_le slope
  have base := Nat.mul_le_mul (boost d) (Nat.pow_le_pow_left (Nat.le_of_lt hAB) L)
  have main : (2^(d/H)*2^d*A^(m+2))^t ≤ (B^(m+2))^t := by
    calc _ = (2^t)^(d/H)*((2^t*A^s)^d)*A^L := by
           simp only [Nat.mul_pow,←Nat.pow_mul]
           rw [Nat.mul_comm (d/H) t,Nat.mul_comm d t,Nat.mul_comm (m+2) t,←ext,Nat.pow_add]
           ac_rfl
         _ ≤ _ := base
         _ = _ := by rw [←Nat.pow_mul,←Nat.pow_add,ext,←Nat.pow_mul,Nat.mul_comm]
  have main' : 2^(d/H)*2^d*A^(m+2) ≤ B^(m+2) := by
    by_cases h : 2^(d/H)*2^d*A^(m+2) ≤ B^(m+2)
    · exact h
    · exact False.elim ((Nat.not_lt_of_ge main) (Nat.pow_lt_pow_left (by omega) (by omega)))
  have enough := poly d hd
  have pa : A^m ≤ A^(m+2) := Nat.pow_le_pow_right hA (by omega)
  apply Nat.le_of_mul_le_mul_right (b := B^m) (c := B^2) _ (Nat.pow_pos (by omega))
  calc _ = ((C*B^2)*(d+1)^K)*2^d*A^m := by ac_rfl
       _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ enough) pa
       _ ≤ _ := by simpa only [Nat.pow_add] using main'

theorem choose_le_poly (d j : Nat) : choose d j ≤ (d+1)^j := by
  induction d generalizing j with
  | zero => cases j <;> simp [choose]
  | succ d ih =>
    cases j with
    | zero => simp [choose]
    | succ j =>
      calc _ ≤ (d+1)^(j+1)+(d+1)^j := Nat.add_le_add (ih _) (ih _)
           _ = (d+1)^j*(d+2) := by simp only [Nat.pow_succ,Nat.mul_succ]
           _ ≤ _ := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-- The rational upper-rate form of the fixed-dimensional face lemma,
specialized to ordinary cells. -/
def SharpUpper (a b : Nat) : Prop := ∀ j A B, 0<j → A<B →
  b^j*B<(a+b)^j*A → ∃ M, ∀ m T, M≤m → (2*m+2)^j ≤ T →
    maxFailure a b j 0 m T * B^m ≤ (a+b)^T * A^m

noncomputable def lowSum (a b d m T lo K : Nat) :=
  positiveSum (fun j => choose d j * 2^(d-j) *
    (if lo≤j ∧ j<K then maxFailure a b j 0 m T else 0)) d

private theorem sum_scaled (f : Nat → Nat) (N den cap : Nat)
    (each : ∀ j, 0<j → j≤N → f j*den ≤ cap) : positiveSum f N * den ≤ N*cap := by
  induction N with
  | zero => simp [positiveSum]
  | succ N ih =>
    rw [positiveSum,Nat.add_mul,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j hj h => each j hj (by omega))) (each _ (by omega) (by omega))

theorem low_sum (a b lo K C s t : Nat) (ha : 0<a) (hb : 0<b)
    (hlo : 0<lo) (hs : 0<s) (ht : 0<t) (gap : 2^t*(b^lo)^s < ((a+b)^lo)^s)
    (sharp : SharpUpper a b) :
    ∃ D, ∀ d m T, D≤d → s*d≤t*(m+2) → (2*m+2)^d≤T →
      lowSum a b d m T lo K * C ≤ (a+b)^T := by
  obtain ⟨A,B,hA,hAB,loGap,ratio⟩ := separator hs gap
  have allGap (j : Nat) (hj : lo≤j) : b^j * B < (a+b)^j * A := by
    let l := j-lo
    have split : j=lo+l := (Nat.add_sub_of_le hj).symm
    rw [split,Nat.pow_add,Nat.pow_add]
    calc _ = (b^lo*B)*b^l := by ac_rfl
         _ < ((a+b)^lo*A)*b^l := Nat.mul_lt_mul_of_pos_right loGap (Nat.pow_pos hb)
         _ ≤ ((a+b)^lo*A)*(a+b)^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
         _ = _ := by ac_rfl
  let P (j m : Nat) := lo≤j → ∀ T, (2*m+2)^j≤T →
    maxFailure a b j 0 m T * B^m ≤ (a+b)^T*A^m
  obtain ⟨M,hM⟩ := uniform_cutoff P K (by
    intro j _
    by_cases hj : lo≤j
    · obtain ⟨L,hL⟩ := sharp j A B (by omega) hAB (allGap j hj)
      exact ⟨L,fun m hm _ T fit => hL m T hm fit⟩
    · exact ⟨0,fun _ _ h => (hj h).elim⟩)
  obtain ⟨D,budget⟩ := scalar hA hAB ht ratio C (K+1)
  refine ⟨max (D+1) (t*(M+2)+1),?_⟩
  intro d m T hd ratioSide fit
  have md : M≤m := by
    have power := Nat.mul_le_mul_right d hs
    simp only [Nat.one_mul] at power
    by_cases h : M≤m
    · exact h
    have bot := Nat.mul_le_mul_left t (show m+2≤M+2 by omega)
    omega
  let f (j : Nat) := choose d j * 2^(d-j) * (if lo≤j ∧ j<K then maxFailure a b j 0 m T else 0)
  have every (j : Nat) (_ : 0<j) (hj : j≤d) : f j*(C*d) ≤ (a+b)^T := by
    by_cases live : lo≤j ∧ j<K
    · have faces := hM j (by omega) m md live.1 T
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) hj) fit)
      have count := Nat.le_trans (choose_le_poly d j) (Nat.pow_le_pow_right (by omega : 0<d+1) (show j≤K by omega))
      have all := budget d m (by omega) ratioSide
      have coeff : (choose d j*2^(d-j))*(C*d)*A^m ≤ B^m := by
        apply Nat.le_trans _ all
        rw [Nat.pow_succ]
        calc
          _ = (C*(choose d j*d))*2^(d-j)*A^m := by ac_rfl
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul count (show d≤d+1 by omega)))
            (Nat.pow_le_pow_right (by decide) (by omega)))
      dsimp only [f]; rw [if_pos live]
      apply Nat.le_of_mul_le_mul_right (c:=A^m) _ (Nat.pow_pos hA)
      calc _ = maxFailure a b j 0 m T*((choose d j*2^(d-j))*(C*d)*A^m) := by ac_rfl
           _ ≤ _ := Nat.mul_le_mul_left _ coeff
           _ ≤ _ := faces
    · simp [f,live]
  have sum := sum_scaled f d (C*d) ((a+b)^T) every
  apply Nat.le_of_mul_le_mul_right (c:=d) _ (by omega)
  calc _ = positiveSum f d*(C*d) := by unfold lowSum; dsimp only [f]; ac_rfl
       _ ≤ _ := sum
       _ = _ := Nat.mul_comm _ _

/-- The ordinary-cell rate at every positive rational density follows
from the fixed-dimensional slab induction. -/
theorem sharp (a b : Nat) (ha : 0<a) (hb : 0<b) : SharpUpper a b := by
  intro j A B hj hAB gap
  simpa using FixedRate.sharp_upper a b ha hb j 0 A B hj hAB (by simpa using gap)

theorem low_sum_unconditional (a b lo K C s t : Nat) (ha : 0<a) (hb : 0<b)
    (hlo : 0<lo) (hs : 0<s) (ht : 0<t) (gap : 2^t*(b^lo)^s < ((a+b)^lo)^s) :
    ∃ D, ∀ d m T, D≤d → s*d≤t*(m+2) → (2*m+2)^d≤T →
      lowSum a b d m T lo K * C ≤ (a+b)^T :=
  low_sum a b lo K C s t ha hb hlo hs ht gap (sharp a b ha hb)

end Bootstrap.SmallCells
