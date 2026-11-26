import Bootstrap.FineLocalProbability
import Bootstrap.Tower

/-! The integer gain schedule from Lemma 4.4. Intermediate thresholds are
multiples of the gain scale A. Capped powers of two reach the logarithmic
cap in iterated-logarithmic time, and the final threshold is A L². -/
namespace Bootstrap.FineSchedule

open Faces FineLocalGeometry FineLocalProbability Backward Bernoulli Witness

def cap (L : Nat) := 3*(L.log2+1)
def theta (L : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => min (cap L) (tower i)

def stages (L : Nat) := height (cap L)+2

def targets (A L i : Nat) := if i < stages L then A*theta L i else A*L^2

theorem schedule_time (L s : Nat) (room : cap L≤s) :
    stages L+1≤height s+3 ∧ stages L+1≤(L.log2+1).log2+7 := by
  have h₁ := height_mono room
  have stage : cap L≤2^((L.log2+1).log2+3) := by
    have rise := Nat.lt_log2_self (n:=L.log2+1)
    rw [show (L.log2+1).log2+3=((L.log2+1).log2+1)+2 by omega,Nat.pow_add]
    unfold cap; omega
  have t2 (j : Nat) : 2^j≤tower (j+1) :=
    Nat.pow_le_pow_right (by decide) (le_tower_self j)
  have h₂ := height_le_iff.mpr (Nat.le_trans stage (t2 _))
  dsimp only [stages]; omega

theorem theta_le (L i : Nat) : theta L i≤cap L := by
  cases i with | zero => exact Nat.zero_le _ | succ i => exact Nat.min_le_left _ _

private theorem self_lt_two_pow (j : Nat) : j < 2^j := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ]; omega

private theorem theta_next (L i : Nat) : theta L (i+1)≤2^(theta L i) := by
  cases i with
  | zero => exact Nat.min_le_right _ _
  | succ i =>
    change min (cap L) (2^tower i) ≤ 2^(min (cap L) (tower i))
    by_cases h : cap L≤tower i
    · rw [Nat.min_eq_left h]; exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt (self_lt_two_pow _))
    · rw [Nat.min_eq_right (show tower i≤cap L by omega)]; exact Nat.min_le_right _ _

theorem next_gain (A L i : Nat) (hi : i<stages L) :
    targets A L (i+1) ≤ A*2^(theta L i) := by
  unfold targets
  split
  · exact Nat.mul_le_mul_left _ (theta_next _ _)
  · have idx : i = height (cap L)+1 := by dsimp [stages] at *; omega
    rw [idx,theta,Nat.min_eq_left (le_tower_height _)]
    have cut := Nat.le_of_lt (Nat.lt_log2_self (n:=L))
    have h := Nat.pow_le_pow_left cut 2
    rw [←Nat.pow_mul] at h
    exact Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold cap; omega)))

theorem targets_fit (A L k : Nat) (hL : 4≤L) (fit : A*L^2≤2*k) (i : Nat) :
    targets A L i≤2*k := by
  unfold targets
  split
  · have square : 4*L≤L^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_right L hL
    have degree := Nat.log2_le_self L
    have capL : cap L≤L^2 := by unfold cap; omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (theta_le _ _) capL)) fit
  · exact fit

private theorem mass_of_count {V : Type} (xs : List V) (ok : V→Prop) (f : V→Nat) (c D : Nat)
    (bound : ∀ x, x∈xs → ok x → D≤c*f x) :
    countOn ok xs*D ≤ c*(xs.map f).sum := by
  induction xs with
  | nil => simp [countOn]
  | cons y ys ih =>
    have tail := ih (fun x hx => bound x (by simp [hx]))
    by_cases h : ok y
    · have head := bound y (by simp) h
      simp only [countOn,h,if_true,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
    · simp only [countOn,h,if_false,Nat.zero_add,List.map_cons,List.sum_cons,Nat.mul_add]; omega

/-- A uniform single-child binomial bound at each integer multiple of A
implies all the scheduled sphere means required by the concentration step. -/
theorem scheduled_means {k n ell : Nat} (a b r A L c : Nat) (hc : 0<c)
    (level : Site k n → Nat) (F : Site k n → Prop) (v : Site k n)
    (many : c≤countOn (fun w => level w=level v+1 ∧ F w) (neighbours v))
    (gainsLaw : ∀ z, z≤cap L → ∀ w, w∈neighbours v → level w=level v+1 → F w →
      32*A*2^z*(a+b)^(inputCount k n ell)≤c*childMass (ell:=ell) a b (r-A*z) level F v w)
    (i : Nat) (hi : i<stages L) :
    16*(targets A L (i+1)+A)*(a+b)^(inputCount k n ell) ≤
      meanMass a b ell (r-targets A L i) level F v := by
  let Z := 2^(theta L i)
  let W := (a+b)^(inputCount k n ell)
  let q := r-A*(theta L i)
  have large := mass_of_count (neighbours v) (fun w => level w=level v+1 ∧ F w)
    (childMass (ell:=ell) a b q level F v) c (32*A*Z*W)
    (fun w hw ok => gainsLaw _ (theta_le _ _) w hw ok.1 ok.2)
  have mass : 32*A*Z*W≤meanMass a b ell q level F v := by
    apply Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right _ many) large) hc
  have next : targets A L (i+1)≤A*Z := next_gain _ _ _ hi
  have self : A≤A*Z := Nat.le_mul_of_pos_right A (Nat.two_pow_pos _)
  have capBound := Nat.mul_le_mul_left 16 (Nat.add_le_add next self)
  have arith : 16*(A*Z+A*Z)=32*A*Z := by rw [←Nat.two_mul]; ac_rfl
  rw [arith] at capBound
  apply Nat.le_trans (Nat.mul_le_mul_right _ capBound)
  simpa only [targets,if_pos hi,q] using mass

end Bootstrap.FineSchedule
