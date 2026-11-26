import Bootstrap.ModerateTail
import Bootstrap.LogLikelihood
import Bootstrap.FineInversion
import Bootstrap.FineLocalOutcome

/-! The logarithmic likelihood comparison needed for the lower bound on
the mean number of outward gains in Lemma 4.4. All logs below are controlled
by rational Riemann sums for the natural logarithm. -/
namespace Bootstrap.FineGain
open LogLikelihood LogScale FineInversion Bernoulli

private theorem harmonic_le (t : Nat) : harmonic t ≤ (t:Rat) := by
  induction t with
  | zero => simp [harmonic,Rat.le_refl]
  | succ t ih =>
    have p : (1:Rat)≤(t:Rat)+1 := by have := Rat.natCast_nonneg (a:=t); grind
    have r := reciprocal_antitone (by decide : (0:Rat)<1) p
    simp only [harmonic,Rat.natCast_add]
    have u : (1:Rat)/1=1 := by decide +kernel
    grind

private theorem mesh_size (M s : Nat) (hM : 0<M) (hs : 0<s) :
    (logFloor s : Rat)-1 ≤ meshLog M s ∧ meshLog M s ≤ s := by
  have comp := grid_enclosure (r:=M) hs hM
  have low : lowerSum s ≤ meshLog M s := by simpa only [meshLog,meshLower,Nat.one_mul,Nat.mul_comm M s] using comp.1
  have hi := refinement M 1 s hM (by decide) hs
  have h := harmonic_le s
  have one : harmonic 1=1 := by decide +kernel
  have small := reciprocal_antitone (by decide : (0:Rat)<1) (by exact_mod_cast hM : (1:Rat)≤M)
  have u : (1:Rat)/1=1 := by decide +kernel
  refine ⟨Rat.le_trans (integral_band hs).1 low,?_⟩
  simp only [Nat.mul_one,one] at hi
  have recpos : (0:Rat)<1/(s:Rat) := (Rat.lt_div_iff (Rat.natCast_pos.mpr hs)).2 (by simp; decide)
  unfold meshLog; grind

private theorem two_mesh (M : Nat) (hM : 0<M) : meshLog M 2 ≤ 1 := by
  have h := grid_enclosure (d:=2) (r:=M) (by decide) hM
  have upper : upperSum 2 = 1 := by decide +kernel
  have lo := mesh_width (l:=1) (n:=2) (r:=M) (by decide) (by decide) hM
  have hr : (0:Rat) ≤ 1/(M:Rat)-1/((M*2:Nat):Rat) := by
    have e := reciprocal_antitone (Rat.natCast_pos.mpr hM)
      (by exact_mod_cast (show M≤M*2 by omega) : (M:Rat)≤(M*2:Nat)); grind
  change harmonic (M*2)-harmonic M ≤ 1
  dsimp only [meshLower,meshUpper] at h lo
  simp only [Nat.one_mul,Nat.mul_comm 2 M,upper] at h lo
  grind

/-- If the log likelihood has 4z+2C units of room below half the
natural logarithm of s (in the doubled comparison), the tilted numerator
has the required square-root prefactor even after paying for 2^z gains. -/
theorem likelihood_budget {M s C U V z : Nat} (hM : 0<M) (hs : 0<s) (hC : 0<C)
    (hU : 0<U) (hV : 0<V) (q : Rat) (upper : meshLog M U - meshLog M V ≤ q)
    (room : 2*q+4*(z:Rat)+2*(C:Rat)+10 ≤ logFloor s) :
    2^z*C*U ≤ (root s+1)*V := by
  let X := 2^z*C*U
  have hp : 0<2^z*C := Nat.mul_pos (Nat.two_pow_pos _) hC
  have hX : 0<X := Nat.mul_pos hp hU
  have left := (log_pow M X 2 hM hX).2
  have right := (log_mul M s (V^2) hM hs (Nat.pow_pos hV)).1
  have vv := (log_pow M V 2 hM hV).1
  have boom := (log_mul M (2^z*C) U hM hp hU).2
  have mark := (log_mul M (2^z) C hM (Nat.two_pow_pos _) hC).2
  have power := (log_pow M 2 z hM (by decide)).2
  have lo := (mesh_size M s hM hs).1
  have co := (mesh_size M C hM hC).2
  have base := two_mesh M hM
  have one : 1/(M:Rat)≤1 := by
    have h := reciprocal_antitone (by decide : (0:Rat)<1) (by exact_mod_cast hM : (1:Rat)≤M)
    simpa only [show (1:Rat)/1=1 by decide +kernel] using h
  have zpos : (0:Rat)≤z := Rat.natCast_nonneg
  have bnd := Rat.mul_le_mul_of_nonneg_left base zpos
  have ebd := Rat.mul_le_mul_of_nonneg_left one zpos
  have xx : X^2 < s*V^2 := by
    apply compare (M:=M)
    change meshLog M X ≤ _ at boom
    grind
  have sq := (root_spec s).2
  have cap := Nat.lt_of_lt_of_le xx (Nat.mul_le_mul_right (V^2) (Nat.le_of_lt sq))
  rw [←Nat.mul_pow] at cap
  exact Nat.le_of_not_gt (fun fail => Nat.not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_lt fail) 2) cap)

/-- Apply the finite moderate-deviation lower bound to an outward child.
U/V is the likelihood ratio between the tilted mode and the original law. -/
theorem from_likelihood {a b r t w L z g s C A : Nat} (hr : 0<r) (ht : 0<t) (hb : 0<b)
    (hL : 0<L) (hw : 0<w) (fit : w≤t) (variance : r*t≤(r+t)*(L*L))
    (high : a*t≤b*r) (slow : 2*w*((b*r-a*t)+(a+b)*w)≤b*r)
    (pay : 32*A*(a+b)*(8*L)*(root s+1) ≤ g*b*w*C)
    (likely : 2^z*C*((r*(a+b))^r*(t*(a+b))^t) ≤ (root s+1)*(((r+t)*a)^r*((r+t)*b)^t))
    (hC : 0<C) :
    32*A*2^z*(a+b)^(r+t+1) ≤ g*(b*binomialTailWeight a b (r+t) r) := by
  let mode := r^r*t^t
  let den := (r+t)^(r+t)*(a^r*b^t)
  let gain := binomialTailWeight a b (r+t) r
  have lr : 2^z*C*((a+b)^(r+t)*mode) ≤ (root s+1)*den := by
    dsimp only [mode,den]
    simpa only [Nat.mul_pow,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using likely
  have tail := ModerateTail.tilted_tail_lower a b r t L w hr ht hb hL hw fit variance high slow
  rw [Nat.mul_assoc w] at tail
  change w*den ≤ (8*L)*mode*gain at tail
  have mpos : 0<mode := Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos ht)
  apply Nat.le_of_mul_le_mul_right (c:=C*(8*L)*mode) _ (Nat.mul_pos (Nat.mul_pos hC (by omega)) mpos)
  rw [Nat.pow_succ]
  calc
    _ = (32*A*(a+b)*(8*L))*(2^z*C*((a+b)^(r+t)*mode)) := by ac_rfl
    _ ≤ (32*A*(a+b)*(8*L))*((root s+1)*den) := Nat.mul_le_mul_left _ lr
    _ = (32*A*(a+b)*(8*L)*(root s+1))*den := by ac_rfl
    _ ≤ (g*b*w*C)*den := Nat.mul_le_mul_right _ pay
    _ = (g*b*C)*(w*den) := by ac_rfl
    _ ≤ (g*b*C)*((8*L)*mode*gain) := Nat.mul_le_mul_left _ tail
    _ = _ := by dsimp [gain]; ac_rfl

end Bootstrap.FineGain
