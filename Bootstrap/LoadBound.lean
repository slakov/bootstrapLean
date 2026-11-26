import Std

/-! Discrete log-convexity of the two-point moment used for bounded input
multiplicity. Both values of the tilt and both Bernoulli weights are integers. -/
namespace Bootstrap.Bernoulli

private theorem ratio_step_bound (s : Nat → Nat) (A B i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n → A*s (j+1) ≤ B*s j) :
    A^n*s (i+n) ≤ B^n*s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun j h₁ h₂ => h j h₁ (by omega))
    have hs := h (i+n) (by omega) (by omega)
    calc
      _ = A^n * (A * s (i+n+1)) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ A^n * (B * s (i+n)) := Nat.mul_le_mul_left _ hs
      _ = B*(A^n*s (i+n)) := by ac_rfl
      _ ≤ B*(B^n*s i) := Nat.mul_le_mul_left _ h₀
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem ratio_step_lower (s : Nat → Nat) (A B i n : Nat)
    (h : ∀ j, i ≤ j → j < i+n → A*s j ≤ B*s (j+1)) :
    A^n*s i ≤ B^n*s (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ := ih (fun j h₁ h₂ => h j h₁ (by omega))
    have hs := h (i+n) (by omega) (by omega)
    calc
      _ = A*(A^n*s i) := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ A*(B^n*s (i+n)) := Nat.mul_le_mul_left _ h₀
      _ = B^n*(A*s (i+n)) := by ac_rfl
      _ ≤ B^n*(B*s (i+n+1)) := Nat.mul_le_mul_left _ hs
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- A positive sequence with increasing ratios lies below its chords on a
logarithmic scale. No logarithms or roots are needed in the conclusion. -/
theorem discrete_logconvex_chord (s : Nat → Nat) (pos : ∀ j, 0 < s j)
    (mono : ∀ i j, i ≤ j → s (i+1)*s j ≤ s i*s (j+1))
    (w r : Nat) : (s w)^(w+r) ≤ (s 0)^r * (s (w+r))^w := by
  have left := ratio_step_bound s (s w) (s (w+1)) 0 w (fun j _ hj => by
    simpa only [Nat.mul_comm] using mono j w (by omega))
  simp only [Nat.zero_add] at left
  have right := ratio_step_lower s (s (w+1)) (s w) w r (fun j hj _ => mono w j hj)
  have L := Nat.pow_le_pow_left left r
  have R := Nat.pow_le_pow_left right w
  simp only [Nat.mul_pow, ← Nat.pow_mul] at L R
  have he : w*r = r*w := Nat.mul_comm _ _
  rw [← he] at R
  have h := Nat.mul_le_mul L R
  let factor := (s w)^(w*r) * (s (w+1))^(w*r)
  have hf : 0 < factor := Nat.mul_pos (Nat.pow_pos (pos _)) (Nat.pow_pos (pos _))
  apply Nat.le_of_mul_le_mul_left (c := factor) _ hf
  dsimp [factor]
  rw [Nat.pow_add]
  calc
    _ = ((s w)^(w*r)*(s w)^r) * ((s (w+1))^(w*r)*(s w)^w) := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl

def bitMoment (a b u t w : Nat) : Nat := b*u^w+a*t^w

private theorem bitMoment_ratio (a b u t i j : Nat) (hut : u ≤ t) (hij : i ≤ j) :
    bitMoment a b u t (i+1)*bitMoment a b u t j ≤
      bitMoment a b u t i*bitMoment a b u t (j+1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  let z := a*b*u^i*t^i
  have hpow := Nat.pow_le_pow_left hut r
  have hx : u * t^r + t * u^r ≤ t * t^r + u * u^r := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hut
    have hh := Nat.mul_le_mul_left v hpow
    conv => lhs; arg 2; lhs; rw [hv]
    conv => rhs; arg 1; lhs; rw [hv]
    simp only [Nat.add_mul]
    omega
  have hz := Nat.mul_le_mul_left z hx
  let c := b^2*u^(i+1)*u^(i+r) + a^2*t^(i+1)*t^(i+r)
  calc
    _ = c + z*(u*t^r+t*u^r) := by
      simp only [bitMoment, c, z, Nat.pow_succ, Nat.pow_add, Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ ≤ c + z*(t*t^r+u*u^r) := Nat.add_le_add_left hz _
    _ = _ := by
      simp only [bitMoment, c, z, Nat.pow_succ, Nat.pow_add, Nat.add_mul, Nat.mul_add]
      ac_rfl

/-- A bit read by `w ≤ k` tests can be charged its proportional share of a
full `k`th moment. The rational tilt is `t/u`. -/
theorem bitMoment_load (a b u t k w : Nat) (hab : 0 < a+b) (hu : 0 < u)
    (hut : u ≤ t) (hw : w ≤ k) :
    (b*u^w+a*t^w)^k ≤ (a+b)^(k-w)*(b*u^k+a*t^k)^w := by
  have hp (j : Nat) : 0 < bitMoment a b u t j := by
    have ht : 0 < t := by omega
    by_cases ha : a = 0
    · have hb : 0 < b := by omega
      simpa [bitMoment, ha] using Nat.mul_pos hb (Nat.pow_pos (n := j) hu)
    · exact Nat.add_pos_right _ (Nat.mul_pos (by omega : 0 < a) (Nat.pow_pos ht))
  have h := discrete_logconvex_chord (bitMoment a b u t) hp
    (fun i j h => bitMoment_ratio a b u t i j hut h) w (k-w)
  rw [show w + (k-w) = k by omega] at h
  simpa only [bitMoment, Nat.pow_zero, Nat.mul_one, Nat.add_comm b a] using h

end Bootstrap.Bernoulli
