import Bootstrap.CoverProbability
import Bootstrap.Multiscale

/-! Scalar estimates for the dyadic iteration in Proposition 2.4. The next
rarity exponent is the largest power of two whose square is at most the
new side length. All constants and quotient roundings are explicit. -/
namespace Bootstrap.ScaleGrowth

open Bootstrap.Cover.Periodic (dyadicSide)

def nextK (d K : Nat) : Nat := 2^(K/(32*d))

def rarity (d K : Nat) : Nat → Nat
  | 0 => K
  | i+1 => nextK d (rarity d K i)

def radius (d K t : Nat) : Nat → Nat
  | 0 => t
  | i+1 => 3*dyadicSide (rarity d K i) d + radius d K t i

private def tracker (d K : Nat) := 2^(K/(64*d))

private theorem eight_mul_le_exp (e : Nat) (h : 8 ≤ e) : 8*e ≤ 2^e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hsmall : 8 ≤ e
    · have prev := ih hsmall
      rw [Nat.pow_succ, Nat.mul_two]
      omega
    · have he : e=7 := by omega
      subst e
      decide

private theorem exponent_doubles (K b : Nat) (hb : 0 < b) :
    2*(K/(2*b)) ≤ K/b := by
  apply (Nat.le_div_iff_mul_le hb).mpr
  have he : (2*(K/(2*b)))*b = (K/(2*b))*(2*b) := by ac_rfl
  rw [he]
  exact Nat.div_mul_le_self _ _

private theorem double_exponents (K d : Nat) (hd : 0 < d) :
    2*(K/(64*d)) ≤ K/(32*d) ∧ 2*(K/(32*d)) ≤ K/(16*d) := by
  constructor
  · simpa [show 2*(32*d)=64*d by omega] using exponent_doubles K (32*d) (by omega)
  · simpa [show 2*(16*d)=32*d by omega] using exponent_doubles K (16*d) (by omega)

private theorem next_square_le (K d : Nat) (hd : 0 < d) :
    nextK d K * nextK d K ≤ dyadicSide K d := by
  unfold nextK dyadicSide
  rw [←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hdbl := (double_exponents K d hd).2
  omega

private theorem tracker_square (K d : Nat) (hd : 0 < d) :
    tracker d K * tracker d K ≤ nextK d K := by
  unfold nextK tracker
  rw [←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hdbl := (double_exponents K d hd).1
  omega

private theorem self_le_exp (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ, Nat.mul_two]; omega

private theorem tracker_le_next (K d : Nat) (hd : 0 < d) : tracker d K ≤ nextK d K := by
  have sq := tracker_square K d hd
  have hp : 1 ≤ tracker d K := Nat.pow_pos (by decide)
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (tracker d K) hp) sq

private theorem next_le_side (K d : Nat) (hd : 0 < d) : nextK d K ≤ dyadicSide K d := by
  have sq := next_square_le K d hd
  have hp : 1 ≤ nextK d K := Nat.pow_pos (by decide)
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_left (nextK d K) hp) sq

private theorem tracker_grows {K d : Nat} (hd : 0 < d) (large : 64*d ≤ K/(64*d)) :
    tracker d K ≤ nextK d K / (64*d) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have h₁ := self_le_exp (K/(64*d))
  have h₂ : 64*d ≤ tracker d K := Nat.le_trans large (by unfold tracker; omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h₂) (tracker_square K d hd)

private theorem rarity_grows {K d : Nat} (hd : 0 < d) (large : 64*d ≤ K/(64*d)) :
    K ≤ nextK d K := by
  let e := K/(64*d)
  have rounded := Nat.lt_mul_div_succ K (by omega : 0 < 64*d)
  have lower := self_le_exp e
  change K < (64*d)*(e+1) at rounded
  have h₀ : 64*d ≤ 2^e := by change 64*d ≤ e at large; omega
  exact Nat.le_trans (Nat.le_of_lt rounded)
    (Nat.le_trans (Nat.mul_le_mul h₀ lower) (tracker_square K d hd))

private theorem room_next_radius {K d : Nat} (hd : 0 < d) (large : 64*d ≤ K/(64*d)) :
    4*dyadicSide K d ≤ nextK d (nextK d K) := by
  let e := K/(64*d)
  have he : 8 ≤ e := by change 64*d ≤ e at large; omega
  have upper : K/(16*d) < 4*(e+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have bound := Nat.lt_mul_div_succ K (by omega : 0 < 64*d)
    have eq : 4*(e+1)*(16*d) = (64*d)*(e+1) := by
      change 4*(e+1)*(16*d) = ((4*16)*d)*(e+1)
      ac_rfl
    simpa only [eq] using bound
  have room : K/(16*d) + 2 ≤ tracker d K := by
    have h := eight_mul_le_exp e he
    change _ ≤ 2^e
    omega
  have bound := Nat.pow_le_pow_right (n := 2) (by decide) room
  have heq : 2^(K/(16*d)+2) = 4*dyadicSide K d := by
    rw [Nat.pow_add]
    change dyadicSide K d * 4 = _
    exact Nat.mul_comm _ _
  rw [heq] at bound
  exact Nat.le_trans bound (Nat.le_trans (Nat.pow_le_pow_right (by decide) (tracker_grows hd large))
    (tracker_le_next (nextK d K) d hd))

/-- The terminal union bound absorbs the volume of the whole torus. -/
theorem terminal_budget {d K n : Nat} (hd : 16 ≤ d) (hK : d*d ≤ K)
    (stop : n ≤ 8*dyadicSide K d) : n^d * 2^(K/2) ≤ 2^K := by
  let j := K/(16*d)
  have hj := Nat.div_mul_le_self K (16*d)
  have h16 : 16*d ≤ K := Nat.le_trans (Nat.mul_le_mul_right _ hd) hK
  have heq : (K/(16*d))*(16*d) = 16*(j*d) := by dsimp [j]; ac_rfl
  rw [heq] at hj
  have ex : (j+3)*d + K/2 ≤ K := by rw [Nat.add_mul]; omega
  have hs : n ≤ 2^(j+3) := by
    rw [Nat.pow_add]
    simpa only [dyadicSide,j,show 2^3=8 by decide,Nat.mul_comm] using stop
  calc
    _ ≤ (2^(j+3))^d * 2^(K/2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
    _ = 2^((j+3)*d+K/2) := by rw [Nat.pow_add 2 ((j+3)*d) (K/2), Nat.pow_mul 2 (j+3) d]
    _ ≤ 2^K := Nat.pow_le_pow_right (by decide) ex

/-- All local inputs to the dyadic one-scale bound, at one index. -/
structure Ready (d K t i : Nat) : Prop where
  dimension : 16 ≤ d
  rarity_large : d*d ≤ rarity d K i
  side_large : 2*t ≤ dyadicSide (rarity d K i) d
  next_positive : 0 < rarity d K (i+1)
  next_square : rarity d K (i+1)*rarity d K (i+1) ≤ dyadicSide (rarity d K i) d
  window_le : t ≤ rarity d K (i+1)
  radius_le : radius d K t i ≤ rarity d K (i+1)
  initial_le : K ≤ rarity d K i
  increasing : rarity d K i ≤ rarity d K (i+1)

/-- Readiness of every scale and the first terminal index for every side
covered by the specified tower budget. -/
def Controlled (A t d K : Nat) : Prop :=
  (∀ i, Ready d K t i) ∧
  ∀ H n, n ≤ iterTower H (d^A) →
    ∃ J, J ≤ H ∧ n ≤ 8*dyadicSide (rarity d K J) d ∧
      (∀ i, i < J → 8*dyadicSide (rarity d K i) d < n) ∧
      n^d * 2^(rarity d K J/2) ≤ 2^(rarity d K J)

/-- A fixed explicit multiple of `d²` already suffices for this scalar part
of the rectangle argument. -/
theorem controlled_of_quadratic (A t d K : Nat) (hd16 : 16 ≤ d) (htd : t ≤ d)
    (initial : (64*(64+A))*(d*d) ≤ K) : Controlled A t d K := by
  have hdpos : 0 < d := by omega
  have cube : (64+A)*d ≤ K/(64*d) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    calc
      _ = (64*(64+A))*(d*d) := by ac_rfl
      _ ≤ _ := initial
  have base : 64*d ≤ K/(64*d) := Nat.le_trans
    (Nat.mul_le_mul_right _ (by omega : 64 ≤ 64+A)) cube
  have baseA : d^A ≤ tracker d K := by
    have ha : d*A ≤ K/(64*d) := by
      rw [Nat.mul_comm d A]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : A ≤ 64+A)) cube
    calc
      _ ≤ (2^d)^A := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_succ d) (self_le_exp d)) _
      _ = 2^(d*A) := (Nat.pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ha
  have large (i : Nat) : 64*d ≤ rarity d K i / (64*d) := by
    induction i with
    | zero => exact base
    | succ i ih =>
      have h := self_le_exp (rarity d K i / (64*d))
      have hh : 64*d ≤ tracker d (rarity d K i) := by unfold tracker; omega
      exact Nat.le_trans hh (tracker_grows hdpos ih)
  have inc (i : Nat) : rarity d K i ≤ rarity d K (i+1) := rarity_grows hdpos (large i)
  have initial (i : Nat) : K ≤ rarity d K i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.le_trans ih (inc i)
  have radius_ok (i : Nat) : radius d K t i ≤ rarity d K (i+1) := by
    induction i with
    | zero => exact Nat.le_trans (by omega : t ≤ 64*d) (Nat.le_trans base
        (Nat.le_trans (by unfold tracker; have hh := self_le_exp (K/(64*d)); omega)
          (tracker_le_next K d hdpos)))
    | succ i ih =>
      have hside := next_le_side (rarity d K i) d hdpos
      have hR : radius d K t i ≤ dyadicSide (rarity d K i) d := Nat.le_trans ih hside
      have upper : 3*dyadicSide (rarity d K i) d + radius d K t i ≤ 4*dyadicSide (rarity d K i) d := by omega
      exact Nat.le_trans upper (room_next_radius hdpos (large i))
  have all (i : Nat) : Ready d K t i := by
    let Ki := rarity d K i
    have hlarge : 64*d ≤ Ki/(64*d) := large i
    have hm := Nat.div_mul_le_self Ki (64*d)
    have hdim : d*d ≤ Ki := Nat.le_trans
      (Nat.mul_le_mul (by omega : d ≤ Ki/(64*d)) (by omega : d ≤ 64*d)) hm
    have htrack : 64*d ≤ tracker d Ki := by
      have := self_le_exp (Ki/(64*d))
      unfold tracker
      omega
    have hn : 64*d ≤ nextK d Ki := Nat.le_trans htrack (tracker_le_next Ki d hdpos)
    exact ⟨hd16,hdim,Nat.le_trans (by omega : 2*t ≤ 64*d)
      (Nat.le_trans hn (next_le_side Ki d hdpos)),Nat.pow_pos (by decide),
      next_square_le Ki d hdpos,Nat.le_trans (by omega : t ≤ 64*d) hn,
      radius_ok i,initial i,inc i⟩
  refine ⟨all,?_⟩
  intro H n side
  let L := fun i => dyadicSide (rarity d K i) d
  let w := fun i => tracker d (rarity d K i)
  have growth (i : Nat) (_ : i < H) : 2^(w i) ≤ w (i+1) :=
    Nat.pow_le_pow_right (by decide) (tracker_grows hdpos (large i))
  have cutoff (i : Nat) (_ : i ≤ H) : w i ≤ 8*L i := by
    have hi : w i ≤ L i := Nat.le_trans (tracker_le_next _ _ hdpos) (next_le_side _ _ hdpos)
    omega
  obtain ⟨J,hJ,last,prior⟩ := Multiscale.stopping_index n (d^A) H L w side baseA growth cutoff
  exact ⟨J,hJ,last,prior,terminal_budget hd16 (all J).rarity_large last⟩

/-- The dimension cutoff works for every initial `K ≥ ⌊d³/C⌋`, fixed
local radius `t`, every scale, and every polynomial starting side `d^A`.
The actual stopping index can be zero. -/
theorem eventually_ready (C A t : Nat) (hC : 0 < C) :
    ∃ D, ∀ d, D ≤ d → ∀ K, d^3/C ≤ K →
      Controlled A t d K := by
  refine ⟨16+t+64*(64+A)*C,?_⟩
  intro d hd K hK
  apply controlled_of_quadratic A t d K (by omega) (by omega)
  apply Nat.le_trans _ hK
  apply (Nat.le_div_iff_mul_le hC).mpr
  calc
    _ = (64*(64+A)*C)*(d*d) := by ac_rfl
    _ ≤ d*(d*d) := Nat.mul_le_mul_right _ (by omega)
    _ = d^3 := by simp [Nat.pow_succ,Nat.mul_assoc]

/-- The same scalar conclusions under the full rarity hypothesis
`K(d)/d² → ∞` in Proposition 2.4. -/
theorem eventually_ready_superquadratic (A t : Nat) (K : Nat → Nat)
    (large : ∀ b, ∃ D, ∀ d, D ≤ d → b*(d*d) ≤ K d) :
    ∃ D, ∀ d, D ≤ d → Controlled A t d (K d) := by
  obtain ⟨D,hD⟩ := large (64*(64+A))
  exact ⟨D+t+16, fun d hd => controlled_of_quadratic A t d _ (by omega) (by omega) (hD d (by omega))⟩

private theorem square_succ_le_pow (q : Nat) (hq : 6 ≤ q) : (q+1)*(q+1) ≤ 2^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : 6 ≤ q
    · have prev := ih h
      have enough := Nat.mul_le_mul_right (q+1) (by omega : 3 ≤ q+1)
      have expand : (q+2)*(q+2) = (q+1)*(q+1) + 2*(q+1) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_two]
        omega
      rw [Nat.pow_succ, Nat.mul_two]
      change (q+2)*(q+2) ≤ _
      omega
    · have eq : q=5 := by omega
      subst q
      decide

private theorem pair_gain : ∀ d : Nat, 2^d * 2^(d/2) ≤ 3^d
  | 0 => by decide
  | 1 => by decide
  | d+2 => by
    have prev := pair_gain d
    have eq : (d+2)/2 = d/2+1 := by omega
    calc
      _ = 8*(2^d*2^(d/2)) := by
        rw [eq, Nat.pow_add 2 d 2, Nat.pow_succ]
        change (2^d*(2*2))*(2^(d/2)*2) = ((2*2)*2)*(2^d*2^(d/2))
        ac_rfl
      _ ≤ 8 * 3^d := Nat.mul_le_mul_left _ prev
      _ ≤ 9 * 3^d := Nat.mul_le_mul_right _ (by decide)
      _ = 3^(d+2) := by rw [Nat.pow_add]; exact Nat.mul_comm _ _

/-- Any fixed power of the neighbour count is absorbed by the dyadic
factor from grouping the `d` coordinates in pairs. -/
theorem eventual_ball_budget (m : Nat) :
    ∃ D, ∀ d, D ≤ d → (2*d+1)^m ≤ 2^(d/2) := by
  let b := 2*(m+1)
  let c := 4*(m+1)
  refine ⟨(6+c)*b,?_⟩
  intro d hd
  let q := d/b
  have hb : 0 < b := by dsimp [b]; omega
  have hq : 6+c ≤ q := (Nat.le_div_iff_mul_le hb).mpr hd
  have bound := Nat.lt_mul_div_succ d hb
  change d < b*(q+1) at bound
  have cb : c = 2*b := by dsimp [b,c]; omega
  have cprod : c*(q+1) = 2*(b*(q+1)) := by rw [cb,Nat.mul_assoc]
  have width : 2*d+1 ≤ 2^q := by
    calc
      _ ≤ c*(q+1) := by omega
      _ ≤ (q+1)*(q+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^q := square_succ_le_pow q (by omega)
  have time := Nat.div_mul_le_self d b
  change q*b ≤ d at time
  have eq : q*b = (q*m+q)*2 := by
    dsimp [b]
    rw [Nat.mul_comm 2 (m+1), ←Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  rw [eq] at time
  calc
    _ ≤ (2^q)^m := Nat.pow_le_pow_left width _
    _ = 2^(q*m) := (Nat.pow_mul ..).symm
    _ ≤ 2^(d/2) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A torus of any side at least three has space for `2^d` separated
centres for the fixed-radius tests, for all sufficiently large dimensions. -/
theorem eventual_packing_budget (h : Nat) :
    ∃ D, ∀ d, D ≤ d → 2^d*(2*d+1)^(2*h) ≤ 3^d := by
  obtain ⟨D,ball⟩ := eventual_ball_budget (2*h)
  exact ⟨D,fun d hd => Nat.le_trans (Nat.mul_le_mul_left _ (ball d hd)) (pair_gain d)⟩

end Bootstrap.ScaleGrowth
