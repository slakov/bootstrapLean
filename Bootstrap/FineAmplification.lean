import Bootstrap.FineTorus

/-! The post-local survival estimate in Section 4. The integer exponent
`strongExponent d` exceeds twice the seventh-fourth power of the dimension,
as expressed by an inequality of fourth powers. -/
namespace Bootstrap.FineAmplification

open FineTorus SurvivorAmplification SurvivorSpheres Bernoulli FineSchedule FineScale

def strongExponent (d : Nat) := 2^(7*d.log2/4+4)

theorem exponent_large (d : Nat) : 16*d^7 ≤ (strongExponent d)^4 := by
  let j := d.log2
  have p := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=d))) 7
  calc
    _ ≤ 2^4*(2^(j+1))^7 := Nat.mul_le_mul_left _ p
    _ = 2^(4+(j+1)*7) := by rw [←Nat.pow_mul,←Nat.pow_add]
    _ ≤ 2^((7*j/4+4)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := Nat.pow_mul ..

private theorem factorial_bounds (u : Nat) : 0<factorial u ∧ factorial u≤u^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    refine ⟨Nat.mul_pos ih.1 (by omega),?_⟩
    change factorial u*(u+1) ≤ (u+1)^(u+1)
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ih.2 (Nat.pow_le_pow_left (by omega) _))

private theorem time_budget : ∃ D, ∀ d, D≤d →
    let t := stages (L d)+1; let u := t+2
    4*((4+u)*u+4) ≤ d.log2 := by
  obtain ⟨S,eventual⟩ := eventual_poly_le_two_pow 2048 2
  refine ⟨2^(2^S),?_⟩
  intro d large
  let j := d.log2
  let q := (j+3).log2
  let t := stages (L d)+1
  let u := t+2
  have dj : d≠0 := by have := Nat.two_pow_pos (2^S); omega
  have start : 2^S≤j := (Nat.le_log2 dj).mpr large
  have lq : S≤q := (Nat.le_log2 (by omega : j+3≠0)).mpr (by omega)
  have plenty := eventual q lq
  have endq := Nat.log2_self_le (by omega : j+3≠0)
  change 2^q≤j+3 at endq
  have lmax := log_cap d
  have st := (schedule_time (L d) (cap (L d)) (Nat.le_refl _)).2
  have qmax : ((L d).log2+1).log2≤q :=
    (Nat.le_log2 (by omega : j+3≠0)).mpr (Nat.le_trans (Nat.log2_self_le (by omega))
      (by have := Nat.log2_le_self (L d); change (L d).log2+1≤d.log2+3; omega))
  have ub : u≤q+9 := by dsimp only [u,t]; omega
  have both := Nat.mul_le_mul (show 4+u≤16*(q+1) by omega) (show u≤16*(q+1) by omega)
  have polynomial : (16*(q+1))*(16*(q+1)) = 256*(q+1)^2 := by rw [Nat.pow_two]; grind
  have pos := Nat.pow_pos (by omega : 0<q+1) (n:=2)
  change 4*((4+u)*u+4)≤j
  omega

private theorem small_powers (u : Nat) :
    (2^2)^u*(2^2)^u*(2^u)^u = 2^((4+u)*u) := by
  calc
    _ = 2^((2*u+2*u)+u*u) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul 2 2 u, Nat.pow_mul 2 u u]
    _ = _ := by rw [Nat.add_mul]; congr 1; omega

private theorem rearrange (X d t u : Nat) :
    X*((3*d)^t)*(4^u*factorial u) = (X*(3^t*4^u*factorial u))*d^t := by
  rw [Nat.mul_pow]
  ac_rfl

set_option maxHeartbeats 400000 in
/-- At time 2t+2 the genuine torus one-site survival probability is at most
2^-strongExponent(d), assuming the canonical weak one-site estimate at t. -/
theorem post_local : ∃ D, ∀ d n a b, D≤d → 3≤n → 0<a+b →
    let t := stages (L d)+1
    (∀ x : Site d n, survivorWeight a b t x*2^errorExponent d≤(a+b)^(n^d)) →
    ∀ x : Site d n, survivorWeight a b (2*t+2) x*2^strongExponent d≤(a+b)^(n^d) := by
  obtain ⟨D,rate⟩ := time_budget
  obtain ⟨E,weak⟩ := path_budget
  refine ⟨max 2 (max D E),?_⟩
  intro d n a b large hn ab t uniform x
  let u := t+2
  let j := d.log2
  let X := strongExponent d
  let den := 4^u*factorial u
  let r := ceilQuot (d^u) den
  let K := (2*d+1)^t
  have small := rate d (by omega)
  change 4*((4+u)*u+4)≤j at small
  have fact := factorial_bounds u
  have dep : 0<den := Nat.mul_pos (Nat.pow_pos (by decide)) fact.1
  have hi : d^u≤r*den := (ceilQuot_le_iff dep).mp (Nat.le_refl _)
  have dp := Nat.pow_pos (by omega : 0<d) (n:=u)
  have rp : 0<r := by
    by_cases hr : r=0
    · rw [hr,Nat.zero_mul] at hi; omega
    · omega
  have threshold : (r-1)*den <d^u := by
    apply Nat.lt_of_not_ge
    intro hh
    have bad : r≤r-1 := (ceilQuot_le_iff dep).mpr hh
    omega
  have smallU : 4*u≤d := by
    have := Nat.log2_le_self d
    have := Nat.le_mul_of_pos_left u (by omega : 0<4+u)
    dsimp only [j] at small; omega
  have enough : 16*(2*d)^u*2^1 ≤ r*2^errorExponent d := by
    let B := 2*d+1
    have base : 2≤B := by dsimp [B]; omega
    have pos : 0<B := by omega
    calc
      _ = 2^5*(2*d)^u := by omega
      _ ≤ B^5*B^u := Nat.mul_le_mul (Nat.pow_le_pow_left base _) (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
      _ = B^(5+u) := (Nat.pow_add ..).symm
      _ ≤ B^(56*t) := Nat.pow_le_pow_right pos (by dsimp only [u,t]; omega)
      _ ≤ 2^errorExponent d := weak d (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ rp
  have raw := dyadic hn a b t u r 1 (errorExponent d) ab rp smallU threshold x enough uniform
  have expo : 3^t*4^u*factorial u ≤ 2^((4+u)*u) := by
    have three : 3^t≤(2^2)^u :=
      Nat.le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) _) (Nat.pow_le_pow_right (by decide) (by dsimp [u]; omega))
    have ff := Nat.le_trans fact.2 (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=u))) u)
    calc
      _ ≤ (2^2)^u*(2^2)^u*(2^u)^u := Nat.mul_le_mul (Nat.mul_le_mul_right _ three) ff
      _ = _ := small_powers u
  have pend : X*(3^t*4^u*factorial u)≤d^2 := by
    calc
      _ ≤ 2^(7*j/4+4)*2^((4+u)*u) := Nat.mul_le_mul_left _ expo
      _ = 2^(7*j/4+4+(4+u)*u) := (Nat.pow_add ..).symm
      _ ≤ 2^(j*2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^j)^2 := Nat.pow_mul ..
      _ ≤ d^2 := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have xk : X*K≤r := by
    apply Nat.le_of_mul_le_mul_right _ dep
    apply Nat.le_trans _ hi
    calc
      _ ≤ (X*((3*d)^t))*den := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2*d+1≤3*d) _))
      _ = (X*(3^t*4^u*factorial u))*d^t := rearrange X d t u
      _ ≤ d^2*d^t := Nat.mul_le_mul_right _ pend
      _ = _ := by rw [←Nat.pow_add]; congr 1; dsimp [u]; omega
  have kp : 0<K := Nat.pow_pos (by omega)
  have tt : 2*t+2=t+u := by dsimp [u]; omega
  rw [tt]
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt kp)).mp
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) xk)) (by simpa using raw)

end Bootstrap.FineAmplification
