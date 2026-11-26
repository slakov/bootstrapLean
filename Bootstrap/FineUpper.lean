import Bootstrap.CreditScale
import Bootstrap.FineLocal
import Bootstrap.FineProfile
import Bootstrap.FineLinear

/-! The sufficient tower height in Proposition 4.5 and its zero-height
branches. All estimates use the actual Bernoulli laws on the two graphs. -/
namespace Bootstrap.FineUpper
open Bernoulli FineScale FineInversion GrowthHeight CreditScale

def tail (g : GridKind) (a b d n : Nat) : Prop :=
  weight a b (sites n d).length (fun s => ¬fillEvent (g.adj d n) s)*4^d ≤ (a+b)^(n^d)

theorem periodic {a b d n : Nat} (h : tail .box a b d n) : tail .torus a b d n := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono ?_)) h
  intro s fail fills
  exact fail (box_fills_torus fills)

theorem half {g : GridKind} {a b d n : Nat} (hd : 0<d) (mass : 0<a+b)
    (h : tail g a b d n) : AtLeastHalf (g.adj d n) a b := by
  have four : 2 ≤ 4^d := Nat.le_trans (by decide : 2≤4^1) (Nat.pow_le_pow_right (by decide) hd)
  have hh := Nat.le_trans (Nat.mul_le_mul_left _ four) h
  have split := weight_add_compl a b (sites n d).length (fillEvent (g.adj d n))
  rw [←sites_length n d] at hh
  refine ⟨mass,?_⟩
  unfold fillWeight
  omega

private theorem linear_radius (C : Nat) (hc : 0<C) : ∃ D, ∀ d J, D≤d →
    radius d (C*d) J+2 ≤ tower (J+height d+2) := by
  obtain ⟨D,h⟩ := polynomial_majorize 1 C
  refine ⟨D+2,?_⟩
  intro d J large
  have cd := Nat.le_mul_of_pos_left d hc
  apply Nat.le_trans (padded_radius_le (by omega) (by omega))
  rw [show J+height d+2=height d+2+J by omega]
  apply h d _ (by omega) (by omega)
  simpa using Nat.mul_le_mul_left C (show d≤d+1 by omega)

private theorem torus_zero (K : Nat) (hK : 0<K) :
    ∃ D, ∀ d n a b, D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
      depth a b d (FineLocal.margin K)=0 → tail .torus a b d n := by
  obtain ⟨D,h⟩ := FineTorus.all_sides K hK
  obtain ⟨S,gain⟩ := FineLocal.gain K hK
  refine ⟨D+S,?_⟩
  intro d n a b large hn ha ab density zero
  let m := FineLocal.margin K
  have bound := (ceilQuot_le_iff (x:=(b-a)*d-correction a b d (L d-(m+1))) (m:=0)
    (by omega : 0<b)).mp (Nat.le_of_eq zero)
  have diff : (b-a)*d ≤ correction a b d (L d-(m+1)) := by simp only [Nat.zero_mul] at bound; omega
  have eq : (a+b)*d-a*(2*d)=(b-a)*d := by
    rw [Nat.sub_mul]; have sum : (a+b)*d=a*d+b*d := Nat.add_mul ..; have tw : a*(2*d)=a*d+a*d := by grind
    omega
  have fine := root_le_iff.mp diff
  have hcut : L d-(m+1) ≤ L d-m := by omega
  have start := FineLocal.simpler_test (k:=d) (ell:=0) (s:=d) (a:=a) (b:=b) (l:=L d-m) rfl (by
    simp only [Nat.add_zero,eq]
    exact Nat.le_trans fine (Nat.mul_le_mul_left _ hcut))
  simp only [Nat.add_zero] at start
  have coarse := Nat.le_trans start (Nat.mul_le_mul_left _ (Nat.sub_le (L d) m))
  apply h d n a b d (by omega) hn ha (by omega) density (Nat.le_refl _) coarse
  apply gain d d 0 a b d (by omega) rfl (Nat.le_mul_of_pos_left _ hK) ha ab density
  simpa only [Nat.add_zero] using start

/-- Assemble propagation up to the selected depth. The local input is
uniform in the admissible densities, widths, and large face dimensions. -/
theorem from_local (K F k₀ : Nat) (hK : 0<K) (hKF : K≤F)
    (loc : ∀ k ell m a b, k₀<k → 2≤m → 0<a → a≤b → a+b≤K*a →
      ((a+b)*k-a*(2*k+ell))^2≤a*(a+b)*(k+ell)*(L (k+ell)-FineLocal.margin F) →
      ProfileGrowth.LocalTest a b k ell m) :
    ∃ C D, 0<C ∧ ∀ d n a b, D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
      let J := depth a b d (FineLocal.margin F)
      (tower (J+height d+2)≤n → tail .box a b d n ∧ tail .torus a b d n) ∧
      (J=0 → tail .torus a b d n ∧ (C*d≤n → tail .box a b d n)) := by
  obtain ⟨S,steps⟩ := CreditScale.steps (FineLocal.margin F)
  obtain ⟨C,D,cp,run⟩ := ProfileGrowth.box_from_local K (max k₀ S) hK
  obtain ⟨D₁,rad⟩ := linear_radius C cp
  obtain ⟨D₂,tor⟩ := torus_zero F (by omega)
  refine ⟨C+2,D+D₁+D₂+2,by omega,?_⟩
  intro d n a b large hn ha ab density J
  have cd := Nat.le_mul_of_pos_left d cp
  have applyBox (fit : radius d (C*d) J+2 ≤ n) : tail .box a b d n := by
    have bd := run a b d n J (by omega) ha density (base a b (FineLocal.margin F) S)
      (fun ell => base_zero _ _ _ _ ell) (by
        intro k ell _ big hit
        obtain tiny|start := hit
        · omega
        · exact loc k ell _ a b (by omega) (by omega) ha ab density start)
      (steps a b d ab (by omega) (by omega)) fit
    simpa only [tail,GridKind.adj,show (4:Nat)=2^2 by decide,←Nat.pow_mul] using bd
  constructor
  · intro side
    have fill := applyBox (Nat.le_trans (rad d J (by omega)) side)
    exact ⟨fill,periodic fill⟩
  · intro zero
    refine ⟨tor d n a b (by omega) hn ha ab (Nat.le_trans density (Nat.mul_le_mul_right a hKF)) zero,?_⟩
    intro side
    apply applyBox
    rw [zero]; change C*d+2≤n
    rw [Nat.add_mul] at side; omega

/-- The upper estimate with one compensated logarithm, for every rational
density in a fixed compact interval up to one half. -/
theorem high_test (K : Nat) (hK : 0<K) :
    ∃ Cb Cs D, 0<Cs ∧ ∀ d n a b, D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
      let J := depth a b d Cb
      (tower (J+height d+2)≤n → tail .box a b d n ∧ tail .torus a b d n) ∧
      (J=0 → tail .torus a b d n ∧ (Cs*d≤n → tail .box a b d n)) := by
  obtain ⟨k₀,localTests⟩ := FineProfile.local_tests K hK
  have KF : K≤100*K^2 := by
    rw [Nat.pow_two]
    have kk := Nat.le_mul_of_pos_left K hK
    omega
  exact ⟨FineLocal.margin (100*K^2),from_local K _ k₀ hK KF localTests⟩

/-- Subtracting a fixed constant from the logarithm changes the cleared
square-root credit by at most a fixed multiple of the next-order window.
The bound is uniform in the numerator and denominator of the density. -/
theorem correction_loss (B : Nat) : ∃ D, ∀ d a b, D≤d → 0<a →
    correction a b d (L d) ≤ correction a b d (L d-B)+(8*B+1)*(a+b)*unit d := by
  obtain ⟨D,largeL⟩ := LogScale.diverges (2*B+1)
  obtain ⟨S,largeU⟩ := unit_dominates 1 0
  refine ⟨D+S,?_⟩
  intro d a b large ha
  let l := L d
  let v := l-B
  let w := unit d
  let Z := a+b
  let r := correction a b d v
  have lb : 2*B+1≤l := largeL d (by omega)
  have wp : 0<w := by have hh := largeU d (by omega); simpa [w] using hh
  have hZ : 0<Z := by dsimp [Z]; omega
  have vl : v≤l := Nat.sub_le .. 
  have ev : v+B=l := Nat.sub_add_cancel (by omega)
  have lg : l≤2*v := by omega
  have ⟨small,big⟩ := unit_window d (by omega) wp
  change w^2*l≤d at small
  change d≤4*(w^2*l) at big
  have vlow := Nat.le_trans (Nat.mul_le_mul_left (w^2) vl) small
  have piece : a*w*v≤r := root_le_iff.mpr (by
    calc (a*w*v)^2 = (a*a)*(w^2*v)*v := by simp only [Nat.pow_two]; ac_rfl
         _ ≤ (a*Z)*d*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left a (by dsimp [Z]; omega)) vlow))
  have dcap : d≤8*(w^2*v) := by
    have up := Nat.mul_le_mul_left (w^2) lg
    rw [show w^2*(2*v)=2*(w^2*v) by ac_rfl] at up
    omega
  let e := 8*B*Z*w
  have pay : a*Z*d*B≤e*r := by
    calc a*Z*d*B ≤ a*Z*(8*(w^2*v))*B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left _ dcap)
         _ = e*(a*w*v) := by dsimp [e]; rw [Nat.pow_two]; ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left e piece
  have below := (root_spec (a*Z*d*v)).2
  change a*Z*d*v<(r+1)^2 at below
  have sq : (r+1)^2+e*r ≤ (r+1+e)^2 := by
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul]; omega
  have cmp : a*Z*d*l < (r+1+e)^2 := by
    rw [←ev,Nat.mul_add]
    omega
  have full := (root_spec (a*Z*d*l)).1
  have high := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (Nat.lt_of_le_of_lt full cmp)
  have one := Nat.mul_pos hZ wp
  change correction a b d (L d)<r+1+e at high
  change correction a b d (L d) ≤ r+(8*B+1)*Z*w
  dsimp only [e] at high
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega

/-- The height overhead is eventually absorbed in the next-order window. -/
theorem height_window : ∃ D, ∀ d, D≤d → height d+4≤unit d := by
  obtain ⟨D,large⟩ := unit_dominates 4 1
  refine ⟨D,?_⟩
  intro d hd
  have hh : height d≤d.log2+2 := height_le_iff.mpr (by
    rw [show d.log2+2=(d.log2+1)+1 by omega,tower_succ]
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n:=d))) (Nat.pow_le_pow_right (by decide) (le_tower_self _)))
  have hw := large d hd
  rw [Nat.pow_one] at hw
  omega

private theorem at_height {a b d n B : Nat} (hb : 0<b)
    (high : (b-a)*d+(8*(B+1)+3)*(a+b)*unit d ≤ b*height n+correction a b d (L d))
    (cost : correction a b d (L d) ≤ correction a b d (L d-(B+1))+
      (8*(B+1)+1)*(a+b)*unit d) (overhead : height d+4≤unit d) :
    depth a b d B=0 ∨ tower (depth a b d B+height d+2)≤n := by
  let J := depth a b d B
  let T := (b-a)*d
  let w := unit d
  let R := correction a b d (L d-(B+1))
  let h := height n
  by_cases atZero : J=0
  · exact Or.inl atZero
  right
  have split : (8*(B+1)+3)*(a+b)*w=(8*(B+1)+1)*(a+b)*w+2*((a+b)*w) := by grind
  change T+(8*(B+1)+3)*(a+b)*w ≤ b*h+_ at high
  rw [split] at high
  change _≤R+(8*(B+1)+1)*(a+b)*w at cost
  have slack : T+b*(height d+3)≤b*h+R := by
    have price : b*(height d+3)≤(a+b)*w := Nat.mul_le_mul (by omega) (by omega)
    omega
  have excess : R<T := by
    by_cases yes : R<T
    · exact yes
    have zr : T-R=0 := by omega
    have j0 := (ceilQuot_le_iff (x:=T-R) (m:=0) hb).mpr (by rw [zr]; omega)
    change J≤0 at j0; omega
  have sh : height d+3≤h := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ hb
    omega
  have remaining : h-(height d+3)+(height d+3)=h := Nat.sub_add_cancel sh
  have hstep : J≤h-(height d+3) := by
    apply (ceilQuot_le_iff (x:=T-R) hb).mpr
    have cap := congrArg (b*·) remaining
    change b*(h-(height d+3)+(height d+3))=b*h at cap
    rw [Nat.mul_add] at cap
    rw [Nat.mul_comm _ b]
    omega
  exact Nat.le_of_lt (lt_height_iff.mp (by change J+height d+2<h; omega))

/-- Uniform upper balance test in the actual filling probabilities. -/
theorem from_balance (K : Nat) (hK : 0<K) :
    ∃ C Cs D, 0<Cs ∧ ∀ d n a b, D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
      (b-a)*d+C*(a+b)*unit d ≤ b*height n+correction a b d (L d) →
      tail .torus a b d n ∧ (Cs*d≤n → tail .box a b d n) := by
  obtain ⟨B,Cs,E,cs,test⟩ := high_test K hK
  obtain ⟨D₁,cost⟩ := correction_loss (B+1)
  obtain ⟨D₂,overhead⟩ := height_window
  refine ⟨8*(B+1)+3,Cs,E+D₁+D₂,cs,?_⟩
  intro d n a b hd hn ha ab density balance
  have tests := test d n a b (by omega) hn ha ab density
  rcases at_height (by omega : 0<b) balance (cost d a b (by omega) ha) (overhead d (by omega)) with zero|tall
  · exact tests.2 zero
  · have fills := tests.1 tall
    exact ⟨fills.2,fun _ => fills.1⟩

private theorem depth_mono {a b d B C : Nat} (hb : 0<b) (bc : B≤C) :
    depth a b d B≤depth a b d C := by
  have logs : L d-(C+1)≤L d-(B+1) := by omega
  have roots : correction a b d (L d-(C+1))≤correction a b d (L d-(B+1)) :=
    root_le_iff.mpr (Nat.le_trans (root_spec _).1 (Nat.mul_le_mul_left _ logs))
  apply ceilQuot_mono hb
  omega

private theorem zero_linear {d a b B : Nat} (hd : 0<d) (hb : 0<b) (ab : a≤b)
    (h : depth a b d B=0) : (b-a)^2*d≤2*a*b*(L d-(B+1)) := by
  have bound := (ceilQuot_le_iff (x:=(b-a)*d-correction a b d (L d-(B+1))) (m:=0) hb).mp (Nat.le_of_eq h)
  have rt : (b-a)*d ≤ correction a b d (L d-(B+1)) := by simp only [Nat.zero_mul] at bound; omega
  have sq := root_le_iff.mp rt
  rw [Nat.mul_pow,Nat.pow_two d] at sq
  have smaller : (b-a)^2*d≤a*(a+b)*(L d-(B+1)) := by
    apply Nat.le_of_mul_le_mul_right (c:=d) _ hd
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sq
  apply Nat.le_trans smaller (Nat.mul_le_mul_right _ ?_)
  rw [show 2*a*b=a*(2*b) by ac_rfl]
  exact Nat.mul_le_mul_left a (by omega)

/-- The balance constant is chosen before the lower bound on the ratio
of side to dimension. Thus only the dimension cutoff can depend on that
ratio. A constant failure bound suffices for the median. -/
theorem slope_balance (K : Nat) (hK : 0<K) :
    ∃ C, ∀ s t, 0<t → t<s → ∃ D, ∀ d n a b, D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
      (b-a)*d+C*(a+b)*unit d ≤ b*height n+correction a b d (L d) →
      AtLeastHalf (torusAdj (d:=d) (n:=n)) a b ∧ (s*d≤t*n → AtLeastHalf (boxAdj (d:=d) (n:=n)) a b) := by
  obtain ⟨B,Cs,E,_,test⟩ := high_test K hK
  let B' := max B (FineLocal.margin K)
  obtain ⟨D₁,cost⟩ := correction_loss (B'+1)
  obtain ⟨D₂,overhead⟩ := height_window
  refine ⟨8*(B'+1)+3,?_⟩
  intro s t ht slope
  obtain ⟨D₃,linear⟩ := FineLinear.eventual K s t 2 hK ht slope
  refine ⟨E+D₁+D₂+D₃+1,?_⟩
  intro d n a b hd hn ha ab density balance
  have tests := test d n a b (by omega) hn ha ab density
  have mono := depth_mono (a:=a) (d:=d) (by omega : 0<b) (Nat.le_max_left B (FineLocal.margin K))
  rcases at_height (by omega : 0<b) balance (cost d a b (by omega) ha) (overhead d (by omega)) with zero|tall
  · have bz : depth a b d B=0 := by change depth a b d B≤depth a b d B' at mono; omega
    refine ⟨half (by omega) (by omega) (tests.2 bz).1,?_⟩
    intro sides
    have dev := zero_linear (by omega : 0<d) (by omega) ab zero
    have le : L d-(B'+1)≤L d-(FineLocal.margin K+1) := by dsimp only [B']; omega
    have fail := linear d n a b (by omega) sides ha ab density (Nat.le_trans dev (Nat.mul_le_mul_left _ le))
    have split := weight_add_compl a b (sites n d).length (fillEvent boxAdj)
    rw [←sites_length n d] at fail
    refine ⟨by omega,?_⟩
    unfold fillWeight
    omega
  · have upper := tests.1 (Nat.le_trans (tower_mono (Nat.add_le_add_right (Nat.add_le_add_right mono _) _)) tall)
    exact ⟨half (by omega) (by omega) upper.2,fun _ => half (by omega) (by omega) upper.1⟩

end Bootstrap.FineUpper
