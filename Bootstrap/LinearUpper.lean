import Bootstrap.FaceTwoRounds
import Bootstrap.Continuity
import Bootstrap.BlockGrowth
import Bootstrap.SmallCells

/-! Uniform estimates on the boundary cells above a prescribed dimension.
The low-dimensional and high-dimensional estimates can use different
reference densities, both coupled to the original sample. -/
namespace Bootstrap.LinearUpper

open Faces Bernoulli BlockGrowth

/-- Raising the density decreases the normalized failure probability on
every model with a fixed active set and number of private bits. -/
theorem model_failure_mono {k n ell : Nat} (a b u v : Nat)
    (order : (u+v)*a ≤ (a+b)*u) (F : Site k n → Prop) :
    modelWeight u v (fun s : Node k n ell → Bool => ¬succeeds F s) * (a+b)^inputCount k n ell ≤
    modelWeight a b (fun s : Node k n ell → Bool => ¬succeeds F s) * (u+v)^inputCount k n ell := by
  let N := (enumNodes k n ell).length
  let E (s : Bits N) := succeeds F (fun z => s (idx z))
  have inc : Increasing E := by
    intro s t sub hs x hx
    obtain ⟨w,hw⟩ := hs x hx
    exact ⟨w,seed_mono_round F _ _ (fun z => sub (idx z)) w _ hw⟩
  let c := (a+b)*u-(u+v)*a
  have eq₁ : (u+v)*a+c=(a+b)*u := by dsimp [c]; omega
  have eqsum : (u+v)*a+(u+v)*b=(a+b)*u+(a+b)*v := by simp only [Nat.add_mul]; ac_rfl
  have eq₂ : (a+b)*v+c=(u+v)*b := by omega
  have up := weight_mono_density ((u+v)*a) ((a+b)*v) c N E inc
  rw [eq₁,eq₂,weight_scale,weight_scale] at up
  have sold := congrArg (fun x => x*(u+v)^N) (weight_add_compl a b N E)
  have snew := congrArg (fun x => x*(a+b)^N) (weight_add_compl u v N E)
  dsimp only at sold snew
  simp only [Nat.add_mul] at sold snew
  rw [Nat.mul_comm ((u+v)^N) ((a+b)^N)] at snew
  rw [Nat.mul_comm ((u+v)^N),Nat.mul_comm ((a+b)^N)] at up
  rw [←enum_length]
  change weight u v N (fun s => ¬E s) * (a+b)^N ≤ weight a b N (fun s => ¬E s) * (u+v)^N
  omega

theorem max_failure_mono (a b u v j ell m T : Nat)
    (order : (u+v)*a ≤ (a+b)*u) (fit : (ell+1)*(2*m+2)^j ≤ T) :
    maxFailure u v j ell m T * (a+b)^T ≤ maxFailure a b j ell m T * (u+v)^T := by
  apply maxFailure_mul_le
  intro w
  let n := paddedLength w
  let N := inputCount j n ell
  have hN : N≤T := Nat.le_trans (normalizer_fits w ell) fit
  have law := model_failure_mono (n:=n) (ell:=ell) a b u v order (activeWidths w)
  have ht : N+(T-N)=T := Nat.add_sub_of_le hN
  let old := rectWeight a b ell n w
  let new := rectWeight u v ell n w
  change new*(u+v)^(T-N)*(a+b)^T ≤ _
  have cap := individual_le_max a b j ell m T w
  change old*(a+b)^(T-N) ≤ _ at cap
  calc
    _ = (new*(a+b)^N)*((u+v)^(T-N)*(a+b)^(T-N)) := by rw [show (a+b)^T=(a+b)^N*(a+b)^(T-N) by rw [←Nat.pow_add,ht]]; ac_rfl
    _ ≤ (old*(u+v)^N)*((u+v)^(T-N)*(a+b)^(T-N)) := Nat.mul_le_mul_right _ law
    _ = (old*(a+b)^(T-N))*(u+v)^T := by rw [show (u+v)^T=(u+v)^N*(u+v)^(T-N) by rw [←Nat.pow_add,ht]]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cap

def PassBelow {d n : Nat} (lo : Nat) (bits : Bits (sites n d).length) : Prop :=
  ∀ sh : Shape d, 0<dimension sh → dimension sh<lo → ¬cellFailure sh bits

noncomputable def lowSum (d a b m T lo K : Nat) :=
  positiveSum (fun j => choose d j * 2^(d-j) *
    (if lo≤j ∧ j<K then maxFailure a b j 0 m T else 0)) d

noncomputable def highSum (d a b m T K : Nat) :=
  positiveSum (fun j => choose d j * 2^(d-j) *
    (if K≤j then maxFailure a b j 0 m T else 0)) d

private theorem sum_add (f g : Nat → Nat) (d : Nat) :
    positiveSum (fun j => f j+g j) d = positiveSum f d + positiveSum g d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [positiveSum,ih]; omega

/-- After all cells below `lo` have passed, the remaining ordinary-box
failure probability is bounded by the sum over the short range and the
sum over all larger dimensions. -/
theorem residual_bound (a b d n lo K : Nat) (hn : 4≤n) :
    let m := n-2
    let T := (2*m+2)^d
    weight a b (sites n d).length (fun s => PassBelow lo s ∧ ¬fillEvent boxAdj s) *
      (a+b)^(T-n^d) ≤ lowSum d a b m T lo K + highSum d a b m T K := by
  let m := n-2
  let T := (2*m+2)^d
  have hn' : n=m+2 := by dsimp [m]; omega
  have hT : n^d ≤ T := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  let U (j : Nat) := if lo≤j then modelWeight a b (fun s : Node j n 0 → Bool => ¬succeeds CellProbability.inner s) *
    (a+b)^(n^d-inputCount j n 0) else 0
  have bound := boundary_sum_with d n a b hn U (PassBelow lo) (by
    intro sh hp
    by_cases h : lo≤dimension sh
    · simp only [U,if_pos h]
      rw [←CellProbability.cell_failure_law hn sh]
      exact weight_mono (fun _ => And.right)
    · have ex (s : Bits (sites n d).length) : (PassBelow lo s ∧ cellFailure sh s) ↔ False :=
        ⟨fun he => he.1 sh hp (by omega) he.2,False.elim⟩
      rw [weight_congr ex,weight_empty]
      exact Nat.zero_le _)
  change _ * (a+b)^(T-n^d) ≤ lowSum d a b m T lo K + highSum d a b m T K
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  unfold lowSum highSum
  rw [←sum_add,Faces.sum_mul]
  apply sum_le
  intro j _ hj
  by_cases lo' : lo≤j
  · have hfit : n^j ≤ n^d := Nat.pow_le_pow_right (by omega) hj
    have split : n^d-inputCount j n 0 + (T-n^d) = T-inputCount j n 0 := by
      simp only [inputCount,Nat.zero_add,Nat.one_mul]; omega
    have cap := cube_le_max a b j m T (by dsimp [m]; omega)
    rw [←hn'] at cap
    simp only [U,if_pos lo',Nat.mul_assoc,←Nat.pow_add,split]
    by_cases jk : j<K
    · simp [lo',jk,show ¬K≤j by omega]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
    · simp [jk,show K≤j by omega]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
  · simp [U,lo']

private theorem transfer_sum (a b u v d m T : Nat) (keep : Nat → Prop) [DecidablePred keep]
    (order : (u+v)*a ≤ (a+b)*u) (hT : (2*m+2)^d≤T) :
    positiveSum (fun j => choose d j * 2^(d-j) * (if keep j then maxFailure u v j 0 m T else 0)) d * (a+b)^T ≤
    positiveSum (fun j => choose d j * 2^(d-j) * (if keep j then maxFailure a b j 0 m T else 0)) d * (u+v)^T := by
  rw [Faces.sum_mul,Faces.sum_mul]
  apply sum_le
  intro j _ hj
  by_cases h : keep j
  · simp only [if_pos h,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_failure_mono a b u v j 0 m T order (by
      simpa using Nat.le_trans (Nat.pow_le_pow_right (n:=2*m+2) (by omega) hj) hT)))
  · simp [h]

/-- Uniformly in every original density at least a half, the high-cell
sum costs at most `2^-e` under the displayed finite side/dimension test. -/
theorem high_cap (u v d m K e T : Nat) (half : v≤u) (hK : 286720≤K)
    (hm : 655360≤m) (scale : e+3*d≤(K/5120)*(m-1)) (hT : (2*m+2)^d≤T) :
    highSum d u v m T K * 2^e ≤ (u+v)^T := by
  have old := FaceTwoRounds.high_cell_contribution d m K e T hK hm scale hT
  have up := transfer_sum 1 1 u v d m T (fun j => K≤j) (by omega) hT
  change highSum d u v m T K*2^T ≤ highSum d 1 1 m T K*(u+v)^T at up
  change highSum d 1 1 m T K*2^e ≤ 2^T at old
  apply Nat.le_of_mul_le_mul_right (c:=2^T) _ (Nat.pow_pos (by decide))
  calc
    _ = (highSum d u v m T K * 2^T)*2^e := by ac_rfl
    _ ≤ (highSum d 1 1 m T K*(u+v)^T)*2^e := Nat.mul_le_mul_right _ up
    _ = (highSum d 1 1 m T K*2^e)*(u+v)^T := by ac_rfl
    _ ≤ _ := by simpa only [Nat.mul_comm (2^T) _] using Nat.mul_le_mul_right ((u+v)^T) old

theorem low_cap (a b u v d m T lo K C : Nat) (pos : 0<a+b)
    (order : (u+v)*a ≤ (a+b)*u) (hT : (2*m+2)^d≤T)
    (small : lowSum d a b m T lo K*C ≤ (a+b)^T) : lowSum d u v m T lo K*C ≤ (u+v)^T := by
  have mono := transfer_sum a b u v d m T (fun j => lo≤j ∧ j<K) order hT
  apply Nat.le_of_mul_le_mul_right (c:=(a+b)^T) _ (Nat.pow_pos pos)
  calc
    _ = (lowSum d u v m T lo K*(a+b)^T)*C := by ac_rfl
    _ ≤ (lowSum d a b m T lo K*(u+v)^T)*C := Nat.mul_le_mul_right _ mono
    _ = (lowSum d a b m T lo K*C)*(u+v)^T := by ac_rfl
    _ ≤ _ := by simpa only [Nat.mul_comm ((a+b)^T) _] using Nat.mul_le_mul_right ((u+v)^T) small

/-- At a linear lower bound for the side, all cells of dimension at least
`lo` pass with high probability in the sense needed for filling. The
reference density for the finite set of small cells can be below one half. -/
theorem residual_small (a b lo C s t : Nat) (ha : 0<a) (hb : 0<b) (hlo : 0<lo)
    (hs : 0<s) (ht : 0<t) (gap : 2^t*(b^lo)^s < ((a+b)^lo)^s)
    :
    ∃ D, ∀ d n u v, D≤d → s*d≤t*n → 0<u+v → v≤u → (u+v)*a≤(a+b)*u →
      weight u v (sites n d).length (fun bits => PassBelow lo bits ∧ ¬fillEvent boxAdj bits)*C ≤
        (u+v)^(n^d) := by
  let e := 2*C
  let K := 5120*(286720+6*t+e)
  have hK : 286720≤K := by dsimp [K]; omega
  obtain ⟨D,hD⟩ := SmallCells.low_sum_unconditional a b lo K (2*C) s t ha hb hlo hs ht gap
  refine ⟨max D (t*655363+1),?_⟩
  intro d n u v hd side den half order
  have dn : d≤t*n := Nat.le_trans (by simpa using Nat.mul_le_mul_right d hs) side
  have nbig : 655363≤n := by
    by_cases hn : 655363≤n
    · exact hn
    · have h := Nat.mul_le_mul_left t (by omega : n≤655363)
      omega
  let m := n-2
  let T := (2*m+2)^d
  have hn : n=m+2 := by dsimp [m]; omega
  have hh : n ≤ 2*(m-1) := by dsimp [m]; omega
  have H := Nat.le_trans dn (Nat.mul_le_mul_left t hh)
  have Kdiv : K/5120=286720+6*t+e := by simp [K]
  have scale : e+3*d ≤ (K/5120)*(m-1) := by
    have hmain := Nat.mul_le_mul_left 3 H
    have hsmall : e ≤ e*(m-1) := by
      simpa using Nat.mul_le_mul_left e (show 1≤m-1 by dsimp [m]; omega)
    rw [Kdiv,Nat.add_mul,Nat.add_mul]
    have eq : 3*(t*(2*(m-1)))=(6*t)*(m-1) := by rw [←Nat.mul_assoc 3 t _,Nat.mul_left_comm _ 2 _,←Nat.mul_assoc]; congr 1; omega
    rw [eq] at hmain; omega
  have low := low_cap a b u v d m T lo K (2*C) (by omega) order (Nat.le_refl _)
    (hD d m T (by omega) (by rwa [←hn]) (Nat.le_refl _))
  have high := high_cap u v d m K e T half hK (by dsimp [m]; omega) scale (Nat.le_refl _)
  have two : 2*C ≤ 2^e := Nat.le_of_lt (Nat.lt_two_pow_self (n:=e))
  have high' := Nat.le_trans (Nat.mul_le_mul_left _ two) high
  have total := residual_bound u v d n lo K (by omega)
  let W := weight u v (sites n d).length (fun bits => PassBelow lo bits ∧ ¬fillEvent boxAdj bits)
  change W*(u+v)^(T-n^d) ≤ lowSum d u v m T lo K + highSum d u v m T K at total
  have hnorm : n^d ≤ T := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  have joint := Nat.mul_le_mul_right (2*C) total
  rw [Nat.add_mul] at joint
  have reduced : W*(u+v)^(T-n^d)*C ≤ (u+v)^T := by
    have hh' : (W*(u+v)^(T-n^d))*(2*C) = 2*(W*(u+v)^(T-n^d)*C) := by ac_rfl
    rw [hh'] at joint
    omega
  apply Nat.le_of_mul_le_mul_right (c:=(u+v)^(T-n^d)) _ (Nat.pow_pos den)
  calc
    _ = W*(u+v)^(T-n^d)*C := by change W*_ * _ = _; ac_rfl
    _ ≤ _ := reduced
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le hnorm]

/-- For any rational linear lower bound on the side, the strict inequalities
above one half and above the empty-line threshold suffice for filling. -/
theorem linear_failure (a b C s t : Nat) (ha : 0<a) (hb : 0<b) (hs : 0<s) (ht : 0<t)
    (half : b≤a) (gap : 2^t*b^s < (a+b)^s) :
    ∃ D, ∀ d n, D≤d → s*d≤t*n →
      weight a b (sites n d).length (fun bits => ¬fillEvent boxAdj bits)*C ≤ (a+b)^(n^d) := by
  obtain ⟨D,small⟩ := residual_small a b 1 C s t ha hb (by decide) hs ht (by simpa using gap)
  refine ⟨D,?_⟩
  intro d n hd side
  apply Nat.le_trans (Nat.mul_le_mul_right C (weight_mono (fun bits fail =>
    (show PassBelow 1 bits ∧ ¬fillEvent boxAdj bits from ⟨fun _ h₁ h₂ => by omega,fail⟩))))
  exact small d n a b hd side (by omega) half (Nat.le_refl _)

end Bootstrap.LinearUpper
