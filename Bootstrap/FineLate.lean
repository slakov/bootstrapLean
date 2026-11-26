import Bootstrap.FineLowerBalance
import Bootstrap.BoxLateTheorem

/-! Local late-infection asymptotics in the compensated lower window of Proposition 4.3. -/
namespace Bootstrap.FineLate
set_option exponentiation.threshold 1000

open Bernoulli Multiscale Cover.Periodic LateInfections FineLower FineLowerBalance
open LogScale FineInversion Witness Backward

/-- Admissible side and lower balance at a single dimension. -/
def Admissible (a b A d n : Nat) : Prop :=
  ∃ H, H≤d ∧ n≤iterTower H (d^A) ∧
    a*(2*d-H)+root ((2*d-H)*a*b*logFloor d)+5000*(a+b)*shiftScale d≤(a+b)*(d-H)

/-- The compensated balance along a sequence of dimensions and side lengths.
The height can be selected separately at each dimension. -/
def Compensated (a b A : Nat) (n : Nat→Nat) : Prop :=
  ∃ D, ∀ d, D≤d → Admissible a b A d (n d)

/-- The uncovered estimate is uniform over all rational laws in a compact interval. -/
theorem uncovered_uniform (K₀ A f R Z : Nat) (hf : 0<f) :
    ∃ D, ∀ a b d n, 0<a → a≤b → a+b≤K₀*a → D≤d → 3≤n → Admissible a b A d n → ∀ x : Site d n,
      2^(Z*d)*weight a b _ (fun u=>Uncovered x (seedSet u) (2*(d/(8*f))) R 4)≤
        (a+b)^(sites n d).length := by
  obtain ⟨B₁,leaf⟩:=leaf_absolute K₀
  obtain ⟨B₂,shift⟩:=shift_budgets (64*(64+A)+2*(Z+3))
  obtain ⟨B₃,win⟩:=square_window (11840*f)
  obtain ⟨B₄,ball⟩:=ScaleGrowth.eventual_ball_budget R
  refine ⟨B₁+B₂+B₃+B₄,?_⟩
  intro a b d n ha half compact hd hn setup x
  obtain ⟨H,hH,side,balance⟩:=setup
  have test:=leaf d H a b (by omega) hH ha half compact balance
  let s:=shiftScale d
  let K:=s^5/2
  let g:=10+64*s
  let W:=(a+b)^(sites n d).length
  obtain ⟨dd,ss,_,room,kb,_,_,_⟩:=shift d (by omega)
  obtain ⟨lpos,_,sb,sq,_,_⟩:=win d (by omega)
  have quad : 64*(64+A)*(d*d)≤K:=Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) kb
  obtain ⟨J,hJ,S,zero,trace,profile⟩:=prepared_schedule dd hn hH side (by omega) ss room quad test
  have errs:=scheduled_stage_errors (g:=g) (a:=a) (b:=b) S dd hn (Nat.pow_pos (by omega))
    (initial_mark_cost hn trace profile)
  dsimp only at errs
  rw [zero] at errs
  have unc:=uncovered_stages hn (by decide : 0<5) a b R (scheduledStages S g) x
    (W/2^(K/2)) errs.1 errs.2
  have sBig : 11840*f≤s := Nat.le_trans (Nat.le_mul_of_pos_right _ lpos) sb
  have sqd : s*s≤4*d := by
    rw [←Nat.pow_two]; exact Nat.le_trans (Nat.le_mul_of_pos_right _ lpos) sq
  have inc : 5*g≤2*(d/(8*f)) := by
    have factor : (5*g)*(8*f)≤d := by
      apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
      calc
        _ ≤ 4*((370*s)*(8*f)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (by dsimp [g,s]; omega))
        _ = (11840*f)*s := by grind only
        _ ≤ s*s := Nat.mul_le_mul_right s sBig
        _ ≤ _ := sqd
    have q:=(Nat.le_div_iff_mul_le (by omega : 0<8*f)).mpr factor
    omega
  have mono : weight a b _ (fun u=>Uncovered x (seedSet u) (2*(d/(8*f))) R 4)≤
      weight a b _ (fun u=>Uncovered x (seedSet u) (5*g) R 4) :=
    weight_mono (fun _ ⟨z,hz,dist,miss⟩=>⟨z,hz,dist,fun ⟨c,hc,rad⟩=>
      miss ⟨c,Nat.le_trans (Nat.sub_le_sub_left inc d) hc,rad⟩⟩)
  have poly : 1+(2*d+1)^R*J≤2^(3*d) := by
    have s':=Nat.le_trans (ball d (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 2))
    have j:=Nat.le_trans (Nat.le_trans hJ hH) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h:=Nat.mul_le_mul s' j
    rw [←Nat.pow_add] at h
    have gt:=Nat.pow_lt_pow_right (by decide : 1<2) (show d+d<3*d by omega)
    omega
  have scalar : (Z+3)*d≤K/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ = (2*(Z+3))*d := by ac_rfl
      _ ≤ (64*(64+A)+2*(Z+3))*(d*d) := Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := kb
  have den : 2^(Z*d)*(1+(2*d+1)^R*J)≤2^(K/2) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ poly)
    rw [←Nat.pow_add,←Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) scalar
  calc
    _ ≤ 2^(Z*d)*((1+(2*d+1)^R*J)*(W/2^(K/2))) := Nat.mul_le_mul_left _ (Nat.le_trans mono unc)
    _ = (2^(Z*d)*(1+(2*d+1)^R*J))*(W/2^(K/2)) := (Nat.mul_assoc ..).symm
    _ ≤ 2^(K/2)*(W/2^(K/2)) := Nat.mul_le_mul_right _ den
    _ ≤ W := Nat.mul_div_le _ _


theorem uncovered_arbitrary (a b A f R Z : Nat) (ha : 0<a) (half : a≤b)
    (n : Nat→Nat) (hn : ∀ d, 3≤n d) (gap : Compensated a b A n) (hf : 0<f) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun u=>Uncovered x (seedSet u) (2*(d/(8*f))) R 4)≤
        (a+b)^(sites (n d) d).length := by
  obtain ⟨D,run⟩:=uncovered_uniform (a+b) A f R Z hf
  obtain ⟨S,ready⟩:=gap
  exact ⟨D+S,fun d hd=>run a b d (n d) ha half (Nat.le_mul_of_pos_right _ ha)
    (by omega) (hn d) (ready d (by omega))⟩

private theorem uncovered_relative (a b A f R K l : Nat) (ha : 0<a) (half : a≤b) (hf : 0<f)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : Compensated a b A n) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let G:=2*(d/(8*f))
      let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G R 4)
      K*(d+1)^l*U*((a+b)^2)^(2*d) ≤ (a+b)^(sites (n d) d).length*(4*a*b)^(2*d) := by
  let Q:=(a+b)^2
  obtain ⟨D,bound⟩:=uncovered_arbitrary a b A f R (1+2*Q) ha half n side gap hf
  obtain ⟨S,poly⟩:=eventual_poly_le_two_pow K l
  refine ⟨max S D,?_⟩
  intro d hd x
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 4)
  have h:=bound d (by omega) x
  have cost : K*(d+1)^l*Q^(2*d)≤2^((1+2*Q)*d) := by
    apply Nat.le_trans (Nat.mul_le_mul (poly d (by omega))
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=Q))) (2*d)))
    rw [←Nat.pow_mul,←Nat.pow_add,show d+Q*(2*d)=(1+2*Q)*d by grind only]
    exact Nat.le_refl _
  change K*(d+1)^l*U*Q^(2*d) ≤ _
  calc
    _ = (K*(d+1)^l*Q^(2*d))*U := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cost
    _ ≤ _ := h
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) (by omega)))

theorem large_component_relative (a b A : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : Compensated a b A n) (K l : Nat) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      K*(d+1)^l * B * ((a+b)^2)^(2*d) ≤ (a+b)^(sites (n d) d).length*(4*a*b)^(2*d) := by
  obtain ⟨L,hL,many⟩:=three_centres_relative a b ha p
  let f:=L
  obtain ⟨S₁,few⟩:=many f (Nat.le_refl _) 22 (2*K) l
  obtain ⟨S₂,uncovered⟩:=uncovered_relative a b A f 18 (2*K) l ha (by omega) hL n side gap
  refine ⟨S₁+S₂+8*f,?_⟩
  intro d hd x
  have hi:=few d (n d) (by omega) (side d) x
  have lo:=uncovered d (by omega) x
  let G:=2*(d/(8*f))
  have hG : 2≤G := by
    have one : 1≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let Q:=((a+b)^2)^(2*d)
  let target:=(a+b)^(sites (n d) d).length*(4*a*b)^(2*d)
  let E:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G 18 4)
  let M:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G 22).length)
  have h : E≤U+M:=local_error_weight (side d) x a b 4 G hG
  change (2*K)*(d+1)^l*U*Q≤target at lo
  change (2*K)*(d+1)^l*M*Q≤target at hi
  change K*(d+1)^l*E*Q≤target
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = ((2*K)*(d+1)^l*E)*Q := by ac_rfl
    _ ≤ ((2*K)*(d+1)^l*(U+M))*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = ((2*K)*(d+1)^l*U*Q)+((2*K)*(d+1)^l*M*Q) := by rw [Nat.mul_add,Nat.add_mul]
    _ ≤ target+target := Nat.add_le_add lo hi
    _ = _ := (Nat.two_mul _).symm

theorem component_arbitrary_exponential (a b A Z : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : Compensated a b A n) :
    ∃ M D, 2≤M ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length := by
  obtain ⟨L,M,hL,hM,many⟩:=many_strong a b (Z+1) ha p
  let f:=L
  obtain ⟨S₁,few⟩:=many f (Nat.le_refl _) (9*M+4)
  obtain ⟨S₂,uncovered⟩:=uncovered_arbitrary a b A f (9*M) (Z+1) ha (by omega) n side gap hL
  refine ⟨M,S₁+S₂+M*(8*f)+1,hM,?_⟩
  intro d hd x
  let G:=2*(d/(8*f))
  have hG : M≤G := by
    have mm : M≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let W:=(a+b)^(sites (n d) d).length
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G (9*M) 4)
  let C:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G (9*M+4)).length)
  let B:=weight a b _ (fun s=>Exceeds (seedSet s) x M)
  have err : B≤U+C:=exceeds_weight_radius (side d) x a b 4 hG
  have bb : 2^((Z+1)*d)*C≤W:=few d (n d) (by omega) (side d) x
  have uu : 2^((Z+1)*d)*U≤W:=uncovered d (by omega) x
  have sc : 2*2^(Z*d)≤2^((Z+1)*d) := by
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change 2^(Z*d)*B≤W
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = (2*2^(Z*d))*B := by ac_rfl
    _ ≤ 2^((Z+1)*d)*(U+C) := Nat.mul_le_mul sc err
    _ = _ := Nat.mul_add _ _ _
    _ ≤ W+W := Nat.add_le_add uu bb
    _ = _ := (Nat.two_mul _).symm


/-- The sharp torus post-first-round asymptotic, including triangles at side three. -/
theorem torus_post_first_round (a b A : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d)
    (gap : Compensated a b A n) (K : Nat) (hK : 0<K) :
    ∃ D, ∀ d, D≤d → ∀ x : Site d (n d),
      let tau : Nat:=if n d=3 then 1 else 0
      let W:=(a+b)^((n d)^d)
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*lateWeight a b x*(a+b)^(2*(2*d-tau))
      Wallis.BelowPi (K*den) ((K+1)*num) ∧ ¬Wallis.BelowPi ((K+1)*den) (K*num) :=
  torus_late_from_pairs a b ha p n side
    (late_equivalent_from_component a b ha p n side (large_component_relative a b A ha p n side gap)) K hK

theorem torus_first_round (a b A : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : Compensated a b A n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*lateWeight a b x ≤ firstRoundWeight torusAdj d x a b :=
  first_round_from_pairs a b ha p n side (by
    simpa using late_equivalent_from_component a b ha p n side (large_component_relative a b A ha p n side gap) 1)

theorem torus_expected (a b A : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : Compensated a b A n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let k:=(sites (n d) d).length
      let F:=b*binomialTailWeight a b (2*d) d*(a+b)^((n d)^d-(2*d+1))
      let Z:=moment a b k (eventCount (newlyInfected torusAdj) (sites (n d) d))
      (n d)^d*F≤Z ∧ 2^(d/c)*Z ≤ (2^(d/c)+1)*((n d)^d*F) :=
  torus_expected_from_site a b n side (torus_first_round a b A ha p n side gap)

theorem admissible_padded {a b A d n : Nat} (hd : 3≤d) (adm : Admissible a b A d n) :
    Admissible a b (A+1) d (max 3 n) := by
  obtain ⟨H,hH,side,balance⟩:=adm
  refine ⟨H,hH,Nat.max_le.mpr ⟨?_,?_⟩,balance⟩
  · have ge : 3≤d^(A+1) := by
      rw [Nat.pow_succ]; exact Nat.le_trans (by omega : 3≤d) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
    have up (j : Nat) : d^(A+1)≤iterTower j (d^(A+1)) := by
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)
    exact Nat.le_trans ge (up H)
  · apply Nat.le_trans side
    have up (j : Nat) : iterTower j (d^A) ≤ iterTower j (d^(A+1)) := by
      induction j with
      | zero => exact Nat.pow_le_pow_right (by omega) (by omega)
      | succ j ih => exact Nat.pow_le_pow_right (by decide) ih
    exact up H

private theorem padded_side {a b A : Nat} {n : Nat→Nat} (gap : Compensated a b A n) :
    Compensated a b (A+1) (fun d=>max 3 (n d)) := by
  obtain ⟨D,valid⟩:=gap
  exact ⟨D+3,fun d hd=>admissible_padded (by omega) (valid d (by omega))⟩

theorem box_first_round (a b A : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 2≤n d) (gap : Compensated a b A n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(d/c)*boxLateWeight a b x ≤ firstRoundWeight boxAdj d x a b := by
  let m (d : Nat):=max 3 (n d)
  have sg:=padded_side gap
  obtain ⟨c,D,cp,main⟩:=box_late_from_component a b ha p m (fun _=>Nat.le_max_left ..)
    (fun Z=>component_arbitrary_exponential a b (A+1) Z ha p m (fun _=>Nat.le_max_left ..) sg)
  refine ⟨c,D,cp,?_⟩
  intro d hd x
  by_cases hn : 3≤n d
  · have eq : m d=n d:=Nat.max_eq_right hn
    have z:=main d hd
    rw [eq] at z
    exact z x
  · have eq : n d=2 := by have:=side d; omega
    have zero : boxLateWeight a b x=0 := by
      unfold boxLateWeight
      rw [←weight_empty a b (sites (n d) d).length]
      apply weight_congr
      intro s
      revert x s
      rw [eq]
      exact fun y v=>⟨binary_no_late (seedSet v) y,False.elim⟩
    simp [zero]

theorem box_expected (a b A : Nat) (ha : 0<a) (p : a<b) (n : Nat→Nat)
    (side : ∀ d, 2≤n d) (gap : Compensated a b A n) :
    ∃ c D, 0<c ∧ ∀ d, D≤d →
      let vs:=sites (n d) d
      let F:=(vs.map (fun x=>firstRoundWeight boxAdj d x a b)).sum
      let Z:=moment a b vs.length (eventCount (newlyInfected boxAdj) vs)
      F≤Z ∧ 2^(d/c)*Z≤(2^(d/c)+1)*F :=
  box_expected_from_site a b n (box_first_round a b A ha p n side gap)

end Bootstrap.FineLate
