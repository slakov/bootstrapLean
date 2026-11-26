import Bootstrap.Wallis
import Bootstrap.SharpTail
import Bootstrap.LateError

/-! Evaluation of the adjacent pair contribution from Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Wallis Faces

/-- Both private-neighbour tests evaluated at their first atom, with the
actual upper tail used in the second factor when `tails` is true. The
dimension is `t+2`, so all atom indices have their ordinary integer values. -/
noncomputable def pairBinomial (a b t : Nat) (triangle tails : Bool) : Nat :=
  let test := if tails then binomialTailWeight a b else pointMass a b
  if triangle then
    b*pointMass a b (2*t+2) (t+1)*test (2*t+2) (t+2) +
    a*pointMass a b (2*t+2) t*test (2*t+2) (t+1)
  else
    pointMass a b (2*t+3) (t+1)*test (2*t+3) (t+2)

theorem exact_pair_binomial (a b n t : Nat) :
    let d:=t+2
    let tau : Nat := if n=3 then 1 else 0
    let k:=2*d-1-tau
    edgeTerm a b n d =
      b^2*pairBinomial a b t (decide (n=3)) true * (a+b)^(n^d-(tau+k+k+2)) := by
  let common (c m : Nat) := weightedValue a b c (fun s=>pairPrivateWeight a b (t+2) m (ones c s))
  let tau : Nat:=if n=3 then 1 else 0
  let m:=2*(t+2)-1-tau
  change b^2*common tau m *_=_
  have empty (k : Nat) : common 0 k=pointMass a b k (t+1)*binomialTailWeight a b k (t+2) := by
    change weight a b k (fun s=>0+ones k s+1=t+2)*_ = _
    exact congrArg (·*_) (weight_congr (fun s=>by change (0+ones k s+1=t+2) ↔ ones k s=t+1; omega))
  have tri (k : Nat) : common 1 k =
      b*(pointMass a b k (t+1)*binomialTailWeight a b k (t+2))+
      a*(pointMass a b k t*binomialTailWeight a b k (t+1)) := by
    change b*pairPrivateWeight a b (t+2) k 0+a*pairPrivateWeight a b (t+2) k 1=_
    change b*common 0 k+a*(weight a b k (fun s=>1+ones k s+1=t+2)*_)=_
    rw [empty,weight_congr (a:=a) (b:=b) (E:=fun s=>1+ones k s+1=t+2) (F:=fun s=>ones k s=t) (fun s=>by omega)]
    rfl
  have main : common tau m=pairBinomial a b t (decide (n=3)) true := by
    by_cases h : n=3
    · have eq : tau=1 := if_pos h
      have size : m=2*t+2 := by dsimp only [m]; omega
      rw [eq,size,tri]
      simp [h,pairBinomial,Nat.mul_assoc]
    · have eq : tau=0 := if_neg h
      have size : m=2*t+3 := by dsimp only [m]; omega
      rw [eq,size,empty]
      simp [h,pairBinomial]
  rw [main]

/-- Uniformly for both torus types, replacing the tail by its first mass
introduces exactly the geometric multiplier `b/(b-a)` asymptotically. -/
theorem pair_tail_uniform (Q K : Nat) :
    ∃ T, ∀ a b, a<b → a+b≤Q*(b-a) → ∀ t, T≤t → ∀ tr : Bool,
      K*b*pairBinomial a b t tr false ≤ (K+1)*(b-a)*pairBinomial a b t tr true ∧
      (b-a)*pairBinomial a b t tr true ≤ b*pairBinomial a b t tr false := by
  obtain ⟨R,hR'⟩:=central_tail_uniform Q 2 K
  refine ⟨R,?_⟩
  intro a b p ratio t ht tr
  have hR:=hR' a b p ratio
  have t₁:=hR (2*t+2) (t+2) (by omega) (by omega) (by omega) (by omega)
  have t₂:=hR (2*t+2) (t+1) (by omega) (by omega) (by omega) (by omega)
  have t₃:=hR (2*t+3) (t+2) (by omega) (by omega) (by omega) (by omega)
  have mono (c u v x y : Nat) (h : u*x≤v*y) : u*(c*x)≤v*(c*y) := by
    simpa only [Nat.mul_left_comm u c,Nat.mul_left_comm v c] using Nat.mul_le_mul_left c h
  cases tr with
  | false => exact ⟨mono _ _ _ _ _ t₃.1,mono _ _ _ _ _ t₃.2⟩
  | true =>
    simp only [pairBinomial,↓reduceIte,Bool.false_eq_true,Nat.mul_add]
    exact ⟨Nat.add_le_add (mono _ _ _ _ _ t₁.1) (mono _ _ _ _ _ t₂.1),
      Nat.add_le_add (mono _ _ _ _ _ t₁.2) (mono _ _ _ _ _ t₂.2)⟩


theorem pair_tail_equivalent (a b K : Nat) (p : a<b) :
    ∃ T, ∀ t, T≤t → ∀ tr : Bool,
      K*b*pairBinomial a b t tr false ≤ (K+1)*(b-a)*pairBinomial a b t tr true ∧
      (b-a)*pairBinomial a b t tr true ≤ b*pairBinomial a b t tr false := by
  obtain ⟨T,h⟩:=pair_tail_uniform (a+b) K
  exact ⟨T,h a b p (Nat.le_mul_of_pos_right _ (by omega))⟩

private theorem small_row (j : Nat) :
    choose (2*j+2) j=choose (2*j+2) (j+2) ∧
    (2*j+3)*choose (2*j+2) (j+1)=(j+2)*choose (2*j+3) (j+1) ∧
    (2*j+3)*choose (2*j+2) j=(j+1)*choose (2*j+3) (j+1) := by
  have a:=choose_raise (2*j+2) j (by omega)
  have b:=choose_raise (2*j+2) (j+1) (by omega)
  have eq:=middle_equal (j+1)
  rw [show 2*(j+1)+1=2*j+3 by omega] at eq
  have adj:=choose_next (2*j+2) (j+1)
  have adj' :=choose_next (2*j+2) j
  rw [show 2*j+2-(j+1)=j+1 by omega] at adj
  rw [show 2*j+2-j=j+2 by omega] at adj'
  constructor
  · apply Nat.eq_of_mul_eq_mul_right (show 0<j+2 by omega)
    rw [←adj',adj]
  · change choose (2*j+3) (j+2)*(j+2)=_ at b
    rw [eq] at b
    exact ⟨by simpa [Nat.mul_comm] using b.symm, by simpa [Nat.mul_comm] using a.symm⟩

/-- Cancellation of the two private binomial atoms on the triangle-free
torus. -/
theorem atom_product_no_triangle (a b t : Nat) :
    4*a*b*pairBinomial a b t false false =
      (central (t+2))^2 * (a*b)^(2*(t+2)) := by
  have c:=central_halves (t+1)
  have e:=middle_equal (t+1)
  rw [show 2*(t+1)+1=2*t+3 by omega] at c e
  change central (t+2)=_ at c
  simp only [pairBinomial,Bool.false_eq_true,↓reduceIte,pointMass_formula]
  rw [e,c,show 2*t+3-(t+1)=t+2 by omega,show 2*t+3-(t+2)=t+1 by omega,
    show 2*(t+2)=t*2+4 by omega]
  simp only [Nat.mul_pow,Nat.pow_add,Nat.pow_mul]
  grind only

/-- The common-neighbour mixture introduces the exact factor
`4*d*(d-1)/(2*d-1)^2` relative to the leading squared central
coefficient on the side-three torus. -/
theorem atom_product_triangle (a b t : Nat) :
    4*(2*t+3)^2*pairBinomial a b t true false =
      (a+b)*(a*b)^(2*t+2)*(central (t+2))^2*(t+2)*(t+1) := by
  have c:=central_halves (t+1)
  rw [show 2*(t+1)+1=2*t+3 by omega] at c
  obtain ⟨sym,em,el⟩:=small_row t
  let mid:=choose (2*t+2) (t+1)
  let left:=choose (2*t+2) t
  let half:=choose (2*t+3) (t+1)
  have co : (2*t+3)^2*(mid*left)=(t+2)*(t+1)*half^2 := by
    calc
      _ = ((2*t+3)*mid)*((2*t+3)*left) := by rw [Nat.pow_two]; ac_rfl
      _ = _ := by rw [show (2*t+3)*mid=(t+2)*half from em,show (2*t+3)*left=(t+1)*half from el,Nat.pow_two]; ac_rfl
  have form : pairBinomial a b t true false=(a+b)*(a*b)^(2*t+2)*(mid*left) := by
    simp only [pairBinomial,Bool.false_eq_true,↓reduceIte,pointMass_formula]
    rw [←sym,show 2*t+2-(t+1)=t+1 by omega,show 2*t+2-(t+2)=t by omega,
      show 2*t+2-t=t+2 by omega,show 2*t+2=t*2+2 by omega]
    simp only [Nat.mul_pow,Nat.pow_add,Nat.pow_mul]
    dsimp only [mid,left]
    rw [show t*2+2=2*t+2 by omega]
    grind only
  rw [form,c]
  change _ = (a+b)*(a*b)^(2*t+2)*(2*half)^2*(t+2)*(t+1)
  calc
    _ = (4*(a+b)*(a*b)^(2*t+2))*((2*t+3)^2*(mid*left)) := by ac_rfl
    _ = _ := by rw [co]; grind only

/-- Numerator and denominator after dividing the oriented-pair sum by the
paper's elementary exponential factor and its prefactor except for `1/π`.
Thus their ratio should approach `1/π`. -/
noncomputable def pairRatioNum (a b t : Nat) (tr : Bool) :=
  4*a*(t+2)*(b-a)*pairBinomial a b t tr true

def pairRatioDen (a b t : Nat) (tr : Bool) :=
  if tr then (a+b)*(4*a*b)^(2*t+3) else (4*a*b)^(2*t+4)

private def corrNum (t : Nat) (tr : Bool) := if tr then 4*(t+2)*(t+1) else 1
private def corrDen (t : Nat) (tr : Bool) := if tr then (2*t+3)^2 else 1

private theorem proxy_ratio (a b t : Nat) (tr : Bool) :
    (4*a*(t+2)*b*pairBinomial a b t tr false)*16^(t+2)*corrDen t tr =
      ((t+2)*(central (t+2))^2)*pairRatioDen a b t tr*corrNum t tr := by
  cases tr with
  | false =>
    simp only [pairRatioDen,corrDen,corrNum,Bool.false_eq_true,↓reduceIte,Nat.mul_one]
    have id:=atom_product_no_triangle a b t
    calc
      _ = ((4*a*b)*pairBinomial a b t false false)*(t+2)*16^(t+2) := by ac_rfl
      _ = _ := by
        rw [id,show 2*t+4=2*(t+2) by omega,show (16:Nat)=4^2 by decide,
          ←Nat.pow_mul,Nat.mul_pow (4*a) b,Nat.mul_pow 4 a,Nat.mul_pow a b]
        ac_rfl
  | true =>
    simp only [pairRatioDen,corrDen,corrNum,↓reduceIte]
    have id:=atom_product_triangle a b t
    calc
      _ = (4*(2*t+3)^2*pairBinomial a b t true false)*(a*b*(t+2)*16^(t+2)) := by ac_rfl
      _ = _ := by
        rw [id,show (16:Nat)=4^2 by decide,←Nat.pow_mul,show 2*(t+2)=(2*t+3)+1 by omega,
          Nat.pow_succ 4,Nat.mul_pow (4*a) b,Nat.mul_pow 4 a,show 2*t+3=(2*t+2)+1 by omega,
          Nat.pow_succ a,Nat.pow_succ b,Nat.mul_pow a b]
        ac_rfl

private theorem corr_bound (t : Nat) (tr : Bool) : corrNum t tr ≤ corrDen t tr := by
  cases tr <;> simp [corrNum,corrDen] <;> grind only

private theorem corr_lower (K t : Nat) (large : K≤t) (tr : Bool) :
    K*corrDen t tr ≤ (K+1)*corrNum t tr := by
  cases tr with
  | false => simp [corrNum,corrDen]
  | true =>
    simp only [corrNum,corrDen,↓reduceIte]
    have eq : (2*t+3)^2=4*(t+2)*(t+1)+1 := by grind only
    rw [eq,Nat.mul_add,Nat.mul_one,Nat.add_mul K 1,Nat.one_mul]
    have h:=Nat.le_mul_of_pos_left (t+1) (show 0<4*(t+2) by omega)
    omega

/-- The normalized pair term is uniformly squeezed between the central
binomial expression and an arbitrarily small relative reduction. -/
theorem pair_central_uniform (Q K : Nat) :
    ∃ T, ∀ a b, a<b → a+b≤Q*(b-a) → ∀ t, T≤t → ∀ tr : Bool,
      K*((t+2)*(central (t+2))^2)*pairRatioDen a b t tr ≤
        (K+1)*pairRatioNum a b t tr*16^(t+2) ∧
      pairRatioNum a b t tr * 16^(t+2) ≤ ((t+2)*(central (t+2))^2)*pairRatioDen a b t tr := by
  let J:=3*K+1
  obtain ⟨T,tail'⟩:=pair_tail_uniform Q J
  refine ⟨max J T,?_⟩
  intro a b p ratio t ht tr
  have tail:=tail' a b p ratio
  obtain ⟨lower,upper⟩:=tail t (Nat.le_trans (Nat.le_max_right _ _) ht) tr
  have close:=corr_lower J t (Nat.le_trans (Nat.le_max_left _ _) ht) tr
  let U:=pairRatioNum a b t tr
  let V:=4*a*(t+2)*b*pairBinomial a b t tr false
  let S:=16^(t+2)
  let C:=(t+2)*(central (t+2))^2*pairRatioDen a b t tr
  let H:=corrNum t tr
  let D:=corrDen t tr
  have eq : V*S*D=C*H:=proxy_ratio _ _ _ _
  have pos : 0<D := by cases tr <;> simp [D,corrDen,Nat.pow_pos]
  have small : U≤V := by
    have q:=Nat.mul_le_mul_left (4*a*(t+2)) upper
    simpa only [U,V,pairRatioNum,Nat.mul_assoc] using q
  have big : J*V ≤ (J+1)*U := by
    have q:=Nat.mul_le_mul_left (4*a*(t+2)) lower
    change J*(4*a*(t+2)*b*pairBinomial a b t tr false) ≤
      (J+1)*(4*a*(t+2)*(b-a)*pairBinomial a b t tr true)
    calc
      _ = (4*a*(t+2))*(J*b*pairBinomial a b t tr false) := by ac_rfl
      _ ≤ _ := q
      _ = _ := by ac_rfl
  rw [Nat.mul_assoc K ((t+2)*(central (t+2))^2)]
  change K*C≤(K+1)*U*S ∧ U*S≤C
  constructor
  · have bounds : J^2*C*D ≤ (J+1)^2*U*S*D := by
      calc
        _ = J*C*(J*D) := by rw [Nat.pow_two]; ac_rfl
        _ ≤ J*C*((J+1)*H) := Nat.mul_le_mul_left _ close
        _ = (J+1)*J*(C*H) := by ac_rfl
        _ = (J+1)*((J*V)*S*D) := by rw [←eq]; ac_rfl
        _ ≤ (J+1)*(((J+1)*U)*S*D) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ big))
        _ = _ := by rw [Nat.pow_two]; ac_rfl
    have loss : K*(J+1)^2 ≤ (K+1)*J^2 := by dsimp only [J]; grind only
    have b1 := (Nat.mul_le_mul_right_iff pos).mp bounds
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (show 0<J by dsimp [J]; omega) (n:=2))).mp
    calc
      _ = K*(J^2*C) := by ac_rfl
      _ ≤ K*((J+1)^2*U*S) := Nat.mul_le_mul_left _ b1
      _ = (K*(J+1)^2)*(U*S) := by ac_rfl
      _ ≤ ((K+1)*J^2)*(U*S) := Nat.mul_le_mul_right _ loss
      _ = _ := by ac_rfl
  · apply (Nat.mul_le_mul_right_iff pos).mp
    calc
      _ ≤ V*S*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
      _ = _ := eq
      _ ≤ C*D := Nat.mul_le_mul_left _ (corr_bound _ _)


theorem pair_central_equivalent (a b K : Nat) (p : a<b) :
    ∃ T, ∀ t, T≤t → ∀ tr : Bool,
      K*((t+2)*(central (t+2))^2)*pairRatioDen a b t tr ≤
        (K+1)*pairRatioNum a b t tr*16^(t+2) ∧
      pairRatioNum a b t tr * 16^(t+2) ≤ ((t+2)*(central (t+2))^2)*pairRatioDen a b t tr := by
  obtain ⟨T,h⟩:=pair_central_uniform (a+b) K
  exact ⟨T,h a b p (Nat.le_mul_of_pos_right _ (by omega))⟩

/-- The reciprocal of the normalized adjacent-pair term tends uniformly
to π on both torus types. The cut defines π by the Wallis product. -/
theorem pair_wallis_uniform (Q K : Nat) :
    ∃ T, ∀ a b, 0<a → a<b → a+b≤Q*(b-a) → ∀ t, T≤t → ∀ tr : Bool,
      BelowPi (K*pairRatioDen a b t tr) ((K+1)*pairRatioNum a b t tr) ∧
      ¬ BelowPi (pairRatioDen a b t tr) (pairRatioNum a b t tr) := by
  let J:=2*K+1
  obtain ⟨T,close'⟩:=pair_central_uniform Q J
  refine ⟨max K T,?_⟩
  intro a b ha p ratio t ht tr
  have close:=close' a b p ratio
  let d:=t+2
  let N:=pairRatioNum a b t tr
  let D:=pairRatioDen a b t tr
  let C:=(central d)^2
  let S:=16^d
  have cd:=close t (Nat.le_trans (Nat.le_max_right _ _) ht) tr
  change J*(d*C)*D≤(J+1)*N*S ∧ N*S≤d*C*D at cd
  have kd : K<d := by have h:=Nat.le_trans (Nat.le_max_left _ _) ht; dsimp [d]; omega
  have hD : 0<D := by
    have ab:=Nat.mul_pos (Nat.mul_pos (show 0<4 by decide) ha) (Nat.lt_trans ha p)
    cases tr <;> simp [D,pairRatioDen,Nat.pow_pos ab,Nat.mul_pos (show 0<a+b by omega)]
  have cpos:=Nat.pow_pos (central_positive d) (n:=2)
  have pos : 0<D*C:=Nat.mul_pos hD cpos
  constructor
  · apply (central_wallis_enclosure d (by omega) _ _).1
    change (K*D)*((2*d+1)*C)<((K+1)*N)*(2*S)
    apply (Nat.mul_lt_mul_right (show 0<J+1 by omega)).mp
    have coeff : K*(2*d+1)*(J+1)<2*(K+1)*J*d := by
      dsimp only [J]
      have strict:=Nat.mul_lt_mul_of_pos_right kd (show 0<2*(K+1) by omega)
      grind only
    calc
      _ = (K*(2*d+1)*(J+1))*(D*C) := by ac_rfl
      _ < (2*(K+1)*J*d)*(D*C) := Nat.mul_lt_mul_of_pos_right coeff pos
      _ = (2*(K+1))*(J*(d*C)*D) := by ac_rfl
      _ ≤ (2*(K+1))*((J+1)*N*S) := Nat.mul_le_mul_left _ cd.1
      _ = _ := by ac_rfl
  · intro high
    have impossible:=(central_wallis_enclosure d (by omega) _ _).2 high
    change D*(d*C)<N*S at impossible
    rw [Nat.mul_comm D] at impossible
    exact (Nat.not_lt_of_ge cd.2) impossible


theorem pair_wallis_asymptotic (a b K : Nat) (ha : 0<a) (p : a<b) :
    ∃ T, ∀ t, T≤t → ∀ tr : Bool,
      BelowPi (K*pairRatioDen a b t tr) ((K+1)*pairRatioNum a b t tr) ∧
      ¬ BelowPi (pairRatioDen a b t tr) (pairRatioNum a b t tr) := by
  obtain ⟨T,h⟩:=pair_wallis_uniform (a+b) K
  exact ⟨T,h a b ha p (Nat.le_mul_of_pos_right _ (by omega))⟩

private theorem size_bound (n t : Nat) (hn : 3≤n) : 4*(t+2)≤n^(t+2) := by
  induction t with
  | zero => exact Nat.le_trans (by decide : 4*2≤3^2) (Nat.pow_le_pow_left hn 2)
  | succ t ih =>
    calc
      _ ≤ (4*(t+2))*3 := by omega
      _ ≤ n^(t+2)*n := Nat.mul_le_mul ih hn
      _ = _ := (Nat.pow_succ _ _).symm

private theorem scale_pi {u v F : Nat} (positive : 0<F) :
    BelowPi (u*F) (v*F) ↔ BelowPi u v := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,(Nat.mul_lt_mul_right positive).mp ?_⟩
    calc
      _ = (u*F)*(lower m).den := by ac_rfl
      _ < _ := h
      _ = _ := by ac_rfl
  · rintro ⟨m,h⟩
    refine ⟨m,?_⟩
    calc
      _ = (u*(lower m).den)*F := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right h positive
      _ = _ := by ac_rfl

/-- Sharp coefficient for the *actual* sum `2*d*edgeTerm` of canonical
oriented-pair probabilities, with the finite total seed weight cleared.
For `p=a/(a+b)` and `q=1-p`, this states that its probability divided by
`q²(4pq)^(2d−τ)/(2p(q−p))` tends uniformly to `1/π`. -/
theorem canonical_pair_uniform (Q K : Nat) :
    ∃ T, ∀ a b, 0<a → a<b → a+b≤Q*(b-a) → ∀ t, T≤t → ∀ n, 3≤n →
      let d:=t+2
      let tau : Nat:=if n=3 then 1 else 0
      let W:=(a+b)^(n^d)
      let E:=2*d*edgeTerm a b n d
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*E*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi den num := by
  obtain ⟨T,h'⟩:=pair_wallis_uniform Q K
  refine ⟨T,?_⟩
  intro a b ha p ratio t ht n hn
  have h:=h' a b ha p ratio
  let d:=t+2
  let tau : Nat:=if n=3 then 1 else 0
  let tr:=decide (n=3)
  let F:=b^2*(a+b)^(n^d-tau)
  let Num:=pairRatioNum a b t tr
  let Den:=pairRatioDen a b t tr
  have positive : 0<F := Nat.mul_pos (Nat.pow_pos (Nat.lt_trans ha p)) (Nat.pow_pos (by omega))
  have size : 4*d≤n^d:=size_bound n t hn
  have tau1 : tau≤1 := by dsimp [tau]; split <;> omega
  have nn : 0<n^d := Nat.pow_pos (by omega)
  have tauSmall : tau≤n^d := by omega
  have repr :=exact_pair_binomial a b n t
  let m:=2*d-1-tau
  change edgeTerm a b n d=b^2*pairBinomial a b t tr true*(a+b)^(n^d-(tau+m+m+2)) at repr
  have expEq : n^d-(tau+m+m+2)+2*(2*d-tau)=n^d-tau := by
    dsimp only [m,d] at *
    omega
  have denPow : Den=(a+b)^tau*(4*a*b)^(2*d-tau) := by
    by_cases e : n=3 <;> simp [Den,pairRatioDen,tr,tau,e,d] <;>
      congr 1 <;> omega
  have denEq : b^2*(a+b)^(n^d)*(4*a*b)^(2*d-tau) = Den*F := by
    rw [denPow]
    change _ = ((a+b)^tau*(4*a*b)^(2*d-tau))*(b^2*(a+b)^(n^d-tau))
    calc
      _ = b^2*(4*a*b)^(2*d-tau)*((a+b)^tau*(a+b)^(n^d-tau)) := by
        rw [←Nat.pow_add,Nat.add_sub_of_le tauSmall]; ac_rfl
      _ = _ := by ac_rfl
  have numEq : 2*a*(b-a)*(2*d*edgeTerm a b n d)*(a+b)^(2*(2*d-tau))=Num*F := by
    rw [repr]
    change _ = (4*a*d*(b-a)*pairBinomial a b t tr true)*(b^2*(a+b)^(n^d-tau))
    rw [←expEq, Nat.pow_add (a+b)]
    change _ = (2*2*a*d*(b-a)*pairBinomial a b t tr true)*_
    ac_rfl
  change BelowPi (K*(b^2*(a+b)^(n^d)*(4*a*b)^(2*d-tau))) ((K+1)*(2*a*(b-a)*(2*d*edgeTerm a b n d)*(a+b)^(2*(2*d-tau)))) ∧
    ¬BelowPi (b^2*(a+b)^(n^d)*(4*a*b)^(2*d-tau)) (2*a*(b-a)*(2*d*edgeTerm a b n d)*(a+b)^(2*(2*d-tau)))
  rw [denEq,numEq,←Nat.mul_assoc K Den F,←Nat.mul_assoc (K+1) Num F,scale_pi positive,scale_pi positive]
  exact h t ht tr


theorem canonical_pair_wallis (a b K : Nat) (ha : 0<a) (p : a<b) :
    ∃ T, ∀ t, T≤t → ∀ n, 3≤n →
      let d:=t+2
      let tau : Nat:=if n=3 then 1 else 0
      let W:=(a+b)^(n^d)
      let E:=2*d*edgeTerm a b n d
      let den:=b^2*W*(4*a*b)^(2*d-tau)
      let num:=2*a*(b-a)*E*(a+b)^(2*(2*d-tau))
      BelowPi (K*den) ((K+1)*num) ∧ ¬BelowPi den num := by
  obtain ⟨T,h⟩:=canonical_pair_uniform (a+b) K
  exact ⟨T,h a b ha p (Nat.le_mul_of_pos_right _ (by omega))⟩

end Bootstrap.LateInfections
