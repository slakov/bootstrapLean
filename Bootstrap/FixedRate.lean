import Bootstrap.SlabBound
import Bootstrap.SlabScale
import Bootstrap.RateAlgebra
import Bootstrap.FixedInternal
import Bootstrap.FixedLine

/-! The sharp rate in Lemma 3.4, stated without logarithms. An arbitrary
rational majorant of (1-p)^(j+ℓ) eventually bounds the m-th root of the
failure probability. The healthy-line lower bound matches that base. -/
namespace Bootstrap.FixedRate

open Faces Bernoulli SlabBound RateAlgebra

private def Rate (a b j ell A B : Nat) : Prop :=
  ∃ M, ∀ m T, M≤m → (ell+1)*(2*m+2)^j ≤ T →
    maxFailure a b j ell m T * B^m ≤ (a+b)^T*A^m

private theorem one (a b ell A B : Nat) (gap : b^(1+ell)*B < (a+b)^(1+ell)*A) :
    Rate a b 1 ell A B := by
  refine ⟨1,?_⟩
  intro m T hm fit
  rw [Nat.pow_one] at fit
  rw [FixedFaces.maxFailure_one _ _ _ _ _ hm fit]
  have hf : (ell+1)*m+2 ≤ T := by
    have hh := Nat.mul_le_mul_left (ell+1) (show m+2≤2*m+2 by omega)
    rw [Nat.mul_add] at hh; omega
  have cut := FixedFaces.cap_mono a b T ((ell+1)*m) ((ell+1)*m+2) (by omega) hf
  have pow := Nat.pow_le_pow_left (Nat.le_of_lt gap) m
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.add_comm 1 ell] at pow
  apply Nat.le_trans (Nat.mul_le_mul_right _ cut)
  calc
    _ = (b^((ell+1)*m)*B^m)*(a+b)^(T-(ell+1)*m) := by ac_rfl
    _ ≤ ((a+b)^((ell+1)*m)*A^m)*(a+b)^(T-(ell+1)*m) := Nat.mul_le_mul_right _ pow
    _ = _ := by rw [Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le (by omega)]

private theorem step (a b k ell A B : Nat) (ha : 0<a) (hb : 0<b) (lt : A<B)
    (gap : b^(k+2+ell)*B < (a+b)^(k+2+ell)*A)
    (ih : ∀ X Z, X<Z → b^(k+1+(ell+1))*Z < (a+b)^(k+1+(ell+1))*X →
      Rate a b (k+1) (ell+1) X Z) : Rate a b (k+2) ell A B := by
  let s := k+2+ell
  let base := a+b
  let C := base^s
  let p := b^s
  let Z := 8*C*B
  let X := 8*(p*B)+1
  have bp : 0<base := by dsimp [base]; omega
  have cp : 0<C := Nat.pow_pos bp
  have zp : 0<Z := Nat.mul_pos (Nat.mul_pos (by decide) cp) (by omega)
  have xp : 0<X := Nat.zero_lt_succ _
  have sep : p*B < C*A := gap
  have last : X+3 ≤ 8*(C*A) := by dsimp [X]; omega
  have xz : X<Z := by
    have zlt := Nat.mul_lt_mul_of_pos_left lt (Nat.mul_pos (show 0<8 by decide) cp)
    change 8*C*A < Z at zlt
    rw [Nat.mul_assoc] at zlt; omega
  have finGap : b^(k+1+(ell+1))*Z < (a+b)^(k+1+(ell+1))*X := by
    rw [show k+1+(ell+1)=s by dsimp [s]; omega]
    change p*Z < C*X
    have eq : p*Z=C*(8*(p*B)) := by dsimp [Z]; ac_rfl
    rw [eq]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) cp
  have target : (X+3)*B ≤ A*Z := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ last)
    apply Nat.le_of_eq; dsimp [Z]; ac_rfl
  obtain ⟨H,face⟩ := ih X Z xz finGap
  obtain ⟨J,_,bare⟩ := FixedInternal.eventually_spans_half a b ha (k+2)
  obtain ⟨L,hL,loss⟩ := amplify_blocks (X+1) (X+2) Z (by omega) zp
  obtain ⟨D,patchpoly⟩ := poly_gap X (X+1) (2*(k+2)+1) (3*(k+2)) (by omega)
  obtain ⟨F,endpoly⟩ := poly_gap (X+2) (X+3) (2^(k+2)*3) 1 (by omega)
  let K := max Z L
  let S := 1+H+J+D+F
  obtain ⟨M,root⟩ := SlabScale.cubeRoot_slab K S (by dsimp [K]; omega) (by dsimp [S]; omega)
  refine ⟨M,?_⟩
  intro m T large fit
  obtain ⟨h,hs,hm,cubic,nuc,deficit⟩ := root m large
  have hH : H≤h := by dsimp [S] at hs; omega
  have hD : D≤h := by dsimp [S] at hs; omega
  have mF : F≤m := by dsimp [S] at hs; omega
  have hJ : J≤h := by dsimp [S] at hs; omega
  have hp : 0<h := by dsimp [S] at hs; omega
  let d := k+2
  let r := m/(h+2)
  let q := m/h
  let L0 := base^T
  let num := slabNumerator a b k ell m h T
  let den := slabDenominator a b m h T
  let g (u : Nat) := maxFailure a b (k+1) (ell+1) u T
  have vr : 0<den := Nat.mul_pos (Nat.pow_pos bp) (Nat.two_pow_pos _)
  have smallFit (u : Nat) (hu : u≤m) : (ell+1+1)*(2*u+2)^(k+1) ≤ T := by
    apply Nat.le_trans _ fit
    have z : ell+1+1≤(ell+1)*(2*m+2) := by
      have := Nat.mul_le_mul_left (ell+1) (show 2≤2*m+2 by omega)
      omega
    apply Nat.le_trans (Nat.mul_le_mul z (Nat.pow_le_pow_left (by omega : 2*u+2≤2*m+2) _))
    rw [Nat.pow_succ (2*m+2) (k+1)]; apply Nat.le_of_eq; ac_rfl
  have gh : g h*Z^h ≤ L0*X^h := face h T hH (smallFit h hm)
  have gm : g m*Z^m ≤ L0*X^m := face m T (by omega) (smallFit m (Nat.le_refl _))
  have ratio : Z^h≤2^q := by
    have self (v : Nat) : v≤2^v := by
      induction v with
      | zero => decide
      | succ v ihv => rw [Nat.pow_succ]; have := Nat.two_pow_pos v; omega
    apply Nat.le_trans (Nat.pow_le_pow_left (self Z) h)
    rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left Z L)) nuc)
  have slabpoly : (2*d*m^d+1)*X^h ≤ (X+1)^h := by
    have hi := Nat.pow_le_pow_left cubic d
    rw [←Nat.pow_mul] at hi
    have coef := Nat.mul_le_mul_left (2*d) hi
    have posPow : 0<(h+1)^(3*d) := Nat.pow_pos (by omega)
    have pp := patchpoly h hD
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show 2*d*m^d+1≤(2*d+1)*(h+1)^(3*d) by rw [Nat.succ_mul (2*d)]; omega))
    exact pp
  have single : num*Z^h ≤ den*(X+1)^h :=
    slab_numerator xp gh ratio slabpoly
  have missing : m-h*r≤m/L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right Z L)) deficit
  have used : h*r≤m := Nat.le_trans (Nat.mul_le_mul_right r (by omega : h≤h+2)) (Nat.mul_div_le _ _)
  have skip : Z^(m-h*r)*(X+1)^m≤(X+2)^m :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right zp missing)) (loss m)
  have amp : num^r*Z^m ≤ den^r*(X+2)^m := amplified (by omega) used single skip
  have full : g m*Z^m ≤ L0*(X+2)^m := Nat.le_trans gm
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : X≤X+2) _))
  have polys : 2^d*(2*m+1)*(X+2)^m≤(X+3)^m := by
    have co := Nat.mul_le_mul_left (2^d) (by omega : 2*m+1≤3*(m+1))
    rw [←Nat.mul_assoc] at co
    exact Nat.le_trans (Nat.mul_le_mul_right _ co) (by simpa using endpoly m mF)
  have recursion := fixed_face_recursion a b k ell m h T bp hp hm fit (bare h hJ)
  have actual := cube_numerator vr recursion amp full polys
  exact change_fraction zp actual target

/-- For every rational R=A/B strictly between (1-p)^(j+ℓ) and one, the
actual maximal failure probability is eventually at most R^m. -/
theorem sharp_upper (a b : Nat) (ha : 0<a) (hb : 0<b) (j ell A B : Nat)
    (hj : 0<j) (hAB : A<B) (gap : b^(j+ell)*B < (a+b)^(j+ell)*A) :
    ∃ M, ∀ m T, M≤m → (ell+1)*(2*m+2)^j ≤ T →
      maxFailure a b j ell m T * B^m ≤ (a+b)^T*A^m := by
  cases j with
  | zero => omega
  | succ k =>
    induction k generalizing ell A B with
    | zero => exact one a b ell A B gap
    | succ k ih =>
      apply step a b k ell A B ha hb hAB gap
      intro X Z xz xgap
      apply ih (ell+1) X Z <;> first | assumption | omega

private theorem cap_fits (m j ell : Nat) : (j+1+ell)*m+2 ≤ (ell+1)*(2*m+2)^(j+1) := by
  have dim : (j+1)*m+2≤(2*m+2)^(j+1) := by
    induction j with
    | zero => simp; omega
    | succ j ih =>
      have growth : (2*m+2)^(j+1)*2 ≤ (2*m+2)^(j+1)*(2*m+2) :=
        Nat.mul_le_mul_left _ (by omega)
      have atLeast : m≤(2*m+2)^(j+1) := by
        have h := Nat.mul_le_mul_right m (show 1≤j+1 by omega)
        omega
      rw [Nat.pow_succ (2*m+2) (j+1),Nat.succ_mul (j+1)]
      omega
  have dm := Nat.mul_le_mul_right m (show 1≤j+1 by omega)
  have more := Nat.mul_le_mul_left ell (show m≤(2*m+2)^(j+1) by omega)
  rw [Nat.add_mul,Nat.succ_mul ell]
  omega

/-- Every nonnegative rational minorant R=A/B of (1-p)^(j+ℓ) eventually
lies below the m-th root of the genuine maximum. Together with sharp_upper
this characterizes convergence to that value. -/
theorem sharp_lower (a b : Nat) (hb : 0<b) (j ell A B : Nat)
    (hj : 0<j) (gap : (a+b)^(j+ell)*A < b^(j+ell)*B) :
    ∃ M, ∀ m T, M≤m → (ell+1)*(2*m+2)^j ≤ T →
      (a+b)^T*A^m ≤ maxFailure a b j ell m T * B^m := by
  cases j with
  | zero => omega
  | succ k =>
    let s := k+1+ell
    let base := a+b
    have bp : 0<base := by dsimp [base]; omega
    obtain ⟨K,hK,grow⟩ := amplify_blocks (base^s*A) (b^s*B) (base^2) gap (Nat.pow_pos bp)
    refine ⟨K,?_⟩
    intro m T hm fit
    have hs : 0<m := by omega
    have pow := grow m
    have times : 1≤m/K := (Nat.le_div_iff_mul_le hK).2 (by simpa using hm)
    have boost := Nat.le_trans (Nat.mul_le_mul_right ((base^s*A)^m)
      (Nat.pow_le_pow_right (Nat.pow_pos bp) times)) pow
    rw [Nat.pow_one,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at boost
    have help : base^(s*m+2)*A^m ≤ b^(s*m+2)*B^m := by
      rw [Nat.pow_add,Nat.pow_add]
      calc
        _ = base^2*(base^(s*m)*A^m) := by ac_rfl
        _ ≤ b^(s*m)*B^m := boost
        _ ≤ (b^(s*m)*B^m)*b^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)
        _ = _ := by ac_rfl
    have hf : s*m+2≤T := Nat.le_trans (cap_fits m k ell) fit
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (FixedLine.fixed_face_lower a b k ell m T hs fit))
    calc
      _ = (base^(s*m+2)*A^m)*base^(T-(s*m+2)) := by rw [Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le hf]
      _ ≤ (b^(s*m+2)*B^m)*base^(T-(s*m+2)) := Nat.mul_le_mul_right _ help
      _ = _ := by dsimp only [s,base]; ac_rfl

end Bootstrap.FixedRate
