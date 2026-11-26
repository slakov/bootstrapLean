import Bootstrap.FineScale

/-! The compensated logarithmic credit per dimension decreases after
a fixed cutoff. One unit of slack covers rounding the logarithm. -/
namespace Bootstrap.CreditScale
open FineScale LogScale

private theorem harmonic_profile {C s : Nat} (hs : 0<s) (enough : (C:Rat)+2≤harmonic s)
    (d : Nat) (sd : s≤d) :
    (s:Rat)*(harmonic d-C-1) ≤ (d:Rat)*(harmonic s-C-1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases eq : s=d+1
    · rw [eq]; exact Rat.le_refl
    · have prev := ih (by omega)
      have sp := Rat.natCast_pos.mpr hs
      have dp : 0<(d:Rat)+1 := by have := Rat.natCast_nonneg (a:=d); grind
      have le : (s:Rat)≤(d:Rat)+1 := by exact_mod_cast sd
      have inv : 0<1/((d:Rat)+1) := (Rat.lt_div_iff dp).mpr (by grind)
      have cmp := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt inv)
      have prod := Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt dp)
      simp only [harmonic,Rat.natCast_add]; grind

theorem profile (C : Nat) : ∃ s0, ∀ s d, s0≤s → s≤d → s*(L d-(C+1))≤d*(L s-C) := by
  obtain ⟨S,large⟩ := diverges (C+2)
  refine ⟨S+1,?_⟩
  intro s d hs sd
  have big := large s (by omega)
  have bigd := large d (by omega)
  have sf := floor_range s
  have df := floor_range d
  have env : (C:Rat)+2≤harmonic s := Rat.le_trans (by exact_mod_cast big) sf.1
  have pr := harmonic_profile (by omega : 0<s) env d sd
  have lo := Rat.mul_le_mul_of_nonneg_left (a:=(L d:Rat)-C-1) (b:=harmonic d-C-1)
    (by change (L d:Rat)≤harmonic d ∧ _ at df; grind) (Rat.natCast_nonneg (a:=s))
  have hi := Rat.mul_le_mul_of_nonneg_left (a:=harmonic s-C-1) (b:=(L s:Rat)-C)
    (by change _ ∧ harmonic s < (L s:Rat)+1 at sf; grind) (Rat.natCast_nonneg (a:=d))
  have hdsub : ((L d-(C+1):Nat):Rat)=(L d:Rat)-C-1 := by
    have eq := Nat.sub_add_cancel (by change C+1≤logFloor d; omega : C+1≤L d)
    have h : ((L d-(C+1):Nat):Rat)+((C:Rat)+1)=L d := by exact_mod_cast eq
    grind
  have hssub : ((L s-C:Nat):Rat)=(L s:Rat)-C := by
    have h : ((L s-C:Nat):Rat)+(C:Rat)=L s := by exact_mod_cast Nat.sub_add_cancel (by change C≤logFloor s; omega : C≤L s)
    grind
  have target : (s:Rat)*((L d-(C+1):Nat):Rat) ≤ (d:Rat)*((L s-C:Nat):Rat) := by
    rw [hdsub,hssub]; exact Rat.le_trans lo (Rat.le_trans pr hi)
  exact_mod_cast target


def base (a b C S₀ k ell : Nat) : Prop :=
  k+ell<S₀ ∨ ((a+b)*k-a*(2*k+ell))^2≤a*(a+b)*(k+ell)*(L (k+ell)-C)

instance (a b C S₀ : Nat) : DecidableRel (base a b C S₀) := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def depth (a b d C : Nat) :=
  ceilQuot ((b-a)*d-FineInversion.correction a b d (L d-(C+1))) b

theorem base_zero (a b C S₀ ell : Nat) : base a b C S₀ 0 ell := by
  right
  simp

private theorem square_credit {a b d j W X Ld Lj : Nat} (hd : 0<d)
    (wx : d*X≤W*j) (w2 : W^2≤a*(a+b)*d*Ld) (scale : j*Ld≤d*Lj) :
    X^2≤a*(a+b)*j*Lj := by
  apply Nat.le_of_mul_le_mul_left (c:=d^2) _ (Nat.pow_pos hd)
  calc _ = (d*X)^2 := (Nat.mul_pow ..).symm
       _ ≤ (W*j)^2 := Nat.pow_le_pow_left wx _
       _ = W^2*j^2 := Nat.mul_pow ..
       _ ≤ (a*(a+b)*d*Ld)*j^2 := Nat.mul_le_mul_right _ w2
       _ = (a*(a+b)*d*j)*(j*Ld) := by rw [Nat.pow_two]; ac_rfl
       _ ≤ (a*(a+b)*d*j)*(d*Lj) := Nat.mul_le_mul_left _ scale
       _ = _ := by rw [Nat.pow_two]; ac_rfl

/-- A single choice at the top dimension pays for every smaller boundary
face. Integer square-root rounding occurs only once, in the top credit. -/
theorem steps (C : Nat) : ∃ S₀, ∀ a b d, a≤b → 0<b → 0<d →
    ∀ j, j≤d → Growth.stepsToBase (base a b C S₀) j 0≤depth a b d C := by
  obtain ⟨S₀,mon⟩ := profile C
  refine ⟨S₀,?_⟩
  intro a b d hab hb hd j hj
  let W := FineInversion.correction a b d (L d-(C+1))
  let J := depth a b d C
  change _≤J
  by_cases small : j≤J
  · exact Nat.le_trans (Growth.stepsToBase_le ..) small
  have back : j-J+J=j := Nat.sub_add_cancel (by omega)
  apply Growth.stepsToBase_min _ _ _ _ (by omega)
  simp only [Nat.zero_add]
  unfold base
  rw [back]
  by_cases tiny : j<S₀
  · exact Or.inl tiny
  right
  let X := (a+b)*(j-J)-a*(2*(j-J)+J)
  have root : (b-a)*d≤W+J*b := by
    have hi := (ceilQuot_le_iff (x:=(b-a)*d-W) (m:=J) hb).mp (Nat.le_refl _)
    omega
  have id : (a+b)*(j-J)+J*b=a*(2*(j-J)+J)+(b-a)*j := by
    have eq₁ := congrArg (·*a) back
    have eq₂ := congrArg (·*b) back
    have eq₃ := congrArg (·*j) (Nat.sub_add_cancel hab)
    dsimp only at eq₁ eq₂ eq₃
    simp only [Nat.add_mul] at eq₁ eq₂ eq₃
    grind
  by_cases zero : (a+b)*(j-J)≤a*(2*(j-J)+J)
  · rw [Nat.sub_eq_zero_of_le zero]; simp
  have eq₄ : X+a*(2*(j-J)+J)=(a+b)*(j-J) := Nat.sub_add_cancel (by omega)
  have gap : X+J*b=(b-a)*j := by omega
  have dgap := congrArg (d*·) gap
  change d*(X+J*b)=d*((b-a)*j) at dgap
  rw [Nat.mul_add] at dgap
  have top := Nat.mul_le_mul_right j root
  rw [Nat.add_mul] at top
  have pay : J*b*j≤d*(J*b) := by simpa only [Nat.mul_comm d _] using Nat.mul_le_mul_left (J*b) hj
  have sh : (b-a)*d*j=d*((b-a)*j) := by ac_rfl
  have wx : d*X≤W*j := by omega
  exact square_credit hd wx (FineInversion.root_spec _).1 (mon j d (by omega) hj)

end Bootstrap.CreditScale
