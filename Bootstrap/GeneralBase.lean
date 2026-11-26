import Bootstrap.FineProfile
import Bootstrap.RealCritical

/-! Lemma 3.5 for a general signed, nonincreasing normalized profile.
The profile is specified by its rational comparisons, which also represent
irrational values. Only the middle-range base pairs need a local input. -/
namespace Bootstrap.GeneralBase
open Bernoulli Faces Growth

/-- Comparisons with the signed real number W(s)/s. A downward-closed
cut suffices; all tests against the profile have rational arguments. -/
structure Profile where
  accepts : Nat → Rat → Prop
  down : ∀ s x y, x≤y → accepts s y → accepts s x
  decreasing : ∀ s d x, 0<s → s≤d → accepts d x → accepts s x
  boundedBelow : ∀ d, 0<d → ∃ x, accepts d x

def seedRate (a b : Nat) : Rat := (a:Rat)/((a+b:Nat):Rat)

/-- Normalized remaining deficit after j dimension steps in total dimension s. -/
def rate (p : Rat) (s j : Nat) := 1-2*p-(1-p)*((j:Rat)/(s:Rat))

def base (W : Profile) (p : Rat) (s₀ k ell : Nat) : Prop :=
  k≤1 ∨ k+ell≤s₀ ∨ W.accepts (k+ell) (rate p (k+ell) ell)

noncomputable instance (W : Profile) (p : Rat) (s₀ : Nat) : DecidableRel (base W p s₀) :=
  fun _ _ => Classical.propDecidable _

theorem steps {W : Profile} {p : Rat} {s₀ d J : Nat} (hp : p≤1)
    (accept : W.accepts d (rate p d J)) :
    ∀ j, j≤d → stepsToBase (base W p s₀) j 0≤J := by
  intro j jd
  by_cases small : j≤J
  · exact Nat.le_trans (stepsToBase_le ..) small
  apply stepsToBase_min _ _ _ _ (by omega)
  right; right
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega)]
  apply W.down _ _ _ _ (W.decreasing j d _ (by omega) jd accept)
  have dj : ((J:Rat)/(d:Rat))≤(J:Rat)/(j:Rat) :=
    (RealCritical.ratio_mono (by exact_mod_cast (show 0<d by omega)) (by exact_mod_cast (show 0<j by omega))).mpr
      (Rat.mul_le_mul_of_nonneg_left (by exact_mod_cast jd) (Rat.natCast_nonneg (a:=J)))
  have := Rat.mul_le_mul_of_nonneg_left dj (show 0≤1-p by grind)
  unfold rate
  grind

/-- The least nonnegative integer above a signed rational. -/
theorem ceiling_iff (x : Rat) (j : Nat) : x.ceil.toNat≤j ↔ x≤(j:Rat) := by
  rw [Int.toNat_le,Rat.ceil_eq_neg_floor_neg]
  have h := Rat.le_floor_iff (x:=-(j:Int)) (a:=-x)
  rw [Rat.intCast_neg,Rat.intCast_natCast] at h
  constructor
  · intro lo
    have q := h.mp (by omega)
    grind
  · intro lo
    have q := h.mpr (by grind)
    omega

theorem rate_iff {p x : Rat} {j d : Nat} (hp : p<1) (hd : 0<d) :
    rate p d j≤x ↔ (((1-2*p-x)*(d:Rat)/(1-p)).ceil.toNat)≤j := by
  rw [ceiling_iff]
  have dp : 0<(d:Rat) := by exact_mod_cast hd
  have qp : 0<1-p := by grind
  have jd := Rat.div_mul_cancel (a:=(j:Rat)) (Rat.ne_of_gt dp)
  have xd := Rat.div_mul_cancel (a:=(1-2*p-x)*(d:Rat)) (Rat.ne_of_gt qp)
  have lhs : (1-2*p-(1-p)*((j:Rat)/(d:Rat)))*(d:Rat)=(1-2*p)*d-(1-p)*j := by
    have h := congrArg ((1-p)*·) jd
    dsimp only at h
    grind
  unfold rate
  constructor
  · intro le
    apply Rat.le_of_mul_le_mul_right (c:=1-p) _ qp
    have h := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt dp)
    rw [lhs] at h
    rw [xd]
    grind
  · intro le
    apply Rat.le_of_mul_le_mul_right (c:=(d:Rat)) _ dp
    have h := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt qp)
    rw [xd] at h
    rw [lhs]
    grind

/-- The positive part of the ceiling in the potential formula. For an
irrational profile its value is determined by the same closed comparisons. -/
noncomputable def potential (W : Profile) (p : Rat) (d : Nat) : Nat := by
  classical
  exact if h : ∃ j, W.accepts d (rate p d j) then
    leastThrough (fun j=>W.accepts d (rate p d j)) h.choose else 0

theorem potential_spec (W : Profile) {p : Rat} (hp : p<1) {d : Nat} (hd : 0<d) :
    W.accepts d (rate p d (potential W p d)) ∧ ∀ j, W.accepts d (rate p d j) → potential W p d≤j := by
  classical
  obtain ⟨x,hx⟩ := W.boundedBelow d hd
  have existsJ : ∃ j,W.accepts d (rate p d j) := ⟨_,W.down d _ _ ((rate_iff hp hd).mpr (Nat.le_refl _)) hx⟩
  rw [potential,dif_pos existsJ]
  let P := fun j => W.accepts d (rate p d j)
  have h := leastThrough_spec P existsJ.choose
  refine ⟨(h.2 _ (Nat.le_refl _) existsJ.choose_spec).1,?_⟩
  intro j yes
  by_cases before : j≤existsJ.choose
  · exact (h.2 j before yes).2
  · exact Nat.le_trans h.1 (by omega)

/-- At rational values of W(d)/d the potential is the literal ceiling in the paper. -/
theorem potential_eq (W : Profile) {p x : Rat} {d : Nat} (hp : p<1) (hd : 0<d)
    (value : ∀ y, W.accepts d y ↔ y≤x) :
    potential W p d=((1-2*p-x)*(d:Rat)/(1-p)).ceil.toNat := by
  have spec := potential_spec W hp hd
  exact Nat.le_antisymm (spec.2 _ ((value _).mpr ((rate_iff hp hd).mpr (Nat.le_refl _))))
    ((rate_iff hp hd).mp ((value _).mp spec.1))

/-- A bound at least (2k+1)^(-16t) in reciprocal units is enough. The
printed bound with 16t(1+ln(2k+1)) in the exponent implies this directly. -/
def Local (a b k ell m : Nat) : Prop :=
  ∃ t, 0<t ∧ ∀ (w : Fin k → Fin (m+1)) (x : Site k (paddedLength w)), activeWidths w x →
    modelWeight a b (fun s => ¬faceProcess (activeWidths w) s t (physical ell x))*(2*k+1)^(16*t)≤
      (a+b)^inputCount k (paddedLength w) ell

/-- A single linear side works for every signed profile and every density
p≥u/(u+v). The starting error is at most 4^(-100d) at each base pair.
The ordinary box has failure probability at most 4^(-d) at the radius
selected by the profile potential. -/
theorem selected_wide (u v s₀ : Nat) (hu : 0<u) :
    ∃ C D, 0<C ∧ ∀ d n a b J, D≤d → 0<a → (a+b)*u≤(u+v)*a →
      ∀ (B : Nat → Nat → Prop) [DecidableRel B], (∀ ell, B 0 ell) →
      (∀ j, j≤d → stepsToBase B j 0≤J) →
      (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → u^2*(k+ell)≤25*k*(u+v)^2 →
        B k ell → Local a b k ell (C*d)) →
      (∀ k ell T, k+ell≤d → B k ell → (ell+1)*(2*(C*d)+2)^k≤T →
        maxFailure a b k ell (C*d) T*4^(100*d) ≤ (a+b)^T) ∧
      (GrowthHeight.radius d (C*d) J+2≤n →
        weight a b (sites n d).length (fun s=>¬fillEvent boxAdj s)*4^d ≤ (a+b)^(n^d)) := by
  obtain ⟨I,thin⟩ := FineProfile.sparse_reference_wide u v hu
  let k₀ := I+s₀+1024
  let K := u+v
  have hK : 0<K := by dsimp [K]; omega
  obtain ⟨A,ap,small⟩ := ProfileGrowth.bounded_uniform K k₀ hK
  obtain ⟨E,grow⟩ := ProfileGrowth.box_from_base K
  let C := max (2*A) 1000
  refine ⟨C,E+4,by dsimp [C]; omega,?_⟩
  intro d n a b J large ha density B inst zero dep loc
  let S := C*d
  have room : 1000*d≤S := Nat.mul_le_mul_right _ (Nat.le_max_right ..)
  have ample : A*(2*d)≤S := by rw [←Nat.mul_assoc,Nat.mul_comm A]; exact Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have den : a+b≤K*a := Nat.le_trans (Nat.le_mul_of_pos_right _ hu) density
  have start (k ell T : Nat) (dim : k+ell≤d) (hit : B k ell)
      (cap : (ell+1)*(2*S+2)^k≤T) : maxFailure a b k ell S T*4^(100*d)≤(a+b)^T := by
    by_cases low : k≤k₀
    · have test := small a b k ell (2*d) S T ha den low (by omega) ample cap
      simpa only [show (4:Nat)=2^2 by decide,←Nat.pow_mul,show 2*(100*d)=100*(2*d) by omega] using test
    have big : 1024≤k ∧ I≤k ∧ s₀<k+ell := by dsimp [k₀] at low; omega
    have localTest : Local a b k ell S := by
      by_cases regular : u^2*(k+ell)≤25*k*(u+v)^2
      · exact loc k ell dim big.2.2 (by omega) regular hit
      obtain ⟨t,M,ht,rate',test⟩ := thin k ell S a b big.2.1 density (by omega)
      refine ⟨t,ht,?_⟩
      intro w x hx
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_left (by omega : 2*k+1≤32*(k+1)) _) rate')) (test w x hx)
    obtain ⟨t,ht,test⟩ := localTest
    have prob := VariableBase.printed_local_to_base (by omega : 0<a+b) big.1 (by omega : 4≤S)
      (by omega : k≤S) ht cap (Nat.le_refl _) test
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 100*d≤S))) prob
  refine ⟨start,?_⟩
  intro side
  have run := grow a b d n J S (by omega) room ha den B
    zero (fun k ell T dim hit cap => by
      have z := start k ell T dim hit cap
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤4) _)) z)
    dep side
  simpa only [show (4:Nat)=2^2 by decide,←Nat.pow_mul] using run

theorem selected (u v s₀ : Nat) (hu : 0<u) :
    ∃ C D, 0<C ∧ ∀ d n a b J, D≤d → 0<a → (a+b)*u≤(u+v)*a →
      ∀ (B : Nat → Nat → Prop) [DecidableRel B], (∀ ell, B 0 ell) →
      (∀ j, j≤d → stepsToBase B j 0≤J) →
      (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → u^2*(k+ell)≤100*k*(u+v)^2 →
        B k ell → Local a b k ell (C*d)) →
      (∀ k ell T, k+ell≤d → B k ell → (ell+1)*(2*(C*d)+2)^k≤T →
        maxFailure a b k ell (C*d) T*4^(100*d) ≤ (a+b)^T) ∧
      (GrowthHeight.radius d (C*d) J+2≤n →
        weight a b (sites n d).length (fun s=>¬fillEvent boxAdj s)*4^d ≤ (a+b)^(n^d)) := by
  obtain ⟨C,D,cp,apply⟩ := selected_wide u v s₀ hu
  refine ⟨C,D,cp,?_⟩
  intro d n a b J large ap density B inst zero dep loc
  exact apply d n a b J large ap density B zero dep (fun k ell dim high big regular hit =>
    loc k ell dim high big (Nat.le_trans regular (Nat.mul_le_mul_right _ (by omega : 25*k≤100*k))) hit)

theorem starting_from_local (u v s₀ : Nat) (hu : 0<u) :
    ∃ C D, 0<C ∧ ∀ W : Profile, ∀ d n a b, D≤d → 0<a → 0<b → (a+b)*u≤(u+v)*a →
      (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → u^2*(k+ell)≤100*k*(u+v)^2 →
        base W (seedRate a b) s₀ k ell → Local a b k ell (C*d)) →
      (∀ k ell T, k+ell≤d → base W (seedRate a b) s₀ k ell → (ell+1)*(2*(C*d)+2)^k≤T →
        maxFailure a b k ell (C*d) T*4^(100*d) ≤ (a+b)^T) ∧
      (GrowthHeight.radius d (C*d) (potential W (seedRate a b) d)+2≤n →
        weight a b (sites n d).length (fun s=>¬fillEvent boxAdj s)*4^d ≤ (a+b)^(n^d)) := by
  obtain ⟨C,D,cp,run⟩ := selected u v s₀ hu
  refine ⟨C,D+1,cp,?_⟩
  intro W d n a b large ha hb density loc
  let p := seedRate a b
  have zp : 0<((a+b:Nat):Rat) := by exact_mod_cast (show 0<a+b by omega)
  have psmall : p<1 := by
    by_cases yes : p<1
    · exact yes
    have opp : 1≤p := Rat.not_lt.mp yes
    have h := Rat.mul_le_mul_of_nonneg_right opp (Rat.le_of_lt zp)
    change 1*((a+b:Nat):Rat)≤((a:Rat)/((a+b:Nat):Rat))*((a+b:Nat):Rat) at h
    rw [Rat.one_mul,Rat.div_mul_cancel (Rat.ne_of_gt zp)] at h
    have up : a+b≤a := by exact_mod_cast h
    omega
  exact run d n a b (potential W p d) (by omega) ha density (base W p s₀)
    (fun _=>Or.inl (by omega)) (steps (Rat.le_of_lt psmall) (potential_spec W psmall (by omega : 0<d)).1) loc

end Bootstrap.GeneralBase
