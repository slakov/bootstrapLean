import Bootstrap.RealGrowth
import Bootstrap.GeneralBase

/-! Lemma 3.5 for actual real Bernoulli parameters and signed real profiles.
The real affine deficit is compared with W(s)/s through its strict rational
lower bounds. This includes equality, regardless of the sign of W. -/
namespace Bootstrap.RealGeneralBase
open ProductPolynomial RealCritical RealLinear OneSidedReal Faces GeneralBase Bernoulli

def belowRate (p : UnitReal) (s j : Nat) (x : Rat) : Prop :=
  ∃ e : Rat, 0<e ∧ ∃ N, ∀ i, N≤i →
    x+e≤rate (Dyadic.upper (realIntervals p) i) s j

def accepted (W : Profile) (p : UnitReal) (s j : Nat) : Prop :=
  ∀ x, belowRate p s j x → W.accepts s x

def chosen (W : Profile) (p : UnitReal) (s₀ k ell : Nat) : Prop :=
  k≤1 ∨ k+ell≤s₀ ∨ accepted W p (k+ell) ell

noncomputable instance (W : Profile) (p : UnitReal) (s₀ : Nat) : DecidableRel (chosen W p s₀) :=
  fun _ _ => Classical.propDecidable _

theorem top_exists (W : Profile) (p : UnitReal) {d : Nat} (hd : 0<d) (h : Below p 1) :
    ∃ J, accepted W p d J := by
  let I := realIntervals p
  obtain ⟨q,eq,atIndex⟩ := inside_name p (Dyadic.upper I) (fun i=>⟨(Dyadic.bounds I i).2.1,Rat.le_refl⟩)
  rw [←eq] at h
  obtain ⟨z,_,z1,N,nz⟩ := below_rep h
  obtain ⟨w,low⟩ := W.boundedBelow d hd
  let x := w-2*z
  let J := ((1-2*z-x)*(d:Rat)/(1-z)).ceil.toNat
  have enough : rate z d J≤x := (rate_iff z1 hd).mpr (Nat.le_refl _)
  refine ⟨J,?_⟩
  intro y cut
  obtain ⟨e,ep,M,after⟩ := cut
  let i := N+M
  have hi := after i (by dsimp [i]; omega)
  have back : Dyadic.upper I i≤z := (atIndex i) ▸ nz i (by dsimp [i]; omega)
  have unit := (Dyadic.bounds I i)
  have pos : (0:Rat)≤(J:Rat)/(d:Rat) := by
    apply Rat.le_of_mul_le_mul_right (c:=(d:Rat)) _ (by exact_mod_cast hd)
    rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt (by exact_mod_cast hd : 0<(d:Rat)))]
    exact Rat.natCast_nonneg
  have pay := Rat.mul_le_mul_of_nonneg_right (show 1-z≤1-Dyadic.upper I i by grind) pos
  apply W.down _ _ _ _ low
  change y+e≤1-2*(Dyadic.upper I i)-(1-Dyadic.upper I i)*((J:Rat)/(d:Rat)) at hi
  change 1-2*z-(1-z)*((J:Rat)/(d:Rat))≤w-2*z at enough
  grind

/-- The least nonnegative integer for which the top-dimensional real
deficit is within W(d). This is the positive part of the printed ceiling. -/
noncomputable def potential (W : Profile) (p : UnitReal) (d : Nat) : Nat := by
  classical
  exact if h : ∃ J, accepted W p d J then leastThrough (accepted W p d) h.choose else 0

theorem potential_spec (W : Profile) (p : UnitReal) {d : Nat} (hd : 0<d) (h : Below p 1) :
    accepted W p d (potential W p d) ∧ ∀ j, accepted W p d j → potential W p d≤j := by
  classical
  have ex := top_exists W p hd h
  rw [potential,dif_pos ex]
  have min := leastThrough_spec (accepted W p d) ex.choose
  refine ⟨(min.2 _ (Nat.le_refl _) ex.choose_spec).1,?_⟩
  intro j hj
  by_cases early : j≤ex.choose
  · exact (min.2 _ early hj).2
  · exact Nat.le_trans min.1 (by omega)

theorem depth (W : Profile) (p : UnitReal) (s₀ d : Nat) (hd : 0<d) (hp : Below p 1) :
    ∀ j, j≤d → Growth.stepsToBase (chosen W p s₀) j 0≤potential W p d := by
  let J := potential W p d
  have hit := (potential_spec W p hd hp).1
  intro j jd
  by_cases small : j≤J
  · exact Nat.le_trans (Growth.stepsToBase_le ..) small
  apply Growth.stepsToBase_min _ _ _ _ (by omega)
  right; right
  rw [Nat.zero_add,Nat.sub_add_cancel (by omega)]
  intro x cut
  apply W.decreasing j d x (by omega) jd (hit x ?_)
  obtain ⟨e,ep,N,after⟩ := cut
  refine ⟨e,ep,N,?_⟩
  intro i hi
  have cost := (ratio_mono (by exact_mod_cast hd) (by exact_mod_cast (show 0<j by omega))).mpr
    (Rat.mul_le_mul_of_nonneg_left (by exact_mod_cast jd : (j:Rat)≤d) (Rat.natCast_nonneg (a:=J)))
  have bound := (Dyadic.bounds (realIntervals p) i).2.2.1
  have ord := Rat.mul_le_mul_of_nonneg_left cost (show 0≤1-Dyadic.upper (realIntervals p) i by grind)
  apply Rat.le_trans (after i hi)
  unfold rate
  grind

def siteEvent {k ell m : Nat} (w : Fin k→Fin (m+1)) (x : Site k (paddedLength w)) (t : Nat) :
    Bits (enumNodes k (paddedLength w) ell).length → Prop :=
  fun bits=>faceProcess (activeWidths w) (fun z=>bits (idx z)) t (physical ell x)

def Local (p : UnitReal) (k ell S : Nat) : Prop :=
  ∃ t, 0<t ∧ ∀ (w : Fin k→Fin (S+1)) (x : Site k (paddedLength w)), activeWidths w x →
    AtMost (probability p _ (fun s=>¬siteEvent (ell:=ell) w x t s)) (1/(((2*k+1)^(16*t):Nat):Rat))

private theorem local_transfer {q : Name} (mon : ∀ i l, i≤l → q.val l≤q.val i) {a b i k ell S : Nat}
    (mass : 0<a+b) (rep : frac a b=q.val i) (test : Local (Quotient.mk _ q) k ell S) :
    GeneralBase.Local a b k ell S := by
  obtain ⟨t,ht,sites⟩ := test
  refine ⟨t,ht,?_⟩
  intro w x hx
  let E := siteEvent (ell:=ell) w x t
  let N := (enumNodes k (paddedLength w) ell).length
  have inc : Increasing E := fun u v sub =>
    BlockGrowth.seed_mono_round (activeWidths w) _ _ (fun z=>sub (idx z)) t _
  have anti (i l : Nat) (le : i≤l) : eval (q.val i) _ (fun bits=>¬E bits)≤eval (q.val l) _ (fun bits=>¬E bits) := by
    have h := eval_density_mono (q.unit l) (q.unit i) (mon i l le) E inc
    rw [eval_compl,eval_compl]; grind
  have up := RealGrowth.term_le (q:=eventName q N (fun bits=>¬E bits))
    (fun i l le=>by simp only [eventName_val]; exact anti i l le) (sites w x hx) i
  rw [eventName_val,←rep] at up
  let M := (2*k+1)^(16*t)
  have bp : 0<M := Nat.pow_pos (by omega)
  have eq := eval_eq_weight a b N mass (fun bits=>¬E bits)
  rw [←Rat.natCast_pow] at eq
  have res := (RealFixedRate.compare_fraction (A:=1) (Nat.pow_pos mass) bp _ eq).1.mp up
  simpa only [N,enum_length,Nat.mul_one,modelWeight,E,siteEvent,M] using res

private theorem radius_le (D S i : Nat) : GrowthHeight.radius D S i≤NaturalGrowth.radius D S i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left ih _)) (NaturalGrowth.ceilExp_range _).1

/-- Lemma 3.5. All local inputs, starting probabilities, and the final
filling probability are evaluated at p itself. The cutoff C depends
only on the lower reference u/(u+v) and the bounded dimension s₀. -/
theorem starting_wide (u v s₀ : Nat) (hu : 0<u) :
    ∃ C D, 0<C ∧ ∀ W : Profile, ∀ d n, D≤d →
    ∀ p : UnitReal, Le (rat u v (by omega)) p → Below p 1 →
    (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → u^2*(k+ell)≤25*k*(u+v)^2 →
       chosen W p s₀ k ell → Local p k ell (C*d)) →
    (∀ k ell, k+ell≤d → chosen W p s₀ k ell → ∀ w : Fin k→Fin (C*d+1),
      AtMost (probability p _ (RealFixedRate.failure ell w)) (1/((4^(100*d):Nat):Rat))) ∧
    (NaturalGrowth.radius d (C*d) (potential W p d)+2≤n →
      AtMost (probability p _ (fun s=>¬fillEvent (boxAdj (d:=d) (n:=n)) s)) (1/((4^d:Nat):Rat))) := by
  obtain ⟨C,D,cp,all⟩ := GeneralBase.selected_wide u v s₀ hu
  refine ⟨C,D+1,cp,?_⟩
  intro W d n large p lower below localTest
  let J := potential W p d
  let B := chosen W p s₀
  obtain ⟨q,eq,mon,numers⟩ := RealGrowth.upper_name p u v hu lower
  have run (i : Nat) : ∃ a b, 0<a+b ∧ frac a b=q.val i ∧
      (∀ k ell T, k+ell≤d → B k ell → (ell+1)*(2*(C*d)+2)^k≤T →
       maxFailure a b k ell (C*d) T*4^(100*d)≤(a+b)^T) ∧
      (GrowthHeight.radius d (C*d) J+2≤n →
       weight a b (sites n d).length (fun s=>¬fillEvent boxAdj s)*4^d ≤ (a+b)^(n^d)) := by
    obtain ⟨a,b,mass,den,valq,_⟩ := numers i
    have ap : 0<a := by
      by_cases no : a=0
      · rw [no,Nat.mul_zero] at den
        have := Nat.mul_pos mass hu
        rw [no] at this; omega
      · omega
    refine ⟨a,b,mass,valq,?_⟩
    apply all d n a b J (by omega) ap den B (fun _=>Or.inl (by omega)) (depth W p s₀ d (by omega) below)
    intro k ell size high big roomy hit
    apply local_transfer mon mass valq
    rw [eq]
    exact localTest k ell size high big roomy hit
  constructor
  · intro k ell size hit w
    rw [←eq]
    apply atMost_of_eventually (p:=eventName q _ _) 0
    intro i _
    obtain ⟨a,b,mass,rep,faces,_⟩ := run i
    let T := (ell+1)*(2*(C*d)+2)^k
    have result := faces k ell T size hit (Nat.le_refl _)
    rw [eventName_val,←rep]
    apply (RealFixedRate.compare_fraction (A:=1) (Nat.pow_pos mass) (Nat.pow_pos (by decide)) _
      (RealFixedRate.evaluated a b k ell (C*d) T mass (Nat.le_refl _) w)).1.mpr
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (individual_le_max a b k ell _ T w)) result
  · intro fit
    rw [←eq]
    apply atMost_of_eventually (p:=eventName q _ _) 0
    intro i _
    obtain ⟨a,b,mass,rep,_,law⟩ := run i
    have side := Nat.le_trans (Nat.add_le_add_right (radius_le d (C*d) J) 2) fit
    have bound := law side
    let E := fun s=>¬fillEvent (boxAdj (d:=d) (n:=n)) s
    have ev := eval_eq_weight a b (sites n d).length mass E
    rw [←Rat.natCast_pow] at ev
    rw [eventName_val,←rep]
    apply (RealFixedRate.compare_fraction (A:=1) (Nat.pow_pos mass) (Nat.pow_pos (by decide)) _ ev).1.mpr
    rw [←sites_length n d] at bound
    simpa only [Nat.mul_one] using bound

theorem starting_from_local (u v s₀ : Nat) (hu : 0<u) :
    ∃ C D, 0<C ∧ ∀ W : Profile, ∀ d n, D≤d →
    ∀ p : UnitReal, Le (rat u v (by omega)) p → Below p 1 →
    (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → u^2*(k+ell)≤100*k*(u+v)^2 →
       chosen W p s₀ k ell → Local p k ell (C*d)) →
    (∀ k ell, k+ell≤d → chosen W p s₀ k ell → ∀ w : Fin k→Fin (C*d+1),
      AtMost (probability p _ (RealFixedRate.failure ell w)) (1/((4^(100*d):Nat):Rat))) ∧
    (NaturalGrowth.radius d (C*d) (potential W p d)+2≤n →
      AtMost (probability p _ (fun s=>¬fillEvent (boxAdj (d:=d) (n:=n)) s)) (1/((4^d:Nat):Rat))) := by
  obtain ⟨C,D,cp,apply⟩ := starting_wide u v s₀ hu
  refine ⟨C,D,cp,?_⟩
  intro W d n large p low high loc
  exact apply W d n large p low high (fun k ell dim cut big reg hit =>
    loc k ell dim cut big (Nat.le_trans reg (Nat.mul_le_mul_right _ (by omega : 25*k≤100*k))) hit)

/-- The exact middle-range condition pMin²s≤100k in the real completion. -/
def regular (pMin : UnitReal) (s k : Nat) : Prop :=
  ∀ x : Rat, 0≤x → Above pMin x → x^2*(s:Rat)≤100*(k:Rat)

private theorem below_upper {P : UnitReal} {x y : Rat} {hy : Unit y}
    (above : Above P x) (upper : Le P (ofRat y hy)) : x≤y := by
  obtain ⟨name,eq,e,ep,N,cap⟩ := above
  rw [←eq] at upper
  have halfP : 0<e/2 := (Rat.lt_div_iff (by decide)).mpr (by grind)
  have half := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  obtain ⟨F,hF⟩ := (upper : NameLE name (constant y hy)) _ halfP
  have lo := cap (N+F) (by omega)
  have hi : name.val (N+F)≤y+e/2 := hF _ (by omega)
  grind

/-- Lemma 3.5 with both pMin and p arbitrary real numbers. -/
theorem starting_real (pMin : UnitReal) (positive : Above pMin 0) (s₀ : Nat) :
    ∃ C D, 0<C ∧ ∀ W : Profile, ∀ d n, D≤d →
    ∀ p : UnitReal, Le pMin p → Below p 1 →
    (∀ k ell, k+ell≤d → s₀<k+ell → 2≤k → regular pMin (k+ell) k →
       chosen W p s₀ k ell → Local p k ell (C*d)) →
    (∀ k ell, k+ell≤d → chosen W p s₀ k ell → ∀ w : Fin k→Fin (C*d+1),
      AtMost (probability p _ (RealFixedRate.failure ell w)) (1/((4^(100*d):Nat):Rat))) ∧
    (NaturalGrowth.radius d (C*d) (potential W p d)+2≤n →
      AtMost (probability p _ (fun s=>¬fillEvent (boxAdj (d:=d) (n:=n)) s)) (1/((4^d:Nat):Rat))) := by
  obtain ⟨i,ipos⟩ := first_positive pMin positive
  let I := realIntervals pMin
  let u := I.index i
  let v := 2^i-u
  have fit := I.fit i
  change u<2^i at fit
  have hu : 0<u := ipos
  have tot : u+v=2^i := Nat.add_sub_of_le (Nat.le_of_lt fit)
  have ⟨low,up⟩ := real_brackets pMin i
  have same : frac u v=Dyadic.lower I i := by unfold frac Dyadic.lower; rw [tot]
  have lo : Le (rat u v (by omega)) pMin := by
    change Le (ofRat (Dyadic.lower I i) _) pMin at low
    unfold rat
    simpa only [same] using low
  obtain ⟨C,D,cp,apply⟩ := starting_wide u v s₀ hu
  refine ⟨C,D,cp,?_⟩
  intro W d n large p lower below loc
  apply apply W d n large p (le_trans lo lower) below
  intro k ell dim cut big enough
  apply loc k ell dim cut big
  intro x xp hX
  let s := k+ell
  let y := Dyadic.upper I i
  have yx : x≤y := below_upper hX up
  have yp := Rat.le_trans xp yx
  have xy := Rat.mul_le_mul_of_nonneg_left yx xp
  have yy := Rat.mul_le_mul_of_nonneg_right yx yp
  have sq : x^2≤y^2 := by grind
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right sq (Rat.natCast_nonneg (a:=s)))
  let z := 2^i
  have zp : 0<(z:Rat) := by exact_mod_cast Nat.two_pow_pos i
  have dy : y*(z:Rat)=((u+1:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt zp)
  have v2 : (u+1)^2*s≤100*k*z^2 := by
    have a := Nat.pow_le_pow_left (by omega : u+1≤2*u) 2
    have b := Nat.mul_le_mul_left 4 enough
    rw [tot] at b
    have id : 4*(25*k*z^2)=100*k*z^2 := by grind
    rw [Nat.mul_pow] at a
    calc _ ≤ (4*u^2)*s := Nat.mul_le_mul_right _ a
         _ = 4*(u^2*s) := by ac_rfl
         _ ≤ 4*(25*k*z^2) := b
         _ = _ := id
  have realpow : (((u+1:Nat):Rat))^2*(s:Rat)≤100*(k:Rat)*(z:Rat)^2 := by exact_mod_cast v2
  apply Rat.le_of_mul_le_mul_right (c:=(z:Rat)^2) _ (by simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using Rat.mul_pos zp zp)
  have id : y^2*(s:Rat)*(z:Rat)^2=((u+1:Nat):Rat)^2*(s:Rat) := by rw [←dy]; grind
  rwa [id]

end Bootstrap.RealGeneralBase
