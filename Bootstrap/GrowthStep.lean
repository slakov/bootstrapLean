import Bootstrap.CandidateCubes
import Bootstrap.GrowthFailure
import Bootstrap.Absorb
import Bootstrap.GrowthHeight

/-! One additional dimension costs a single exponential scale. The candidate
count is chosen from the exact Bernoulli fullness probability of the cube. -/
namespace Bootstrap.GrowthStep
open Faces CandidateCubes BoxSchedule

private theorem pow_linear (w a n : Nat) :
    (w+n*a)*w^n ≤ w*(w+a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul]
    have step : (w+(n*a+a))*w ≤ (w+n*a)*(w+a) := by
      simp only [Nat.add_mul,Nat.mul_add]
      have eq : a*w=w*a := Nat.mul_comm _ _
      omega
    calc
      _ = ((w+(n*a+a))*w)*w^n := by ac_rfl
      _ ≤ ((w+n*a)*(w+a))*w^n := Nat.mul_le_mul_right _ step
      _ = ((w+n*a)*w^n)*(w+a) := by ac_rfl
      _ ≤ (w*(w+a)^n)*(w+a) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

private theorem group_half (A V B : Nat) (hA : A≤V) (big : V≤B*A) (hB : 0<B) :
    2*(V-A)^B ≤ V^B := by
  let w := V-A
  by_cases hz : w=0
  · change 2*w^B ≤ _; rw [hz,Nat.zero_pow hB]; omega
  have pos : 0<w := by omega
  have h := pow_linear w A B
  have eq : w+A=V := Nat.sub_add_cancel hA
  rw [eq] at h
  have step : 2*w ≤ w+B*A := by dsimp [w]; omega
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (2*w)*w^B := by ac_rfl
    _ ≤ (w+B*A)*w^B := Nat.mul_le_mul_right _ step
    _ ≤ _ := h

private theorem quota (A V c : Nat) (hA : 0<A) (le : A≤V) :
    ∃ q, q*A ≤ 2*c*V ∧ q ≤ 2*c*V ∧ 2^c*(V-A)^q ≤ V^q := by
  let B := V/A+1
  have hb : 0<B := Nat.zero_lt_succ _
  have hba : V≤B*A := by
    have rem := Nat.mod_lt V hA
    have hd := Nat.div_add_mod V A
    dsimp [B]; rw [Nat.succ_mul,Nat.mul_comm (V/A) A]; omega
  have cap : B*A ≤ 2*V := by
    have div := Nat.div_mul_le_self V A
    dsimp [B]; rw [Nat.succ_mul]; omega
  have bound : (c*B)*A ≤ 2*c*V := by
    calc _ = c*(B*A) := by ac_rfl
         _ ≤ c*(2*V) := Nat.mul_le_mul_left c cap
         _ = _ := by ac_rfl
  refine ⟨c*B,bound,Nat.le_trans (by simpa using Nat.mul_le_mul_left (c*B) hA) bound,?_⟩
  have power := Nat.pow_le_pow_left (group_half A V B le hba hb) c
  simpa only [Nat.mul_pow, ←Nat.pow_mul, Nat.mul_comm B c] using power

private theorem combine {W Z V A q e E c : Nat} (hV : 0<V) (hE : 0<E)
    (raw : W*(V^q*(V*E)) ≤ Z*((V-A)^q*(V*E)+q*A*e*V^q))
    (none : 2^(c+1)*(V-A)^q ≤ V^q)
    (bad : 2^(c+1)*(q*A*e) ≤ V*E) : W*2^c ≤ Z := by
  let den := V^q*(V*E)
  have pos : 0<den := Nat.mul_pos (Nat.pow_pos hV) (Nat.mul_pos hV hE)
  have bound : ((V-A)^q*(V*E)+q*A*e*V^q)*2^c ≤ den := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ = (2^(c+1)*(V-A)^q)*(V*E)+(2^(c+1)*(q*A*e))*V^q := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.pow_succ]; ac_rfl
      _ ≤ V^q*(V*E)+(V*E)*V^q := Nat.add_le_add (Nat.mul_le_mul_right _ none) (Nat.mul_le_mul_right _ bad)
      _ = _ := by dsimp only [den]; rw [Nat.two_mul,Nat.mul_comm (V*E) (V^q)]
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (W*den)*2^c := by ac_rfl
    _ ≤ (Z*((V-A)^q*(V*E)+q*A*e*V^q))*2^c := Nat.mul_le_mul_right _ raw
    _ = Z*(((V-A)^q*(V*E)+q*A*e*V^q)*2^c) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ bound

private theorem quota_scale {a b k D R L K : Nat} (ha : 0<a) (hD : k+1≤D)
    (hR : 1000*D≤R) (lower : a+b≤K*a) (density : K+1≤R) (poly : R≤2^(R/12))
    (large : 2^(R^(4*D))≤L) :
    let m := R*R
    let v := m^(k+1)
    let A := a^v
    let V := (a+b)^v
    let c := 200*D+1
    let e := 4*R*(k+1)
    ∃ q, q*m≤L ∧ 2^c*(V-A)^q≤V^q ∧ 2^c*(q*A*e)≤V*2^(m/(2*R)) := by
  intro m v A V c e
  have rpos : 0<R := by omega
  have hpow : 0<2 := by decide
  have cv : 2*c≤R := by dsimp [c]; omega
  have kv : 4*(k+1)≤R := by omega
  have vol : R ≤ v := Nat.le_trans (by dsimp [m]; simpa using Nat.mul_le_mul_left R rpos)
    (Nat.le_self_pow (by omega : k+1 ≠ 0) m)
  have poly3 : R^3 ≤ 2^(3*(R/12)) := by
    simpa only [←Nat.pow_mul,Nat.mul_comm (R/12) 3] using Nat.pow_le_pow_left poly 3
  have hA : 0<A := Nat.pow_pos ha
  have le : A≤V := Nat.pow_le_pow_left (by omega : a≤a+b) v
  obtain ⟨q,qty,_,none⟩ := quota A V c hA le
  have density_pow : V ≤ K^v*A := by
    simpa only [V,A,Nat.mul_pow] using Nat.pow_le_pow_left lower v
  have many : q ≤ 2*c*K^v := by
    apply Nat.le_of_mul_le_mul_right _ hA
    exact Nat.le_trans qty (Nat.le_trans (Nat.mul_le_mul_left (2*c) density_pow)
      (Nat.le_of_eq (by ac_rfl)))
  refine ⟨q,?_,none,?_⟩
  · have bloc : 2*c*m ≤ 2^v := by
      calc _ ≤ R*m := Nat.mul_le_mul_right _ cv
           _ = R^3 := by dsimp [m]; simp [Nat.pow_succ,Nat.mul_assoc]
           _ ≤ _ := Nat.le_trans poly3 (Nat.pow_le_pow_right hpow (by omega))
    have vbd : v ≤ R^(2*D) := by
      change (R*R)^(k+1) ≤ _
      rw [←Nat.pow_two, ←Nat.pow_mul]
      exact Nat.pow_le_pow_right rpos (by omega)
    have exponent : v+K*v ≤ R^(4*D) := by
      have dr : K+1 ≤ R^(2*D) := Nat.le_trans density (Nat.le_self_pow (by omega) R)
      calc _ = (K+1)*v := by rw [Nat.succ_mul]; omega
           _ ≤ R^(2*D)*R^(2*D) := Nat.mul_le_mul dr vbd
           _ = _ := by rw [←Nat.pow_add]; congr 1; omega
    have mass : K^v ≤ 2^(K*v) := by
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=K))) v)
        (Nat.le_of_eq (Nat.pow_mul 2 K v).symm)
    calc _ ≤ (2*c*K^v)*m := Nat.mul_le_mul_right _ many
         _ = (2*c*m)*K^v := by ac_rfl
         _ ≤ 2^v*2^(K*v) := Nat.mul_le_mul bloc mass
         _ = 2^(v+K*v) := (Nat.pow_add ..).symm
         _ ≤ _ := Nat.le_trans (Nat.pow_le_pow_right hpow exponent) large
  · have pref : (2*c)*e ≤ R^3 := by
      dsimp only [e]
      calc _ = (2*c)*(4*(k+1))*R := by ac_rfl
           _ ≤ R*R*R := Nat.mul_le_mul_right R (Nat.mul_le_mul cv kv)
           _ = _ := by simp [Nat.pow_succ]
    have enough : 2^c*((2*c)*e) ≤ 2^(m/(2*R)) := by
      calc _ ≤ 2^c*2^(3*(R/12)) := Nat.mul_le_mul_left _ (Nat.le_trans pref poly3)
           _ = 2^(c+3*(R/12)) := (Nat.pow_add ..).symm
           _ ≤ _ := Nat.pow_le_pow_right hpow (by
             dsimp only [m,c]
             rw [Nat.mul_div_mul_right R 2 rpos]; omega)
    calc _ ≤ 2^c*((2*c*V)*e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ qty)
         _ = V*(2^c*((2*c)*e)) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ enough

/-- A translated target of general shape with all sides in `[L,2L]`
inherits the dyadic failure bound from its lower-dimensional faces. -/
theorem rectangle_step_strong {k ell N D R L T a b K : Nat} (lo hi : Site (k+1) N)
    (ha : 0<a) (hD : k+1≤D) (hR : 1000*D≤R) (lower : a+b≤K*a) (density : K+1≤R)
    (poly : R ≤ 2^(R/12)) (large : 2^(R^(4*D))≤L)
    (hl : ∀ i, 0<(lo i).val) (hh : ∀ i, (hi i).val+1<N)
    (width : ∀ i, L≤(hi i).val+1-(lo i).val ∧ (hi i).val+1-(lo i).val≤2*L)
    (big : inputCount (k+1) N ell≤T) (canon : (ell+2)*(2*L+2)^k≤T)
    (base : maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬succeeds (rectangle lo hi) s)*2^(200*D) ≤
      (a+b)^inputCount (k+1) N ell := by
  let m := R*R
  have rpos : 0<R := by omega
  have hm : 0<m := Nat.mul_pos rpos rpos
  have rm : R≤m := by dsimp [m]; simpa using Nat.mul_le_mul_left R rpos
  have ml : m≤L := by
    calc m = R^2 := (Nat.pow_two R).symm
         _ ≤ R^(4*D) := Nat.pow_le_pow_right rpos (by omega)
         _ ≤ _ := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) large
  obtain ⟨q,room,none,bad⟩ := quota_scale ha hD hR lower density poly large
  have hL : 0<L := by omega
  let Q := along_first (q:=q) lo hi hm hl hh
    (fun i => by have := (width i).1; omega)
    (by have := (width 0).1; change q*m≤L at room; omega)
  have bounds (i : Fin q) (j : Fin (k+1)) :
      L ≤ ((Q.plan i).I j).size ∧ ((Q.plan i).I j).size ≤ 2*L := width j
  let growth (i : Fin q) (s : Node (k+1) N ell → Bool) := (Q.plan i).allTests s
  let e := 4*R*(k+1)
  have hab : 0<a+b := by omega
  have bound := CandidateCubes.failure_bound Q a b e (2^(m/(2*R))) hab growth
    (fun i => (Q.plan i).allTests_local)
    (fun i => by
      have t := (Q.plan i).failure_bound a b R L D T hab rpos rm (by omega)
        (bounds i) (by omega) (by omega) big canon base
      change _*2^(m/(2*R)) ≤ (a+b)^inputCount (k+1) N ell*e
      refine Nat.le_trans t (Nat.le_of_eq ?_)
      dsimp only [e]; rw [show (4 : Nat) = 2*2 by decide]; ac_rfl)
    (fun i s full pass => (Q.target i) ▸ (Q.plan i).grows s full (2*L)
      (fun j => (bounds i j).2) (by omega) pass)
  exact combine (Nat.pow_pos hab) (Nat.two_pow_pos _) bound none bad

theorem rectangle_step_uniform {k ell N D R L T a b K : Nat} (lo hi : Site (k+1) N)
    (ha : 0<a) (hD : k+1≤D) (hR : 1000*D≤R) (lower : a+b≤K*a) (density : K+1≤R)
    (poly : R ≤ 2^(R/12)) (large : 2^(R^(4*D))≤L)
    (hl : ∀ i, 0<(lo i).val) (hh : ∀ i, (hi i).val+1<N)
    (width : ∀ i, L≤(hi i).val+1-(lo i).val ∧ (hi i).val+1-(lo i).val≤2*L)
    (big : inputCount (k+1) N ell≤T) (canon : (ell+2)*(2*L+2)^k≤T)
    (base : maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬succeeds (rectangle lo hi) s)*2^(100*D) ≤
      (a+b)^inputCount (k+1) N ell := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 100*D≤200*D)))
    (rectangle_step_strong lo hi ha hD hR lower density poly large hl hh width big canon base)

/-- The fixed-rational specialization of the translated rectangle estimate. -/
theorem rectangle_step {k ell N D R L T a b : Nat} (lo hi : Site (k+1) N)
    (ha : 0<a) (hD : k+1≤D) (hR : 1000*D≤R) (density : a+b+1≤R)
    (poly : R ≤ 2^(R/12)) (large : 2^(R^(4*D))≤L)
    (hl : ∀ i, 0<(lo i).val) (hh : ∀ i, (hi i).val+1<N)
    (width : ∀ i, L≤(hi i).val+1-(lo i).val ∧ (hi i).val+1-(lo i).val≤2*L)
    (big : inputCount (k+1) N ell≤T) (canon : (ell+2)*(2*L+2)^k≤T)
    (base : maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T) :
    modelWeight a b (fun s : Node (k+1) N ell → Bool => ¬succeeds (rectangle lo hi) s)*2^(100*D) ≤
      (a+b)^inputCount (k+1) N ell :=
  rectangle_step_uniform lo hi ha hD hR (by simpa using Nat.mul_le_mul_left (a+b) ha)
    density poly large hl hh width big canon base

/-- The recursive step in Proposition 3.3 for the actual maximum over
padded rectangles. Every rational seed density with positive numerator
has a fixed starting cutoff. The result holds at every larger target side. -/
theorem dimension_step_strong (K : Nat) :
    ∃ R₀, ∀ a b k ell D R L T : Nat, 0<a → a+b≤K*a → R₀≤R → 1000*D≤R → k+1≤D →
      2^(R^(4*D))≤L → (ell+1)*(2*L+2)^(k+1)≤T →
      maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T →
      maxFailure a b (k+1) ell L T*2^(200*D)≤(a+b)^T := by
  obtain ⟨R₀,decay⟩ := Absorb.linear_le_two_pow 1 12 (by decide)
  refine ⟨max R₀ (K+1),?_⟩
  intro a b k ell D R L T ha lower cut hR hD large norm base
  have density := Nat.le_trans (Nat.le_max_right _ _) cut
  have poly : R≤2^(R/12) := by
    have := decay R (Nat.le_trans (Nat.le_max_left _ _) cut)
    omega
  have hL : 0<L := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have canon : (ell+2)*(2*L+2)^k ≤ T := by
    have le : ell+2 ≤ (ell+1)*(2*L+2) := Nat.le_trans (by omega : _ ≤ (ell+1)*2)
      (Nat.mul_le_mul_left _ (by omega))
    apply Nat.le_trans (Nat.mul_le_mul_right _ le)
    rw [Nat.pow_succ] at norm
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) norm
  apply maxFailure_mul_le
  intro w
  let n := paddedLength w
  have hmin : L+2≤n := by dsimp [n,paddedLength]; split <;> omega
  have padding (i : Fin (k+1)) : L+(w i).val+1 < n := by
    dsimp [n,paddedLength]; split
    · rename_i all; have hz := all i; omega
    · have hi := (w i).isLt; omega
  let lo : Site (k+1) n := fun _ => ⟨1,by omega⟩
  let hi : Site (k+1) n := fun i => ⟨L+(w i).val,by have := padding i; omega⟩
  have eq : rectangle lo hi = activeWidths w := rfl
  have fits := Nat.le_trans (normalizer_fits w ell) norm
  have law := rectangle_step_strong lo hi ha hD hR lower density poly large (fun _ => Nat.zero_lt_succ _) padding
    (fun i => by dsimp [lo,hi]; have := (w i).isLt; omega) fits canon base
  rw [eq] at law
  let W := rectWeight a b ell n w
  change W*(a+b)^(T-inputCount (k+1) n ell)*2^(200*D)≤(a+b)^T
  calc
    _ = (W*2^(200*D))*(a+b)^(T-inputCount (k+1) n ell) := by ac_rfl
    _ ≤ (a+b)^inputCount (k+1) n ell*(a+b)^(T-inputCount (k+1) n ell) := Nat.mul_le_mul_right _ law
    _ = _ := by rw [←Nat.pow_add,Nat.add_sub_of_le fits]

theorem dimension_step_uniform (K : Nat) :
    ∃ R₀, ∀ a b k ell D R L T : Nat, 0<a → a+b≤K*a → R₀≤R → 1000*D≤R → k+1≤D →
      2^(R^(4*D))≤L → (ell+1)*(2*L+2)^(k+1)≤T →
      maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T →
      maxFailure a b (k+1) ell L T*2^(100*D)≤(a+b)^T := by
  obtain ⟨R₀,all⟩ := dimension_step_strong K
  refine ⟨R₀,?_⟩
  intro a b k ell D R L T ha den cut large dim fit norm first
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : 100*D≤200*D)))
    (all a b k ell D R L T ha den cut large dim fit norm first)

theorem dimension_step (a b : Nat) (ha : 0<a) :
    ∃ R₀, ∀ k ell D R L T : Nat, R₀≤R → 1000*D≤R → k+1≤D →
      2^(R^(4*D))≤L → (ell+1)*(2*L+2)^(k+1)≤T →
      maxFailure a b k (ell+1) R T*2^(100*D)≤(a+b)^T →
      maxFailure a b (k+1) ell L T*2^(100*D)≤(a+b)^T := by
  obtain ⟨R₀,all⟩ := dimension_step_uniform (a+b)
  exact ⟨R₀,fun k ell D R L T => all a b k ell D R L T ha
    (by simpa using Nat.mul_le_mul_left (a+b) ha)⟩

theorem radius_step_le {D S : Nat} (hD : 0<D) (i : Nat) :
    GrowthHeight.radius D S i ≤ GrowthHeight.radius D S (i+1) := by
  let x := GrowthHeight.radius D S i
  change x ≤ 2^(x^(4*D))
  exact Nat.le_trans (Nat.le_self_pow (by omega) x) (Nat.le_of_lt Nat.lt_two_pow_self)

theorem radius_start_le {D S : Nat} (hD : 0<D) (i : Nat) : S ≤ GrowthHeight.radius D S i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (radius_step_le hD i)

/-- Failure bound at the radius obtained by stepping through the specified
base pairs. Only pairs having the same total number of physical and private
directions as the target are used. The normalizing exponent may be chosen
separately for every target rectangle. -/
theorem from_base_uniform (K : Nat) :
    ∃ S₀, ∀ (a b D S s : Nat) (base : Nat → Nat → Prop) [DecidableRel base],
      0<a → a+b≤K*a → S₀≤S → 1000*D≤S → 0<D → s≤D → (∀ ell, base 0 ell) →
      (∀ k ell T, k+ell=s → base k ell → (ell+1)*(2*S+2)^k≤T →
        maxFailure a b k ell S T*2^(100*D)≤(a+b)^T) →
      ∀ k ell T, k+ell=s →
        let R := GrowthHeight.radius D S (Growth.stepsToBase base k ell)
        (ell+1)*(2*R+2)^k≤T → maxFailure a b k ell R T*2^(100*D)≤(a+b)^T := by
  obtain ⟨S₀,grow⟩ := dimension_step_uniform K
  refine ⟨S₀,?_⟩
  intro a b D S s base inst ha lower small large hD hsum base0 initial k
  induction k with
  | zero =>
    intro ell T hel
    exact initial 0 ell T hel (base0 ell)
  | succ k ih =>
    intro ell T hel
    by_cases h : base (k+1) ell
    · simpa only [Growth.stepsToBase,if_pos h,GrowthHeight.radius] using initial (k+1) ell T hel h
    · simp only [Growth.stepsToBase,if_neg h]
      let i := Growth.stepsToBase base k (ell+1)
      let R := GrowthHeight.radius D S i
      let L := GrowthHeight.radius D S (i+1)
      intro norm
      change (ell+1)*(2*L+2)^(k+1)≤T at norm
      have growR : S≤R := radius_start_le hD i
      have RL : R≤L := radius_step_le hD i
      have coun : (ell+1+1)*(2*R+2)^k ≤ T := by
        have dim : ell+1+1 ≤ (ell+1)*(2*L+2) :=
          Nat.le_trans (by omega : _ ≤ (ell+1)*2) (Nat.mul_le_mul_left _ (by omega))
        have low := Nat.mul_le_mul dim (Nat.pow_le_pow_left (by omega : 2*R+2≤2*L+2) k)
        apply Nat.le_trans low
        rw [Nat.pow_succ] at norm
        exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) norm
      exact grow a b k ell D R L T ha lower (Nat.le_trans small growR) (Nat.le_trans large growR)
        (by omega) (Nat.le_refl _) norm (ih (ell+1) T (by omega) coun)

theorem from_base (a b : Nat) (ha : 0<a) :
    ∃ S₀, ∀ (D S s : Nat) (base : Nat → Nat → Prop) [DecidableRel base],
      S₀≤S → 1000*D≤S → 0<D → s≤D → (∀ ell, base 0 ell) →
      (∀ k ell T, k+ell=s → base k ell → (ell+1)*(2*S+2)^k≤T →
        maxFailure a b k ell S T*2^(100*D)≤(a+b)^T) →
      ∀ k ell T, k+ell=s →
        let R := GrowthHeight.radius D S (Growth.stepsToBase base k ell)
        (ell+1)*(2*R+2)^k≤T → maxFailure a b k ell R T*2^(100*D)≤(a+b)^T := by
  obtain ⟨S₀,all⟩ := from_base_uniform (a+b)
  exact ⟨S₀,fun D S s base inst => all a b D S s base ha (by simpa using Nat.mul_le_mul_left (a+b) ha)⟩

/-- The combined base-radius and large-side conclusions of Proposition 3.3,
with the `2^(-5D*side/radius)` tail represented by integer weights. -/
theorem from_base_and_tail_uniform (K : Nat) :
    ∃ S₀, ∀ (a b D S s : Nat) (base : Nat → Nat → Prop) [DecidableRel base],
      0<a → a+b≤K*a → S₀≤S → 1000*D≤S → 0<D → s≤D → (∀ ell, base 0 ell) →
      (∀ k ell T, k+ell=s → base k ell → (ell+1)*(2*S+2)^k≤T →
        maxFailure a b k ell S T*2^(100*D)≤(a+b)^T) →
      ∀ k ell n T, k+ell=s →
        let R := GrowthHeight.radius D S (Growth.stepsToBase base k ell)
        R≤n → (ell+1)*(2*n+2)^k≤T →
          maxFailure a b k ell R T*2^(100*D)≤(a+b)^T ∧
          maxFailure a b k ell n T*2^(5*D*(n/R+1))≤(a+b)^T := by
  obtain ⟨S₀,ind⟩ := from_base_uniform K
  refine ⟨S₀,?_⟩
  intro a b D S s base inst ha lower small large dim hsum base0 initial k ell n T hel R hn norm
  have hR : 0<R := Nat.lt_of_lt_of_le (by omega : 0<S)
    (radius_start_le (S:=S) dim (Growth.stepsToBase base k ell))
  have mono := Nat.mul_le_mul_left (ell+1) (Nat.pow_le_pow_left (by omega : 2*R+2≤2*n+2) k)
  have h := ind a b D S s base ha lower small large dim hsum base0 initial k ell T hel (Nat.le_trans mono norm)
  exact ⟨h,BlockGrowth.maxFailure_block_tail a b k ell R n D T (by omega) hR hn (by omega) norm h⟩

theorem from_base_and_tail (a b : Nat) (ha : 0<a) :
    ∃ S₀, ∀ (D S s : Nat) (base : Nat → Nat → Prop) [DecidableRel base],
      S₀≤S → 1000*D≤S → 0<D → s≤D → (∀ ell, base 0 ell) →
      (∀ k ell T, k+ell=s → base k ell → (ell+1)*(2*S+2)^k≤T →
        maxFailure a b k ell S T*2^(100*D)≤(a+b)^T) →
      ∀ k ell n T, k+ell=s →
        let R := GrowthHeight.radius D S (Growth.stepsToBase base k ell)
        R≤n → (ell+1)*(2*n+2)^k≤T →
          maxFailure a b k ell R T*2^(100*D)≤(a+b)^T ∧
          maxFailure a b k ell n T*2^(5*D*(n/R+1))≤(a+b)^T := by
  obtain ⟨S₀,all⟩ := from_base_and_tail_uniform (a+b)
  exact ⟨S₀,fun D S s base inst => all a b D S s base ha (by simpa using Nat.mul_le_mul_left (a+b) ha)⟩

end Bootstrap.GrowthStep
