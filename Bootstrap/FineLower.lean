import Bootstrap.Growth
import Bootstrap.ModerateTail
import Bootstrap.OutwardProbability
import Bootstrap.SubcriticalDensity

/-! The five-generation lower test of Proposition 4.3. The only
probabilistic input is an explicit finite binomial tail. -/
namespace Bootstrap.FineLower
set_option exponentiation.threshold 1000
open Bernoulli Witness Backward OutwardProbability Multiscale Cover.Periodic

/-- Integer version of the leaf condition at the shifted threshold. -/
def LeafTest (a b d H s : Nat) : Prop :=
  d*(b*binomialTailWeight a b (2*d-H) (d-5*(10+64*s)-10-H)) ≤
    s*(a+b)^(2*d-H+1)

theorem degree_le_sites (d n : Nat) (hn : 3≤n) : 2*d+1 ≤ n^d := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left hn _)
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

private theorem leaf_mass {a b d n H s h g : Nat} (hn : 3≤n) (hd : 0<d) (Hle : H≤d)
    (test : d*(b*binomialTailWeight a b (2*d-H) (d-h*g-2*h-H)) ≤ s*(a+b)^(2*d-H+1)) (F : Site d n → Prop)
    (hf : ∀ y, ¬ F y → countOn F (neighbours y)≤H) (root x : Site d n) :
    d*outwardWeight a b h g 0 F root x ≤ s*(a+b)^(n^d) := by
  have eq : (2*d-H+1)+(n^d-(2*d-H+1))=n^d := by have := degree_le_sites d n hn; omega
  have bound := outward_leaf_bound hn a b h g H (by omega) F hf root x
  have h := Nat.mul_le_mul_right ((a+b)^(n^d-(2*d-H+1))) test
  rw [Nat.mul_assoc s,←Nat.pow_add,eq] at h
  exact Nat.le_trans (Nat.mul_le_mul_left d bound) (by
    rw [←Nat.mul_assoc d]; exact h)

theorem gain {W T u r B f d z : Nat} (ht : 0<T) (hu : 0<u) (hr : 0<r)
    (raw : W^r*(u*T)^u ≤ T^r*(16*((2*d)*B))^u)
    (cheap : (16*((2*d)*B))*2^f ≤ u*T) (budget : z*r ≤ f*u) :
    W*2^z ≤ T := by
  apply (Nat.pow_le_pow_iff_left (by omega : r≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.mul_pos hu ht) (n:=u))
  calc
    _ = (W^r*(u*T)^u)*2^(z*r) := by rw [Nat.mul_pow,←Nat.pow_mul]; ac_rfl
    _ ≤ (T^r*(16*((2*d)*B))^u)*2^(f*u) := Nat.mul_le_mul raw (Nat.pow_le_pow_right (by decide) budget)
    _ = T^r*((16*((2*d)*B))*2^f)^u := by rw [Nat.mul_pow (16*((2*d)*B)) (2^f),Nat.pow_mul]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cheap u)

/-- For a fixed witness depth, each generation multiplies the rarity exponent
by `s`. The two width budgets pay for the first amplification and for the
maximum read multiplicity in subsequent generations. -/
theorem marked_generations {a b d n H s h u : Nat} (hn : 3≤n) (hd : 0<d) (hH : H≤d)
    (hab : 0<a+b) (hs : 2≤s) (baseRoom : 64*s≤u) (readRoom : 6*(h+1)*s≤u)
    (room : 32*d≤u*2^(s/2))
    (test : d*(b*binomialTailWeight a b (2*d-H) (d-h*(2*h+u)-2*h-H)) ≤ s*(a+b)^(2*d-H+1)) (F : Site d n → Prop)
    (hf : ∀ y, ¬ F y → countOn F (neighbours y)≤H) :
    ∀ i, i≤h → ∀ x : Site d n,
      let w := weight a b _ (fun bits => marks neighbours (fun y=>seedSet bits y ∨ F y) d h (2*h+u) i x)
      let T := (a+b)^(n^d)
      if i=0 then d*w≤s*T else w*2^(s^i)≤T := by
  let g := 2*h+u
  let T := (a+b)^(n^d)
  have ueq : g-2*h=u := by dsimp [g]; omega
  have hT : 0<T := Nat.pow_pos hab
  have hu : 0<u := by omega
  have hg : 2*h<g := by dsimp [g]; omega
  have all (i : Nat) (hi : i≤h) (root x : Site d n) :
      if i=0 then d*outwardWeight a b h g i F root x≤s*T
      else outwardWeight a b h g i F root x*2^(s^i)≤T := by
    induction i generalizing x with
    | zero => exact leaf_mass (h:=h) (g:=g) hn hd hH test F hf root x
    | succ i ih =>
      simp only [Nat.succ_ne_zero,if_false]
      by_cases e : i=0
      · subst i
        let B := s*T/d
        have bound := outward_step_bound hn a b h g 0 B hab hg F root x (by
          intro y _ _
          exact (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm d] using ih (by omega) y))
        rw [ueq] at bound
        apply gain hT hu (by decide) bound (f:=1)
        · have cap : d*B ≤ s*T := by simpa only [Nat.mul_comm d,B] using Nat.div_mul_le_self (s*T) d
          calc _ = 64*(d*B) := by rw [show (64:Nat)=16*(2*2) by decide]; simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
               _ ≤ 64*(s*T) := Nat.mul_le_mul_left _ cap
               _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right T baseRoom
        · simp; omega
      · let z := s^i
        let B := T/2^z
        have bound := outward_step_bound hn a b h g i B hab hg F root x (by
          intro y _ _
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos z)).mpr (by simpa only [if_neg e] using ih (by omega) y))
        rw [ueq] at bound
        have sz : s≤z := Nat.le_self_pow e s
        apply gain hT hu (by omega) bound (f:=z/2)
        · have coef : 32*d≤u*2^(z/2) := Nat.le_trans room
            (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) (by omega)))
          have base : B*2^z ≤ T := Nat.div_mul_le_self T _
          calc _ = (32*d)*(B*2^(z/2)) := by rw [show (32:Nat)=16*2 by decide]; ac_rfl
               _ ≤ (u*2^(z/2))*(B*2^(z/2)) := Nat.mul_le_mul_right _ coef
               _ = u*(B*2^(z/2+z/2)) := by rw [Nat.pow_add]; ac_rfl
               _ ≤ u*T := Nat.mul_le_mul_left _ (Nat.le_trans
                 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : z/2+z/2 ≤z))) base)
        · have read : 2*(i+2) ≤ 2*(h+1) := by omega
          have zhalf : z ≤ 3*(z/2) := by omega
          calc _ = (z*(2*(i+2)))*s := by dsimp only [z]; rw [Nat.pow_succ]; ac_rfl
               _ ≤ (3*(z/2)*(2*(h+1)))*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul zhalf read)
               _ = (6*(h+1)*s)*(z/2) := by rw [show (6:Nat)=3*2 by decide]; ac_rfl
               _ ≤ u*(z/2) := Nat.mul_le_mul_right _ readRoom
               _ = (z/2)*u := Nat.mul_comm ..
  intro i hi x
  have bound := all i hi x x
  have mono : weight a b _ (fun bits => marks neighbours (fun y=>seedSet bits y ∨ F y) d h g i x)
      ≤ outwardWeight a b h g i F x x := weight_mono (fun _ hm=>torus_outward hn x _ i hi hm)
  by_cases hit : i=0 <;> simp only [hit,if_true,if_false] at bound ⊢
  · exact Nat.le_trans (Nat.mul_le_mul_left d (hit ▸ mono)) bound
  · exact Nat.le_trans (Nat.mul_le_mul_right _ mono) bound

theorem five_generations {a b d n H s : Nat} (hn : 3≤n) (hd : 0<d) (hH : H≤d)
    (hab : 0<a+b) (hs : 2≤s) (room : 32*d≤(64*s)*2^(s/2))
    (test : LeafTest a b d H s) (F : Site d n → Prop)
    (hf : ∀ y, ¬ F y → countOn F (neighbours y)≤H) :
    ∀ i, i≤5 → ∀ x : Site d n,
      let w := weight a b _ (fun bits => marks neighbours (fun y=>seedSet bits y ∨ F y) d 5 (10+64*s) i x)
      let T := (a+b)^(n^d)
      if i=0 then d*w≤s*T else w*2^(s^i)≤T := by
  exact marked_generations (h:=5) (u:=64*s) hn hd hH hab hs (Nat.le_refl _) (by omega) room test F hf

/-- Union bound over the first h generations of the empty-background barrier. -/
theorem barrier_mass {a b d n H s h u : Nat} (hn : 3≤n) (hd : 0<d) (hH : H≤d)
    (hab : 0<a+b) (hs : 2≤s) (baseRoom : 64*s≤u) (readRoom : 6*(h+1)*s≤u)
    (room : 32*d≤64*s*2^(s/2))
    (test : d*(b*binomialTailWeight a b (2*d-H) (d-h*(2*h+u)-2*h-H)) ≤ s*(a+b)^(2*d-H+1)) (x : Site d n) :
    weight a b _ (fun bits => barrier neighbours (seedSet bits) d h (2*h+u) h x ∧ ¬seedSet bits x)*d ≤
      h*s*(a+b)^(n^d) := by
  let E (i : Nat) (bits : Inputs d n) := marks neighbours (seedSet bits) d h (2*h+u) i x
  let T := (a+b)^(n^d)
  let upper := s*T/d
  have coeff : d ≤ s*2^s := by
    have budget : 2^(s/2+1) ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans _ (Nat.mul_le_mul_left s budget)
    rw [Nat.pow_succ,←Nat.mul_assoc]; rw [show (64*s)*2^(s/2)=32*((s*2^(s/2))*2) by
      rw [show (64:Nat)=32*2 by decide]; ac_rfl] at room
    omega
  have bounds (i : Nat) (hi : i<h) : weight a b _ (E i) ≤ upper := by
    have no (z : Site d n) : (∀ _ : ¬False, countOn (fun _ : Site d n => False) (neighbours z)≤H) := by
      have zero (xs : List (Site d n)) : countOn (fun _ => False) xs=0 := by
        induction xs with | nil => rfl | cons y ys ih => simp [countOn,ih]
      simp [zero]
    have hh := marked_generations hn hd hH hab hs baseRoom readRoom (Nat.le_trans room (Nat.mul_le_mul_right _ baseRoom)) test (fun _ => False) no i (by omega) x
    simp only [or_false] at hh
    apply (Nat.le_div_iff_mul_le hd).mpr
    by_cases h : i=0
    · simpa only [if_pos h,Nat.mul_comm d,E,T] using hh
    · have bb : weight a b _ (E i)*2^(s^i)≤T := by simpa only [if_neg h] using hh
      have c : d ≤ s*2^(s^i) := Nat.le_trans coeff
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow h s)))
      calc _ ≤ weight a b _ (E i)*(s*2^(s^i)) := Nat.mul_le_mul_left _ c
           _ = s*(weight a b _ (E i)*2^(s^i)) := by ac_rfl
           _ ≤ _ := Nat.mul_le_mul_left _ bb
  have inc : weight a b _ (fun bits => barrier neighbours (seedSet bits) d h (2*h+u) h x ∧ ¬seedSet bits x) ≤
      weight a b _ (fun u => ∃ i, i<h ∧ E i u) :=
    weight_mono (fun _ h => (barrier_iff.mp h.1).resolve_left h.2)
  calc
    _ ≤ (h*upper)*d := Nat.mul_le_mul_right _ (Nat.le_trans inc (Growth.weight_some_lt _ _ _ E h upper bounds))
    _ = h*(upper*d) := by ac_rfl
    _ ≤ h*(s*T) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by dsimp only [T]; ac_rfl

private theorem late_bound {a b d n H s : Nat} (hn : 3≤n) (hd : 0<d) (hH : H≤d)
    (hab : 0<a+b) (hs : 2≤s) (room : 32*d≤(64*s)*2^(s/2))
    (test : LeafTest a b d H s) (x : Site d n) :
    weight a b _ (fun u => barrier neighbours (seedSet u) d 5 (10+64*s) 5 x ∧ ¬seedSet u x)*d ≤
      5*s*(a+b)^(n^d) := by
  exact barrier_mass (h:=5) (u:=64*s) hn hd hH hab hs (Nat.le_refl _) (by omega) room test x

private theorem fine_trace {d J K : Nat} (hd : 0<d) (hJ : J≤d) (hK : 730*(d*d)≤K) :
    ((2^(3^6))^d+1)^J ≤ 2^K := by
  have one : (2^(3^6))^d+1 ≤ 2^((3^6)*d+1) := by
    rw [←Nat.pow_mul,Nat.pow_succ 2 ((3^6)*d)]; have := Nat.two_pow_pos ((3^6)*d); omega
  have ex : ((3^6)*d+1)*J≤K := by
    have small : (3^6)*d+1 ≤ 730*d := by change 729*d+1≤730*d; omega
    exact Nat.le_trans (Nat.mul_le_mul small hJ) (by rwa [Nat.mul_assoc])
  exact Nat.le_trans (Nat.pow_le_pow_left one J) (by rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) ex)

/-- The scale schedule and the uniform initial profile bound for the five-generation test. -/
theorem prepared_schedule {A d n H a b s : Nat} (hd : 16≤d) (hn : 3≤n) (hH : H≤d)
    (side : n≤iterTower H (d^A)) (hab : 0<a+b) (hs : 2≤s)
    (room : 32*d≤64*s*2^(s/2)) (quad : 64*(64+A)*(d*d)≤s^5/2)
    (test : LeafTest a b d H s) :
    let K:=s^5/2
    ∃ J, J≤H ∧ ∃ sch : ScaleSchedule d n 6 J, sch.K 0=K ∧
      ((2^(3^6))^d+1)^J≤2^(sch.K 0) ∧
      ∀ x (p : Profile d n J), ProfileProper p →
        weight a b _ (fun u=>marks neighbours (fun z=>seedSet u z ∨ ProfileInside p z) d 5
          (10+64*s) 5 x)*2^(2*sch.K 0)≤(a+b)^(sites n d).length := by
  intro K
  obtain ⟨ready,stops⟩ := ScaleGrowth.controlled_of_quadratic A 6 d K hd (by omega) quad
  obtain ⟨J,hJ,_,active,last⟩ := stops H n side
  let sch : ScaleSchedule d n 6 J := {
    K := ScaleGrowth.rarity d K
    R := ScaleGrowth.radius d K 6
    firstRadius := rfl
    base_le := fun i _ => (ready i).initial_le
    large := fun i _ => (ready i).rarity_large
    active := active
    width := fun i _ => by have := (ready i).side_large; omega
    time := fun i _ => (ready i).side_large
    next_pos := fun i _ => (ready i).next_positive
    next_sq := fun i _ => (ready i).next_square
    next_time := fun i _ => (ready i).window_le
    next_radius := fun i _ => (ready i).radius_le
    radius_eq := fun _ _ => rfl
    terminal := by
      have he := (ready J).initial_le
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega :
        K/2 ≤ ScaleGrowth.rarity d K J/2))) last
  }
  have trace := fine_trace (d:=d) (J:=J) (K:=K) (by omega) (by omega)
    (Nat.le_trans (Nat.mul_le_mul_right (d*d) (by omega : 730≤64*(64+A))) quad)
  have profile (x : Site d n) (p : Profile d n J) (proper : ProfileProper p) := five_generations hn
    (by omega) hH hab hs room test (ProfileInside p)
    (fun z hz => Nat.le_trans (profile_support hn p proper z hz) hJ) 5 (by decide) x
  refine ⟨J,hJ,sch,rfl,trace,?_⟩
  intro x p hp
  have h := profile x p hp
  simp only [if_neg (by decide : ¬(5:Nat)=0)] at h
  rw [show (a+b)^(sites n d).length=(a+b)^(n^d) by rw [sites_length]]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by dsimp only [sch,ScaleGrowth.rarity,K]; omega))) h

/-- The actual global and site-wise conclusions for the five-generation
test, on both graphs. All inequalities are finite. Here `s` is the shift
scale, and `K=⌊s⁵/2⌋` is the initial rarity exponent. -/
theorem finite_lower (A : Nat) :
    ∃ B, ∀ d n H a b s : Nat, 16≤d → 3≤n → H≤d → n≤iterTower H (d^A) →
      0<a+b → a≤b → 2≤s → 20*s≤d → 32*d≤64*s*2^(s/2) →
      let K := s^5/2
      B≤K → 64*(64+A)*(d*d)≤K → K*(2*d+1)^10≤n^d →
      LeafTest a b d H s →
      let T := (a+b)^(sites n d).length
      (2^(K/16)*fillWeight (torusAdj (d:=d) (n:=n)) a b≤T ∧
        2^(K/16)*fillWeight (boxAdj (d:=d) (n:=n)) a b≤T) ∧
      ∀ x : Site d n, weight a b _ (newlyInfected torusAdj x)*d≤6*s*T ∧
        weight a b _ (newlyInfected boxAdj x)*d≤6*s*T := by
  obtain ⟨B,absorb⟩ := SubcriticalDensity.absorb_global
  refine ⟨B,?_⟩
  intro d n H a b s hd hn hH side hab half hs tol room K big quad space test
  let T := (a+b)^(sites n d).length
  let g := 10+64*s
  have hT : 0<T := Nat.pow_pos hab
  obtain ⟨J,hJ,sch,base,trace,profile⟩:=prepared_schedule hd hn hH side hab hs room quad test
  have late (x : Site d n) := late_bound hn (by omega) hH hab hs room test x
  have got := nonpercolation_from_local_test (g:=g) (h:=5) sch hd hn (by decide) hT trace profile (by
    intro x
    apply barrier_three_quarters _ _ _ half
    have lt := late x
    rw [←sites_length n d] at lt
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d)
    calc
      _ = (weight a b _ (fun u => barrier neighbours (seedSet u) d 5 g 5 x ∧ ¬seedSet u x)*d)*4 := by ac_rfl
      _ ≤ (5*s*T)*4 := Nat.mul_le_mul_right _ lt
      _ = T*(20*s) := by rw [show (20 : Nat)=5*4 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left T tol) K space
  dsimp only at got
  rw [base] at got
  have dk : 8*d ≤ K := Nat.le_trans (by
    have h := Nat.mul_le_mul_left d (show 1≤d by omega); rw [Nat.mul_one] at h
    exact Nat.le_trans (Nat.mul_le_mul_left 8 h) (Nat.mul_le_mul_right _ (by omega : 8≤64*(64+A)))) quad
  have gf := absorb K J (fillWeight (torusAdj (d:=d) (n:=n)) a b) T big (by omega) got.1
  refine ⟨⟨gf,Nat.le_trans (Nat.mul_le_mul_left _ (box_weight_le_torus d n a b)) gf⟩,?_⟩
  intro x
  let E := T/2^(K/2)
  have error : (E+J*E)*d ≤ T := by
    have pow : (1+J)*d ≤ 2^(K/2) := by
      have p : d+1 ≤ 2^d := Nat.lt_two_pow_self
      have le : 1+J≤2^d := by omega
      calc _ ≤ 2^d*2^d := Nat.mul_le_mul le (by omega)
           _ = 2^(d+d) := (Nat.pow_add ..).symm
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    calc _ = E*((1+J)*d) := by simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add]; ac_rfl
         _ ≤ E*2^(K/2) := Nat.mul_le_mul_left _ pow
         _ ≤ T := Nat.div_mul_le_self _ _
  have site : weight a b _ (newlyInfected torusAdj x)*d≤6*s*T := by
    let W := weight a b _ (fun u => barrier neighbours (seedSet u) d 5 g 5 x ∧ ¬seedSet u x)
    have st : weight a b _ (newlyInfected torusAdj x) ≤ W+(E+J*E) := by
      simpa only [Nat.add_assoc] using got.2 x
    have l : W*d≤5*s*T := by simpa only [W,T,g,sites_length] using late x
    calc _ ≤ (W+(E+J*E))*d := Nat.mul_le_mul_right d st
         _ = W*d+(E+J*E)*d := Nat.add_mul ..
         _ ≤ 5*s*T+T := Nat.add_le_add l error
         _ ≤ _ := by have := Nat.mul_le_mul_right T (by omega : 5*s+1≤6*s); rwa [Nat.succ_mul] at this
  exact ⟨site,Nat.le_trans (Nat.mul_le_mul_right d
    (weight_mono (a:=a) (b:=b) (fun _ h => ⟨box_to_torus (fun _ h => h) _ h.1,h.2⟩))) site⟩

/-- A dyadic integer of order `sqrt(d/log d)`. -/
def shiftScale (d : Nat) : Nat := 2^((d.log2-(d.log2+1).log2)/2)

/-- At the dyadic square-root scale every geometric and numerical condition
in the cover follows for large dimension. The last pair of inequalities
gives the scale comparison including absolute constants. -/
theorem shift_budgets (C : Nat) :
    ∃ D, ∀ d, D≤d →
      let s := shiftScale d
      let K := s^5/2
      16≤d ∧ 2≤s ∧ 20*s≤d ∧ 32*d≤64*s*2^(s/2) ∧
      C*(d*d)≤K ∧ K*(2*d+1)^10≤3^d ∧
      s*s*(d.log2+1)≤2*d ∧ d≤4*(s*s*(d.log2+1)) := by
  obtain ⟨J,lin⟩ := Absorb.linear_le_two_pow 1 12 (by decide)
  obtain ⟨D,pack⟩ := ScaleGrowth.eventual_packing_budget 5
  refine ⟨max D (2^(J+12*C+100)),?_⟩
  intro d hd s K
  let j := d.log2
  let l := (j+1).log2
  let r := (j-l)/2
  have dn : d ≠ 0 := by have := Nat.two_pow_pos (J+12*C+100); omega
  have jlarge : J+12*C+100 ≤ j := (Nat.le_log2 dn).2 (Nat.le_trans (Nat.le_max_right _ _) hd)
  have lo : 2^j≤d := Nat.log2_self_le dn
  have up : d≤2^(j+1) := Nat.le_of_lt Nat.lt_log2_self
  have jlin : j+1≤2^(j/12) := by simpa using lin j (by omega)
  have lsmall : l ≤ j/12 := by
    have hlog := Nat.log2_self_le (by omega : j+1≠0)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_trans hlog jlin)
  have st : s=2^r := rfl
  have e : 2^j ≤ 2^r*2^r*2^l*2 := by
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
  have s_big : j*2≤s := by
    calc _ ≤ 2^(j/12)*2 := Nat.mul_le_mul_right _ (by omega)
         _ = 2^(j/12+1) := (Nat.pow_succ ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change j/12+1 ≤ (j-l)/2; omega)
  have ds : 20*s≤d := by
    calc _ ≤ 32*s := Nat.mul_le_mul_right s (by decide)
         _ = 2^(5+r) := by rw [Nat.pow_add,st]
         _ ≤ _ := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)) lo
  have sr : 32*d≤64*s*2^(s/2) := by
    have side : d≤2^(s/2+1) := Nat.le_trans up (Nat.pow_le_pow_right (by decide) (by omega))
    calc _ ≤ 32*2^(s/2+1) := Nat.mul_le_mul_left _ side
         _ = 64*2^(s/2) := by rw [Nat.pow_succ,show (64:Nat)=32*2 by decide]; ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_left 64 (Nat.two_pow_pos r))
  have rare : C*(d*d)≤K := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
    change C*(d*d)*2 ≤ s^5
    calc _ ≤ 2^C*(2^(j+1)*2^(j+1))*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.mul_le_mul up up))
         _ = 2^(C+((j+1)+(j+1))+1) := by rw [Nat.pow_succ 2 (C+((j+1)+(j+1))), Nat.pow_add 2 C, Nat.pow_add 2 (j+1)]
         _ ≤ _ := by rw [st,←Nat.pow_mul]; apply Nat.pow_le_pow_right (by decide); dsimp [r]; omega
  have Kd : K≤2^d := by
    have bound : 5*j≤2^j := by
      have h : j≤2^(j/12) := by omega
      calc _ ≤ 8*2^(j/12) := Nat.mul_le_mul (by decide) h
           _ = 2^(3+j/12) := by rw [Nat.pow_add]
           _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.le_trans (Nat.div_le_self _ _)
    rw [st,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [r]; omega)
  have actual := Nat.le_trans (Nat.mul_le_mul_right ((2*d+1)^10) Kd) (pack d (Nat.le_trans (Nat.le_max_left _ _) hd))
  have left : s*s*(j+1) ≤ 2*d := by
    calc _ ≤ (2^r*2^r)*2^(l+1) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)
         _ = 2^(r+r+(l+1)) := by rw [←Nat.pow_add,←Nat.pow_add]
         _ ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)
         _ ≤ _ := by rw [Nat.pow_succ,Nat.mul_comm 2 d]; exact Nat.mul_le_mul_right _ lo
  have right : d ≤ 4*(s*s*(j+1)) := by
    calc _ ≤ 2^(j+1) := up
         _ ≤ (2^r*2^r*2^l*2)*2 := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ e
         _ = 4*(s*s*2^l) := by rw [st,show (4:Nat)=2*2 by decide]; ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega : j+1≠0)))
  exact ⟨by omega,by omega,ds,sr,rare,actual,left,right⟩

/-- Proposition 4.3 with its single analytic binomial test stated explicitly.
The final two inequalities compare the shift parameter to the square root
of `d/(log₂ d+1)`. -/
theorem lower_from_binomial (A : Nat) :
    ∃ D, ∀ d n H a b : Nat, D≤d → 3≤n → H≤d → n≤iterTower H (d^A) →
      0<a+b → a≤b → LeafTest a b d H (shiftScale d) →
      let s := shiftScale d
      let T := (a+b)^(sites n d).length
      (2^(s^5/32)*fillWeight (torusAdj (d:=d) (n:=n)) a b≤T ∧
        2^(s^5/32)*fillWeight (boxAdj (d:=d) (n:=n)) a b≤T) ∧
      (∀ x : Site d n, weight a b _ (newlyInfected torusAdj x)*d≤6*s*T ∧
        weight a b _ (newlyInfected boxAdj x)*d≤6*s*T) ∧
      s*s*(d.log2+1)≤2*d ∧ d≤4*(s*s*(d.log2+1)) := by
  obtain ⟨B,low⟩ := finite_lower A
  let C := max B (64*(64+A))
  obtain ⟨D,budget⟩ := shift_budgets C
  refine ⟨D,?_⟩
  intro d n H a b hd hn hH side hab half test s T
  obtain ⟨hd16,hs,tol,room,quad,space,left,right⟩ := budget d hd
  have db : C ≤ C*(d*d) := by have := Nat.mul_pos (by omega : 0<d) (by omega : 0<d); simpa using Nat.mul_le_mul_left C this
  have got := low d n H a b s hd16 hn hH side hab half hs tol room
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans db quad))
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) quad)
    (Nat.le_trans space (Nat.pow_le_pow_left hn d)) test
  exact ⟨by simpa only [Nat.div_div_eq_div_mul] using got.1,got.2,left,right⟩

/-- A scalar test for the moderate-deviation likelihood ratio, with the
probability prefactor included. It suffices to bound powers of natural
numbers; there is no remaining binomial point mass or tail to estimate. -/
theorem leaf_of_likelihood {a b d H s w : Nat}
    (hw : 0<w) :
    let N := 2*d-H
    let r := d-5*(10+64*s)-10-H
    let t := N-r
    let D := (b*r-a*t)*w*(r^r*t^t)
    w≤t → 2*w*w*N≤r*t → 0<D →
    d*b*((2*b*r)*N^N*(a^r*b^t)) ≤ (s*(a+b)^(N+1))*D →
      LeafTest a b d H s := by
  intro N r t D fit variance pos likely
  have sum : r+t=N := by dsimp only [t,r,N]; omega
  have vu : (2*w*w)*(r+t)≤r*t := sum ▸ variance
  have bound := ModerateTail.tilted_tail_upper a b r t w hw fit vu
  rw [sum] at bound
  change D*binomialTailWeight a b N r ≤ _ at bound
  change d*(b*binomialTailWeight a b N r)≤s*(a+b)^(N+1)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ = (d*b)*(D*binomialTailWeight a b N r) := by ac_rfl
       _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_left _ bound) likely

private theorem count_scaled {d n a b s : Nat} (adj : Site d n → Site d n → Prop) (hd : 0<d)
    (site : ∀ x, weight a b _ (newlyInfected adj x)*d ≤ 6*s*(a+b)^(sites n d).length) :
    moment a b _ (eventCount (newlyInfected adj) (sites n d))*d ≤
      n^d*(6*s*(a+b)^(sites n d).length) := by
  let U := 6*s*(a+b)^(sites n d).length
  have cnt := expected_count_le a b _ (U/d) (newlyInfected adj) (sites n d)
    (fun x _ => (Nat.le_div_iff_mul_le hd).2 (site x))
  calc _ ≤ ((sites n d).length*(U/d))*d := Nat.mul_le_mul_right _ cnt
       _ = n^d*((U/d)*d) := by rw [sites_length,Nat.mul_assoc]
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Expected number of newly infected sites on either graph under the same
single binomial test. The estimate is normalized by volume and seed mass. -/
theorem expected_density (A : Nat) :
    ∃ D, ∀ d n H a b : Nat, D≤d → 3≤n → H≤d → n≤iterTower H (d^A) →
      0<a+b → a≤b → LeafTest a b d H (shiftScale d) →
      ∀ adj : Site d n → Site d n → Prop, (adj=torusAdj ∨ adj=boxAdj) →
        moment a b _ (eventCount (newlyInfected adj) (sites n d))*d ≤
          n^d*(6*shiftScale d*(a+b)^(sites n d).length) := by
  obtain ⟨D,low⟩ := lower_from_binomial A
  refine ⟨D+1,?_⟩
  intro d n H a b hd hn hH side hab half test adj graph
  have result := low d n H a b (by omega) hn hH side hab half test
  apply count_scaled adj (by omega)
  rcases graph with rfl|rfl
  · exact fun x => (result.2.1 x).1
  · exact fun x => (result.2.1 x).2

end Bootstrap.FineLower
