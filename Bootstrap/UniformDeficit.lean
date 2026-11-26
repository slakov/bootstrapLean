import Bootstrap.OneSidedReal
import Bootstrap.BinomialDeviation
import Bootstrap.FineLower

/-! Density-uniform form of Lemma 2.2. Supplying any g with 8g below
the deficit and d≤K g accommodates rounding an arbitrary real εd/8. -/
namespace Bootstrap.UniformDeficit
open Bernoulli FineLower Backward Witness OutwardProbability Multiscale

private theorem upper_quadratic {a b N r w H : Nat} (ha : 0<a) (wr : 0<w) (fit : r≤N)
    (rare : (a+b)*(N-r+1+2*w)≤b*N) (spread : 2*H*N≤w*w) :
    binomialTailWeight a b N r*2^H≤(a+b)^N := by
  have est := quadratic_lower b a N (N-r+1) w H ha wr (by simpa only [Nat.add_comm b a] using rare) spread
  have flip := BaseEstimate.flip_interchange a b N (fun s => ones N s<N-r+1)
  have eq : binomialTailWeight a b N r=lowerMass b a N (N-r+1) := by
    rw [lowerMass,←flip]
    apply weight_congr
    intro s; rw [BaseEstimate.ones_flip]; have := ones_le s; omega
  rwa [eq,Nat.add_comm a b]

private theorem leaf {a b d n H g s : Nat} (hn : 3≤n) (hd : 0<d) (ha : 0<a)
    (hH : H≤d) (gs : 8≤g) (spread : 4*s*(2*d)≤g*g)
    (deficit : a*(2*d)+b*H+(a+b)*(8*g)≤(a+b)*d)
    (F : Site d n→Prop) (forced : ∀ z, ¬F z → countOn F (neighbours z)≤H)
    (root x : Site d n) :
    outwardWeight a b 2 g 0 F root x*2^(2*s)≤(a+b)^(n^d) := by
  let N := 2*d-H
  let r := d-2*g-4-H
  let Z := a+b
  have zp : 0<Z := by dsimp [Z]; omega
  have nh : N+H=2*d := Nat.sub_add_cancel (by omega)
  have znh : a*N+Z*H=a*(2*d)+b*H := by rw [←nh,Nat.mul_add]; dsimp [Z]; grind only
  have nd : a*N+Z*(H+8*g)≤Z*d := by rw [Nat.mul_add,←Nat.add_assoc,znh]; exact deficit
  have enough : H+8*g≤d := Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_left _ _) nd) zp
  have rid : r+H+2*g+4=d := by dsimp [r]; omega
  have rN : r≤N := by dsimp only [r,N]; omega
  have ar : a*N+Z*(1+2*g)≤Z*r := by
    apply Nat.le_of_add_le_add_right (b:=Z*(H+2*g+4))
    calc
      _ = a*N+Z*(H+4*g+5) := by rw [Nat.add_assoc,←Nat.mul_add]; congr 2; omega
      _ ≤ a*N+Z*(H+8*g) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ ≤ Z*d := nd
      _ = _ := by rw [←rid,←Nat.mul_add]; congr 1; omega
  have comp : Z*(N-r+1+2*g)≤b*N := by
    have dec : Z*(N-r)+Z*r=Z*N := by rw [←Nat.mul_add,Nat.sub_add_cancel rN]
    have whole : Z*N=a*N+b*N := Nat.add_mul .. 
    rw [show N-r+1+2*g=(N-r)+(1+2*g) by omega,Nat.mul_add]
    omega
  have sp : 2*(2*s)*N≤g*g := Nat.le_trans (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)) spread
  have law := upper_quadratic ha (by omega) rN comp sp
  have raw := outward_leaf_bound hn a b 2 g H (by omega) F forced root x
  let fit := degree_le_sites d n hn
  have f : N+1≤n^d := by dsimp only [N]; omega
  change outwardWeight a b 2 g 0 F root x≤b*binomialTailWeight a b N r*Z^(n^d-(N+1)) at raw
  calc
    _ ≤ (b*binomialTailWeight a b N r*Z^(n^d-(N+1)))*2^(2*s) := Nat.mul_le_mul_right _ raw
    _ = b*(binomialTailWeight a b N r*2^(2*s))*Z^(n^d-(N+1)) := by ac_rfl
    _ ≤ Z*Z^N*Z^(n^d-(N+1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp only [Z]; omega) law)
    _ = _ := by rw [Nat.mul_comm Z,←Nat.pow_succ,←Nat.pow_add,Nat.add_sub_of_le f]

/-- An initial fixed-ratio exponent s amplifies to s³ in two
generations for every density and every admissible forced set. -/
theorem marks_bound {a b d n H g s : Nat} (hn : 3≤n) (hd : 0<d) (ha : 0<a) (hH : H≤d)
    (ss : 2≤s) (us : 12*s≤g-4) (spread : 4*s*(2*d)≤g*g)
    (room : 32*d≤(g-4)*2^s) (deficit : a*(2*d)+b*H+(a+b)*(8*g)≤(a+b)*d)
    (F : Site d n→Prop) (forced : ∀ z, ¬F z → countOn F (neighbours z)≤H)
    (i : Nat) (hi : i≤2) (x : Site d n) :
    weight a b _ (fun u=>marks neighbours (fun y=>seedSet u y ∨ F y) d 2 g i x)*
      2^(2*s^(i+1))≤(a+b)^(n^d) := by
  let T := (a+b)^(n^d)
  let u := g-4
  have hg : 4<g := by omega
  have hp : 0<T := Nat.pow_pos (by omega)
  have levels (j : Nat) (hj : j≤2) (r y : Site d n) :
      outwardWeight a b 2 g j F r y*2^(2*s^(j+1))≤T := by
    induction j generalizing y with
    | zero =>
      simpa only [Nat.zero_add,Nat.pow_one] using leaf hn hd ha hH (by omega) spread deficit F forced r y
    | succ j ih =>
      let z := s^(j+1)
      let B := T/2^(2*z)
      have p := outward_step_bound hn a b 2 g j B (by omega) (by omega) F r y (by
        intro w _ _
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (ih (by omega) w))
      have sz : s≤z := Nat.le_self_pow (Nat.succ_ne_zero j) s
      have coef : 32*d≤u*2^z := Nat.le_trans room (Nat.mul_le_mul_left u (Nat.pow_le_pow_right (by decide) sz))
      apply gain hp (by omega) (by omega) p (f:=z)
      · have bw : B*2^(z+z)≤T := by rw [←Nat.two_mul]; exact Nat.div_mul_le_self _ _
        change (16*(2*d*B))*2^z≤u*T
        calc
          _ = (32*d)*(B*2^z) := by grind only
          _ ≤ (u*2^z)*(B*2^z) := Nat.mul_le_mul_right _ coef
          _ = u*(B*2^(z+z)) := by rw [Nat.pow_add]; ac_rfl
          _ ≤ u*T := Nat.mul_le_mul_left _ bw
      · have read : 2*(j+2)≤6 := by omega
        calc
          _ ≤ 2*s^(j+1+1)*6 := Nat.mul_le_mul_left _ read
          _ = z*(12*s) := by rw [Nat.pow_succ s (j+1)]; dsimp only [z]; grind only
          _ ≤ z*u := Nat.mul_le_mul_left _ us
  exact Nat.le_trans (Nat.mul_le_mul_right _ (weight_mono (fun _ hm => torus_outward hn x _ i hi hm))) (levels i hi x x)

/-- Both conclusions of the linear deficit lemma. The cutoff and the
constant depend only on a lower bound for g/d, and every density gets
the same bounds. -/
theorem linear_deficit (K : Nat) (hK : 0<K) :
    ∃ C D, 0<C ∧ ∀ d n H g a b, D≤d → 3≤n → H≤d → d≤K*g → 0<a →
      a*(2*d)+b*H+(a+b)*(8*g)≤(a+b)*d →
      ∀ (x : Site d n) (F : Site d n→Prop), (∀ z, ¬F z → countOn F (neighbours z)≤H) →
      let s:=d/C; let T:=(a+b)^(sites n d).length
      weight a b _ (fun u=>marks neighbours (fun y=>seedSet u y ∨ F y) d 2 g 2 x)*2^(s^3)≤T ∧
      weight a b _ (fun u=>barrier neighbours (seedSet u) d 2 g 2 x ∧ ¬seedSet u x)*2^s≤T := by
  let C := 64*K^2
  have cp : 0<C := Nat.mul_pos (by decide) (Nat.pow_pos hK)
  refine ⟨C,(64*K+2)*C,cp,?_⟩
  intro d n H g a b hd hn hH kg ha deficit x F forced s T
  have big : 64*K+2≤s := (Nat.le_div_iff_mul_le cp).mpr hd
  have pd : 0<d := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) cp) hd
  have spend : 64*K*s≤g := by
    apply Nat.le_of_mul_le_mul_left (c:=K) _ hK
    calc
      _ = C*s := by dsimp only [C]; rw [Nat.pow_two]; ac_rfl
      _ ≤ d := Nat.mul_div_le _ _
      _ ≤ K*g := kg
  have afford : 16*s≤g := Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 16≤64*K)) spend
  have sub : 12*s≤g-4 := by omega
  have spread : 4*s*(2*d)≤g*g := calc
    _ ≤ 4*s*(2*(K*g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ kg)
    _ = (8*K*s)*g := by grind only
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right s (by omega : 8*K≤64*K)) spend)
  have room : 32*d≤(g-4)*2^s := calc
    _ ≤ 32*(K*g) := Nat.mul_le_mul_left _ kg
    _ ≤ 32*(K*(2*(g-4))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (g-4)*(64*K) := by grind only
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_trans (by omega : 64*K≤s) (Nat.le_of_lt Nat.lt_two_pow_self))
  have marked := marks_bound hn pd ha hH (by omega) sub spread room deficit F forced 2 (by decide) x
  rw [←sites_length n d] at marked
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega : s^3≤2*s^3)))
    exact marked
  let E (j : Nat) (u : Inputs d n) := marks neighbours (seedSet u) d 2 g j x
  have empty (j : Nat) (hj : j≤1) : weight a b _ (E j)*2^(2*s)≤T := by
    have e := marks_bound hn pd ha hH (by omega) sub spread room deficit (fun _=>False)
      (fun z _ => by rw [show countOn (fun _=>False) (neighbours z)=0 by
        induction neighbours z with | nil => rfl | cons y ys ih => simpa [countOn] using ih]; omega) j (by omega) x
    have prop (u : Inputs d n) : (fun y=>seedSet u y ∨ False)=seedSet u := by funext y; simp
    simp only [prop,←sites_length n d] at e
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero j) s)))) e
  have w : weight a b _ (fun u=>barrier neighbours (seedSet u) d 2 g 2 x ∧ ¬seedSet u x) ≤
      weight a b _ (E 0)+weight a b _ (E 1) := by
    apply Nat.le_trans (weight_mono (F:=fun u=>E 0 u ∨ E 1 u) ?_) (weight_union_le ..)
    intro u h
    obtain ⟨i,hi,hit⟩ := (barrier_iff.mp h.1).resolve_left h.2
    by_cases z : i=0
    · exact Or.inl (z ▸ hit)
    · exact Or.inr ((show i=1 by omega) ▸ hit)
  apply Nat.le_of_mul_le_mul_right (c:=2) _ (by decide)
  have e0 := empty 0 (by decide); have e1 := empty 1 (by decide)
  have ex : 2^s*2≤2^(2*s) := by rw [←Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = _ := Nat.mul_assoc ..
    _ ≤ (weight a b _ (E 0)+weight a b _ (E 1))*2^(2*s) := Nat.mul_le_mul w ex
    _ = _ := Nat.add_mul ..
    _ ≤ T+T := Nat.add_le_add e0 e1
    _ = T*2 := (Nat.mul_two _).symm

open OneSidedReal ProductPolynomial in
/-- The real-density linear deficit conclusion. The scalar test uses
lower rational cuts to include equality. Taking g=floor(εd/8), any
fixed integer K>8/ε eventually ensures d≤K g. -/
theorem real_deficit (K V : Nat) (hK : 0<K) (hV : 0<V) :
    ∃ C D, 0<C ∧ ∀ d n H g, D≤d → 3≤n → H≤d → d≤K*g →
      ∀ p : UnitReal, Compact p V hV →
      Cut false V p (fun a b=>a*(2*d)+b*H+(a+b)*(8*g)≤(a+b)*d) →
      ∀ (x : Site d n) (F : Site d n→Prop), (∀ z, ¬F z → countOn F (neighbours z)≤H) →
      let s:=d/C
      AtMost (probability p _ (fun u=>marks neighbours (fun y=>seedSet u y ∨ F y) d 2 g 2 x))
        (1/((2^(s^3):Nat):Rat)) ∧
      AtMost (probability p _ (fun u=>barrier neighbours (seedSet u) d 2 g 2 x ∧ ¬seedSet u x))
        (1/((2^s:Nat):Rat)) := by
  obtain ⟨C,D,cp,reg⟩ := linear_deficit K hK
  refine ⟨C,D,cp,?_⟩
  intro d n H g hd hn Hle dim p comp test x F forced s
  have both (a b : Nat) (ha : 0<a) (ab : a≤b) (den : a+b≤V*a) (ray : Side false p (rat a b (by omega))) :=
    reg d n H g a b hd hn Hle dim ha (test a b ha ab den ray) x F forced
  constructor
  · apply event_bound (h:=1) (above:=false) hV comp (Nat.two_pow_pos _)
    exact fun a b ha ab den ray => by simpa only [Nat.mul_comm (2^s^3),Nat.one_mul] using (both a b ha ab den ray).1
  · apply event_bound (h:=1) (above:=false) hV comp (Nat.two_pow_pos _)
    exact fun a b ha ab den ray => by simpa only [Nat.mul_comm (2^s),Nat.one_mul] using (both a b ha ab den ray).2

end Bootstrap.UniformDeficit
