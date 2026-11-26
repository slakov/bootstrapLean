import Bootstrap.SuperquadraticCover
import Bootstrap.UniformEvents

/-! Proposition 2.4 at arbitrary real density, with closed probability
hypotheses on the actual local events and no monotonicity requirement. -/
namespace Bootstrap.RealCover
open ProductPolynomial Bernoulli Multiscale Cover.Periodic Backward Witness

private theorem eval_difference {a b k c j : Nat} (pos : 0<a+b) (hc : 0<c)
    (E F : Bits k→Prop) (bound : weight a b k E≤weight a b k F+j*((a+b)^k/c)) :
    eval ((a:Rat)/((a+b:Nat):Rat)) k E ≤ eval ((a:Rat)/((a+b:Nat):Rat)) k F+(j:Rat)/c := by
  let T := (a+b)^k
  have cp : (0:Rat)<c := by exact_mod_cast hc
  have tp : (0:Rat)<T := by exact_mod_cast (Nat.pow_pos pos : 0<(a+b)^k)
  have cl := Nat.mul_le_mul_right c bound
  rw [Nat.add_mul,Nat.mul_assoc] at cl
  have raw := Nat.le_trans cl (Nat.add_le_add_left (Nat.mul_le_mul_left j (Nat.div_mul_le_self _ _)) _)
  have cast : (weight a b k E:Rat)*c≤(weight a b k F:Rat)*c+j*(T:Rat) := by exact_mod_cast raw
  have ew := eval_eq_weight a b k pos E
  have fw := eval_eq_weight a b k pos F
  rw [←Rat.natCast_pow] at ew fw
  have jc := Rat.div_mul_cancel (a:=(j:Rat)) (Rat.ne_of_gt cp)
  apply Rat.le_of_mul_le_mul_left (c:=(T:Rat)) _ tp
  apply Rat.le_of_mul_le_mul_right (c:=(c:Rat)) _ cp
  rw [Rat.mul_add,Rat.add_mul]
  change _ ≤ (T:Rat)*eval _ k F*c+(T:Rat)*((j:Rat)/c)*c
  rw [Rat.mul_assoc (T:Rat) ((j:Rat)/c),jc]
  dsimp only [T] at *
  rw [ew,fw,Rat.mul_comm ((↑((a+b)^k)):Rat)]
  exact cast

theorem superquadratic_nonpercolation (A h : Nat) (hh : 0<h) (K : Nat→Nat)
    (super : ∀ z, ∃ D, ∀ d, D≤d → z*(d*d)≤K d) :
    ∃ D, ∀ d, D≤d → ∀ n H g, 3≤n → H≤d → n≤iterTower H (d^A) → K d≤2*2^d →
      ∀ p : UnitReal,
      (∀ j, j≤H → ∀ (x : Site d n) (v : Profile d n j), ProfileProper v →
        AtMost (probability p _ (fun s=>marks neighbours (fun z=>seedSet s z ∨ ProfileInside v z)
          d h g h x)) (1/((2^(2*K d):Nat):Rat))) →
      (∀ x : Site d n, AtMost (probability p _ (fun s=>barrier neighbours (seedSet s) d h g h x)) (3/4)) →
      AtMost (probability p _ (fillEvent (torusAdj (d:=d) (n:=n)))) (1/((2^(K d/32):Nat):Rat)) ∧
      ∀ (x : Site d n) (u : Rat), AtMost (probability p _ (fun s=>barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)) u →
        AtMost (probability p _ (newlyInfected torusAdj x)) (u+((H+1:Nat):Rat)/((2^((K d+2)/2):Nat):Rat)) := by
  let J (d : Nat) := K d+2
  have more z : ∃ D, ∀ d, D≤d → z*(d*d)≤J d := by
    obtain ⟨D,hr⟩ := super z
    exact ⟨D,fun d hd=>Nat.le_trans (hr d hd) (Nat.le_add_right ..)⟩
  obtain ⟨B,run⟩ := superquadratic_relaxed A h hh J more
  obtain ⟨D,large⟩ := super 1
  refine ⟨B+D+1,fun d hd n H g hn hH side cap p => ?_⟩
  have positive : 0<K d := by
    have := large d (by omega); have := Nat.mul_pos (by omega : 0<d) (by omega : 0<d); omega
  induction p using Quotient.inductionOn with
  | _ p =>
    intro prof empty
    let N := (sites n d).length
    let v := 2^(2*K d-1)
    have vp : 0<v := Nat.two_pow_pos _
    have vr : (0:Rat)<v := by exact_mod_cast vp
    have nr : ((2^(2*K d):Nat):Rat)=(v:Rat)*2 := by
      rw [show 2*K d=(2*K d-1)+1 by omega,Nat.pow_succ,Rat.natCast_mul]; rfl
    let r := 1/((2^(2*K d):Nat):Rat)
    have rp : 0<r := by
      change 0<1/((2^(2*K d):Nat):Rat)
      apply (Rat.lt_div_iff (by exact_mod_cast Nat.two_pow_pos (2*K d))).2; simp only [Rat.zero_mul]; decide
    have split : (r+r)*(v:Rat)=1 := by
      have e := Rat.div_mul_cancel (a:=(1:Rat)) (b:=((2^(2*K d):Nat):Rat))
        (Rat.ne_of_gt (by exact_mod_cast Nat.two_pow_pos (2*K d)))
      change r*_=1 at e
      rw [nr] at e
      grind only
    obtain ⟨Q,prob⟩ := uniform_event_cut p N r r rp
    obtain ⟨U,bar⟩ := uniform_event_cut p N (3/4) (1/8) (by apply (Rat.lt_div_iff (by decide)).2; simp only [Rat.zero_mul]; decide)
    have per (i : Nat) (hi : Q+U≤i) :
        ((2^(K d/32):Nat):Rat)*eval (p.val i) N (fillEvent (torusAdj (d:=d) (n:=n)))≤1 ∧
        ∀ x : Site d n, eval (p.val i) N (newlyInfected torusAdj x)≤
          eval (p.val i) N (fun s=>barrier neighbours (seedSet s) d h g h x ∧ ¬seedSet s x)+
            ((H+1:Nat):Rat)/((2^((K d+2)/2):Nat):Rat) := by
      obtain ⟨a,b,mass,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
      have prof' j (hj : j≤H) (x : Site d n) (w : Profile d n j) (hw : ProfileProper w) :
          v*weight a b N (fun s=>marks neighbours (fun z=>seedSet s z ∨ ProfileInside w z) d h g h x)≤1*(a+b)^N := by
        have h := prob i (by omega) _ (prof j hj x w hw)
        rw [←eq] at h
        have sc := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt vr)
        rw [split,Rat.mul_comm] at sc
        exact (RealDensity.scaled_eval_iff a b N v 1 mass _).1 sc
      have bar' (x : Site d n) :
          8*weight a b N (fun s=>barrier neighbours (seedSet s) d h g h x)≤7*(a+b)^N := by
        have z := bar i (by omega) _ (empty x)
        rw [←eq] at z
        have sc : (8:Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) N (fun s=>barrier neighbours (seedSet s) d h g h x)≤(7:Rat) := by
          have zm := Rat.mul_le_mul_of_nonneg_left z (by decide : (0:Rat)≤8)
          have f := Rat.div_mul_cancel (a:=(3:Rat)) (b:=4) (by decide)
          have e := Rat.div_mul_cancel (a:=(1:Rat)) (b:=8) (by decide)
          grind only
        exact (RealDensity.scaled_eval_iff a b N 8 7 mass _).1 sc
      have newcap : J d≤4*2^d := by dsimp [J]; have := Nat.two_pow_pos d; omega
      have out := run d (by omega) n H g a b hn hH side newcap mass
        (fun j hj x w hw=>by simpa only [show 2*J d-5=2*K d-1 by dsimp [J]; omega,Nat.mul_comm v,Nat.one_mul] using prof' j hj x w hw)
        (fun x=>by simpa only [Nat.mul_comm 8,Nat.mul_comm 7] using bar' x)
      have pf := (RealDensity.scaled_eval_iff a b N (2^(K d/32)) 1 mass _).2 (by
        simpa only [Nat.one_mul] using Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n:=2)
          (by decide) (show K d/32≤J d/32 by dsimp [J]; omega))) out.1)
      rw [eq] at pf
      exact And.intro pf (fun x=>by
        have z:=eval_difference mass (Nat.two_pow_pos ((K d+2)/2)) _ _ (out.2 x)
        rwa [eq] at z)
    constructor
    · apply atMost_of_eventually (p:=eventName p N _) (Q+U)
      intro i hi; rw [eventName_val]
      apply Rat.le_of_mul_le_mul_right (c:=((2^(K d/32):Nat):Rat)) _ (by exact_mod_cast Nat.two_pow_pos (K d/32))
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (by exact_mod_cast Nat.two_pow_pos (K d/32)))]
      rw [Rat.mul_comm]; exact (per i hi).1
    · intro x u base ε ep
      obtain ⟨M,m⟩ := base ε ep
      refine ⟨M+Q+U,fun i hi=>?_⟩
      have ev := m i (by omega)
      rw [eventName_val] at ev
      change (eventName p N (newlyInfected torusAdj x)).val i≤_
      rw [eventName_val]
      have step := (per i (by omega)).2 x
      grind only

end Bootstrap.RealCover
