import Bootstrap.BoundedDeviation
import Bootstrap.RealBinomial
import Bootstrap.RealFixedRate

/-! The positive lower bound in the bounded-deviation branch of Eq. (bin)
for arbitrary real p and z. The actual event uses the real threshold
ceil(Np+z); the displayed constant is uniform in both parameters. -/
namespace Bootstrap.RealBinomial
open ProductPolynomial RealCritical Bernoulli

private theorem square_bound (G : Nat) : 2*G^2+2 ≤ (2*G+2)^2 := by
  have h : (2*G+2)^2=4*G^2+8*G+4 := by grind only
  omega

private theorem rational_test {K G N m a b : Nat} (Npos : 0<N) (mass : 0<a+b) {p z : Rat}
    (values : (a:Rat)/((a+b:Nat):Rat)=p) (band : 1≤(K:Rat)*p ∧ 1≤(K:Rat)*(1-p))
    (zp : 0≤z) (bound : z^2≤(G:Rat)^2*N) (rounding : (m:Rat)≤p*N+z+1) :
    0<a ∧ 0<b ∧ a+b≤K*a ∧ a+b≤K*b ∧ ((a+b)*m-a*N)^2≤(2*G^2+2)*(a+b)^2*N := by
  let S:=a+b
  have sp : 0<(S:Rat) := by exact_mod_cast mass
  have ap : p*(S:Rat)=a := values ▸ Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have bp : (1-p)*(S:Rat)=b := by
    have sum : (S:Rat)=(a:Rat)+b := by exact_mod_cast (rfl : S=a+b)
    grind -zetaDelta only
  have ra := Rat.mul_le_mul_of_nonneg_right band.1 (Rat.le_of_lt sp)
  have rb := Rat.mul_le_mul_of_nonneg_right band.2 (Rat.le_of_lt sp)
  rw [Rat.mul_assoc,ap,Rat.one_mul] at ra
  rw [Rat.mul_assoc,bp,Rat.one_mul] at rb
  have ca : S≤K*a := by exact_mod_cast ra
  have cb : S≤K*b := by exact_mod_cast rb
  have ap' : 0<a := by by_cases z : a=0 <;> simp [z] at ca <;> omega
  have bp' : 0<b := by by_cases z : b=0 <;> simp [z] at cb <;> omega
  refine ⟨ap',bp',ca,cb,?_⟩
  by_cases lm : S*m≤a*N
  · rw [Nat.sub_eq_zero_of_le lm]; simp
  let X:=S*m-a*N
  have ZG : (X:Rat)+(a:Rat)*N=(S:Rat)*m := by exact_mod_cast (Nat.sub_add_cancel (by omega : a*N≤S*m))
  have lhs := Rat.mul_le_mul_of_nonneg_right rounding (Rat.le_of_lt sp)
  have commute : p*(N:Rat)*S=(p*S)*N := by grind only
  have xz : (X:Rat)≤(S:Rat)*(z+1) := by grind -zetaDelta only
  have zz : 0≤(S:Rat)*(z+1) := Rat.mul_nonneg (Rat.le_of_lt sp) (by grind only)
  have x2 := Rat.mul_le_mul_of_nonneg_left xz (Rat.natCast_nonneg (a:=X))
  have z2 := Rat.mul_le_mul_of_nonneg_right xz zz
  have npos : (1:Rat)≤N := by exact_mod_cast Npos
  have square : 0≤(z-1)^2 := by
    by_cases yes : 0≤z-1
    · exact Rat.pow_nonneg yes
    · have nn := Rat.pow_nonneg (n:=2) (show 0≤1-z by grind only)
      grind only
  have gn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=G)) (Rat.natCast_nonneg (a:=N))
  have more := Rat.mul_nonneg (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=G))) (Rat.natCast_nonneg (a:=N))
  have plus : (z+1)^2 ≤ (2*(G:Rat)^2+2)*N := by grind only
  have S2 := Rat.pow_nonneg (n:=2) (Rat.le_of_lt sp)
  have final := Rat.mul_le_mul_of_nonneg_left plus S2
  have up : (X:Rat)^2≤((2*G^2+2 : Nat):Rat)*(S:Rat)^2*N := by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
    grind -zetaDelta only
  have nat : X^2≤(2*G^2+2)*S^2*N := by exact_mod_cast up
  exact nat

/-- At any fixed compact density range and bounded multiple of √N, the
true binomial law puts a uniformly positive mass above the true shifted
threshold. Here u=z/N and C determines the lower bound 1/(1+C). -/
theorem bounded_deviation (K G : Nat) (hK : 0<K) : ∃ C D : Nat, ∀ N : Nat, D≤N → ∀ p u : UnitReal,
    Band K p → (∀i, (lower u i*N)^2≤(G:Rat)^2*N) →
    Le (ofRat ((1:Rat)/((1+C:Nat):Rat)) (rat_unit 1 C (by omega)))
      (probability p N (fun s=>threshold p u N≤ones N s)) := by
  obtain ⟨C,D,cp,test⟩ := BoundedDeviation.lower K (2*G+2) hK
  refine ⟨C,D+1,?_⟩
  intro N large p u band small
  obtain ⟨J,hJ⟩ := band
  obtain ⟨I,hI⟩ := eventual_ceiling p u N
  rw [←tail_name p N (threshold p u N)]
  apply le_eventually (p:=constant _ _) (J+I)
  intro i idx
  let q:=lower p i
  let z:=lower u i*N
  let r:=threshold p u N
  obtain ⟨a,b,mass,rep⟩ := weights_of_rat ((dyadicName p).unit i).1 ((dyadicName p).unit i).2
  change (a:Rat)/((a+b:Nat):Rat)=q at rep
  have shift := (hI i (by omega)).2
  have fit : (r:Rat)≤q*N+z+1 := by
    change (r:Rat)≤(q+lower u i)*N+1 at shift
    dsimp only [z]; grind only
  have positive := ((dyadicName u).unit i).1
  change 0≤lower u i at positive
  obtain ⟨ha,hb,ac,bc,window⟩ := rational_test (by omega : 0<N) mass rep (hJ i (by omega))
    (Rat.mul_nonneg positive (Rat.natCast_nonneg (a:=N))) (small i) fit
  have quad := square_bound G
  have target := test N a b r (by omega) ha hb ac bc (Nat.le_trans window (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ quad)))
  rw [eventName_val]
  change (1:Rat)/((1+C:Nat):Rat)≤eval q N (fun s=>r≤ones N s)
  rw [←rep]
  have eq := eval_eq_weight a b N mass (fun s=>r≤ones N s)
  rw [←Rat.natCast_pow] at eq
  apply (RealFixedRate.compare_fraction (A:=1) (B:=1+C) (Nat.pow_pos mass) (by omega) _ eq).2.mpr
  change (a+b)^N*1 ≤ binomialTailWeight a b N r*(1+C)
  rw [Nat.mul_one,Nat.mul_comm _ (1+C)]
  exact Nat.le_trans target (Nat.mul_le_mul_right _ (by omega))

/-- Every smaller count threshold has the same lower bound. This includes
negative shifts, by comparison with the threshold at shift zero. -/
theorem lower_cutoffs (K G : Nat) (hK : 0<K) : ∃ C D : Nat, ∀ N : Nat, D≤N → ∀ p u : UnitReal,
    Band K p → (∀i, (lower u i*N)^2≤(G:Rat)^2*N) →
    ∀ r, r≤threshold p u N → Le (ofRat ((1:Rat)/((1+C:Nat):Rat)) (rat_unit 1 C (by omega)))
      (probability p N (fun s=>r≤ones N s)) := by
  obtain ⟨C,D,run⟩ := bounded_deviation K G hK
  refine ⟨C,D,?_⟩
  intro N large p u band cut r small
  apply le_trans (run N large p u band cut)
  rw [←tail_name p N (threshold p u N),←tail_name p N r]
  apply le_eventually 0 (fun i _ => ?_)
  simp only [eventName_val]
  exact eval_mono ((dyadicName p).unit i) (fun _ h => Nat.le_trans small h)

end Bootstrap.RealBinomial
