import Bootstrap.PoissonMixture
import Bootstrap.RealDensity

/-! Concentration of the conditional mean of the empty-line count. The
variance estimate for the exposed corner edges is uniform in the seed law. -/
namespace Bootstrap.CornerEdges
open Bernoulli ProductPolynomial

def edgeTotal (d : Nat) := (d+1)*2^d

def healthyRate (a b : Nat) : Rat := (b:Rat)/((a+b:Nat):Rat)

private theorem counts_le {d n : Nat} (hn : 2≤n) (s : Input d n) : endpointCount hn s≤edgeTotal d := by
  unfold endpointCount edgeTotal
  rw [←lines_length]
  exact List.length_filter_le ..

private theorem large_deviation (d H K : Nat) (hH : 0<H) (hK : 0<K) (hd : 8*H^2*K≤d) :
    let N := edgeTotal d
    K*(N*(2*d+1))≤(N/H)*(N/H) := by
  let S := 2^d
  let N := edgeTotal d
  have dh : 8*H^2*K≤S := Nat.le_trans hd (Nat.le_of_lt Nat.lt_two_pow_self)
  have hH' : H≤H^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hH
  have lt : 2*H≤8*H^2*K := by
    have a := Nat.mul_le_mul_left (8*H^2) hK
    rw [Nat.mul_one] at a
    omega
  have SN : S≤N := by dsimp only [N,edgeTotal,S]; simpa using Nat.mul_le_mul_right (2^d) (show 1≤d+1 by omega)
  have cut : N≤2*(H*(N/H)) := by
    have Hlt : H≤N := by omega
    have hq : 1≤N/H := (Nat.le_div_iff_mul_le hH).2 (by simpa)
    have hpow := Nat.mul_le_mul_left H hq
    have rem := Nat.mod_lt N hH
    have div := Nat.mod_add_div N H
    omega
  have sq := Nat.mul_le_mul cut cut
  have eq : (2*(H*(N/H)))*(2*(H*(N/H)))=(4*H^2)*((N/H)*(N/H)) := by rw [Nat.pow_two]; grind
  rw [eq] at sq
  have budget : 4*H^2*(K*(2*d+1))≤N := by
    have h₁ := Nat.mul_le_mul_left (4*H^2*K) (show 2*d+1≤(d+1)*2 by omega)
    have h₂ := Nat.mul_le_mul_left (d+1) dh
    calc
      _ = 4*H^2*K*(2*d+1) := by ac_rfl
      _ ≤ 4*H^2*K*((d+1)*2) := h₁
      _ = (d+1)*(8*H^2*K) := by grind
      _ ≤ N := h₂
  have cap := Nat.le_trans (Nat.mul_le_mul_right N budget) sq
  apply Nat.le_of_mul_le_mul_left (c:=4*H^2) _ (Nat.mul_pos (by decide) (Nat.pow_pos hH))
  calc
    _ = (4*H^2*(K*(2*d+1)))*N := by ac_rfl
    _ ≤ _ := cap

private theorem normalized_mean {d n : Nat} (hn : 2≤n) (a b : Nat) (h : 0<a+b) :
    let k := (sites n (d+1)).length
    let T := (a+b)^k
    let N := edgeTotal d
    (T:Rat)*(N:Rat)*healthyRate a b*healthyRate a b =
      ((N*(b^2*(a+b)^(k-2)):Nat):Rat) := by
  let k := (sites n (d+1)).length
  let w := ((a+b:Nat):Rat)
  let q := healthyRate a b
  have hp : 0<w := by dsimp [w]; exact_mod_cast h
  have qw : q*w=(b:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have two : 2≤k := by
    rw [show k=n^(d+1) by dsimp [k]; rw [sites_length]]
    exact Nat.le_trans hn (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<n) (by omega : 1≤d+1))
  have wp : (a+b)^k=(a+b)^(k-2)*(a+b)*(a+b) := by rw [←Nat.pow_succ,←Nat.pow_succ,show (k-2).succ.succ=k by omega]
  change (((a+b)^k:Nat):Rat)*_*q*q=_
  rw [wp]
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  change _= (edgeTotal d:Rat)*((b:Rat)*(b:Rat)*w^(k-2))
  change _*w*w*_*q*q=_
  grind

private theorem negative_tail {d n : Nat} (hn : 2≤n) (a b H K : Nat)
    (mass : 0<a+b) (hH : 0<H) (hK : 0<K) (hd : 8*H^2*K≤d) :
    let k := (sites n (d+1)).length
    let T := (a+b)^k
    let N := edgeTotal d
    let M := N*(b^2*(a+b)^(k-2))
    let bad := fun (s : Input d n) => T*(N/H)+1 ≤ deviation (T*endpointCount hn s) M
    ((K:Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) k bad) ≤ 1 := by
  let k := (sites n (d+1)).length
  let T := (a+b)^k
  let N := edgeTotal d
  let M := N*(b^2*(a+b)^(k-2))
  let u := T*(N/H)+1
  let bad := fun (s : Input d n) => u≤deviation (T*endpointCount hn s) M
  let W := weight a b k bad
  have Tpos : 0<T := Nat.pow_pos mass
  have Epos : 0<N*(2*d+1) := Nat.mul_pos (Nat.mul_pos (by omega : 0<d+1) (Nat.two_pow_pos d)) (by omega)
  have estimate := endpoint_concentration hn a b u (d:=d)
  change u*u*W≤N*(2*d+1)*(T*T)*T at estimate
  have bound := large_deviation d H K hH hK hd
  change K*(N*(2*d+1))≤(N/H)*(N/H) at bound
  have factor : K*(N*(2*d+1))*(T*T)≤u*u := by
    calc
      _ ≤ ((N/H)*(N/H))*(T*T) := Nat.mul_le_mul_right _ bound
      _ = (T*(N/H))*(T*(N/H)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by dsimp [u]; omega) (by dsimp [u]; omega)
  have raw := Nat.le_trans (Nat.mul_le_mul_right W factor) estimate
  have cap : K*W≤T := by
    apply Nat.le_of_mul_le_mul_left (c:=N*(2*d+1)*(T*T)) _ (Nat.mul_pos Epos (Nat.mul_pos Tpos Tpos))
    calc
      _ = (K*(N*(2*d+1))*(T*T))*W := by ac_rfl
      _ ≤ _ := raw
  exact (RealDensity.scaled_eval_iff a b k K 1 mass bad).2 (by simpa only [Nat.one_mul] using cap)

end Bootstrap.CornerEdges

namespace Bootstrap.CornerEdges
open Bernoulli ProductPolynomial

private theorem rat_nonneg_ratio (a b : Nat) (hb : 0<b) : 0≤(a:Rat)/(b:Rat) := by
  have bp : (0:Rat)<b := by exact_mod_cast hb
  apply Rat.le_of_mul_le_mul_right _ bp
  rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt bp)]
  exact Rat.natCast_nonneg

private theorem nat_scale (e : Rat) (he : 0<e) (b : Nat) :
    ∃ H : Nat, 0<H ∧ (b:Rat)≤e*(H:Rat) := by
  have dp : (0:Rat)<(e.den:Rat) := by exact_mod_cast Nat.zero_lt_of_ne_zero e.den_nz
  have np : 0<e.num := by
    have nn := Rat.num_nonneg.mpr (Rat.le_of_lt he)
    have nz : e.num≠0 := fun h => Rat.ne_of_gt he (Rat.num_eq_zero.mp h)
    omega
  have np' : (1:Rat)≤(e.num:Rat) := by exact_mod_cast np
  have eq : (e.num:Rat)/(e.den:Rat)=e := by simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den e
  have prod : e*(e.den:Rat)=(e.num:Rat) := (congrArg (·*(e.den:Rat)) eq.symm).trans (Rat.div_mul_cancel (Rat.ne_of_gt dp))
  have pos : 0<e.den := Nat.zero_lt_of_ne_zero e.den_nz
  refine ⟨e.den*(b+1),Nat.mul_pos pos (by omega),?_⟩
  rw [Rat.natCast_mul,← Rat.mul_assoc,prod]
  have h := Rat.mul_le_mul_of_nonneg_right np' (Rat.natCast_nonneg (a:=b+1))
  rw [Rat.one_mul] at h
  exact Rat.le_trans (by exact_mod_cast Nat.le_succ b) h

private theorem near_mean {d n : Nat} (hn : 2≤n) (a b H B : Nat) (mass : 0<a+b) (hH : 0<H)
    (e : Rat) (eps : 0<e) (small : (B:Rat)≤e*(H:Rat))
    (rate : (edgeTotal d:Rat)*interiorRate b (a+b) n≤(B:Rat))
    (s : Input d n)
    (off : let k := (sites n (d+1)).length
           let T := (a+b)^k
           let N := edgeTotal d
           let M := N*(b^2*(a+b)^(k-2))
           ¬ (T*(N/H)+1≤deviation (T*endpointCount hn s) M)) :
    Close e ((endpointCount hn s:Rat)*interiorRate b (a+b) n)
      ((edgeTotal d:Rat)*healthyRate a b*healthyRate a b*interiorRate b (a+b) n) := by
  let k := (sites n (d+1)).length
  let T := (a+b)^k
  let N := edgeTotal d
  let M := N*(b^2*(a+b)^(k-2))
  let Y := endpointCount hn s
  let r := interiorRate b (a+b) n
  let q := healthyRate a b
  have rp : 0≤r := rat_nonneg_ratio _ _ (Nat.pow_pos mass)
  change ¬ T*(N/H)+1≤deviation (T*Y) M at off
  unfold deviation at off
  have cap₁ : T*Y≤M+T*(N/H) := by omega
  have cap₂ : M≤T*Y+T*(N/H) := by omega
  have c₁ : (T:Rat)*(Y:Rat)≤(M:Rat)+(T:Rat)*((N/H:Nat):Rat) := by exact_mod_cast cap₁
  have c₂ : (M:Rat)≤(T:Rat)*(Y:Rat)+(T:Rat)*((N/H:Nat):Rat) := by exact_mod_cast cap₂
  have me := normalized_mean hn a b mass (d:=d)
  change (T:Rat)*(N:Rat)*q*q=(M:Rat) at me
  have tp : (0:Rat)<T := by dsimp [T]; exact_mod_cast Nat.pow_pos (n:=k) mass
  have y₁ : (Y:Rat)≤(N:Rat)*q*q+((N/H:Nat):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ tp
    rwa [Rat.mul_add,←Rat.mul_assoc,←Rat.mul_assoc,me]
  have y₂ : (N:Rat)*q*q≤(Y:Rat)+((N/H:Nat):Rat) := by
    apply Rat.le_of_mul_le_mul_left _ tp
    rwa [Rat.mul_add,←Rat.mul_assoc,←Rat.mul_assoc,me]
  have Hpos : (0:Rat)<H := by exact_mod_cast hH
  have size : (H:Rat)*((N/H:Nat):Rat)≤(N:Rat) := by exact_mod_cast Nat.mul_div_le N H
  have limit : ((N/H:Nat):Rat)*r≤e := by
    apply Rat.le_of_mul_le_mul_right _ Hpos
    calc
      _ = ((H:Rat)*((N/H:Nat):Rat))*r := by grind
      _ ≤ (N:Rat)*r := Rat.mul_le_mul_of_nonneg_right size rp
      _ ≤ _ := Rat.le_trans rate small
  have a₁ := Rat.mul_le_mul_of_nonneg_right y₁ rp
  have a₂ := Rat.mul_le_mul_of_nonneg_right y₂ rp
  change Close e ((Y:Rat)*r) ((N:Rat)*q*q*r)
  rw [Rat.add_mul] at a₁ a₂
  unfold Close; grind

/-- If the expected number of empty edge lines approaches μ and N times
the empty-interior probability stays bounded, the exposed-line binomial
has conditional mean approaching μ and conditionally negligible sum of
squared success probabilities. -/
theorem endpoint_converges (a b n : Nat → Nat) (hn : ∀d, 2≤n d) (mass : ∀d, 0<a d+b d)
    (B : Nat) (μ : Nat → Rat)
    (rate : ∃D, ∀d, D≤d → (edgeTotal d:Rat)*interiorRate (b d) (a d+b d) (n d)≤(B:Rat))
    (mean : ∀e : Rat, 0<e → ∃D, ∀d, D≤d →
      Close e ((edgeTotal d:Rat)*healthyRate (a d) (b d)*healthyRate (a d) (b d)*interiorRate (b d) (a d+b d) (n d)) (μ d)) :
    ∀e : Rat, 0<e → ∃D, ∀d, D≤d →
      let r := interiorRate (b d) (a d+b d) (n d)
      eval ((a d:Rat)/((a d+b d:Nat):Rat)) (sites (n d) (d+1)).length
        (fun s => ¬ (Close e ((endpointCount (hn d) s:Rat)*r) (μ d) ∧
          (endpointCount (hn d) s:Rat)*r*r≤e)) ≤e := by
  intro e he
  have ep : 0<e/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using he)
  have split := Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  obtain ⟨M,hm⟩ := mean _ ep
  obtain ⟨R,hR⟩ := rate
  obtain ⟨H,hH,small⟩ := nat_scale _ ep B
  obtain ⟨K,hK,kpos⟩ := nat_scale e he 1
  obtain ⟨J,_,jpos⟩ := nat_scale e he (B*B)
  refine ⟨M+R+J+8*H^2*K,fun d hd => ?_⟩
  let n₀ := n d
  let k := (sites n₀ (d+1)).length
  let A := a d
  let B₀ := b d
  let T := (A+B₀)^k
  let N := edgeTotal d
  let r := interiorRate B₀ (A+B₀) n₀
  let q := healthyRate A B₀
  let m := N*(B₀^2*(A+B₀)^(k-2))
  let p := (A:Rat)/((A+B₀:Nat):Rat)
  let X := endpointCount (d:=d) (hn d)
  let E := fun (s : Input d n₀) => T*(N/H)+1≤deviation (T*X s) m
  have rp : 0≤r := rat_nonneg_ratio _ _ (Nat.pow_pos (mass d))
  have budget := hR d (by omega)
  change (N:Rat)*r≤(B:Rat) at budget
  have np : (0:Rat)<N := by dsimp only [N,edgeTotal]; exact_mod_cast Nat.mul_pos (by omega : 0<d+1) (Nat.two_pow_pos d)
  have nd : J≤N := by
    have h : d≤2^d := Nat.le_of_lt Nat.lt_two_pow_self
    dsimp only [N,edgeTotal]
    exact Nat.le_trans (by omega : J≤2^d) (by simpa using Nat.mul_le_mul_right (2^d) (show 1≤d+1 by omega))
  have quad : (B:Rat)*r≤e := by
    apply Rat.le_of_mul_le_mul_right _ np
    calc
      _ = (B:Rat)*((N:Rat)*r) := by grind
      _ ≤ (B:Rat)*(B:Rat) := Rat.mul_le_mul_of_nonneg_left budget Rat.natCast_nonneg
      _ ≤ e*(J:Rat) := by simpa only [Rat.natCast_mul] using jpos
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left (by exact_mod_cast nd) (Rat.le_of_lt he)
  have hp : ProductPolynomial.Unit p := by
    have x : A≤A+B₀ := by omega
    have mass' : (0:Rat)<((A+B₀:Nat):Rat) := by exact_mod_cast mass d
    refine ⟨rat_nonneg_ratio _ _ (mass d),?_⟩
    apply Rat.le_of_mul_le_mul_right _ mass'
    rw [Rat.one_mul]
    dsimp only [p]; rw [Rat.div_mul_cancel (Rat.ne_of_gt mass')]; exact_mod_cast x
  have bounds := negative_tail (hn d) A B₀ H K (mass d) hH hK (by omega) (d:=d)
  change (K:Rat)*eval p k E≤1 at bounds
  have ref : eval p k E≤e := by
    apply Rat.le_of_mul_le_mul_left (c:=(K:Rat)) _ (by exact_mod_cast hK)
    rw [Rat.mul_comm (K:Rat) e]; exact Rat.le_trans bounds kpos
  apply Rat.le_trans (b:=eval p k E) _ ref
  apply eval_mono hp
  intro s bad
  apply Classical.byContradiction
  intro off
  apply bad
  have clos := near_mean (hn d) A B₀ H B (mass d) hH _ ep small budget s off
  have target := hm d (by omega)
  change Close _ ((N:Rat)*q*q*r) (μ d) at target
  change Close _ ((X s:Rat)*r) ((N:Rat)*q*q*r) at clos
  have smallY : (X s:Rat)≤(N:Rat) := by exact_mod_cast counts_le (hn d) s
  have YR := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right smallY rp) budget
  refine ⟨?_,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right YR rp) quad⟩
  obtain ⟨x,y⟩ := clos
  obtain ⟨z,w⟩ := target
  change Close e ((X s:Rat)*r) (μ d)
  unfold Close; grind

end Bootstrap.CornerEdges

namespace Bootstrap.CornerEdges
open Bernoulli ProductPolynomial Poisson

theorem edge_mean_eq (d n a b : Nat) (hn : 2≤n) (mass : 0<a+b) :
    (edgeTotal d:Rat)*healthyRate a b*healthyRate a b*interiorRate b (a+b) n =
      (edgeTotal d:Rat)*((b^n:Nat):Rat)/(((a+b)^n:Nat):Rat) := by
  let q := healthyRate a b
  let r := interiorRate b (a+b) n
  let S := ((a+b:Nat):Rat)
  let V := (((a+b)^(n-2):Nat):Rat)
  let W := (((a+b)^n:Nat):Rat)
  have sp : 0<S := by dsimp [S]; exact_mod_cast mass
  have vp : 0<V := by dsimp [V]; exact_mod_cast Nat.pow_pos (n:=n-2) mass
  have wp : 0<W := by dsimp [W]; exact_mod_cast Nat.pow_pos (n:=n) mass
  have qw : q*S=(b:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt sp)
  have rv : r*V=((b^(n-2):Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt vp)
  have fac (x : Nat) : x^(n-2)*x*x=x^n := by rw [←Nat.pow_succ,←Nat.pow_succ,show (n-2).succ.succ=n by omega]
  have wf : V*S*S=W := by dsimp [V,S,W]; exact_mod_cast fac (a+b)
  have bf : ((b^(n-2):Nat):Rat)*(b:Rat)*(b:Rat)=((b^n:Nat):Rat) := by exact_mod_cast fac b
  let N := (edgeTotal d:Rat)
  have rhs : (N*((b^n:Nat):Rat)/W)*W=N*((b^n:Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wp)
  change N*q*q*r=N*((b^n:Nat):Rat)/W
  have cmp : (N*q*q*r)*W=N*((b^n:Nat):Rat) := by
    rw [←wf,←bf,←qw,←rv]; grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ wp <;> rw [cmp,rhs] <;> exact Rat.le_refl

/-- Total-variation convergence of the actual empty-line count for varying
iid rational seed laws. The mean is Nqⁿ. Only an eventual positive lower
bound on the health probability is needed in addition to convergence of
this mean. -/
theorem poisson_from_edge_mean (n a b : Nat → Nat) (μ : Mean) (hn : ∀d, 2≤n d) (mass : ∀d, 0<a d+b d)
    (C : Nat) (health : ∃D, ∀d, D≤d → (1:Rat)≤(C:Rat)*healthyRate (a d) (b d))
    (mean : ∀e : Rat, 0<e → ∃D, ∀d, D≤d → Close e
      ((edgeTotal d:Rat)*((b d^(n d):Nat):Rat)/(((a d+b d)^(n d):Nat):Rat)) (μ.val d)) :
    ∀ e : Rat, 0<e → ∃ D, ∀ d, D≤d → ∀ E : Nat → Prop,
      Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length
        (fun s => E (emptyCount (hn d) s))) ((lawName μ E).val d) := by
  apply poisson_from_typical n a b μ hn mass
  apply endpoint_converges a b n hn mass (C*C*(μ.bound+1)) μ.val
  · obtain ⟨H,hH⟩ := health
    obtain ⟨M,hM⟩ := mean 1 (by decide)
    refine ⟨H+M,fun d hd => ?_⟩
    let q := healthyRate (a d) (b d)
    let r := interiorRate (b d) (a d+b d) (n d)
    let N := (edgeTotal d:Rat)
    have posr : 0≤r := rat_nonneg_ratio _ _ (Nat.pow_pos (mass d))
    have posN : 0≤N := Rat.natCast_nonneg
    have hp := hH d (by omega)
    change (1:Rat)≤(C:Rat)*q at hp
    have hp' := Rat.mul_le_mul_of_nonneg_left hp (Rat.le_trans (by decide : (0:Rat)≤1) hp)
    rw [Rat.mul_one] at hp'
    have sq := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hp hp') (Rat.mul_nonneg posN posr)
    have hm := (hM d (by omega)).1
    rw [←edge_mean_eq d (n d) (a d) (b d) (hn d) (mass d)] at hm
    have lim := (μ.range d).2
    change N*q*q*r≤μ.val d+1 at hm
    have mp : N*q*q*r≤(μ.bound:Rat)+1 := by grind
    have final := Rat.mul_le_mul_of_nonneg_left mp (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.natCast_nonneg (a:=C)))
    change N*r≤_
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    have trans : N*r≤(C:Rat)*C*(N*q*q*r) := by
      rw [Rat.mul_one] at sq
      calc
        _ ≤ _ := sq
        _ = _ := by grind
    exact Rat.le_trans trans final
  · intro e he
    obtain ⟨D,hD⟩ := mean e he
    exact ⟨D,fun d hd => by rw [edge_mean_eq d (n d) (a d) (b d) (hn d) (mass d)]; exact hD d hd⟩

end Bootstrap.CornerEdges
