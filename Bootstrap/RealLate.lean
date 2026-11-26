import Bootstrap.CompactLate
import Bootstrap.RealCritical

/-! The sharp torus late-infection formula at real densities. -/
namespace Bootstrap.LateInfections.Real
open ProductPolynomial Bernoulli Wallis RealCritical Multiscale

private theorem nat_cross {a b c d : Nat} (hb : 0<b) (hd : 0<d)
    (le : (a:Rat)/(b:Rat)≤(c:Rat)/(d:Rat)) : a*d≤c*b := by
  have bp : (0:Rat)<b := by exact_mod_cast hb
  have dp : (0:Rat)<d := by exact_mod_cast hd
  have h:=(ratio_mono bp dp).mp le
  exact_mod_cast h

/-- Every real density in the open subcritical interval has a rational
upper reference satisfying the same height condition, and all its rational
Cauchy approximants eventually satisfy the uniform compact bounds. -/
theorem compact_anchors (q : Name) (n : Nat→Nat) (pos : Above (Quotient.mk _ q) 0)
    (gap : RealDensity.StrictGap (Quotient.mk _ q) n) :
    ∃ A B H N, A<B ∧ 0<H ∧ StrictHeightGap A B n ∧ ∀ i, N≤i →
      ∃ a b, CompactLaw H a b ∧ (A+B)*a≤(a+b)*A ∧ q.val i=(a:Rat)/((a+b:Nat):Rat) := by
  obtain ⟨A,B,U,ab,base,gp,hi⟩:=RealDensity.anchor gap
  obtain ⟨lo,loPos,V,lower⟩:=above_rep q 0 pos
  have loUnit : lo≤1:=Rat.le_trans (lower V (Nat.le_refl _)) (q.unit V).2
  obtain ⟨l,m,lpos,leq⟩:=weights_of_rat (Rat.le_of_lt loPos) loUnit
  have lp : 0<l := by
    by_cases z : l=0
    · rw [z] at leq
      simp at leq
      grind
    · omega
  let H:=max (l+m) (A+B)
  have pH : 0<H:=Nat.lt_of_lt_of_le lpos (Nat.le_max_left ..)
  refine ⟨A,B,H,max U V,ab,pH,gp,?_⟩
  intro i ii
  obtain ⟨a,b,spos,eq⟩:=weights_of_rat (q.unit i).1 (q.unit i).2
  have lowR:=lower i (by omega)
  have highR:=hi i (by omega)
  rw [←leq,←eq] at lowR
  rw [←eq] at highR
  have low:=nat_cross lpos spos lowR
  have high:=nat_cross spos base highR
  have order : (A+B)*a≤(a+b)*A:=by simpa only [Nat.mul_comm] using high
  have lowerLaw : a+b≤H*a := by
    apply Nat.le_trans (Nat.le_mul_of_pos_left _ lp)
    apply Nat.le_trans low
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have aPos : 0<a := by by_cases z : a=0; simp [z] at lowerLaw; omega; omega
  have cross : a*B≤b*A := by
    simp only [Nat.mul_add,Nat.mul_comm A a,Nat.mul_comm A b] at high
    omega
  have strict : a<b := by
    by_cases s : b≤a
    · have m:=Nat.mul_le_mul_right A s
      have t:=Nat.mul_lt_mul_of_pos_left ab aPos
      omega
    · omega
  have upperLaw : a+b≤H*(b-a) := by
    have e : (a+b)*(B-A)≤(A+B)*(b-a) := by
      have id : a+(b-a)=b:=Nat.add_sub_of_le (Nat.le_of_lt strict)
      have id' : A+(B-A)=B:=Nat.add_sub_of_le (Nat.le_of_lt ab)
      rw [←id,←id'] at cross
      rw [Nat.mul_add,Nat.add_mul] at cross
      rw [←id,←id']
      simp only [Nat.add_sub_cancel_left]
      grind only
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<B-A by omega))
    exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
  exact ⟨a,b,⟨aPos,strict,lowerLaw,upperLaw⟩,order,eq.symm⟩

/-- Strict comparison to π for two rational quantities. -/
def wallisBelow (u v : Rat) : Prop :=
  ∃ m, u*((lower m).den:Rat)<v*((lower m).num:Rat)

private theorem cast_cut {u v : Nat} : BelowPi u v ↔ wallisBelow u v := by
  constructor <;> rintro ⟨m,h⟩ <;> exact ⟨m,by exact_mod_cast h⟩

private theorem scale_cut {u v f : Rat} (pos : 0<f) :
    wallisBelow (f*u) (f*v) ↔ wallisBelow u v := by
  constructor
  · rintro ⟨m,h⟩
    exact ⟨m,Rat.lt_of_mul_lt_mul_left (by simpa only [Rat.mul_assoc] using h) (Rat.le_of_lt pos)⟩
  · rintro ⟨m,h⟩
    exact ⟨m,by simpa only [Rat.mul_assoc] using Rat.mul_lt_mul_of_pos_left h pos⟩

private theorem pow_product (a b : Rat) (l : Nat) : (a*b)^l=a^l*b^l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Rat.pow_succ,Rat.pow_succ a,Rat.pow_succ b,ih]; grind only

theorem probability_cut {a b k l K J : Nat} (ha : 0<a) (hab : a<b)
    (E : Bits k→Prop) :
    let s:=a+b
    let rawDen:=b^2*s^k*(4*a*b)^l
    let rawNum:=2*a*(b-a)*weight a b k E*s^(2*l)
    let r:Rat:=(a:Rat)/(s:Rat)
    BelowPi (K*rawDen) (J*rawNum) ↔
      wallisBelow ((K:Rat)*((1-r)^2*(4*r*(1-r))^l))
        ((J:Rat)*(2*r*(1-2*r)*eval r k E)) := by
  let s:=a+b
  let z:Rat:=s
  let r:Rat:=(a:Rat)/z
  let W:Rat:=z^k
  let Z:Rat:=z^(2*l)
  let f:=W*Z*z^2
  let D:Rat:=(1-r)^2*(4*r*(1-r))^l
  let P:Rat:=2*r*(1-2*r)*eval r k E
  have hs : 0<s := by dsimp [s]; omega
  have zp : 0<z := by dsimp only [z]; exact_mod_cast hs
  have total : z=(a:Rat)+(b:Rat) := Rat.natCast_add ..
  have wp : z*r=(a:Rat) := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt zp)
  have wq : z*(1-r)=(b:Rat) := by grind only
  have sub : ((b-a:Nat):Rat)+(a:Rat)=b := by exact_mod_cast Nat.sub_add_cancel (Nat.le_of_lt hab)
  have wc : z*(1-2*r)=((b-a:Nat):Rat) := by grind only
  have cp : z^2*(4*r*(1-r))=(((4*a*b:Nat)):Rat) := by
    rw [Rat.natCast_mul,Rat.natCast_mul]
    grind only
  have ep : Z*(4*r*(1-r))^l=(((4*a*b)^l:Nat):Rat) := by
    have mul : Z=((z^2)^l) := by
      dsimp only [Z,z]
      rw [←Rat.natCast_pow,Nat.pow_mul,Rat.natCast_pow,Rat.natCast_pow]
    rw [mul,←pow_product,cp,Rat.natCast_pow]
  have mass : W*eval r k E=(weight a b k E:Rat):=eval_eq_weight a b k hs E
  have d : f*D=((b^2*s^k*(4*a*b)^l:Nat):Rat) := by
    simp only [Rat.natCast_mul,Rat.natCast_pow]
    change (W*Z*z^2)*((1-r)^2*(4*r*(1-r))^l)=(b:Rat)^2*W*((4:Rat)*a*b)^l
    have e : Z*(4*r*(1-r))^l=((4:Rat)*a*b)^l := by simpa only [Rat.natCast_pow,Rat.natCast_mul] using ep
    calc
      _ = (z*(1-r))^2*W*(Z*(4*r*(1-r))^l) := by grind only
      _ = _ := by rw [wq,e]
  have num : f*P=((2*a*(b-a)*weight a b k E*s^(2*l):Nat):Rat) := by
    simp only [Rat.natCast_mul,Rat.natCast_pow]
    change (W*Z*z^2)*(2*r*(1-2*r)*eval r k E)=2*(a:Rat)*((b-a:Nat):Rat)*(weight a b k E:Rat)*Z
    calc
      _ = 2*(z*r)*(z*(1-2*r))*(W*eval r k E)*Z := by grind only
      _ = _ := by rw [wp,wc,mass]
  have positive : 0<f:=Rat.mul_pos (Rat.mul_pos (Rat.pow_pos zp) (Rat.pow_pos zp)) (Rat.pow_pos zp)
  dsimp only
  rw [cast_cut,Rat.natCast_mul K,Rat.natCast_mul J,←d,←num]
  change wallisBelow ((K:Rat)*(f*D)) ((J:Rat)*(f*P)) ↔ wallisBelow ((K:Rat)*D) ((J:Rat)*P)
  have c (w v : Rat) : w*(f*v)=f*(w*v) := by grind only
  rw [c,c]
  exact scale_cut positive

/-- Sharp post-first-round asymptotic for an arbitrary real seed probability.
The Cauchy representative of the actual iid event probability and the
coefficient are compared uniformly in site, dimension and approximation
index. `wallisBelow u v` means `u < π v` for positive `v`. -/
theorem torus_late_infection_asymptotic (p : UnitReal) (pos : Above p 0) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : RealDensity.StrictGap p n) (K : Nat) (hK : 0<K)
    (q : Name) (rep : Quotient.mk _ q=p) :
    ∃ D N, ∀ d, D≤d → ∀ x : Site d (n d), ∀ i, N≤i →
      let r:=q.val i
      let E:=fun s=>AfterOne (seedSet s) x
      let l:=2*d-(if n d=3 then 1 else 0)
      let den:=(1-r)^2*(4*r*(1-r))^l
      let num:=2*r*(1-2*r)*(eventName q _ E).val i
      wallisBelow ((K:Rat)*den) (((K+1:Nat):Rat)*num) ∧
        ¬wallisBelow (((K+1:Nat):Rat)*den) ((K:Rat)*num) := by
  subst p
  obtain ⟨A,B,H,N,ab,hH,anchor,cover⟩:=compact_anchors q n pos gap
  obtain ⟨D,bound⟩:=compact_late_wallis A B H (Nat.le_of_lt ab) (by omega) hH n side anchor K hK
  refine ⟨D,N,?_⟩
  intro d hd x i hi
  obtain ⟨a,b,law,order,rat⟩:=cover i hi
  let E:=fun s=>AfterOne (seedSet s) x
  let l:=2*d-(if n d=3 then 1 else 0)
  have raw:=bound a b law order d hd x
  let k:=(sites (n d) d).length
  have eqk : k=(n d)^d:=sites_length .. 
  have bridge (I J : Nat):=probability_cut (a:=a) (b:=b) (k:=k) (l:=l) (K:=I) (J:=J) law.pos law.subcritical E
  dsimp only at bridge raw ⊢
  simp only [←eqk] at raw
  rw [eventName_val,rat]
  exact ⟨(bridge K (K+1)).mp raw.1,fun h=>raw.2 ((bridge (K+1) K).mpr h)⟩

end Bootstrap.LateInfections.Real
