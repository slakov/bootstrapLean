import Bootstrap.ShiftedGain
import Bootstrap.GainPopulation

/-! Likelihood of a shifted outward gain at the compensated threshold.
All variances and losses are scaled by the squared Bernoulli denominator. -/
namespace Bootstrap.CompensatedGain

open FineInversion FineSchedule FineScale GainPopulation
open FineGain LogLikelihood LogScale

/-- The deviation after depletion either comes from rounding the mean
or from the initial excess reduced by the scheduled shift. -/
theorem displacement (a b N M r0 s z u : Nat) (hd : 0<a+b) (depleted : N≤M+u-1)
    (hU : 1≤u) (total : R a b M r0 s z+(M-R a b M r0 s z)=M)
    (high : a*(M-R a b M r0 s z)≤b*R a b M r0 s z) :
    let rr := R a b M r0 s z
    let G := b*rr-a*(M-rr)
    let X := (a+b)*r0-a*N
    G≤(a+b)*u ∨ G+(a+b)*A s*z≤X+(a+b)*u := by
  intro rr G X
  let D := a+b
  let t := M-rr
  have e : G+a*M=D*rr := by
    have eq : G+a*t=b*rr := Nat.sub_add_cancel high
    change rr+t=M at total
    rw [←total]; dsimp only [D]; grind
  let B := ceilQuot (a*M) D
  have bnd : D*B≤a*M+D := by
    have q := Nat.div_mul_le_self (a*M+(D-1)) D
    change B*D≤a*M+(D-1) at q
    rw [Nat.mul_comm]; omega
  have linear : a*N≤a*M+D*u := by
    have h := Nat.mul_le_mul_left a (by omega : N≤M+u)
    have da : a≤D := by dsimp [D]; omega
    have f := Nat.mul_le_mul_right u da
    rw [Nat.mul_add] at h; omega
  have du : D≤D*u := Nat.le_mul_of_pos_right _ (by omega)
  change G≤D*u ∨ G+D*A s*z≤X+D*u
  by_cases small : r0-A s*z≤B
  · left
    have eq : rr=B := Nat.max_eq_right small
    rw [eq] at e; omega
  · right
    have big : B<r0-A s*z := by omega
    have eq : rr=r0-A s*z := Nat.max_eq_left (Nat.le_of_lt big)
    have rs : rr+A s*z=r0 := by rw [eq]; omega
    have num := congrArg (D*·) rs
    change D*(rr+A s*z)=D*r0 at num
    rw [Nat.mul_add,←Nat.mul_assoc] at num
    have x : D*r0 ≤ X+a*N := by dsimp only [X,D]; omega
    omega

private theorem shifted_rate (N M a b r0 s z u C : Nat)
    (hr : 0<R a b M r0 s z) (ht : 0<M-R a b M r0 s z)
    (ha : 0<a) (hb : 0<b) (hM : M≤N) (hC : 1≤C) (hu : 1≤u)
    (hA : 0<A s) (comp : N≤2*M)
    (depleted : N≤M+u-1)
    (above : a*(M-R a b M r0 s z) ≤ b*R a b M r0 s z)
    (room : 2*(C+4*z)≤L s)
    (scale : 32*N*a*b≤(a+b)^2*(A s)^2*L s)
    (start : ((a+b)*r0-a*N)^2≤a*b*N*(L s-C))
    (error : (2*((a+b)*r0-a*N)+(a+b)*u)*u*(a+b)≤N*a*b)
    (lost : (N-M)*L s≤N) :
    let rr := R a b M r0 s z
    let G := b*rr-a*(M-rr)
    2*((G:Rat)^2/(2*(M:Rat)*a*b))≤(L s:Rat)-C-4*(z:Rat)+4 := by
  intro rr G
  let X := (a+b)*r0-a*N
  let D := a+b
  let As := D*A s
  let us := D*u
  let v := M*a*b
  let V := N*a*b
  have mpos : 0<M := by omega
  have vpos : 0<v := Nat.mul_pos (Nat.mul_pos mpos ha) hb
  have vv : v≤V := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
  have vv' : V≤2*v := by
    simpa [v,V,Nat.mul_assoc] using Nat.mul_le_mul_right b (Nat.mul_le_mul_right a comp)
  have apos : 0<As := Nat.mul_pos (by dsimp [D]; omega) hA
  have upos : 1≤us := Nat.mul_pos (by dsimp [D]; omega : 0<D) hu
  have sc : 32*V≤As*As*L s := by
    simpa only [V,As,D,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using scale
  have st : X*X≤V*(L s-C) := by
    simpa only [X,V,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using start
  have er : (2*X+us)*us≤V := by
    simpa only [X,us,D,V,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using error
  have diff : V-v=(N-M)*a*b := by simp [V,v,Nat.sub_mul]
  have ls : (V-v)*L s≤V := by
    rw [diff]; simpa only [V,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
      Nat.mul_le_mul_right b (Nat.mul_le_mul_right a lost)
  have total : rr+(M-rr)=M := Nat.add_sub_of_le (by change 0<M-rr at ht; omega)
  have disp := displacement a b N M r0 s z u (by omega) depleted hu total above
  have sh : (G:Rat)≤(us:Rat) ∨ (G:Rat)≤(X:Rat)-(As:Rat)*z+us := by
    rcases disp with h|h
    · exact Or.inl (by exact_mod_cast h)
    · right
      have h' : (G:Rat)+(As:Rat)*z≤(X:Rat)+us := by exact_mod_cast h
      grind
  have vc : (V:Rat)-(v:Rat)=((V-v:Nat):Rat) := by
    have eq : ((V-v:Nat):Rat)+(v:Rat)=V := by exact_mod_cast Nat.sub_add_cancel vv
    grind
  have lc : (L s:Rat)-(C:Rat)=((L s-C:Nat):Rat) := by
    have eq : ((L s-C:Nat):Rat)+(C:Rat)=L s := by exact_mod_cast Nat.sub_add_cancel (by omega : C≤L s)
    grind
  have quad := shifted_square (V:=(V:Rat)) (v:=(v:Rat)) (L:=(L s:Rat)) (C:=(C:Rat)) (A:=(As:Rat))
    (X:=(X:Rat)) (z:=(z:Rat)) (u:=(us:Rat)) (D:=(G:Rat))
    (by exact_mod_cast vpos) (by exact_mod_cast vv) (by exact_mod_cast vv')
    (by exact_mod_cast apos) Rat.natCast_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    (by exact_mod_cast upos) (by exact_mod_cast room) (by exact_mod_cast hC)
    (by exact_mod_cast sc) (by rw [lc]; exact_mod_cast st) (by exact_mod_cast er)
    (by rw [vc]; exact_mod_cast ls) sh
  have vnat : (v:Rat)=(M:Rat)*a*b := by simp [v]
  have vp := Rat.natCast_pos.mpr vpos
  have dd : 0<2*(M:Rat)*a*b := by grind
  have den := Rat.div_mul_cancel (a:=(G:Rat)^2) (Rat.ne_of_gt dd)
  apply Rat.not_lt.mp
  intro bad
  have h := Rat.mul_lt_mul_of_pos_right bad vp
  grind


/-- Finite shifted tail estimate with a bounded cubic error in the Gaussian expansion. -/
theorem likelihood (N M a b r0 s z u K : Nat)
    (ha : 0<a) (hb : 0<b) (hs : 0<s) (hK : 0<K) (hM : M≤N)
    (hr : 0<R a b M r0 s z) (ht : 0<M-R a b M r0 s z)
    (high : a*(M-R a b M r0 s z)≤b*R a b M r0 s z)
    (hu : 1≤u) (hA : 0<A s) (comparable : N≤2*M) (depleted : N≤M+u-1)
    (room : 2*((2*cost K+24)+4*z)≤L s)
    (scale : 32*N*a*b≤(a+b)^2*(A s)^2*L s)
    (start : ((a+b)*r0-a*N)^2≤a*b*N*(L s-(2*cost K+24)))
    (error : (2*((a+b)*r0-a*N)+(a+b)*u)*u*(a+b)≤N*a*b)
    (lost : (N-M)*L s≤N) :
    let r := R a b M r0 s z
    let t := M-r
    let G := b*r-a*t
    G≤M*a → 2*G≤M*b →
    3*(M:Rat)*(((G:Rat)/((M*a:Nat):Rat))^3+((G:Rat)/((M*b:Nat):Rat))^3)≤1 →
    2^z*cost K*((r*(a+b))^r*(t*(a+b))^t)≤(root s+1)*((M*a)^r*(M*b)^t) := by
  intro r t G gu gl cubic
  have htot : r+t=M := Nat.add_sub_of_le (by change 0<M-r at ht; omega)
  have hmpos : 0<M := by omega
  let mesh := 2*M+1
  have hp : 0<mesh := by dsimp [mesh]; omega
  have ratM : (mesh:Rat)=2*(M:Rat)+1 := by simp [mesh]
  have inv := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr hp))
  have er : (2*(M:Rat)+1)*(1/(mesh:Rat))=1 := by rw [←ratM,Rat.mul_comm]; exact inv
  have gm := gaussian_mesh mesh a b r t hp ha hb hr ht high
  dsimp only at gm
  rw [htot] at gm
  have ub := (gm gu gl).2
  have quad := shifted_rate N M a b r0 s z u (2*cost K+24) hr ht ha hb hM (by omega)
    hu hA comparable depleted high room scale start error lost
  let q := (G:Rat)^2/(2*(M:Rat)*a*b)+2
  let U := (r*(a+b))^r*(t*(a+b))^t
  let V := (M*a)^r*(M*b)^t
  have hU : 0<U := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hr (by omega))) (Nat.pow_pos (Nat.mul_pos ht (by omega)))
  have hV : 0<V := Nat.mul_pos (Nat.pow_pos (Nat.mul_pos hmpos ha)) (Nat.pow_pos (Nat.mul_pos hmpos hb))
  apply likelihood_budget hp hs (Nat.mul_pos (by decide) (Nat.pow_pos hK) : 0<cost K) hU hV q
  · change meshLog mesh U-meshLog mesh V ≤ (G:Rat)^2/(2*(M:Rat)*a*b)+
        (3*(M:Rat)*(((G:Rat)/((M*a:Nat):Rat))^3+((G:Rat)/((M*b:Nat):Rat))^3)+(2*(M:Rat)+1)*(1/(mesh:Rat))) at ub
    rw [er] at ub; dsimp only [q]; grind
  · change 2*((G:Rat)^2/(2*(M:Rat)*a*b)) ≤ (L s:Rat)-((2*cost K+24:Nat):Rat)-4*(z:Rat)+4 at quad
    simp only [Rat.natCast_mul,Rat.natCast_add] at quad
    change _≤(L s:Rat)
    change 2*((G:Rat)^2/(2*(M:Rat)*a*b)+2)+4*(z:Rat)+2*(cost K:Rat)+10≤(L s:Rat)
    revert quad
    generalize (G:Rat)^2/(2*(M:Rat)*a*b)=qval
    generalize (cost K:Rat)=cval
    generalize (L s:Rat)=lval
    generalize (z:Rat)=zval
    exact (by intro h; grind : 2*qval ≤ lval-(2*cval+24)-4*zval+4 → 2*(qval+2)+4*zval+2*cval+10 ≤ lval)

end Bootstrap.CompensatedGain
