import Bootstrap.FineLower
import Bootstrap.LogLikelihood
import Bootstrap.FineInversion
import Bootstrap.UniformLower

/-! The compensated lower threshold from the five-generation test, using
the harmonic integer logarithm and the exact tilted binomial estimate. -/
namespace Bootstrap.FineLowerBalance
open Bernoulli FineLower LogLikelihood LogScale FineInversion

private theorem log_mul_cap {c d e : Nat} (hc : 0<c) (hd : 0<d) (he : 0<e) (less : e≤c*d) :
    logFloor e ≤ logFloor c + logFloor d + 4 := by
  have m := harmonic_mono less
  have comp : meshLog 1 e ≤ meshLog 1 (c*d) := by dsimp [meshLog]; simp only [Nat.one_mul]; grind
  have high := (log_mul 1 c d (by decide) hc hd).2
  have l := (mesh_floor_bounds 1 e (by decide) he).1
  have u := (mesh_floor_bounds 1 c (by decide) hc).2
  have v := (mesh_floor_bounds 1 d (by decide) hd).2
  have hh : (logFloor e:Rat) ≤ (logFloor c:Rat)+(logFloor d:Rat)+4 := by
    rw [show (1:Rat)/((1:Nat):Rat)=1 by decide +kernel] at high; grind
  exact_mod_cast hh

private theorem mass_to_leaf {a b d H s r t w P cutoff : Nat} (hr : 0<r) (ht : 0<t)
    (hw : 0<w) (hp : 0<P) (fit : w≤t) (var : (2*w*w)*(r+t)≤r*t)
    (N : r+t=2*d-H) (cut : r ≤ cutoff)
    (gap : 0<b*r-a*t)
    (decay : P*((r+t)^(r+t)*(a^r*b^t)) ≤ (r^r*t^t)*(a+b)^(r+t))
    (pref : 2*b*r*d ≤ s*(b*r-a*t)*w*P) :
    d*(b*binomialTailWeight a b (2*d-H) cutoff) ≤ s*(a+b)^(2*d-H+1) := by
  let J := r+t
  let G := b*r-a*t
  let M := r^r*t^t
  let V := J^J*(a^r*b^t)
  let B := binomialTailWeight a b J r
  have bound : G*w*M*B ≤ (2*b*r)*V := by
    exact Nat.le_trans (ModerateTail.tilted_tail_upper a b r t w hw fit var) (Nat.le_of_eq (by dsimp [V,J]; ac_rfl))
  have shrink : binomialTailWeight a b (2*d-H) (cutoff) ≤ B := by
    rw [←N]; exact weight_mono (fun _ h => Nat.le_trans cut h)
  apply Nat.le_trans (Nat.mul_le_mul_left d (Nat.mul_le_mul_left b shrink))
  have common : 0<(G*w*M)*P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos gap hw)
    (Nat.mul_pos (Nat.pow_pos hr) (Nat.pow_pos ht))) hp
  apply Nat.le_of_mul_le_mul_right _ common
  rw [←N]
  calc
    _ = (G*w*M*B)*(d*b*P) := by ac_rfl
    _ ≤ ((2*b*r)*V)*(d*b*P) := Nat.mul_le_mul_right _ bound
    _ = (2*b*r*d)*b*(P*V) := by ac_rfl
    _ ≤ (s*G*w*P)*(a+b)*(M*(a+b)^J) := Nat.mul_le_mul (Nat.mul_le_mul pref (by omega)) decay
    _ = _ := by dsimp only [J]; rw [Nat.pow_succ]; ac_rfl

theorem square_window (B : Nat) :
    ∃ D, ∀ d, D≤d →
      let s := shiftScale d
      let L := logFloor d
      1≤L ∧ B≤L ∧ B*L≤s ∧ s^2*L≤4*d ∧ d≤16*(s^2*L) ∧ B≤root d := by
  obtain ⟨D,hD⟩ := shift_budgets (8*B+8)
  obtain ⟨D₁,h₁⟩ := diverges (B+1)
  refine ⟨D+D₁+B^2+16,?_⟩
  intro d hd s L
  have dn : d≠0 := by omega
  obtain ⟨_,_,_,_,rare,_,left,right⟩ := hD d (by omega)
  have hL : B+1≤L := h₁ _ (by omega)
  let j := d.log2
  have lo := (two_bounds j).1
  have up := (two_bounds (j+1)).2
  have mon := harmonic_mono (Nat.log2_self_le dn)
  have ant := harmonic_mono (Nat.le_of_lt (Nat.lt_log2_self (n:=d)))
  have f := floor_range d
  have m1 : (j:Rat)+1 ≤ 2*((L:Rat)+1) := by grind
  have m2 : (L:Rat)≤(j:Rat)+2 := by simp only [Rat.natCast_add] at up; grind
  have q1 : j+1≤2*(L+1) := by exact_mod_cast m1
  have q2 : L≤j+2 := by exact_mod_cast m2
  change s*s*(j+1)≤2*d at left
  change d≤4*(s*s*(j+1)) at right
  change (8*B+8)*(d*d)≤s^5/2 at rare
  have lower : s^2*L≤4*d := by
    calc _ ≤ (s*s)*(2*(j+1)) := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (by omega)
         _ = 2*(s*s*(j+1)) := by ac_rfl
         _ ≤ _ := by omega
  have upper : d≤16*(s^2*L) := by
    rw [Nat.pow_two]
    calc _ ≤ _ := right
         _ ≤ 4*(s*s*(4*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
         _ = _ := by rw [show (16:Nat)=4*4 by decide]; ac_rfl
  have enough : B*L≤s := by
    have ss : 0<s^4 := Nat.pow_pos (by have := (hD d (by omega)).2.1; omega)
    apply Nat.le_of_mul_le_mul_right _ ss
    have base : (s*s*(j+1))^2 ≤ (2*d)^2 := Nat.pow_le_pow_left left 2
    have p : L≤2*((j+1)*(j+1)) := by
      have h := Nat.le_mul_of_pos_right (j+1) (by omega : 0<j+1); omega
    calc
      _ ≤ (B*(2*((j+1)*(j+1))))*s^4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
      _ = (2*B)*(s*s*(j+1))^2 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
      _ ≤ (2*B)*(2*d)^2 := Nat.mul_le_mul_left _ base
      _ = (8*B)*(d*d) := by rw [Nat.pow_two,show (8:Nat)=2*2*2 by decide]; ac_rfl
      _ ≤ (8*B+8)*(d*d) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ s^5 := Nat.le_trans rare (Nat.div_le_self _ _)
      _ = s*s^4 := by rw [Nat.pow_succ,Nat.mul_comm]
  exact ⟨by omega,by omega,enough,lower,upper,root_le_iff.mpr (by omega)⟩

private theorem gap_scale_lower {K Z a b d N s L G : Nat} (za : Z≤K*a) (zb : Z≤K*b)
    (dim : d≤N) (scale : d≤16*(s^2*L)) (level : N*a*b*L≤G^2) :
    Z*d≤4*K*s*G := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  have p : Z^2≤K^2*(a*b) := by
    rw [Nat.pow_two,Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul za zb) (Nat.le_of_eq (by ac_rfl))
  calc _ = Z^2*(d*d) := by rw [Nat.mul_pow,Nat.pow_two d]
       _ ≤ (K^2*(a*b))*(N*(16*(s^2*L))) := Nat.mul_le_mul p (Nat.mul_le_mul dim scale)
       _ = (4*K*s)^2*(N*a*b*L) := by simp only [Nat.mul_pow,Nat.pow_two 4]; rw [show 4*4=16 by decide]; ac_rfl
       _ ≤ (4*K*s)^2*G^2 := Nat.mul_le_mul_left _ level
       _ = _ := (Nat.mul_pow ..).symm

private theorem prefix_bound {d N a b Z s L c : Nat} (nz : 0<Z) (ss : 0<s) (lc : 0<L)
    (az : a≤Z) (bz : b≤Z) (dim : N≤2*d) (scale : d≤16*(s^2*L)) (comp : c≤L) :
    (root (N*a*b*(L+c))+1)+Z ≤ 10*Z*s*L := by
  have lim : N*a*b*(L+c) ≤ (8*Z*s*L)^2 := by
    calc _ ≤ ((2*(16*(s^2*L)))*Z*Z)*(2*L) := Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans dim (Nat.mul_le_mul_left _ scale)) az) bz) (by omega)
         _ = _ := by grind
  have h := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (Nat.le_trans (root_spec _).1 lim)
  have zcap : Z≤Z*s*L := Nat.le_trans (Nat.le_mul_of_pos_right _ ss) (Nat.le_mul_of_pos_right _ lc)
  have e1 : 8*Z*s*L=8*(Z*s*L) := by ac_rfl
  have e2 : 10*Z*s*L=10*(Z*s*L) := by ac_rfl
  omega

private theorem prefactor_windows (K d x w P : Nat) (hk : 0<K) (big : 16*K≤x)
    (spec : x^2≤d ∧ d<(x+1)^2) (ww : w=x/(8*K)) (pp : P=(4096*K^2)*(x+1)) :
    0<w ∧ 0<P ∧ (8*K)*w≤x ∧ 32*K*d≤w*P ∧ P^2≤(4*(4096*K^2)^2)*d := by
  have hK : 0<8*K := by omega
  have small : (8*K)*w≤x := by rw [ww]; exact Nat.mul_div_le _ _
  have upper : x < 8*K*(w+1) := by rw [ww]; exact Nat.lt_mul_div_succ _ hK
  have wp : 0<w := by rw [ww]; exact (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hi : x≤16*K*w := by
    have h := Nat.mul_le_mul_left (8*K) (show w+1≤2*w by omega)
    exact Nat.le_trans (Nat.le_of_lt upper) (Nat.le_trans h (Nat.le_of_eq (by rw [show (16:Nat)=8*2 by decide]; ac_rfl)))
  have high : (x+1)^2 ≤ 4*x^2 := by
    have e := Nat.pow_le_pow_left (by omega : x+1≤2*x) 2
    simpa only [Nat.mul_pow,show (2:Nat)^2=4 by decide] using e
  have ppos : 0<P := by rw [pp]; exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)) (Nat.succ_pos _)
  refine ⟨wp,ppos,small,?_,?_⟩
  · calc _ ≤ 32*K*(4*x^2) := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt spec.2) high)
         _ = 128*K*x*x := by rw [show (128:Nat)=32*4 by decide,Nat.pow_two]; ac_rfl
         _ ≤ 128*K*(16*K*w)*(x+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (Nat.le_succ x)
         _ = w*((2048*K^2)*(x+1)) := by rw [show (2048:Nat)=128*16 by decide,Nat.pow_two]; ac_rfl
         _ ≤ _ := by rw [pp]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · rw [pp,Nat.mul_pow]
    calc _ ≤ (4096*K^2)^2*(4*d) := Nat.mul_le_mul_left _ (Nat.le_trans high (Nat.mul_le_mul_left _ spec.1))
         _ = _ := by ac_rfl

private theorem variance_width {K N d r t x w : Nat}
    (hk : 0<K) (sum : N=r+t) (small : (8*K)*w≤x) (sq : x^2≤d) (upper : N≤2*d)
    (lowR : d≤2*K*r) (lowT : d≤2*K*t) :
    (2*w*w)*N≤r*t := by
  have pos : 0<(2*K)^2 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ pos
  have wx := Nat.le_trans (Nat.pow_le_pow_left small 2) sq
  have sqs : (2*K)^2*(4*w*w) ≤ d := by
    apply Nat.le_trans _ wx
    have rK : 4*K≤8*K := by omega
    calc _ = (4*K*w)^2 := by grind
         _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ rK) 2
  calc _ ≤ (2*K)^2*((2*w*w)*(2*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
       _ = ((2*K)^2*(4*w*w))*d := by grind
       _ ≤ d*d := Nat.mul_le_mul_right _ sqs
       _ ≤ (2*K*r)*(2*K*t) := Nat.mul_le_mul lowR lowT
       _ = _ := by rw [Nat.pow_two]; ac_rfl

private theorem offset_squared (K : Nat) (hk : 0<K) :
    (logFloor (4*(4096*K^2)^2)+12)^2≤65536*K := by
  let j := K.log2
  have upper : K≤2^(j+1) := Nat.le_of_lt Nat.lt_log2_self
  have count : 4*(4096*K^2)^2≤2^(26+4*(j+1)) := by
    calc _ ≤ 4*(4096*(2^(j+1))^2)^2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)) 2)
         _ = 2^(26+4*(j+1)) := by
           rw [show (4096:Nat)=2^12 by decide,show (4:Nat)=2^2 by decide,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_mul,←Nat.pow_add]
           congr 1; omega
  have h := harmonic_mono count
  have gap := (two_bounds (26+4*(j+1))).2
  have fl := (floor_range (4*(4096*K^2)^2)).1
  have hj : (logFloor (4*(4096*K^2)^2):Rat)≤(26+4*(j+1):Nat)+1 := by grind
  have l : logFloor (4*(4096*K^2)^2)≤26+4*(j+1)+1 := by exact_mod_cast hj
  have poly : (j+1)^2≤16*2^j := by
    by_cases hj : 4≤j
    · have e := Absorb.square_le_two_pow j hj
      have h2 := Nat.pow_le_pow_left (by omega : j+1≤2*j) 2
      rw [Nat.mul_pow,show (2:Nat)^2=4 by decide,Nat.pow_two j] at h2
      omega
    · have small := Nat.pow_le_pow_left (by omega : j+1≤4) 2
      have po := Nat.two_pow_pos j
      change (j+1)^2≤16 at small; omega
  calc _ ≤ (64*(j+1))^2 := Nat.pow_le_pow_left (by omega) 2
       _ = 4096*(j+1)^2 := by rw [Nat.mul_pow,show (64:Nat)^2=4096 by decide]
       _ ≤ 4096*(16*2^j) := Nat.mul_le_mul_left _ poly
       _ = 65536*2^j := by rw [show (65536:Nat)=4096*16 by decide,Nat.mul_assoc]
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))

private theorem uniform_root_cost {K Z a b d N s L c : Nat} (az : a≤Z) (bz : b≤Z)
    (effective : (K-1)*a≤Z) (comp : c^2≤65536*K) (hk : 0<K)
    (dmax : N≤2*d) (scale : d≤16*(s^2*L)) :
    root (N*a*b*(L+c))≤(root (N*a*b*L)+1)+(4096*Z*s) := by
  let y := root (N*a*b*L)+1
  let D := 4096*Z*s
  have kap : K*a≤2*Z := by
    have eq : K*a=(K-1)*a+a := by rw [←Nat.succ_mul,show (K-1).succ=K by omega]
    omega
  have rel : c^2*(a*b)≤131072*Z^2 := by
    calc _ ≤ (65536*K)*(a*b) := Nat.mul_le_mul_right _ comp
         _ = 65536*((K*a)*b) := by ac_rfl
         _ ≤ 65536*((2*Z)*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul kap bz)
         _ = _ := by rw [Nat.pow_two,show (131072:Nat)=65536*2 by decide]; ac_rfl
  have two : N*c^2*(a*b)≤L*D^2 := by
    calc _ = N*(c^2*(a*b)) := by ac_rfl
         _ ≤ (2*(16*(s^2*L)))*(131072*Z^2) :=
           Nat.mul_le_mul (Nat.le_trans dmax (Nat.mul_le_mul_left _ scale)) rel
         _ = 4194304*(L*(Z*s)^2) := by rw [show (4194304:Nat)=2*16*131072 by decide,Nat.mul_pow]; ac_rfl
         _ ≤ (4096^2)*(L*(Z*s)^2) := Nat.mul_le_mul_right _ (by decide)
         _ = _ := by dsimp only [D]; rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]; ac_rfl
  have layer : N*a*b*c ≤ y*D := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc _ = (N*a*b)*(N*c^2*(a*b)) := by rw [Nat.pow_two,Nat.pow_two]; ac_rfl
         _ ≤ (N*a*b)*(L*D^2) := Nat.mul_le_mul_left _ two
         _ = (N*a*b*L)*D^2 := by ac_rfl
         _ ≤ y^2*D^2 := Nat.mul_le_mul_right _ (Nat.le_of_lt (root_spec _).2)
         _ = _ := (Nat.mul_pow ..).symm
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_trans (root_spec _).1
  rw [Nat.mul_add]
  have m : N*a*b*L≤y^2 := Nat.le_of_lt (root_spec _).2
  change _≤(y+D)^2
  exact Nat.le_trans (Nat.add_le_add m layer) (by simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]; omega)

/-- The compensated lower balance suffices for the single binomial test
at all large dimensions uniformly over densities in `[1/K,1/2]`. The
leading square root uses the unrounded variance and the integer natural
logarithm. The square root is rounded down to an integer. -/
private theorem leaf_at_effective (K : Nat) (hk : 0<K) :
    ∃ D, ∀ d H a b extra, D≤d → H≤d → 0<a → a≤b → a+b≤K*a → (K-1)*a≤a+b →
      let N := 2*d-H
      let s := shiftScale d
      let L := logFloor d
      a*N+root (N*a*b*L)+(5000*(a+b)*s)+extra*(a+b)≤(a+b)*(d-H) →
        d*(b*binomialTailWeight a b N (d-5*(10+64*s)-10-extra-H)) ≤ s*(a+b)^(N+1) := by
  let p₀ := 4096*K^2
  let c := logFloor (4*p₀^2)+12
  let B := c+192*(40*K)^3+80*K+16*K+2
  obtain ⟨D,window⟩ := square_window B
  refine ⟨D,?_⟩
  intro d H a b extra hd hH ha half lower effective N s L balance
  have hD := window d hd
  obtain ⟨lp,lb,room,low,up,root_big⟩ := hD
  change 1≤L at lp
  change B≤L at lb
  change B*L≤s at room
  change s^2*L≤4*d at low
  change d≤16*(s^2*L) at up
  have Bpos : 0<B := by dsimp [B]; omega
  have Bsmall : B≤s := Nat.le_trans (Nat.le_mul_of_pos_right _ lp) room
  have sp : 0<s := by omega
  have dp : 0<d := by have := low; have h := Nat.mul_pos (Nat.pow_pos sp (n:=2)) lp; omega
  have dN : d≤N := by dsimp [N]; omega
  have Nd : N≤2*d := Nat.sub_le _ _
  have Np : 0<N := by omega
  let Z := a+b
  have za : a≤Z := by dsimp [Z]; omega
  have zb : b≤Z := by dsimp [Z]; omega
  have hb : 0<b := by omega
  have zp : 0<Z := by omega
  have zk : Z≤K*b := Nat.le_trans lower (Nat.mul_le_mul_left _ half)
  let h := root (N*a*b*(L+c))+1
  let r := (a*N+h)/Z + 1
  have rpos : 0<r := Nat.zero_lt_succ _
  have rZ : a*N+h < r*Z := by
    have t := Nat.lt_mul_div_succ (a*N+h) zp
    simpa only [r,Nat.mul_comm Z] using t
  have rTop : r*Z≤a*N+h+Z := by
    dsimp [r]; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have csmall : c≤L := by dsimp [B] at lb; omega
  have hbig : h+Z≤10*Z*s*L := prefix_bound zp sp lp za zb Nd up csmall
  let G := r*Z-a*N
  have hgap : h≤G := by dsimp [G]; omega
  have gpos : 0<G := by have hp : 0<h := Nat.zero_lt_succ _; omega
  have gwide : G*s≤40*Z*d := by
    have mid : G≤10*Z*s*L := by dsimp [G]; omega
    calc _ ≤ (10*Z*s*L)*s := Nat.mul_le_mul_right _ mid
         _ = (10*Z)*(s^2*L) := by rw [Nat.pow_two]; ac_rfl
         _ ≤ (10*Z)*(4*d) := Nat.mul_le_mul_left _ low
         _ = _ := by rw [show (40:Nat)=10*4 by decide]; ac_rfl
  have cheap (x : Nat) (bound : Z≤K*x) : G*s≤(40*K)*(N*x) := by
    apply Nat.le_trans gwide
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 40 bound) dN
    exact Nat.le_trans h (Nat.le_of_eq (by ac_rfl))
  have ga := cheap a lower
  have gb := cheap b zk
  have width : 80*K≤s := by dsimp [B] at Bsmall; omega
  have sA : G≤N*a := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<40*K)
    exact Nat.le_trans (by rw [Nat.mul_comm (40*K)]; exact Nat.mul_le_mul_left _ (by omega)) ga
  have sB : 2*G≤N*b := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<40*K)
    calc _ = G*(80*K) := by rw [show (80:Nat)=40*2 by decide]; ac_rfl
         _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_left _ width) gb
  have eqG : r*Z=a*N+G := by dsimp [G]; omega
  have rN : r<N := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Z)
    have e : Z*N=a*N+N*b := by dsimp [Z]; grind
    rw [Nat.mul_comm N Z,e,eqG]; omega
  let t := N-r
  have total : r+t=N := by dsimp [t]; omega
  have tpos : 0<t := by dsimp [t]; omega
  have ex : G+a*t=b*r := by
    have eq₁ := congrArg (a*·) total
    dsimp [Z] at eqG; grind
  have high : a*t≤b*r := by omega
  have castG : b*r-a*t=G := by omega
  have good : G^2 ≥ N*a*b*(L+c) := Nat.le_trans (Nat.le_of_lt (root_spec _).2) (Nat.pow_le_pow_left hgap 2)
  have gu : Z*d≤4*K*s*G := gap_scale_lower lower zk dN up (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right L c)) good)
  have base := uniform_root_cost (Z:=Z) (K:=K) (c:=c) za zb effective (offset_squared K hk) hk Nd up
  have affordable : h≤root (N*a*b*L)+(4096*Z*s)+2 := by
    dsimp only [h]; omega
  have cutoff : r ≤ d-5*(10+64*s)-10-extra-H := by
    apply Nat.le_of_mul_le_mul_right _ zp
    have loss : Z*(5*(10+64*s)+10+1) ≤ 381*Z*s := by
      have sc := Nat.le_mul_of_pos_right Z sp
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
      grind
    have main : a*N+root (N*a*b*L)+5000*Z*s+extra*Z ≤ Z*(d-H) := balance
    have eqC : 5000*Z*s=4096*Z*s+904*Z*s := by grind
    have gz : 0<Z*s := Nat.mul_pos zp sp
    have all : r*Z+(5*(10+64*s)+10)*Z+extra*Z≤(d-H)*Z := by
      rw [Nat.mul_comm (d-H)]
      rw [eqC] at main
      rw [Nat.mul_comm Z (5*(10+64*s)+10+1),Nat.succ_mul] at loss
      have slack : 381*Z*s=381*(Z*s) := by ac_rfl
      have slack' : 904*Z*s=904*(Z*s) := by ac_rfl
      omega
    rw [show d-5*(10+64*s)-10-extra-H=(d-H)-(5*(10+64*s)+10+extra) by omega,Nat.sub_mul,Nat.add_mul (5*(10+64*s)+10) extra Z]; omega
  let x := root d
  let w := x/(8*K)
  let P := p₀*(x+1)
  have ⟨wp,pp,wx,stretch,ps⟩ := prefactor_windows K d x w P hk
    (by dsimp only [B] at root_big; omega) (root_spec d) rfl rfl
  have lr : d≤2*K*r := by
    have lo : a*N≤r*Z := by omega
    have hi := Nat.mul_le_mul_left r lower
    have scale : r*(K*a)=a*(K*r) := by ac_rfl
    have h := Nat.le_of_mul_le_mul_left (Nat.le_trans lo (scale ▸ hi)) ha
    exact Nat.le_trans dN (Nat.le_trans h (Nat.mul_le_mul_right r (by omega)))
  have lt : d≤2*K*t := by
    have eq2 : t*Z+G=N*b := by dsimp [Z] at *; grind
    have e := Nat.mul_le_mul_left t zk
    have bound : N*b ≤ (2*K*t)*b := by
      have rewrite : (2*K*t)*b=2*(t*(K*b)) := by ac_rfl
      rw [rewrite]; omega
    exact Nat.le_trans dN (Nat.le_of_mul_le_mul_right bound hb)
  have fit : w≤t := by
    have dwin : (2*K)*w≤d := Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) wx)
      (Nat.le_trans (by change x ≤ x^2; simp [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by dsimp [x]; omega)) (root_spec d).1)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<2*K)
    exact Nat.le_trans dwin lt
  have vw := variance_width hk total.symm wx (root_spec d).1 Nd lr lt
  have pref : 2*b*r*d≤s*G*w*P := by
    calc _ ≤ (2*Z)*(2*d)*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ zb) (by omega))
         _ = (Z*d)*(4*d) := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
         _ ≤ (4*K*s*G)*(4*d) := Nat.mul_le_mul_right _ gu
         _ = (s*G)*(16*K*d) := by rw [show (16:Nat)=4*4 by decide]; ac_rfl
         _ ≤ (s*G)*(w*P) := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : 16*K≤32*K)) stretch)
         _ = _ := by ac_rfl
  have large : N≤8*(s*s)*(4*L) := by
    exact Nat.le_trans Nd (Nat.le_trans (Nat.mul_le_mul_left 2 up) (Nat.le_of_eq (by grind)))
  have crow : 48*(40*K)^3*(4*L)≤s := by
    have Cb : 192*(40*K)^3 ≤ B := by dsimp only [B]; omega
    exact Nat.le_trans (Nat.le_of_eq (by rw [show (192:Nat)=48*4 by decide]; ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right L Cb) room)
  have small := cubic_budget N (N*a) (N*b) G s (4*L) (40*K) sp
    (Nat.mul_pos Np ha) (Nat.mul_pos Np hb) large ga gb crow
  have offset := log_mul_cap (c:=4*p₀^2) (d:=d) (e:=P^2) (by
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)))) dp (Nat.pow_pos pp) ps
  have sci : (logFloor (P^2):Rat)+8 ≤ 2*((G:Rat)^2/(2*(N:Rat)*a*b)) := by
    have ec : logFloor (P^2)+8 ≤ L+c := by dsimp [c] at *; omega
    have power : N*a*b*(logFloor (P^2)+8)≤G^2 := Nat.le_trans (Nat.mul_le_mul_left _ ec) good
    have cast : (N:Rat)*a*b*((logFloor (P^2):Rat)+8)≤(G:Rat)^2 := by exact_mod_cast power
    have zpos := Rat.mul_pos (Rat.mul_pos (Rat.natCast_pos.mpr Np) (Rat.natCast_pos.mpr ha)) (Rat.natCast_pos.mpr hb)
    have positive : 0<2*(N:Rat)*a*b := by
      have := Rat.mul_pos (by decide : (0:Rat)<2) zpos; grind
    have div := Rat.div_mul_cancel (a:=(G:Rat)^2) (Rat.ne_of_gt positive)
    apply Rat.not_lt.mp; intro bad
    have h := Rat.mul_lt_mul_of_pos_right bad zpos
    have id : 2*((G:Rat)^2/(2*(N:Rat)*a*b))*((N:Rat)*a*b)=(G:Rat)^2 := by grind
    rw [id] at h; grind
  have decay := likelihood_upper_decay (P^2) a b r t (Nat.pow_pos pp) ha hb rpos tpos high
    (total.symm ▸ castG.symm ▸ sA) (total.symm ▸ castG.symm ▸ sB)
    (total.symm ▸ castG.symm ▸ small) (total.symm ▸ castG.symm ▸ sci)
  have rate := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_pow ..)) decay)
  exact mass_to_leaf rpos tpos wp pp fit (total.symm ▸ vw) (by dsimp [N] at total; exact total) cutoff
    (castG.symm ▸ gpos) rate (castG.symm ▸ pref)

/-- An additional integer loss in the leaf threshold is paid for by the
same extra deficit in the balance. The base coefficient 5000 is absolute. -/
theorem leaf_with_extra (K : Nat) :
    ∃ D, ∀ d H a b extra, D≤d → H≤d → 0<a → a≤b → a+b≤K*a →
      let N := 2*d-H
      let s := shiftScale d
      let L := logFloor d
      a*N+root (N*a*b*L)+5000*(a+b)*s+extra*(a+b)≤(a+b)*(d-H) →
        d*(b*binomialTailWeight a b N (d-5*(10+64*s)-10-extra-H)) ≤ s*(a+b)^(N+1) := by
  let test (k d : Nat) := ∀ H a b extra, H≤d → 0<a → a≤b → a+b≤k*a → (k-1)*a≤a+b →
    a*(2*d-H)+root ((2*d-H)*a*b*logFloor d)+5000*(a+b)*shiftScale d+extra*(a+b)≤(a+b)*(d-H) →
      d*(b*binomialTailWeight a b (2*d-H) (d-5*(10+64*shiftScale d)-10-extra-H)) ≤ shiftScale d*(a+b)^(2*d-H+1)
  obtain ⟨D,run⟩ := uniform_cutoff test (K+1) (by
    intro k _
    by_cases kz : 0<k
    · obtain ⟨S,apply⟩ := leaf_at_effective k kz
      exact ⟨S,fun d hd H a b extra => apply d H a b extra hd⟩
    · refine ⟨0,fun _ _ _ a b _ _ pos _ bound => ?_⟩
      have zero : k=0 := by omega
      rw [zero,Nat.zero_mul] at bound; omega)
  refine ⟨D,?_⟩
  intro d H a b extra hd hH ha hb hK N s L bal
  let k := (a+b)/a+1
  have up : a+b≤k*a := by
    have hi := Nat.lt_mul_div_succ (a+b) ha
    simpa only [k,Nat.mul_comm a] using Nat.le_of_lt hi
  have lo : (k-1)*a≤a+b := Nat.div_mul_le_self _ _
  have cp : k≤K+1 := by
    have scale := Nat.div_mul_le_self (a+b) a
    have h := Nat.le_of_mul_le_mul_right (Nat.le_trans scale hK) ha
    dsimp only [k]; omega
  exact run k cp d hd H a b extra hH ha hb up lo bal

theorem leaf_absolute (K : Nat) :
    ∃ D, ∀ d H a b, D≤d → H≤d → 0<a → a≤b → a+b≤K*a →
      let N := 2*d-H
      let s := shiftScale d
      let L := logFloor d
      a*N+root (N*a*b*L)+5000*(a+b)*s≤(a+b)*(d-H) →
        LeafTest a b d H s := by
  obtain ⟨D,run⟩ := leaf_with_extra K
  refine ⟨D,?_⟩
  intro d H a b hd hH ha half cap N s L test
  simpa only [Nat.sub_zero] using run d H a b 0 hd hH ha half cap (by simpa using test)

theorem leaf_from_balance (K : Nat) (_hk : 0<K) :
    ∃ C D, ∀ d H a b, D≤d → H≤d → 0<a → a≤b → a+b≤K*a →
      let N := 2*d-H
      let s := shiftScale d
      let L := logFloor d
      a*N+root (N*a*b*L)+C*(a+b)*s≤(a+b)*(d-H) → LeafTest a b d H s := by
  obtain ⟨D,h⟩ := leaf_absolute K
  exact ⟨5000,D,h⟩

/-- The global filling and density conclusions of Proposition 4.3 for the
torus and the box, with absolute compensation and rate constants. -/
theorem compensated_lower (K A : Nat) :
    ∃ D, ∀ d n H a b, D≤d → 3≤n → H≤d → n≤iterTower H (d^A) → 0<a → a≤b → a+b≤K*a →
      let N := 2*d-H
      let s := shiftScale d
      let T := (a+b)^(sites n d).length
      a*N+root (N*a*b*logFloor d)+5000*(a+b)*s≤(a+b)*(d-H) →
      ∀ adj : Site d n → Site d n → Prop, (adj=torusAdj ∨ adj=boxAdj) →
        2^(s^5/32)*fillWeight adj a b≤T ∧
        (∀ x, weight a b _ (newlyInfected adj x)*d≤6*s*T) ∧
        moment a b _ (eventCount (newlyInfected adj) (sites n d))*d ≤ n^d*(6*s*T) := by
  obtain ⟨D₁,leaf⟩ := leaf_absolute K
  obtain ⟨D₂,site⟩ := lower_from_binomial A
  obtain ⟨D₃,mean⟩ := expected_density A
  refine ⟨D₁+D₂+D₃,?_⟩
  intro d n H a b hd hn hH side ha half p N s T balance adj graph
  have small := leaf d H a b (by omega) hH ha half p balance
  have loc := site d n H a b (by omega) hn hH side (by omega) half small
  have den := mean d n H a b (by omega) hn hH side (by omega) half small adj graph
  rcases graph with rfl|rfl
  · exact ⟨loc.1.1,(fun x=>(loc.2.1 x).1),den⟩
  · exact ⟨loc.1.2,(fun x=>(loc.2.1 x).2),den⟩

end Bootstrap.FineLowerBalance
