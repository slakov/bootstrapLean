import Bootstrap.RealOneScale
import Bootstrap.RealCoverSharp
import Bootstrap.ExponentialFloor

/-! The one-scale construction at the floor of the natural exponential.
All three exponential probability comparisons are at the stated real rate. -/
namespace Bootstrap.RealOneScaleSharp
open ProductPolynomial RealCritical NaturalGrowth RealGrowth RealCoverSharp Bernoulli
open Multiscale Cover Cover.Periodic LocalIndependence FineInversion

private theorem weaken {P : UnitReal} {a b : Rat} (h : AtMost P a) (bnd : a≤b) : AtMost P b := by
  induction P using Quotient.inductionOn with | _ p =>
  intro e ep
  obtain ⟨D,cut⟩:=h e ep
  exact ⟨D,fun i hi=>Rat.le_trans (cut i hi) (Rat.add_le_add_right.mpr bnd)⟩

private theorem close_cap (P : UnitReal) (S : Nat) (sp : 0<S)
    (envelopes : ∀k, 0<k → AtMost P (((k+1:Nat):Rat)/((S*k:Nat):Rat))) :
    AtMost P (1/(S:Rat)) := by
  induction P using Quotient.inductionOn with | _ p =>
  intro e ep
  have halfP : 0<e/2 := (Rat.lt_div_iff (by decide)).mpr (by simpa using ep)
  obtain ⟨J,inv⟩:=inv_tends_zero _ halfP
  let k:=2^J
  have kp : 0<k:=Nat.two_pow_pos _
  have kr:=Rat.natCast_pos.mpr kp
  have sr:=Rat.natCast_pos.mpr sp
  have sk:=Rat.mul_pos sr kr
  have small : 1/(k:Rat)≤e/2:=inv J (Nat.le_refl _)
  have unit : (1:Rat)≤S:=by exact_mod_cast sp
  have lim : 1/((S:Rat)*k)≤1/k := (ratio_mono sk kr).mpr (by
    rw [Rat.one_mul,Rat.one_mul]; simpa using Rat.mul_le_mul_of_nonneg_right unit (Rat.le_of_lt kr))
  have cap : ((k+1:Nat):Rat)/((S*k:Nat):Rat)=1/(S:Rat)+1/((S:Rat)*k) := by
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    have x:=Rat.div_mul_cancel (a:=((k:Rat)+1)) (Rat.ne_of_gt sk)
    have y:=Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt sr)
    have z:=Rat.div_mul_cancel (a:=1) (Rat.ne_of_gt sk)
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right (c:=(S:Rat)*k) _ sk
      rw [x,Rat.add_mul,z,←Rat.mul_assoc,y,Rat.one_mul]; exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right (c:=(S:Rat)*k) _ sk
      rw [x,Rat.add_mul,z,←Rat.mul_assoc,y,Rat.one_mul]; exact Rat.le_refl
  obtain ⟨N,hN⟩:=envelopes k kp (e/2) halfP
  refine ⟨N,fun i hi=>?_⟩
  have h:=hN i hi
  rw [cap] at h
  have split:=Rat.div_mul_cancel (a:=e) (b:=2) (by decide)
  grind only

private theorem rare_exp {P : UnitReal} {L : Nat}
    (h : AtMost P (1/((4^(root L+1):Nat):Rat))) {j r : Nat} (rp : 0<r) (below : j^2≤L*r^2) :
    RealBound P r j := by
  intro m X Y mp yp target
  have order : j≤(root L+1)*r := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [Nat.mul_pow]
    exact Nat.le_trans below (Nat.mul_le_mul_right _ (Nat.le_of_lt (root_spec L).2))
  have cap:=Nat.pow_le_pow_left (Nat.le_trans (euler_cap m mp)
    (Nat.mul_le_mul_right _ (by decide : 3≤4))) j
  have dp : 0<(den m)^j:=Nat.pow_pos (Nat.pow_pos mp)
  have crossed : Y≤X*4^(root L+1) := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt rp)).mp
    apply (Nat.mul_le_mul_right_iff dp).mp
    calc
      _ ≤ _ := target
      _ ≤ X^r*(4*den m)^j := Nat.mul_le_mul_left _ cap
      _ ≤ X^r*(4^((root L+1)*r)*(den m)^j) := by
        rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) order))
      _ = _ := by rw [Nat.pow_mul,Nat.mul_pow X]; ac_rfl
  apply weaken h ((ratio_mono (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))) (Rat.natCast_pos.mpr yp)).mpr ?_)
  rw [Rat.one_mul]
  exact_mod_cast crossed

private theorem floor_to_hit {L d t : Nat} (hl : 8≤L) (ht : t^2≤L) :
    (2*L+2*t+1)^d*(L+1)^(8*d) ≤ L^(16*d) := by
  have tl : 2*t≤L := by
    by_cases one : 2≤t
    · have q:=Nat.mul_le_mul_right t one; rw [Nat.pow_two] at ht; omega
    · omega
  have vol : 2*L+2*t+1≤L^2 := by
    have cap:=Nat.mul_le_mul_right L (by omega : 4≤L); rw [Nat.pow_two]; omega
  have four : (2:Nat)^8≤L^6 := Nat.le_trans (by decide : 2^8≤8^6) (Nat.pow_le_pow_left hl 6)
  have base : (2*L+2*t+1)*(L+1)^8≤L^16 := by
    calc
      _ ≤ L^2*(2*L)^8 := Nat.mul_le_mul vol (Nat.pow_le_pow_left (by omega) _)
      _ ≤ L^2*(L^6*L^8) := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ four)
      _ = _ := by rw [←Nat.pow_add,←Nat.pow_add]
  simpa only [Nat.mul_pow,←Nat.pow_mul] using Nat.pow_le_pow_left base d

private theorem source_cap {K : Poisson.Mean} {S : Nat} (sp : 0<S)
    (lower : ∀ X Y, 0<Y → X<S*Y → ∃ j r m, rateLE K j r ∧ 0<m ∧ X^r*(den m)^j<Y^r*(num m)^j)
    {P : UnitReal} (h : ∀ j r, rateLE K j r → RealBound P r j) : AtMost P (1/(S:Rat)) := by
  apply close_cap _ _ sp
  intro k kp
  have strict : S*k<S*(k+1):=Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) sp
  obtain ⟨j,r,m,cut,mp,w⟩:=lower (S*k) (k+1) (by omega) strict
  exact h j r cut m (k+1) (S*k) mp (Nat.mul_pos sp kp) (Nat.le_of_lt w)

private theorem hit_exp {P : UnitReal} {L t d : Nat} (hL : 8≤L) (time : t^2≤L)
    (K : Poisson.Mean)
    (h : AtMost P ((((2*L+2*t+1)^d:Nat):Rat)*(1/((L^(16*d):Nat):Rat))))
    (upper : ∀ j r m, rateLE K j r → 0<m → (num m)^j≤(L+1)^((16*d)*r)*(den m)^j) :
    ∀ j r, rateLE K j r → RealBound P (2*r) j := by
  intro j r valid m A B hm hp target
  have rp:=valid.1
  have good := upper j r m valid hm
  have dp : 0<(den m)^j:=Nat.pow_pos (Nat.pow_pos hm)
  let X:=(L+1)^(8*d)
  have exp : (L+1)^((16*d)*r)=X^(2*r) := by
    dsimp only [X]; rw [←Nat.pow_mul,show 16*d*r=8*d*(2*r) by grind only]
  have num : B≤A*X := by
    apply (Nat.pow_le_pow_iff_left (by omega : 2*r≠0)).mp
    apply (Nat.mul_le_mul_right_iff dp).mp
    calc
      _ ≤ _ := target
      _ ≤ A^(2*r)*((L+1)^((16*d)*r)*(den m)^j) := Nat.mul_le_mul_left _ good
      _ = _ := by rw [exp,Nat.mul_pow]; ac_rfl
  let v:=(2*L+2*t+1)^d
  let S:=L^(16*d)
  have vol : v*X≤S:=floor_to_hit hL time
  have cross : v*B≤A*S := by
    calc _ ≤ v*(A*X) := Nat.mul_le_mul_left _ num
         _ = A*(v*X) := by ac_rfl
         _ ≤ A*S := Nat.mul_le_mul_left _ vol
  have pos : 0<S := Nat.pow_pos (by omega)
  apply weaken h
  change (v:Rat)*(1/(S:Rat))≤(A:Rat)/B
  rw [Rat.div_def,Rat.one_mul,←Rat.div_def]
  apply (ratio_mono (Rat.natCast_pos.mpr pos) (Rat.natCast_pos.mpr hp)).mpr
  exact_mod_cast cross

private theorem floor_room {d L t : Nat} (hd : 16*(max 8 (t^2)+1)≤d)
    (K : Poisson.Mean) (big : rateLE K (d*d) 1)
    (upper : ∀ j r m, rateLE K j r → 0<m → (num m)^j≤(L+1)^((16*d)*r)*(den m)^j) :
    8≤L ∧ t^2≤L := by
  let M:=max 8 (t^2)
  have q:=upper (d*d) 1 1 big (by decide)
  change 2^(d*d)≤(L+1)^(16*d*1)*1^(d*d) at q
  simp only [Nat.mul_one,Nat.one_pow] at q
  have e : (M+1)*(16*d)≤d*d := by
    rw [←Nat.mul_assoc,Nat.mul_comm (M+1) 16]
    exact Nat.mul_le_mul_right _ hd
  have order:=Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) e) q
  rw [Nat.pow_mul] at order
  have lim:= (Nat.pow_le_pow_iff_left (by omega : 16*d≠0)).mp order
  have low:=Nat.lt_two_pow_self (n:=M+1)
  change 2^(M+1)≤L+1 at lim
  have a : 8≤M:=Nat.le_max_left ..
  have b : t^2≤M:=Nat.le_max_right ..
  omega

/-- The exact natural-exponential estimates from the two cut
inequalities for L = floor(exp(K/(16d))). -/
theorem from_exponential_floor {d n t R L k : Nat} (hd : 16*(max 8 (t^2)+1)≤d)
    (K : Poisson.Mean) (large : rateLE K (d*d) 1)
    (lower : ∀ X Y, 0<Y → X<L^(16*d)*Y → ∃ j r m, rateLE K j r ∧ 0<m ∧ X^r*(den m)^j<Y^r*(num m)^j)
    (upper : ∀ j r m, rateLE K j r → 0<m → (num m)^j≤(L+1)^((16*d)*r)*(den m)^j)
    (hn : 8*L<n) (rad : R^2≤L)
    (loc : Fin k→Site d n) (marks : Bits k→List (Site d n))
    (locality : ∀ y, DependsOn (fun s=>y∈marks s) (fun i=>Window R y (loc i)))
    (p : UnitReal) (marg : ∀ y j r, rateLE K j r → RealBound (probability p k (fun s=>y∈marks s)) r j) :
    ∃ keep : Bits k→List (Rect d),
      (∀ s, ∀ D∈keep s, Short L D) ∧
      (∀ s A, A∈keep s → ∀ C, C∈keep s → A≠C → ¬Mergeable n (2*t) A C) ∧
      (∀ s, ∀ x∈marks s, InFamily (Contains (n:=n) (by omega)) (keep s) x ∨ Rare t R L (marks s) x) ∧
      (∀ x, DependsOn (fun s=>Rare t R L (marks s) x) (fun i=>Window (3*L+R) x (loc i))) ∧
      (∀ x j r, 0<r → j^2≤L*r^2 → RealBound (probability p k (fun s=>Rare t R L (marks s) x)) r j) ∧
      (∀ x j r, rateLE K j r → RealBound (probability p k (fun s=>Hits (n:=n) (by omega) t x (keep s))) (2*r) j) := by
  obtain ⟨hL,ht⟩:=floor_room hd K large upper
  let S:=L^(16*d)
  have sp : 0<S:=Nat.pow_pos (by omega)
  have spos:=Rat.natCast_pos.mpr sp
  let q:Rat:=1/(S:Rat)
  have nonneg : 0≤q:=Rat.le_of_lt ((Rat.lt_div_iff spos).mpr (by rw [Rat.zero_mul]; decide))
  have cap : q*(S:Rat)≤1:=by dsimp only [q]; rw [Rat.div_mul_cancel (Rat.ne_of_gt spos)]; exact Rat.le_refl
  obtain ⟨keep,short,sep,cov,local',rare,hit,_⟩:=RealCover.one_scale_at_side (by omega : 2≤d) hL hn ht rad
    loc marks locality p q nonneg cap (fun y=>source_cap sp lower (marg y))
  exact ⟨keep,short,sep,cov,local',fun x j r rp small=>rare_exp (rare x) rp small,
    fun x=>hit_exp hL ht K (hit x) upper⟩

/-- Lemma 2.3 on the torus at arbitrary real K and p. The side is the
actual floor of exp(K/(16d)). The lower bound on d depends only on t.
The residual and rectangle-hit estimates have natural exponents √L and K/2. -/
theorem one_scale {d n t R k : Nat} (hd : 16*(max 8 (t^2)+1)≤d)
    (K : Poisson.Mean) (large : rateLE K (d*d) 1)
    (loc : Fin k→Site d n) (marks : Bits k→List (Site d n))
    (locality : ∀ y, DependsOn (fun s=>y∈marks s) (fun i=>Window R y (loc i)))
    (p : UnitReal) (marg : ∀ y j r, rateLE K j r → RealBound (probability p k (fun s=>y∈marks s)) r j) :
    let L:=ExponentialFloor.floorExp K (16*d) (by omega)
    ∀ _hn : 8*L<n, R^2≤L →
    ∃ keep : Bits k→List (Rect d),
      (∀ s, ∀ D∈keep s, Short L D) ∧
      (∀ s A, A∈keep s → ∀ C, C∈keep s → A≠C → ¬Mergeable n (2*t) A C) ∧
      (∀ s, ∀ x∈marks s, InFamily (Contains (n:=n) (by omega)) (keep s) x ∨ Rare t R L (marks s) x) ∧
      (∀ x, DependsOn (fun s=>Rare t R L (marks s) x) (fun i=>Window (3*L+R) x (loc i))) ∧
      (∀ x j r, 0<r → j^2≤L*r^2 → RealBound (probability p k (fun s=>Rare t R L (marks s) x)) r j) ∧
      (∀ x j r, rateLE K j r → RealBound (probability p k (fun s=>Hits (n:=n) (by omega) t x (keep s))) (2*r) j) := by
  intro L hn rad
  exact from_exponential_floor hd K large
    (ExponentialFloor.floor_lower K (16*d) (by omega))
    (ExponentialFloor.floor_upper K (16*d) (by omega))
    hn rad loc marks locality p marg

end Bootstrap.RealOneScaleSharp
