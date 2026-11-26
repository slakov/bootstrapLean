import Bootstrap.ModerateAsymptotic

/-! Uniform positive lower probability for the upper binomial tail in
every bounded standardized window, including cutoffs below the mean. -/
namespace Bootstrap.BoundedDeviation
open Bernoulli FineInversion LogLikelihood LogScale

private theorem remove_tilt {A U T F V G H B : Nat} (ap : 0<A) (up : 0<U)
    (comp : A*V^2 ≤ 32*(2*(G*T*U)^2)) (gap : G^2≤H^2*A) (lr : F*U≤B*V) :
    F≤(8*B*H)*T := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_right (c:=A*U^2) _ (Nat.mul_pos ap (Nat.pow_pos up))
  calc
    _ = A*(F*U)^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ A*(B*V)^2 := Nat.mul_le_mul_left A (Nat.pow_le_pow_left lr 2)
    _ = B^2*(A*V^2) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ B^2*(32*(2*(G*T*U)^2)) := Nat.mul_le_mul_left _ comp
    _ = (B^2*64*(T*U)^2)*G^2 := by simp only [Nat.mul_pow]; rw [show (64:Nat)=32*2 by decide]; ac_rfl
    _ ≤ (B^2*64*(T*U)^2)*(H^2*A) := Nat.mul_le_mul_left _ gap
    _ = _ := by simp only [Nat.mul_pow]; rw [show (64:Nat)=8^2 by decide]; ac_rfl

/-- Bounded standardized thresholds that lie at least √N above the mean.
The upper constraint is in units of √(Np(1-p)). -/
theorem standardized (K H : Nat) (hK : 0<K) : ∃ B D, ∀ a b r t, D≤r+t → 0<a → 0<b →
    a+b≤K*a → a+b≤K*b → a*t≤b*r →
    (a+b)^2*(r+t)≤(b*r-a*t)^2 → (b*r-a*t)^2≤H^2*((r+t)*a*b) →
    (a+b)^(r+t)≤B*binomialTailWeight a b (r+t) r := by
  obtain ⟨D,cmp⟩ := ModerateAsymptotic.comparable K (H^2) hK
  obtain ⟨E,big⟩ := LogScale.diverges 1
  obtain ⟨B,logB⟩ := LogScale.diverges (H^2+5)
  let P:=B+1
  refine ⟨8*P*H,D+E+1,?_⟩
  intro a b r t hd ha hb ac bc high minG maxG
  let N:=r+t
  let S:=a+b
  let G:=b*r-a*t
  let M:=2*N+1
  let T:=binomialTailWeight a b N r
  let U:=r^r*t^t
  let V:=N^N*(a^r*b^t)
  let F:=S^N
  have np : 0<N := by dsimp [N]; omega
  have mp : 0<M := by dsimp [M]; omega
  have vp : 0<V := Nat.mul_pos (Nat.pow_pos np) (Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hb))
  have self (j : Nat) : 0<j^j := by cases j with
    | zero => decide
    | succ j => exact Nat.pow_pos (Nat.succ_pos _)
  have up : 0<U := Nat.mul_pos (self r) (self t)
  have cap : N*a*b≤S^2*N*logFloor N := by
    have ab := Nat.mul_le_mul (show a≤S by dsimp [S]; omega) (show b≤S by dsimp [S]; omega)
    have ⟨l,z⟩ := And.intro (big N (by dsimp [N]; omega)) (Nat.mul_le_mul_right N ab)
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) z) (Nat.le_mul_of_pos_right _ l)
  have ⟨⟨lower,_⟩,logs⟩ := cmp a b r t (by omega) ha hb ac bc high minG
    (Nat.le_trans maxG (Nat.mul_le_mul_left _ cap))
  change (N*a*b)*(a^r*b^t*N^N)^2 ≤ 32*(2*(G*T*U)^2) at lower
  have vId : a^r*b^t*N^N=V := Nat.mul_comm ..
  rw [vId] at lower
  apply remove_tilt (A:=N*a*b) (G:=G) (U:=U) (V:=V) (Nat.mul_pos (Nat.mul_pos np ha) hb) up lower maxG
  let X:=(r*S)^r*(t*S)^t
  let Y:=(N*a)^r*(N*b)^t
  have raw := (logs M (Nat.le_refl _)).1
  have q : (G:Rat)^2/(2*(N:Rat)*a*b) ≤ (H:Rat)^2 := by
    have zz : (0:Rat)<2*(N:Rat)*a*b := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) (by exact_mod_cast np)) (by exact_mod_cast ha)) (by exact_mod_cast hb)
    apply Rat.le_of_mul_le_mul_right (c:=2*(N:Rat)*a*b) _ zz
    rw [Rat.div_mul_cancel (Rat.ne_of_gt zz)]
    have z : (G:Rat)^2≤(H:Rat)^2*(N*a*b:Nat) := by exact_mod_cast maxG
    simp only [Rat.natCast_mul] at z
    have cap' := Rat.natCast_nonneg (a:=H^2*(N*a*b))
    simp only [Rat.natCast_mul,Rat.natCast_pow] at cap'
    grind
  have bp : 0<P := Nat.succ_pos _
  have uy : Y=V := by dsimp [Y,V,N]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add (r+t)]; ac_rfl
  have ux : X=F*U := by dsimp [X,F,U,N]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add S]; ac_rfl
  have floorP : (H:Rat)^2+5≤(logFloor P:Rat) := by exact_mod_cast logB P (by dsimp [P]; omega)
  have lh := (mesh_floor_bounds M P mp bp).1
  have add := (log_mul M P V mp bp vp).1
  change meshLog M X-meshLog M Y ≤ (G:Rat)^2/(2*(N:Rat)*a*b)+2 at raw
  rw [uy,ux] at raw
  exact Nat.le_of_lt (compare (M:=M) (by grind : meshLog M (F*U)<meshLog M (P*V)))

/-- Uniformly on p and 1-p ≥ 1/K, every threshold with
(m-Np)₊≤H√N has probability at least 1/B. In particular H=1
is the bounded-deviation assertion following Eq. (bin). -/
theorem lower (K H : Nat) (hK : 0<K) : ∃ B D, 0<B ∧ ∀ N a b m, D≤N →
    0<a → 0<b → a+b≤K*a → a+b≤K*b →
    ((a+b)*m-a*N)^2≤H^2*(a+b)^2*N →
    (a+b)^N≤B*binomialTailWeight a b N m := by
  let C:=H+2
  let J:=2*C*K
  obtain ⟨B,E,apply⟩:=standardized K J hK
  refine ⟨B+1,E+(2*K*C+1)^2+1,Nat.succ_pos _,?_⟩
  intro N a b m large ha hb da db threshold
  let S:=a+b
  let z:=root N
  let l:=a*N/S
  let step:=C*(z+1)
  let r:=l+step
  let t:=N-r
  have sp : 0<S := by dsimp [S]; omega
  have zp : 2*K*C+1≤z := root_le_iff.mpr (by omega)
  have ⟨zlow,zhigh⟩:=root_spec N
  change z^2≤N at zlow
  change N<(z+1)^2 at zhigh
  have z1 : 1≤z := by omega
  have lowerL : l*S≤a*N := Nat.div_mul_le_self _ _
  have upperL : a*N < S*(l+1) := Nat.lt_mul_div_succ _ sp
  have smallStep : K*step≤N := by
    calc _ ≤ K*(C*(2*z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega : z+1≤2*z))
         _ = (2*K*C)*z := by ac_rfl
         _ ≤ z*z := Nat.mul_le_mul_right _ (by omega)
         _ ≤ N := by simpa only [Nat.pow_two] using zlow
  have piece : S*step ≤ b*N := by
    calc _ ≤ (K*b)*step := Nat.mul_le_mul_right _ db
         _ = b*(K*step) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ smallStep
  have fits : r≤N := by
    apply Nat.le_of_mul_le_mul_right (c:=S) _ sp
    change (l+step)*S≤N*(a+b)
    rw [Nat.add_mul l step S,Nat.mul_add N a b,Nat.mul_comm N a,Nat.mul_comm N b,Nat.mul_comm step S]
    exact Nat.add_le_add lowerL piece
  have nt : r+t=N := Nat.add_sub_of_le fits
  have below : S*(z+1)+a*N≤S*r := by
    have st : 2*(z+1)≤step := Nat.mul_le_mul_right _ (by dsimp [C]; omega : 2≤C)
    have sc : S+(S*(z+1))≤S*step := Nat.le_trans (by rw [Nat.add_comm S _,←Nat.mul_succ S (z+1)]; apply Nat.mul_le_mul_left; omega)
      (Nat.mul_le_mul_left _ st)
    rw [Nat.mul_succ] at upperL
    change _≤S*(l+step)
    rw [Nat.mul_add S l step]
    omega
  have pos : a*N≤S*r := by omega
  have rb : b*r+a*r=S*r := by dsimp [S]; grind
  have an : a*N=a*r+a*t := by rw [←nt,Nat.mul_add]
  have he : a*t≤b*r := by omega
  let G:=b*r-a*t
  have ge : G+a*N=S*r := by have := Nat.sub_add_cancel he; dsimp only [G]; omega
  have lowGap : S^2*N≤G^2 := by
    have drift : S*(z+1)≤G := by omega
    calc _ ≤ S^2*(z+1)^2 := Nat.mul_le_mul_left _ (Nat.le_of_lt zhigh)
         _ = (S*(z+1))^2 := (Nat.mul_pow ..).symm
         _ ≤ _ := Nat.pow_le_pow_left drift _
  have gap : G≤S*step := by
    change G+a*N=S*(l+step) at ge
    rw [Nat.mul_add,Nat.mul_comm S l] at ge
    omega
  have zscale : (z+1)^2≤4*N := by
    have cap:=Nat.pow_le_pow_left (by omega : z+1≤2*z) 2
    rw [Nat.mul_pow] at cap
    exact Nat.le_trans cap (Nat.mul_le_mul_left _ zlow)
  have highGap : G^2 ≤ J^2*(N*a*b) := by
    have pscale := Nat.mul_le_mul da db
    calc G^2 ≤ (S*(C*(z+1)))^2 := Nat.pow_le_pow_left gap _
         _ = (S*S)*(C^2*(z+1)^2) := by simp only [Nat.pow_two]; ac_rfl
         _ ≤ (K*a)*(K*b)*(C^2*(4*N)) := Nat.mul_le_mul pscale (Nat.mul_le_mul_left _ zscale)
         _ = _ := by dsimp [J]; rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_two K,show (2:Nat)^2=4 by decide]; ac_rfl
  have mcap : m≤r := by
    have h : ((S*m-a*N)^2)≤(H*S*(z+1))^2 := by
      calc _ ≤ H^2*S^2*N := threshold
           _ ≤ H^2*S^2*(z+1)^2 := Nat.mul_le_mul_left _ (Nat.le_of_lt zhigh)
           _ = _ := by rw [Nat.mul_pow,Nat.mul_pow]
    have mlo := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp h
    have st : S+H*S*(z+1)≤S*step := by
      change _≤S*((H+2)*(z+1))
      have sz : S≤S*(z+1) := Nat.le_mul_of_pos_right S (Nat.succ_pos z)
      rw [Nat.add_mul H 2 (z+1),Nat.mul_add S,show S*(H*(z+1))=H*S*(z+1) by ac_rfl,show S*(2*(z+1))=2*(S*(z+1)) by ac_rfl]
      omega
    apply Nat.le_of_mul_le_mul_left (c:=S) _ sp
    rw [Nat.mul_succ] at upperL
    change _≤S*(l+step)
    rw [Nat.mul_add S l step]
    omega
  have tail := apply a b r t (by omega) ha hb da db he (by simpa only [nt] using lowGap) (by simpa only [nt] using highGap)
  rw [nt] at tail
  exact Nat.le_trans tail (Nat.mul_le_mul (Nat.le_succ B) (Bernoulli.weight_mono (fun _ hg=>Nat.le_trans mcap hg)))

end Bootstrap.BoundedDeviation
