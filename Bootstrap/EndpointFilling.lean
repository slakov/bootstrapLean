import Bootstrap.PoissonFilling
import Bootstrap.PoissonMixture
import Bootstrap.EndpointLimit

/-! Slopes, density localization and the Poisson filling limit for ordinary boxes. -/
namespace Bootstrap.EndpointFilling

open CornerEdges ProductPolynomial Poisson Bernoulli

/-- A rational interval of aspect ratios, bounded by one and of positive
width small enough to distinguish the dimension-two rate from the line rate. -/
def SideWindow (n : Nat → Nat) := ∃ s t v D : Nat, 0<s ∧ 0<t ∧ s≤v ∧ v≤t ∧ v<2*s ∧
  ∀d, D≤d → s*(d+1)≤t*n d ∧ t*n d≤v*(d+1)

theorem diagonal_window : SideWindow (fun d => d+1) :=
  ⟨1,1,1,0,by decide,by decide,Nat.le_refl _,Nat.le_refl _,by decide,fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩

theorem minimal (P : Nat → Prop) (n : Nat) (h : P n) : ∃j, j≤n ∧ P j ∧ ∀i, i<j → ¬P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃j,j<n ∧ P j
    · obtain ⟨j,hj,p⟩ := ex
      obtain ⟨l,h₁,h₂,h₃⟩ := ih j hj p
      exact ⟨l,by omega,h₂,h₃⟩
    · exact ⟨n,Nat.le_refl _,h,fun i hi pi => ex ⟨i,hi,pi⟩⟩

theorem pow_increment (x L : Nat) (h : x+1≤L) (v : Nat) :
    (x+1)^(v+1)≤x^(v+1)+(v+1)*L^v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have a := Nat.mul_le_mul_right x ih
    have ax : ((v+1)*L^v)*x≤(v+1)*L^(v+1) := by
      rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have b := Nat.pow_le_pow_left h (v+1)
    rw [Nat.add_mul] at a
    rw [Nat.pow_succ (x+1),Nat.mul_succ,Nat.pow_succ x,Nat.succ_mul (v+1)]
    omega

/-- Choose a rational healthy probability whose line exponent is too small
at the upper slope and whose dimension-two exponent suffices at the lower
slope. Integer powers keep all comparisons exact. -/
theorem reference {s t v : Nat} (_hs : 0<s) (hsu : s≤v) (hvt : v≤t) (narrow : v<2*s) :
    ∃ z L, 0<z ∧ z<L ∧ L^v ≤ 2^t*z^v ∧ 2^t*(z^2)^s < (L^2)^s := by
  let H := 2^t*v+1
  let L := 4*H
  have Hpos : 0<H := by dsimp [H]; omega
  have Lpos : 0<L := by dsimp [L]; omega
  have base : L^v ≤ 2^t*(2*H)^v := by
    have h₁ : L=2*(2*H) := by dsimp [L]; omega
    rw [h₁,Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hvt)
  obtain ⟨z,cap,hit,first⟩ := minimal (fun z => L^v ≤ 2^t*z^v) (2*H) base
  have pos : 0<z := by
    by_cases z0 : z=0
    · rw [z0,Nat.zero_pow (by omega : 0<v),Nat.mul_zero] at hit
      have := Nat.pow_pos (n:=v) Lpos
      omega
    · omega
  have before := first (z-1) (by omega)
  change ¬L^v≤2^t*(z-1)^v at before
  let u := v-1
  have vu : u+1=v := by dsimp [u]; omega
  have zj : z-1+1=z := by omega
  have pc := pow_increment (z-1) L (by dsimp [L]; omega) u
  rw [zj,vu] at pc
  have mul := Nat.mul_le_mul_left (2^t) pc
  rw [Nat.mul_add] at mul
  have bump : 2^t*(v*L^u) ≤ L^v := by
    rw [←Nat.mul_assoc,←vu,Nat.pow_succ L]
    rw [vu]
    exact Nat.le_trans (Nat.mul_le_mul_right (L^u) (by dsimp [L,H]; omega)) (Nat.le_of_eq (Nat.mul_comm ..))
  have upper : 2^t*z^v < 2*L^v := by omega
  have extra : 2^t*z^(v+1)<L^(v+1) := by
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (2^t*z^v)*z := by ac_rfl
      _ < (2*L^v)*z := Nat.mul_lt_mul_of_pos_right upper pos
      _ = L^v*(2*z) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by dsimp [L]; omega)
  let w := 2*s-(v+1)
  have split : v+1+w=2*s := Nat.add_sub_of_le narrow
  have last := Nat.mul_lt_mul_of_pos_right extra (Nat.pow_pos (n:=w) pos)
  have hextra := Nat.pow_le_pow_left (by dsimp [L]; omega : z≤L) w
  refine ⟨z,L,pos,by dsimp [L]; omega,hit,?_⟩
  rw [←Nat.pow_mul,←Nat.pow_mul,←split,Nat.pow_add z (v+1) w,Nat.pow_add L (v+1) w,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le last (Nat.mul_le_mul_left _ hextra)

private theorem below_line_cost {z L v t d n : Nat} (tpos : 0<t) (zpos : 0<z) (zL : z≤L)
    (ref : L^v≤2^t*z^v) (side : t*n≤v*(d+1)) : L^n≤2^(d+1)*z^n := by
  let h := v*(d+1)-t*n
  have e : t*n+h=v*(d+1) := Nat.add_sub_of_le side
  have bound := Nat.pow_le_pow_left ref (d+1)
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←e,Nat.pow_add,Nat.pow_add] at bound
  have fit := Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left zL h)))
  rw [←Nat.mul_assoc] at fit
  have reduced := Nat.le_of_mul_le_mul_right fit (Nat.pow_pos (Nat.le_trans zpos zL))
  by_cases yes : L^n≤2^(d+1)*z^n
  · exact yes
  · have strict := Nat.pow_lt_pow_left (Nat.lt_of_not_ge yes) (Nat.ne_of_gt tpos)
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm (d+1) t,Nat.mul_comm n t] at strict
    omega

/-- Positive and finite expected empty-line counts, with natural denominators
cleared. These inequalities follow from convergence to any strictly positive
finite mean. -/
def MeanWindow (n a b : Nat → Nat) := ∃ H D : Nat, 0<H ∧ ∀ d,D≤d →
  (a d+b d)^(n d) ≤ H*(edgeTotal d*(b d)^(n d)) ∧
  edgeTotal d*(b d)^(n d) ≤ H*(a d+b d)^(n d)

theorem localization {n a b : Nat → Nat} (mass : ∀d,0<a d+b d)
    (window : SideWindow n) (size : MeanWindow n a b) :
    ∃ s t A B C D : Nat, 0<s ∧ 0<t ∧ 0<A ∧ 0<B ∧ 2^t*(B^2)^s<((A+B)^2)^s ∧
      ∀d,D≤d → 4≤n d ∧ s*(d+1)≤t*n d ∧ b d≤a d ∧
        (a d+b d)*A≤(A+B)*a d ∧ a d+b d≤C*b d := by
  obtain ⟨s,t,v,D,hs,ht,hsv,hvt,hv,sides⟩ := window
  obtain ⟨H,G,hH,means⟩ := size
  obtain ⟨z,L,hz,hL,line,gap⟩ := reference hs hsv hvt hv
  let C := 2^(4*t)
  refine ⟨s,t,L-z,z,C,D+G+2*H+t*4+H+2,hs,ht,by omega,hz,by rwa [Nat.sub_add_cancel (Nat.le_of_lt hL)],?_⟩
  intro d hd
  have ⟨lo,hi⟩ := sides d (by omega)
  have ⟨pos,small⟩ := means d (by omega)
  let w := a d+b d
  let h := b d
  let l := n d
  have norm : 0<w^l := Nat.pow_pos (mass d)
  have dn : d+1≤t*l := Nat.le_trans (by simpa using Nat.mul_le_mul_right (d+1) hs) lo
  have side : l≤d+1 := Nat.le_of_mul_le_mul_left (Nat.le_trans hi (Nat.mul_le_mul_right _ hvt)) ht
  have bound : ¬w^l ≤ 2^(d+1)*h^l := by
    intro bad
    have m := Nat.mul_le_mul_left (d+1) bad
    have eq : (d+1)*(2^(d+1)*h^l)=2*(edgeTotal d*h^l) := by
      dsimp only [edgeTotal]; rw [Nat.pow_succ]; ac_rfl
    rw [eq] at m
    have cap := Nat.le_trans m (Nat.mul_le_mul_left 2 small)
    have ne := Nat.le_of_mul_le_mul_right (by simpa only [w,h,l,←Nat.mul_assoc] using cap) norm
    omega
  have half : h≤a d := by
    by_cases yes : h≤a d
    · exact yes
    · have hden : w≤2*h := by dsimp [w,h] at *; omega
      have a' := Nat.pow_le_pow_left hden l
      rw [Nat.mul_pow] at a'
      exact (bound (Nat.le_trans a' (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) side)))).elim
  have ref : ¬z*w≤L*h := by
    intro bad
    have ord := Nat.pow_le_pow_left bad l
    rw [Nat.mul_pow,Nat.mul_pow] at ord
    have bas := below_line_cost ht hz (Nat.le_of_lt hL) line hi
    apply bound
    apply Nat.le_of_mul_le_mul_left (c:=z^l) _ (Nat.pow_pos hz)
    apply Nat.le_trans ord
    calc
      _ ≤ (2^(d+1)*z^l)*h^l := Nat.mul_le_mul_right _ bas
      _ = _ := by ac_rfl
  have hC : w≤C*h := by
    by_cases cap : w≤C*h
    · exact cap
    · have hbad := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_not_ge cap)) l
      rw [Nat.mul_pow] at hbad
      have cap' := Nat.le_trans (Nat.mul_le_mul_left (C^l) pos) (by
        show C^l*(H*(edgeTotal d*h^l))≤H*edgeTotal d*w^l
        have hh := Nat.mul_le_mul_left (H*edgeTotal d) hbad
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh)
      have small' := Nat.le_of_mul_le_mul_right cap' norm
      have pw : 2^(4*(d+1)) ≤ C^l := by dsimp only [C]; rw [←Nat.pow_mul,Nat.mul_assoc]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 4 dn)
      have Hle : H≤2^d := Nat.le_trans (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
      have dLe : d+1≤2^d := Nat.lt_two_pow_self
      have max' : H*edgeTotal d ≤ 2^(d+d+d) := by
        dsimp only [edgeTotal]; rw [Nat.pow_add,Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul Hle (Nat.mul_le_mul dLe (Nat.le_refl _))) (Nat.le_of_eq (by ac_rfl))
      have opp := Nat.pow_lt_pow_right (a:=2) (by decide : 1<2) (by omega : d+d+d<4*(d+1))
      omega
  have n4 : 4≤l := by
    by_cases he : 4≤l
    · exact he
    · have u := Nat.mul_le_mul_left t (by omega : l≤4)
      omega
  have ref' : w*(L-z)≤L*a d := by
    have decom : w*(L-z)+w*z=w*L := by rw [←Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt hL)]
    have ws : w*L=L*a d+L*h := by dsimp only [w,h]; rw [Nat.add_mul]; ac_rfl
    rw [Nat.mul_comm z w] at ref
    omega
  exact ⟨n4,lo,half,by rwa [Nat.sub_add_cancel (Nat.le_of_lt hL)],hC⟩

def PositiveMean (μ : Mean) := ∃ r : Rat, 0<r ∧ ∃D, ∀d,D≤d → r≤μ.val d

def MeanConverges (n a b : Nat → Nat) (μ : Mean) := ∀e : Rat, 0<e → ∃D, ∀d, D≤d → Close e
  ((edgeTotal d:Rat)*((b d^(n d):Nat):Rat)/(((a d+b d)^(n d):Nat):Rat)) (μ.val d)

theorem reciprocal (r : Rat) (hr : 0<r) : ∃ C : Nat, 0<C ∧ 1≤(C:Rat)*r := by
  have den : 0<r.den := Nat.zero_lt_of_ne_zero r.den_nz
  have nn := Rat.num_nonneg.mpr (Rat.le_of_lt hr)
  have nz : r.num≠0 := fun eq => Rat.ne_of_gt hr (Rat.num_eq_zero.mp eq)
  have num : (1:Rat)≤(r.num:Rat) := by exact_mod_cast (show (1:Int)≤r.num by omega)
  have ratio : (r.num:Rat)/(r.den:Rat)=r := by
    simpa only [Rat.divInt_eq_div,Rat.intCast_natCast] using Rat.num_divInt_den r
  have de : (r.den:Rat)≠0 := by exact_mod_cast r.den_nz
  refine ⟨r.den,den,?_⟩
  have eq := (congrArg (fun x => x*(r.den:Rat)) ratio).symm.trans (Rat.div_mul_cancel de)
  rwa [Rat.mul_comm,eq]

theorem mean_window {n a b : Nat → Nat} (mass : ∀d,0<a d+b d) (μ : Mean)
    (positive : PositiveMean μ) (conv : MeanConverges n a b μ) : MeanWindow n a b := by
  obtain ⟨r,hr,S,hs⟩ := positive
  let z := r/2
  have zpos : 0<z := (Rat.lt_div_iff (by decide)).mpr (by simpa using hr)
  have twice : z*2=r := Rat.div_mul_cancel (by decide)
  obtain ⟨C,hC,recip⟩ := reciprocal z zpos
  obtain ⟨A,low⟩ := conv z zpos
  obtain ⟨B,high⟩ := conv 1 (by decide)
  let H := C+μ.bound+1
  refine ⟨H,S+A+B,by dsimp [H]; omega,?_⟩
  intro d hd
  let X := edgeTotal d*(b d)^(n d)
  let Y := (a d+b d)^(n d)
  let ratio := (X:Rat)/(Y:Rat)
  have hY : (0:Rat)<Y := by exact_mod_cast (Nat.pow_pos (n:=n d) (mass d))
  have eq : ratio*(Y:Rat)=(X:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hY)
  have lo := (low d (by omega)).2
  have hi := (high d (by omega)).1
  rw [←Rat.natCast_mul] at lo hi
  change μ.val d≤ratio+z at lo
  change ratio≤μ.val d+1 at hi
  have mr := hs d (by omega)
  have bu := (μ.range d).2
  have lower : z≤ratio := by grind
  have C' : (C:Rat)≤(H:Rat) := by exact_mod_cast (show C≤H by dsimp [H]; omega)
  have H' : (μ.bound:Rat)+1≤(H:Rat) := by exact_mod_cast (show μ.bound+1≤H by dsimp [H]; omega)
  have g := Rat.mul_le_mul_of_nonneg_right C' (Rat.le_of_lt zpos)
  have gg := Rat.mul_le_mul_of_nonneg_left lower (Rat.natCast_nonneg (a:=H))
  have l := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans recip (Rat.le_trans g gg)) (Rat.le_of_lt hY)
  have u := Rat.mul_le_mul_of_nonneg_right (by grind : ratio≤(H:Rat)) (Rat.le_of_lt hY)
  rw [Rat.one_mul,Rat.mul_assoc,eq] at l
  rw [eq] at u
  change Y≤H*X ∧ X≤H*Y
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

private theorem scaled_difference {x y T C : Nat} {X Y e : Rat}
    (xX : (T:Rat)*X=(x:Rat)) (yY : (T:Rat)*Y=(y:Rat))
    (xy : x≤y) (little : (y-x)*C≤T) (pos : 0<T) (den : 0<C) (rate : 1≤(C:Rat)*e) :
    Close e X Y := by
  have Tpos : (0:Rat)<T := by exact_mod_cast pos
  have Cpos : (0:Rat)<C := by exact_mod_cast den
  have hm : (y-x)*C+x*C=y*C := by rw [←Nat.add_mul,Nat.sub_add_cancel xy]
  have cap : y*C≤T+x*C := by omega
  have cap' : (y:Rat)*(C:Rat)≤T+(x:Rat)*C := by exact_mod_cast cap
  have xy' : (x:Rat)≤(y:Rat) := by exact_mod_cast xy
  rw [←xX,←yY] at xy' cap'
  have compare := Rat.le_of_mul_le_mul_left xy' Tpos
  have budget := Rat.mul_le_mul_of_nonneg_left rate (Rat.le_of_lt Tpos)
  have ep : 0≤e := by
    apply Rat.le_of_mul_le_mul_left (c:=(C:Rat)) _ Cpos
    rw [Rat.mul_zero]; grind
  constructor
  · grind
  · apply Rat.le_of_mul_le_mul_left (c:=(T:Rat)*(C:Rat)) _ (Rat.mul_pos Tpos Cpos)
    grind

private theorem double_close {z e X Y : Rat} (zp : 0<z) (total : z*2=e) (h : Close z X Y) : Close e X Y := by
  obtain ⟨a,b⟩ := h
  constructor <;> grind

private theorem join_close {e z X Y Z : Rat} (total : z*2=e) (h : Close z X Y) (k : Close z Y Z) : Close e X Z := by
  obtain ⟨a,b⟩ := h; obtain ⟨c,d⟩ := k
  constructor <;> grind

/-- Proposition 3.7, count and fill limits together. The second component
asserts convergence to `exp(-u)` through its Euler representatives. -/
theorem endpoint_limits (n a b : Nat → Nat) (hn : ∀d, 2≤n d) (mass : ∀d,0<a d+b d)
    (μ : Mean) (positive : PositiveMean μ) (conv : MeanConverges n a b μ) (side : SideWindow n) :
    ∀ e : Rat, 0<e → ∃ D, ∀d, D≤d →
      (∀ E : Nat → Prop, Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length
        (fun bits => E (emptyCount (hn d) bits))) ((lawName μ E).val d)) ∧
      Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length (fillEvent boxAdj))
        ((1-μ.val d/(eulerSize μ d:Rat))^(eulerSize μ d)) := by
  obtain ⟨s,t,A,B,H,S,hs,ht,ha,hb,gap,good⟩ := localization mass side (mean_window mass μ positive conv)
  have health : ∃D,∀d,D≤d → (1:Rat)≤(H:Rat)*healthyRate (a d) (b d) := by
    refine ⟨S,?_⟩
    intro d hd
    have mpos : (0:Rat)<((a d+b d:Nat):Rat) := by exact_mod_cast mass d
    have k := (good d hd).2.2.2.2
    apply Rat.le_of_mul_le_mul_right (c:=((a d+b d:Nat):Rat)) _ mpos
    rw [Rat.one_mul,Rat.mul_assoc,healthyRate,Rat.div_mul_cancel (Rat.ne_of_gt mpos)]
    exact_mod_cast k
  intro e he
  let z := e/2
  have zp : 0<z := (Rat.lt_div_iff (by decide)).mpr (by simpa using he)
  have ze : z*2=e := Rat.div_mul_cancel (by decide)
  obtain ⟨D,all⟩ := poisson_from_edge_mean n a b μ hn mass H health conv z zp
  obtain ⟨C,cp,recip⟩ := reciprocal z zp
  obtain ⟨J,error⟩ := PoissonFilling.fills_iff_no_empty_up_to_error A B C s t ha hb hs ht gap
  refine ⟨max S (max D J),?_⟩
  intro d hd
  have ⟨n4,sl,half,ord,_⟩ := good d (by omega)
  have probs := all d (by omega)
  refine ⟨fun E => double_close zp ze (probs E),?_⟩
  let Q := (sites (n d) (d+1)).length
  let W := (a d+b d)^Q
  let Z (bits : Input d (n d)) := emptyCount (hn d) bits=0
  let p := density (a d) (b d)
  have h₁ : (W:Rat)*eval p Q (fillEvent boxAdj)=(fillWeight (boxAdj (d:=d+1) (n:=n d)) (a d) (b d):Rat) := by
    simpa only [W,Rat.natCast_pow] using eval_eq_weight (a d) (b d) Q (mass d) (fillEvent boxAdj)
  have h₂ : (W:Rat)*eval p Q Z=(weight (a d) (b d) Q Z:Rat) := by
    simpa only [W,Rat.natCast_pow] using eval_eq_weight (a d) (b d) Q (mass d) Z
  have ⟨sub,er⟩ := error d (n d) (a d) (b d) (by omega) n4 sl (mass d) half ord (hn d)
  have hW : (a d+b d)^((n d)^(d+1))=W := by simp only [W,Q,sites_length]
  rw [hW] at er
  have fz := scaled_difference h₁ h₂ sub er (Nat.pow_pos (mass d)) cp recip
  have law := probs (fun j => j=0)
  rw [law_zero] at law
  exact join_close ze fz law

/-- Convergence of the actual side-to-dimension ratio to an interior real
number, written using a rational Cauchy representative of the aspect ratio. -/
def InteriorAspect (n : Nat → Nat) (α : Name) : Prop :=
  (∃ r : Rat, 0<r ∧ ∃D,∀i,D≤i → r≤α.val i ∧ α.val i≤1-r) ∧
    ∀ e : Rat, 0<e → ∃D,∀d,D≤d → Close e ((n d:Rat)/((d+1:Nat):Rat)) (α.val d)

private theorem window_from_band {n : Nat → Nat} (a b : Rat)
    (lo : 0<a) (ord : a≤b) (hi : b≤1) (near : b<2*a)
    (band : ∃D,∀d,D≤d → a≤(n d:Rat)/((d+1:Nat):Rat) ∧ (n d:Rat)/((d+1:Nat):Rat)≤b) :
    SideWindow n := by
  obtain ⟨A,B,hAB,eqA⟩ := weights_of_rat (Rat.le_of_lt lo) (Rat.le_trans ord hi)
  obtain ⟨U,V,hUV,eqB⟩ := weights_of_rat (Rat.le_trans (Rat.le_of_lt lo) ord) hi
  obtain ⟨D,good⟩ := band
  let s := A*(U+V)
  let v := U*(A+B)
  let t := (A+B)*(U+V)
  have tp : 0<t := Nat.mul_pos hAB hUV
  have tr : (0:Rat)<t := by exact_mod_cast tp
  have ab : ((A+B:Nat):Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt hAB)
  have uv : ((U+V:Nat):Rat)≠0 := by exact_mod_cast (Nat.ne_of_gt hUV)
  have hA := (congrArg (fun p => p*((A+B:Nat):Rat)) eqA).symm.trans (Rat.div_mul_cancel ab)
  have hB := (congrArg (fun p => p*((U+V:Nat):Rat)) eqB).symm.trans (Rat.div_mul_cancel uv)
  change a*((A+B:Nat):Rat)=A at hA
  change b*((U+V:Nat):Rat)=U at hB
  have sEq : a*(t:Rat)=s := by dsimp only [s,t]; simp only [Rat.natCast_mul]; grind
  have vEq : b*(t:Rat)=v := by dsimp only [v,t]; simp only [Rat.natCast_mul]; grind
  have sp := Rat.mul_pos lo tr
  have cmp := Rat.mul_le_mul_of_nonneg_right ord (Rat.le_of_lt tr)
  have vt := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt tr)
  have two := Rat.mul_lt_mul_of_pos_right near tr
  rw [sEq] at sp
  rw [sEq,vEq] at cmp
  rw [vEq,Rat.one_mul] at vt
  rw [vEq,Rat.mul_assoc,sEq] at two
  refine ⟨s,t,v,D,by exact_mod_cast sp,tp,by exact_mod_cast cmp,by exact_mod_cast vt,by exact_mod_cast two,?_⟩
  intro d hd
  let dim := d+1
  have pos : (0:Rat)<dim := by exact_mod_cast (show 0<dim by dsimp [dim]; omega)
  have eq := Rat.div_mul_cancel (a:=(n d:Rat)) (Rat.ne_of_gt pos)
  obtain ⟨l,r⟩ := good d hd
  have l' := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pos)
  have r' := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt pos)
  rw [eq] at l' r'
  have ll := Rat.mul_le_mul_of_nonneg_left l' (Rat.le_of_lt tr)
  have rr := Rat.mul_le_mul_of_nonneg_left r' (Rat.le_of_lt tr)
  have lhs : (t:Rat)*(a*(dim:Rat))=(s:Rat)*dim := by rw [←sEq]; grind
  have rhs : (t:Rat)*(b*(dim:Rat))=(v:Rat)*dim := by rw [←vEq]; grind
  rw [lhs] at ll
  rw [rhs] at rr
  exact ⟨by exact_mod_cast ll,by exact_mod_cast rr⟩

/-- Every convergent aspect ratio in the open unit interval eventually
lies in one fixed admissible rational window. -/
theorem window_of_aspect {n : Nat → Nat} {α : Name} (aspect : InteriorAspect n α) : SideWindow n := by
  obtain ⟨⟨r,rp,A,interior⟩,conv⟩ := aspect
  let z := r/16
  have zp : 0<z := (Rat.lt_div_iff (by decide)).mpr (by simpa using rp)
  have ze : z*16=r := Rat.div_mul_cancel (by decide)
  obtain ⟨B,cauchy⟩ := α.cauchy z zp
  obtain ⟨C,near⟩ := conv z zp
  let D := A+B+C
  let x := α.val D
  have ⟨lx,ux⟩ := interior D (by dsimp [D]; omega)
  change r≤x at lx
  change x≤1-r at ux
  apply window_from_band (x-2*z) (x+2*z) (by grind) (by grind) (by grind) (by grind)
  refine ⟨D,?_⟩
  intro d hd
  obtain ⟨l,u⟩ := near d (by dsimp [D] at hd; omega)
  obtain ⟨l',u'⟩ := cauchy d D (by dsimp [D] at hd; omega) (by dsimp [D]; omega)
  change _≤x+z at l'
  change x≤_ at u'
  constructor <;> grind

/-- The endpoint limit under precisely the two side regimes in the
manuscript, for varying rational Bernoulli parameters. -/
theorem printed_endpoint (n a b : Nat → Nat) (hn : ∀d, 2≤n d) (mass : ∀d,0<a d+b d)
    (μ : Mean) (positive : PositiveMean μ) (conv : MeanConverges n a b μ)
    (side : (∃D,∀d,D≤d → n d=d+1) ∨ ∃ α : Name, InteriorAspect n α) :
    ∀ e : Rat, 0<e → ∃ D, ∀d, D≤d →
      (∀ E : Nat → Prop, Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length
        (fun bits => E (emptyCount (hn d) bits))) ((lawName μ E).val d)) ∧
      Close e (eval (density (a d) (b d)) (sites (n d) (d+1)).length (fillEvent boxAdj))
        ((1-μ.val d/(eulerSize μ d:Rat))^(eulerSize μ d)) := by
  apply endpoint_limits n a b hn mass μ positive conv
  rcases side with ⟨D,diag⟩ | ⟨α,asp⟩
  · exact ⟨1,1,1,D,by decide,by decide,Nat.le_refl _,Nat.le_refl _,by decide,fun d hd => by simp [diag d hd]⟩
  · exact window_of_aspect asp

end Bootstrap.EndpointFilling
