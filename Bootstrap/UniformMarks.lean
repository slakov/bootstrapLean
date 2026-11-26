import Bootstrap.LateGlobal
import Bootstrap.Continuity

/-! Uniformity in the Bernoulli parameter for the finite profile tests.
Only the leaf centres supply negative tests; they lie in the radius-two ball. -/
namespace Bootstrap.LateInfections

open Bernoulli Witness Backward Multiscale Cover.Periodic

theorem increasing_cross {a b u v k : Nat} (E : Bits k→Prop) (incr : Increasing E)
    (order : (u+v)*a≤(a+b)*u) :
    (u+v)^k*weight a b k E≤(a+b)^k*weight u v k E := by
  let c:=(a+b)*u-(u+v)*a
  have sums : (u+v)*a+(u+v)*b=(a+b)*u+(a+b)*v := by grind only
  have h₁ : (u+v)*a+c=(a+b)*u := by dsimp only [c]; omega
  have h₂ : (a+b)*v+c=(u+v)*b := by omega
  have h:=weight_mono_density ((u+v)*a) ((a+b)*v) c k E incr
  rwa [h₁,h₂,weight_scale,weight_scale] at h

private def erasures (mask : Bits k) (E : Bits k→Prop) (s : Bits k) :=
  ∃ t, Included t s ∧ (∀ i, mask i=false → s i=t i) ∧ E t

private theorem erase_split {k : Nat} (mask : Bits (k+1)) (E : Bits (k+1)→Prop) (b : Bool) (s : Bits k) :
    erasures mask E (prepend b s) ↔
      erasures (fun i=>mask i.succ) (fun t=>E (prepend b t)) s ∨
      (b=true ∧ mask 0=true ∧ erasures (fun i=>mask i.succ) (fun t=>E (prepend false t)) s) := by
  constructor
  · rintro ⟨t,inc,eq,et⟩
    let tail:=fun (i:Fin k)=>t i.succ
    have rep : prepend (t 0) tail=t := by funext i; exact Fin.cases rfl (fun _=>rfl) i
    have h : erasures (fun i=>mask i.succ) (fun v=>E (prepend (t 0) v)) s :=
      ⟨tail,fun i hi=>inc i.succ hi,fun i hh=>eq i.succ hh,rep ▸ et⟩
    by_cases same : b=t 0
    · exact Or.inl (same ▸ h)
    · have ab : t 0=false ∧ b=true := by
        have q:=inc 0
        change (t 0=true → b=true) at q
        cases z : t 0 <;> cases b <;> simp_all
      have ht : mask 0=true := by
        cases he : mask 0
        · exact False.elim (same (eq 0 he))
        · rfl
      rw [ab.1] at h
      exact Or.inr ⟨ab.2,ht,h⟩
  · rintro (⟨t,inc,eq,hit⟩|⟨rfl,h,⟨t,inc,eq,hit⟩⟩)
    · exact ⟨prepend b t,fun i=>Fin.cases id (fun j=>inc j) i,
        fun i=>Fin.cases (fun _=>rfl) (fun j=>eq j) i,hit⟩
    · exact ⟨prepend false t,fun i=>Fin.cases (fun h=>by contradiction) (fun j=>inc j) i,
        fun i=>Fin.cases (fun q=>by simp [h] at q) (fun j=>eq j) i,hit⟩

private theorem erasures_bound (a b : Nat) (ab : a≤b) (k : Nat) (mask : Bits k) (E : Bits k→Prop) :
    weight a b k (erasures mask E)≤2^(ones k mask)*weight a b k E := by
  induction k with
  | zero =>
    have eq : weight a b 0 (erasures mask E)=weight a b 0 E :=
      weight_congr (fun s=>⟨fun ⟨t,_,_,h⟩=> (show t=s from funext (fun i=>Fin.elim0 i)) ▸ h,
        fun h=>⟨s,fun _ u=>u,fun _ _=>rfl,h⟩⟩)
    simp [eq,ones]
  | succ k ih =>
    let m:=fun (i:Fin k)=>mask i.succ
    let F:=fun s=>E (prepend false s)
    let T:=fun s=>E (prepend true s)
    let U:=weight a b k (erasures m F)
    let V:=weight a b k (erasures m T)
    let factor:=2^(ones k m)
    have u : U≤factor*weight a b k F:=ih m F
    have v : V≤factor*weight a b k T:=ih m T
    have lhs : weight a b k (fun s=>erasures mask E (prepend false s))=U :=
      weight_congr (fun s=>by simp [erase_split,m,F])
    cases head : mask 0 with
    | false =>
      have rhs : weight a b k (fun s=>erasures mask E (prepend true s))=V :=
        weight_congr (fun s=>by simp [erase_split,head,m,T])
      simp only [weight,lhs,rhs,ones,head,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
      change b*U+a*V≤factor*(b*weight a b k F+a*weight a b k T)
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left b u) (Nat.mul_le_mul_left a v))
      exact Nat.le_of_eq (by rw [Nat.mul_add]; ac_rfl)
    | true =>
      have rhs : weight a b k (fun s=>erasures mask E (prepend true s))≤V+U :=
        Nat.le_trans (weight_mono (F:=fun s=>erasures m T s ∨ erasures m F s)
          (fun s he=>by simpa only [erase_split,head,true_and,m,T,F] using he)) (weight_union_le ..)
      simp only [weight,lhs,ones,head,↓reduceIte]
      rw [Nat.add_comm 1,Nat.pow_succ]
      change b*U+a*_≤(factor*2)*(b*weight a b k F+a*weight a b k T)
      apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left a rhs) _)
      rw [Nat.mul_add a]
      have inc:=Nat.mul_le_mul_right U ab
      have uu:=Nat.mul_le_mul_left b u
      have vv:=Nat.mul_le_mul_left a v
      calc
        _ ≤ b*(factor*weight a b k F)+ (a*(factor*weight a b k T)+b*(factor*weight a b k F)) := by omega
        _ ≤ (factor*(b*weight a b k F+a*weight a b k T))*2 := by
          rw [Nat.mul_add,Nat.mul_two]
          have l : b*(factor*weight a b k F)=factor*(b*weight a b k F) := by ac_rfl
          have r : a*(factor*weight a b k T)=factor*(a*weight a b k T) := by ac_rfl
          omega
        _ = _ := by ac_rfl

private theorem marks_agree_centres {d n h g : Nat} (hn : 3≤n) (F : Site d n→Prop)
    (s t : Inputs d n) (inc : Included s t) (i : Nat) (x : Site d n)
    (same : ∀ y, distance x y≤i → (seedSet s y ↔ seedSet t y)) :
    marks neighbours (fun y=>seedSet s y ∨ F y) d h g i x →
      marks neighbours (fun y=>seedSet t y ∨ F y) d h g i x := by
  induction i generalizing x with
  | zero =>
    rintro ⟨neg,threshold⟩
    refine ⟨fun u=>neg (u.imp_left (same x (by simp)).mpr),Nat.le_trans threshold ?_⟩
    exact countOn_mono (fun _ z=>z.imp_left (seedsOn_mono inc _)) _
  | succ i ih =>
    intro hits
    apply Nat.lt_of_lt_of_le hits
    apply countOn_mono_mem
    intro z hz m
    apply ih z _ m
    intro y hy
    exact same y (by have tri:=distance_triangle x z y; have step:=neighbour_distance_one hn hz; omega)

/-- Unnormalized probability comparison of a depth-two mark with its law at
a larger reference density. The price is only exponential in `d²`, even
though its positive tests depend on a radius-three ball. -/
theorem profile_cross {d n g : Nat} (hn : 3≤n) (a b u v : Nat) (uv : u≤v)
    (order : (u+v)*a≤(a+b)*u) (x : Site d n) (F : Site d n→Prop) :
    let E (s : Inputs d n):=marks neighbours (fun y=>seedSet s y ∨ F y) d 2 g 2 x
    let k:=(sites n d).length
    (u+v)^k*weight a b k E≤(a+b)^k*(2^((2*d+1)^2)*weight u v k E) := by
  classical
  let k:=(sites n d).length
  let E (s : Inputs d n):=marks neighbours (fun y=>seedSet s y ∨ F y) d 2 g 2 x
  let hull (s : Bits k):=∃ t, Included t s ∧ E t
  let mask (i : Fin k):=decide (distance x (sites n d)[i]≤2)
  have inc : Increasing hull := fun _ _ incl ⟨t,h,e⟩=>⟨t,fun i hi=>incl i (h i hi),e⟩
  have fm (s : Bits k) (hs : hull s) : erasures mask E s := by
    obtain ⟨t,it,et⟩:=hs
    let w (i : Fin k):=if mask i then t i else s i
    have grow : Included t w := fun i hi=>by cases hh : mask i <;> simp [w,hh,hi,it i hi]
    have shrink : Included w s := fun i hi=>by cases hh : mask i <;> simp_all [w,Included]
    refine ⟨w,shrink,fun i hh=>by simp [w,hh],?_⟩
    apply marks_agree_centres hn F t w grow 2 x _ et
    intro y hy
    simp only [seedSet,seedsOn_iff_siteIndex]
    have yy : mask (siteIndex y)=true := by
      apply decide_eq_true
      change distance x ((sites n d).get (siteIndex y)) ≤2
      rw [show (sites n d).get (siteIndex y)=y from siteIndex_spec y]
      exact hy
    simp [w,yy]
  have msize : ones k mask≤(2*d+1)^2 := by
    have m:=ones_on_list (fun y=>decide (distance x y≤2)) (sites n d)
    have t:=Concentration.transfer_count x (P:=fun y=>decide (distance x y≤2)=true) (Q:=fun _=>True)
      (ys:=endpoints x 2) (sites_nodup n d) (fun z _ h=>⟨ball_subset hn (of_decide_eq_true h),trivial⟩)
    rw [Concentration.count_true,endpoints_length] at t
    exact Nat.le_trans (Nat.le_of_eq m) t
  have subset : weight a b k E ≤ weight a b k hull := weight_mono (fun s h=>⟨s,fun _ p=>p,h⟩)
  change (u+v)^k*weight a b k E≤(a+b)^k*(2^((2*d+1)^2)*weight u v k E)
  calc
    _ ≤ (u+v)^k*weight a b k hull := Nat.mul_le_mul_left _ subset
    _ ≤ (a+b)^k*weight u v k hull := increasing_cross hull inc order
    _ ≤ (a+b)^k*weight u v k (erasures mask E) := Nat.mul_le_mul_left _ (weight_mono fm)
    _ ≤ (a+b)^k*(2^(ones k mask)*weight u v k E) := Nat.mul_le_mul_left _ (erasures_bound u v uv k mask E)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) msize))

theorem uncovered_uniform (a b f R Z : Nat) (ab : a≤b) (hb : 0<b) (hf : 0<f) :
    ∃ D, ∀ d n, D≤d → 3≤n → HeightDeficit a b 1 f d n → ∀ a' b',
      (a+b)*a'≤(a'+b')*a → 0<a'+b' → ∀ x : Site d n,
      2^(Z*d)*weight a' b' _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 1) ≤
        (a'+b')^(sites n d).length := by
  obtain ⟨c,_,d₀,hc,_,localBd⟩:=Concentration.linear_deficit a b 1 f hb (by decide) hf
  let A:=4*c
  have posA : 0<A := by dsimp only [A]; omega
  obtain ⟨D,schs⟩:=tower_schedule A 0 2 posA
  obtain ⟨B,ball⟩:=ScaleGrowth.eventual_ball_budget R
  refine ⟨D+d₀+B+(3^(2+1)+1)*A+(Z+3)*2*A+36*c+1,?_⟩
  intro d n hd hn deficit aa bb order salt x
  let H:=height n
  let g:=d/(8*f)
  let K:=d^3/A
  let W:=(aa+bb)^(sites n d).length
  have HH : H≤d := by
    have le:=Nat.le_of_mul_le_mul_left (c:=f)
      (show f*(a*(2*d)+b*height n) ≤ f*((a+b)*d) by unfold HeightDeficit at deficit; omega) hf
    rw [Nat.add_mul,show a*(2*d)=2*(a*d) by ac_rfl] at le
    exact Nat.le_of_mul_le_mul_left (c:=b) (by dsimp [H]; omega) hb
  have start : 2*K+(2*d+1)^2≤d^3/c := by
    apply (Nat.le_div_iff_mul_le hc).mpr
    have v:=Nat.mul_div_le (d^3) A
    change A*K≤d^3 at v
    have width : 2*d+1≤3*d := by omega
    have s :=Nat.pow_le_pow_left width 2
    have ratio : (4*c)*((2*d+1)^2)≤d^3 := by
      calc
        _ ≤ (4*c)*(3*d)^2 := Nat.mul_le_mul_left _ s
        _ = (36*c)*(d*d) := by grind only
        _ ≤ d*(d*d) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by grind only
    have small : (2*d+1)^2≤K := (Nat.le_div_iff_mul_le posA).mpr (by dsimp only [A]; rwa [Nat.mul_comm])
    have coeff : (2*K+(2*d+1)^2)*c≤4*c*K := by
      apply Nat.le_trans (Nat.mul_le_mul_right c (show 2*K+(2*d+1)^2≤4*K by omega))
      exact Nat.le_of_eq (by ac_rfl)
    exact Nat.le_trans coeff v
  have side : n≤iterTower H (d^0) := by simpa only [Nat.pow_zero,H,tower] using le_tower_height n
  obtain ⟨J,hJ,S,zero,hd16⟩:=schs d (by omega) n H K side (Nat.le_refl _)
  have profile (y : Site d n) (p : Profile d n J) (hp : ProfileProper p) :=
    (localBd d n H (by omega) hn deficit y (ProfileInside p)
      (fun z hz=>Nat.le_trans (profile_support hn p hp z hz) hJ)).1
  have refpos : 0<(a+b)^(sites n d).length:=Nat.pow_pos (by omega)
  have errs:=scheduled_stage_errors (g:=g) (a:=aa) (b:=bb) S hd16 hn (Nat.pow_pos salt)
    (initial_mark_cost hn (by rw [zero]; exact trace_budget posA (by omega) (by omega) (Nat.le_refl _))
      (fun y p hp=>by
        rw [zero]
        let evt (s : Inputs d n):=marks neighbours (fun z=>seedSet s z ∨ ProfileInside p z) d 2 g 2 y
        let w:=weight aa bb _ evt
        let w₀:=weight a b _ evt
        let V:=(a+b)^(sites n d).length
        let v:=(2*d+1)^2
        have tr : V*w≤W*(2^v*w₀):=profile_cross hn aa bb a b ab order y (ProfileInside p)
        have catchup : 2^(2*K+v)*w₀≤V := by
          have h:=profile y p hp
          simp only [Nat.one_mul] at h
          exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) start)) h
        change w*2^(2*K)≤W
        apply (Nat.mul_le_mul_right_iff refpos).mp
        change (w*2^(2*K))*V≤W*V
        calc
          _ = 2^(2*K)*(V*w) := by ac_rfl
          _ ≤ 2^(2*K)*(W*(2^v*w₀)) := Nat.mul_le_mul_left _ tr
          _ = W*(2^(2*K+v)*w₀) := by rw [Nat.pow_add]; ac_rfl
          _ ≤ W*V := Nat.mul_le_mul_left _ catchup))
  dsimp only at errs
  rw [zero] at errs
  have u:=uncovered_stages hn (by decide : 0<2) aa bb R (scheduledStages S g) x (W/2^(K/2)) errs.1 errs.2
  have poly : 1+(2*d+1)^R*J≤2^(3*d) := by
    have s:=Nat.le_trans (ball d (by omega)) (Nat.pow_le_pow_right (by decide) (Nat.div_le_self d 2))
    have j:=Nat.le_trans (Nat.le_trans hJ HH) (Nat.le_of_lt Nat.lt_two_pow_self)
    have h:=Nat.mul_le_mul s j
    rw [←Nat.pow_add] at h
    have gt:=Nat.pow_lt_pow_right (by decide : 1<2) (show d+d<3*d by omega)
    omega
  have scalar : (Z+3)*d≤K/2 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le posA).mpr
    calc
      _ = ((Z+3)*2*A)*d := by ac_rfl
      _ ≤ d*d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d*d*d := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by grind only
  have den : 2^(Z*d)*(1+(2*d+1)^R*J)≤2^(K/2) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ poly)
    rw [←Nat.pow_add,←Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) scalar
  calc
    _ ≤ 2^(Z*d)*((1+(2*d+1)^R*J)*(W/2^(K/2))) := Nat.mul_le_mul_left _ u
    _ = (2^(Z*d)*(1+(2*d+1)^R*J))*(W/2^(K/2)) := (Nat.mul_assoc ..).symm
    _ ≤ 2^(K/2)*(W/2^(K/2)) := Nat.mul_le_mul_right _ den
    _ ≤ W := Nat.mul_div_le _ _

end Bootstrap.LateInfections
