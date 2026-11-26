import Bootstrap.SharpRead
import Bootstrap.SharpReadLower
import Bootstrap.UniformEvents

/-! Read-k Chernoff bounds for independent bits with coordinate-dependent
biases, allowing deterministic coordinates as well. -/
namespace Bootstrap.HeterogeneousRead
open Bernoulli ProductPolynomial

abbrev Mass (n : Nat) := Fin n→Nat×Nat

def value : {n : Nat} → Mass n → (Bits n→Nat) → Nat
  | 0,_,f => f (fun i=>i.elim0)
  | _+1,v,f => (v 0).2*value (fun i=>v i.succ) (fun s=>f (prepend false s))+
    (v 0).1*value (fun i=>v i.succ) (fun s=>f (prepend true s))

def total {n : Nat} (v : Mass n) := finProduct (fun i=>(v i).1+(v i).2)

open Classical in
noncomputable def event {n : Nat} (v : Mass n) (E : Bits n→Prop) :=
  value v (fun s=>if E s then 1 else 0)

noncomputable def mean {n l : Nat} (v : Mass n) (I : Fin l→Bits n→Bool) :=
  functionSum (fun i=>event v (fun s=>I i s=true))

theorem value_const {n : Nat} (v : Mass n) (c : Nat) : value v (fun _=>c)=c*total v := by
  induction n with
  | zero => simp [value,total]
  | succ n ih =>
    dsimp only [value]; rw [ih]
    unfold total; rw [finProduct_succ]
    simp only [Nat.add_mul,Nat.mul_add]; ac_rfl

theorem value_mono {n : Nat} (v : Mass n) {f g : Bits n→Nat} (h : ∀s, f s≤g s) :
    value v f≤value v g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ (fun s=>h (prepend false s))))
      (Nat.mul_le_mul_left _ (ih _ (fun s=>h (prepend true s))))

theorem value_add {n : Nat} (v : Mass n) (f g : Bits n→Nat) :
    value v (fun s=>f s+g s)=value v f+value v g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [value,ih,Nat.mul_add]; omega

theorem value_mul {n : Nat} (v : Mass n) (c : Nat) (f : Bits n→Nat) :
    value v (fun s=>c*f s)=c*value v f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [value,ih,Nat.mul_add]; ac_rfl

theorem event_bound {n : Nat} (v : Mass n) (E : Bits n→Prop) : event v E≤total v := by
  rw [←Nat.one_mul (total _),←value_const]
  apply value_mono; intro s; split <;> omega

theorem event_markov {n : Nat} (v : Mass n) (E : Bits n→Prop) (f : Bits n→Nat) (c : Nat)
    (h : ∀s, E s → c≤f s) : event v E*c≤value v f := by
  unfold event; rw [Nat.mul_comm,←value_mul]; apply value_mono
  intro s; split <;> simp_all

theorem value_switch {n : Nat} (v : Mass n) (I : Bits n→Bool) (t u : Nat) :
    value v (fun s=>if I s then t else u)=t*event v (fun s=>I s=true)+u*event v (fun s=>I s=false) := by
  unfold event; rw [←value_mul,←value_mul,←value_add]
  apply congrArg (value v); funext s; cases h : I s <;> simp [h]

theorem mean_value {n l : Nat} (v : Mass n) (I : Fin l→Bits n→Bool) : mean v I=value v (successes I) := by
  induction l with
  | zero => change functionSum (l:=0) _=value v (fun _=>0); simp [functionSum,value_const]
  | succ l ih =>
    let J := fun j : Fin l=>I j.succ
    have he : successes I=fun s=>(if I 0 s then 1 else 0)+successes J s := rfl
    rw [he,value_add,value_switch v (I 0),←ih J]
    unfold mean; rw [functionSum_succ]; simp [J]

theorem finner {n l k : Nat} (v : Mass n) (hk : 0<k) (mask : Fin l→Bits n)
    (F : Fin l→Bits n→Nat) (dep : ∀ i, UsesOnly (mask i) (F i))
    (read : ∀ j, ones l (fun i=>mask i j)≤k) :
    (value v (fun s=>finProduct (fun i=>F i s)))^k*(total v)^l ≤
      (total v)^k*finProduct (fun i=>value v (fun s=>(F i s)^k)) := by
  induction n with
  | zero =>
    simp only [value, total, finProduct_zero, Nat.one_pow, Nat.mul_one, Nat.one_mul]
    rw [finProduct_pow (fun i => F i (fun j => Fin.elim0 j)) k]
    exact Nat.le_refl _
  | succ n ih =>
    let a := (v 0).1
    let b := (v 0).2
    let next : Mass n := fun i=>v i.succ
    let tail := fun i (j : Fin n) => mask i j.succ
    let f (c : Bool) := fun i (s : Bits n) => F i (prepend c s)
    let M (c : Bool) := value next (fun s => finProduct (fun i => f c i s))
    let arm (c : Bool) (i : Fin l) := value next (fun s => (f c i s)^k)
    let W := total next
    have hd (c : Bool) (i : Fin l) : UsesOnly (tail i) (f c i) := by
      intro s t hs
      apply dep i
      intro j
      exact Fin.cases (fun _ => rfl) (fun z hz => hs z hz) j
    have hI (c : Bool) : (M c)^k*W^l ≤ W^k*finProduct (arm c) :=
      ih next tail (f c) (hd c) (fun j => read j.succ)
    have static (i : Fin l) (h : mask i 0=false) : arm false i=arm true i := by
      have he (s : Bits n) : f false i s = f true i s := by
        apply dep i
        intro j
        exact Fin.cases (fun hh => by simp [h] at hh) (fun _ _ => rfl) j
      apply congrArg (value next)
      funext s
      rw [he]
    have combined := sparse_holder a b (M false) (M true) (W^l) (W^k) k l hk
      (fun i => mask i 0) (arm false) (arm true) (read 0) static (hI false) (hI true)
    have eq : total v=W*(a+b) := by rw [total,finProduct_succ,Nat.mul_comm]; rfl
    rw [eq]
    change (b*M false+a*M true)^k * (W*(a+b))^l ≤
      (W*(a+b))^k * finProduct (fun i => b*arm false i+a*arm true i)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
    exact combined

theorem tilt {n l k : Nat} (v : Mass n) (hk : 0<k) (mask : Fin l→Bits n)
    (I : Fin l→Bits n→Bool) (dep : ∀ i, UsesOnly (mask i) (I i))
    (read : ∀ j, ones l (fun i=>mask i j)≤k) (t u r : Nat) (E : Bits n→Prop)
    (bound : ∀s, E s → t^r*u^(l-r)≤t^(successes I s)*u^(l-successes I s)) :
    let W := total v
    let P := event v E
    let M := mean v I
    l^l*((P*(t^r*u^(l-r)))^k*W^l)≤W^k*(t^k*M+u^k*(l*W-M))^l := by
  intro W P M
  let yes i := event v (fun s=>I i s=true)
  let no i := event v (fun s=>I i s=false)
  let F i (s : Bits n) := if I i s then t else u
  have fit (i : Fin l) : yes i+no i=W := by
    have h:=value_switch v (I i) 1 1
    simpa only [ite_self,value_const,Nat.one_mul] using h.symm
  have hm := finner v hk mask F (fun i s z h=>by simp only [F,dep i s z h]) read
  have per i : value v (fun s=>(F i s)^k)=t^k*yes i+u^k*no i := by
    rw [←value_switch v (I i)]; apply congrArg (value v); funext s; cases h : I i s <;> simp [F,h]
  have cfg s : finProduct (fun i=>F i s)=t^(successes I s)*u^(l-successes I s) := count_product ..
  simp only [cfg,per] at hm
  let C i := t^k*yes i+u^k*no i
  have tot : functionSum yes+functionSum no=l*W := by rw [←functionSum_add]; simp only [fit,functionSum_const]
  have comp : functionSum no=l*W-M := by change functionSum no=l*W-functionSum yes; omega
  have ag := scaled_amgm (List.ofFn C)
  simp only [List.length_ofFn] at ag
  change l^l*finProduct C≤(functionSum C)^l at ag
  have eq : functionSum C=t^k*M+u^k*(l*W-M) := by simp only [C,functionSum_add,functionSum_mul,comp]; rfl
  rw [eq] at ag
  have mv := event_markov v E _ _ bound
  have tail := Nat.le_trans (Nat.mul_le_mul_right (W^l) (Nat.pow_le_pow_left mv k)) hm
  exact Nat.le_trans (Nat.mul_le_mul_left (l^l) tail) (by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ ag)

theorem upper_finite {n l k : Nat} (v : Mass n) (hp : 0<total v) (hk : 0<k) (r : Nat) (hr : 0<r)
    (hrl : r≤l) (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool) (dep : ∀ i, UsesOnly (mask i) (I i))
    (read : ∀ j, ones l (fun i=>mask i j)≤k) (gap : mean v I≤r*total v) :
    let W := total v
    let P := event v (fun s=>r≤successes I s)
    (P^k*(r*W)^r)*l^l≤(W^k*(mean v I)^r)*(l+r)^l := by
  apply upper_from_tilts _ _ _ _ _ _ hp hk hr hrl gap
  · rw [mean_value]; exact event_markov v _ _ _ (fun _ h=>h)
  · exact fun t u h=>tilt v hk mask I dep read t u r _ (fun _ s=>tilt_up h s (ones_le _))

theorem mean_bound {n l : Nat} (v : Mass n) (I : Fin l→Bits n→Bool) : mean v I≤l*total v := by
  induction l with
  | zero => simp [mean,functionSum]
  | succ l ih =>
    unfold mean; rw [functionSum_succ,Nat.succ_mul,Nat.add_comm (l*_)]; exact Nat.add_le_add (event_bound ..) (ih _)

theorem lower_finite {n l k : Nat} (v : Mass n) (hk : 0<k) (r T U : Nat)
    (rl : r≤l) (tp : 0<T) (tu : T≤U) (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k) :
    let P := event v (fun s=>successes I s≤r)
    let W := total v
    let M := mean v I
    (P^k*T^r)*(U*(l*W))^l≤W^k*U^r*(T*M+U*(l*W-M))^l :=
  lower_from_tilts _ _ _ _ _ _ _ _ hk rl tp tu
    (fun t u h=>tilt v hk mask I dep read t u r _ (fun _ s=>tilt_down h s rl))

theorem lower_gaussian {n l k : Nat} (v : Mass n) (hp : 0<total v) (lp : 0<l) (hk : 0<k)
    (r T U : Nat) (rl : r≤l) (tp : 0<T) (tu : T≤U) (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (cut : r*U*total v≤T*mean v I) :
    let P := event v (fun s=>successes I s≤r)
    let W := total v
    let μ := (mean v I:Rat)/(W:Rat)
    let η := 1-(T:Rat)/U
    P=0 ∨ ∀ J : Nat, 0<J → μ*η*η≤2*((k:Rat)*(LogLikelihood.meshLog J W-LogLikelihood.meshLog J P)+
      ((k:Rat)+r+l+2)*(1/(J:Rat))) := by
  rcases lower_gaussian_from_finite _ _ _ _ _ _ _ _ hp lp tp tu (mean_bound ..) cut
    (lower_finite v hk r T U rl tp tu mask I dep read) with z|h
  · exact Or.inl z
  · exact Or.inr (fun J jp=>(h J jp).1)



noncomputable def weights (x : Name) (j : Nat) : Nat×Nat :=
  let h := weights_of_rat (x.unit j).1 (x.unit j).2
  ⟨Classical.choose h,Classical.choose (Classical.choose_spec h)⟩

private theorem weights_spec (x : Name) (j : Nat) : let (a,b):=weights x j
    0<a+b ∧ (a:Rat)/((a+b:Nat):Rat)=x.val j := by
  exact Classical.choose_spec (Classical.choose_spec (weights_of_rat (x.unit j).1 (x.unit j).2))

private theorem has_name (p : UnitReal) : ∃ x : Name, Quotient.mk _ x=p := by
  induction p using Quotient.inductionOn with | _ x => exact ⟨x,rfl⟩

noncomputable def representative (p : UnitReal) := Classical.choose (has_name p)

theorem represents (p : UnitReal) : Quotient.mk _ (representative p)=p := Classical.choose_spec (has_name p)

noncomputable def sample {n : Nat} (p : Fin n→UnitReal) (j : Nat) : Mass n :=
  fun i=>weights (representative (p i)) j

theorem sample_positive {n : Nat} (p : Fin n→UnitReal) (j : Nat) : 0<total (sample p j) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,finProduct_succ]
    exact Nat.mul_pos (weights_spec (representative (p 0)) j).1 (ih (fun i=>p i.succ))

/-- Expectation of f/c under an arbitrary vector of independent real biases.
Conditioning on the first coordinate constructs an actual Cauchy real. -/
noncomputable def expectationName {c : Nat} (hc : 0<c) : {n : Nat} → (Fin n→UnitReal) →
    (f : Bits n→Nat) → (∀s, f s≤c) → Name
  | 0,_,f,h => ProductPolynomial.meanName (RealCritical.constant 0 ⟨by decide,by decide⟩) c hc 0 f h
  | _+1,p,f,h => blendName (representative (p 0))
      (expectationName hc (fun i=>p i.succ) (fun s=>f (prepend false s)) (fun s=>h _))
      (expectationName hc (fun i=>p i.succ) (fun s=>f (prepend true s)) (fun s=>h _))

theorem sample_value {n c : Nat} (p : Fin n→UnitReal) (j : Nat) (hc : 0<c) (f : Bits n→Nat)
    (h : ∀s,f s≤c) : ((total (sample p j)):Rat)*(c:Rat)*(expectationName hc p f h).val j=
      (value (sample p j) f:Rat) := by
  induction n with
  | zero =>
    change 1*(c:Rat)*((f (fun i=>i.elim0):Rat)/c)=_
    rw [Rat.one_mul,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hc))]; rfl
  | succ n ih =>
    let q (i : Fin n) := p i.succ
    let a := (sample p j 0).1
    let b := (sample p j 0).2
    let T := total (sample q j)
    let u := ((representative (p 0))).val j
    let w := ((a+b:Nat):Rat)
    have spec : 0<a+b ∧ (a:Rat)/w=u := weights_spec (representative (p 0)) j
    have pa : w*u=(a:Rat) := by rw [←spec.2,Rat.mul_comm]; exact Rat.div_mul_cancel (by dsimp only [w]; exact_mod_cast Nat.ne_of_gt spec.1)
    have pb : w*(1-u)=(b:Rat) := by have plus : w=(a:Rat)+b := Rat.natCast_add ..; grind only
    let off s := f (prepend false s)
    let on s := f (prepend true s)
    have f0 := ih q off (fun _=>h _)
    have f1 := ih q on (fun _=>h _)
    let z := (expectationName hc q off (fun _=>h _)).val j
    let o := (expectationName hc q on (fun _=>h _)).val j
    change (T:Rat)*c*z=_ at f0
    change (T:Rat)*c*o=_ at f1
    have ww : total (sample p j)=(a+b)*T := finProduct_succ _
    rw [ww,Rat.natCast_mul]
    change w*(T:Rat)*c*((1-u)*z+u*o)=↑(b*value (sample q j) off+a*value (sample q j) on)
    rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,←f0,←f1,←pa,←pb]
    grind only

open Classical in
noncomputable def chanceName {n : Nat} (p : Fin n→UnitReal) (E : Bits n→Prop) : Name :=
  expectationName (by decide : 0<1) p (fun s=>if E s then 1 else 0) (fun z=>by by_cases h : E z <;> simp [h])

theorem sample_event {n : Nat} (p : Fin n→UnitReal) (E : Bits n→Prop) (j : Nat) :
    (total (sample p j):Rat)*(chanceName p E).val j=(event (sample p j) E:Rat) := by
  classical
  simpa only [chanceName,show ((1:Nat):Rat)=1 by rfl,Rat.mul_one] using sample_value p j (by decide : 0<1) (fun s=>if E s then 1 else 0)
    (fun z=>by by_cases h : E z <;> simp [h])

noncomputable def meanAt {n l : Nat} (p : Fin n→UnitReal) (I : Fin l→Bits n→Bool) (j : Nat) : Rat :=
  (mean (sample p j) I:Rat)/(total (sample p j):Rat)

/-- The rational mean at each approximation is l times the Cauchy real of
the normalized success count. -/
theorem mean_is_expectation {n l : Nat} (p : Fin n→UnitReal) (lp : 0<l) (I : Fin l→Bits n→Bool) (j : Nat) :
    meanAt p I j=(l:Rat)*(expectationName lp p (successes I) (fun _=>ones_le _)).val j := by
  have eq := sample_value p j lp (successes I) (fun _=>ones_le _)
  rw [←mean_value, Rat.mul_assoc,Rat.mul_comm (total (sample p j):Rat)] at eq
  unfold meanAt
  rw [←eq,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (sample_positive p j)))]

private theorem times_power (x y : Rat) (k : Nat) : (x*y)^k=x^k*y^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,Rat.pow_succ x,Rat.pow_succ y,ih]; grind only

private theorem exchange (a b c : Rat) : a*(b*c)=b*(a*c) := by rw [←Rat.mul_assoc,Rat.mul_comm a b,Rat.mul_assoc]

private theorem normalize_upper {P W M r l k : Nat} (wp : 0<W) (x μ : Rat)
    (pr : (W:Rat)*x=P) (exp : (W:Rat)*μ=M) (finite : P^k*(r*W)^r*l^l≤W^k*M^r*(l+r)^l) :
    x^k*(r:Rat)^r*((l^l:Nat):Rat)≤μ^r*(((l+r)^l:Nat):Rat) := by
  have cas : (P:Rat)^k*((r:Rat)*W)^r*((l^l:Nat):Rat)≤(W:Rat)^k*(M:Rat)^r*(((l+r)^l:Nat):Rat) := by
    exact_mod_cast finite
  rw [←pr,←exp,times_power,times_power (r:Rat),times_power (W:Rat) μ] at cas
  apply Rat.le_of_mul_le_mul_left (c:=(W:Rat)^k*(W:Rat)^r) _
    (Rat.mul_pos (Rat.pow_pos (Rat.natCast_pos.mpr wp)) (Rat.pow_pos (Rat.natCast_pos.mpr wp)))
  simpa only [Rat.mul_assoc,Rat.mul_comm,exchange] using cas

/-- Upper read-k tail for heterogeneous real biases. This is the closed
inequality P^k r^r ≤ μ^r (1+r/l)^l, which implies the Euler bound. -/
theorem upper_real {n l k : Nat} (p : Fin n→UnitReal) (hk : 0<k) (r : Nat) (hr : 0<r) (rl : r≤l)
    (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool) (dep : ∀ i, UsesOnly (mask i) (I i))
    (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (gap : ∃ D, ∀j,D≤j → meanAt p I j≤(r:Rat)) :
    let P := chanceName p (fun s=>r≤successes I s)
    ∃ D, ∀j,D≤j → (P.val j)^k*(r:Rat)^r*((l^l:Nat):Rat)≤(meanAt p I j)^r*(((l+r)^l:Nat):Rat) := by
  obtain ⟨D,g⟩ := gap
  refine ⟨D,fun j hj=>?_⟩
  let v := sample p j
  have mass := sample_positive p j
  have ep : (total v:Rat)*meanAt p I j=(mean v I:Rat) := by
    rw [meanAt,Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr mass))
  have cap := Rat.mul_le_mul_of_nonneg_left (g j hj) (Rat.natCast_nonneg (a:=total v))
  rw [ep,Rat.mul_comm] at cap
  exact normalize_upper mass _ _ (sample_event p _ j) ep
    (upper_finite v mass hk r hr rl mask I dep read (by exact_mod_cast cap))



private theorem close_shortfall (μ r η F δ : Rat) (mp : 0<μ) (rp : 0≤r) (ηunit : Unit η)
    (dp : 0≤δ) (cut : r≤(1-η)*μ+δ) (rm : r≤μ)
    (scale : (μ-r)*(μ-r)≤2*μ*F) : μ*η*η≤2*F+2*δ := by
  let x := μ*η
  let y := μ-r
  have xp : 0≤x := Rat.mul_nonneg (Rat.le_of_lt mp) ηunit.1
  have yp : 0≤y := by dsimp [y]; grind only
  have xμ : x≤μ := by have b := Rat.mul_le_mul_of_nonneg_left ηunit.2 (Rat.le_of_lt mp); simpa only [Rat.mul_one] using b
  have yμ : y≤μ := by dsimp [y]; grind only
  have delta : x-y≤δ := by dsimp [x,y]; grind only
  have mult := Rat.mul_le_mul_of_nonneg_right delta (show 0≤x+y by grind only)
  have maxerr := Rat.mul_le_mul_of_nonneg_left (show x+y≤2*μ by grind only) dp
  change y*y≤2*μ*F at scale
  have cap : x*x≤μ*(2*F+2*δ) := by grind only
  apply Rat.le_of_mul_le_mul_right (c:=μ) _ mp
  change x*η*μ≤_
  rw [Rat.mul_assoc,Rat.mul_comm η μ]; simpa only [Rat.mul_comm μ (2*F+2*δ)] using cap

/-- Literal lower Gaussian read-k inequality, with arbitrary real η and
arbitrary independent real-coordinate biases. The logarithmic comparison is
valid uniformly along every pair of independent refinements of the bias and
integration approximations. A zero tail has infinite negative logarithm. -/
theorem lower_real {n l k : Nat} (p : Fin n→UnitReal) (lp : 0<l) (hk : 0<k) (r : Nat) (rl : r≤l)
    (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool) (dep : ∀ i, UsesOnly (mask i) (I i))
    (read : ∀ j, ones l (fun i=>mask i j)≤k) (η : Name)
    (cut : ∀ ε : Rat, 0<ε → ∃ D, ∀ j,D≤j → (r:Rat)≤(1-η.val j)*meanAt p I j+ε) :
    let E := fun s=>successes I s≤r
    ∀ ε : Rat, 0<ε → ∃ D, ∀ j J,D≤j → D≤J →
      let v := sample p j
      event v E=0 ∨ meanAt p I j*η.val j*η.val j≤
        2*(k:Rat)*(LogLikelihood.meshLog J (total v)-LogLikelihood.meshLog J (event v E))+ε := by
  intro E ε ep
  let δ := ε/4
  have pos : 0<δ := (Rat.lt_div_iff (by decide)).mpr (by simpa using ep)
  have split : δ*4=ε := Rat.div_mul_cancel (by decide)
  obtain ⟨D,rate⟩ := read_fine_mesh (k+r+l+2) δ pos
  obtain ⟨C,bound⟩ := cut δ pos
  refine ⟨D+C,fun j J hj hJ => ?_⟩
  let v := sample p j
  let P := event v E
  let W := total v
  let μ := meanAt p I j
  let F := (k:Rat)*(LogLikelihood.meshLog J W-LogLikelihood.meshLog J P)
  let R := ((k:Rat)+r+l+2)*(1/(J:Rat))
  have wp := sample_positive p j
  have wr := Rat.natCast_pos.mpr wp
  have me : μ*(W:Rat)=(mean v I:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt wr)
  have μp : 0≤μ := by
    apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)) _ wr
    rw [Rat.zero_mul,me]; exact Rat.natCast_nonneg
  have bnd := bound j (by omega)
  change (r:Rat)≤(1-η.val j)*μ+δ at bnd
  have pe := event_bound v E
  have logpos : 0≤LogLikelihood.meshLog J W-LogLikelihood.meshLog J P := by
    have cmp := LogScale.harmonic_mono (Nat.mul_le_mul_left J pe)
    unfold LogLikelihood.meshLog; dsimp only [W,P]; grind only
  have Fpos := Rat.mul_nonneg (Rat.natCast_nonneg (a:=k)) logpos
  change 0≤F at Fpos
  obtain ⟨jp,sz⟩ := rate J (by omega)
  have Rs : R≤δ := by simpa only [R,Rat.natCast_add,Rat.natCast_ofNat] using sz
  by_cases zero : P=0
  · exact Or.inl zero
  right
  change μ*η.val j*η.val j≤2*(k:Rat)*(LogLikelihood.meshLog J W-LogLikelihood.meshLog J P)+ε
  rw [Rat.mul_assoc (2:Rat)]
  change μ*η.val j*η.val j≤2*F+ε
  by_cases μ0 : μ=0
  · rw [μ0,Rat.zero_mul,Rat.zero_mul]; grind only
  have mp : 0<μ := by grind only
  by_cases rm : (r:Rat)≤μ
  · have cl := Rat.mul_le_mul_of_nonneg_right rm (Rat.le_of_lt wr)
    rw [me] at cl
    have nth : r*W≤mean v I := by exact_mod_cast cl
    have gauss := (lower_gap_from_finite l k r P W (mean v I) wp lp (mean_bound ..) nth
      (fun T U tp tu=>lower_finite v hk r T U rl tp tu mask I dep read)).resolve_left zero
    have val := gauss J jp
    change (μ-r)*(μ-r)≤2*μ*(F+R) at val
    have z := close_shortfall μ r _ (F+R) δ mp Rat.natCast_nonneg (η.unit j) (Rat.le_of_lt pos) bnd rm val
    grind only
  · have small : μ*η.val j≤δ := by grind only
    have non := Rat.mul_nonneg μp (η.unit j).1
    have eas := Rat.mul_le_mul_of_nonneg_left (η.unit j).2 non
    rw [Rat.mul_one] at eas
    grind only



open LogLikelihood

private theorem end_cost (J l r : Nat) (jp : 0<J) (lp : 0<l) :
    (l:Rat)*(meshLog J (l+r)-meshLog J l)≤(r:Rat) := by
  have tr := (mesh_trapezoid J l (l+r) jp lp (by omega)).2
  let x := meshLog J (l+r)-meshLog J l
  change 2*(l:Rat)*↑(l+r)*x≤_ at tr
  have lr : (0:Rat)<2*↑(l+r:Nat) := Rat.mul_pos (by decide) (by exact_mod_cast (show 0<l+r by omega))
  apply Rat.le_of_mul_le_mul_right (c:=2*((l+r:Nat):Rat)) _ lr
  rw [Rat.natCast_add] at tr ⊢
  have rr := Rat.mul_nonneg (Rat.natCast_nonneg (a:=r)) (Rat.natCast_nonneg (a:=r))
  change (l:Rat)*x*(2*((l:Rat)+r))≤(r:Rat)*(2*((l:Rat)+r))
  grind only

private theorem log_rate_order (J r U V W M : Nat) (jp : 0<J) (rp : 0<r) (wp : 0<W)
    (mp : 0<M) (vp : 0<V) (Upos : 0<U) (fit : U≤r*V) (gap : M*V≤W*U) :
    let u := (U:Rat)/V
    u*(meshLog J (W*U)-meshLog J (M*V)-1)≤
      (r:Rat)*(meshLog J (r*W)-meshLog J M-1)+(r:Rat)*(1/(J:Rat)) := by
  intro u
  let A := r*W
  let C := A*V
  let B := W*U
  let F := M*V
  let x := meshLog J B-meshLog J F
  let y := meshLog J C-meshLog J B
  have le : B≤C := by dsimp [B,C,A]; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left W fit
  have ax := (mesh_trapezoid J B C jp (Nat.mul_pos wp Upos) le).1
  have ap := Nat.mul_pos rp wp
  have cp := Rat.natCast_pos.mpr (Nat.mul_pos wp vp)
  have e : u*(V:Rat)=(U:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr vp))
  have diff : (r:Rat)-u≤(r:Rat)*y := by
    apply Rat.le_of_mul_le_mul_right (c:=(W:Rat)*V) _ (Rat.mul_pos (Rat.natCast_pos.mpr wp) (Rat.natCast_pos.mpr vp))
    change (C:Rat)-B≤(C:Rat)*y at ax
    dsimp only [C,B,A] at ax
    simp only [Rat.natCast_mul] at ax
    rw [←e] at ax
    grind only
  have xn : 0≤x := by
    have cmp := LogScale.harmonic_mono (Nat.mul_le_mul_left J gap)
    dsimp only [x,B,F,meshLog]; grind only
  have ur : u≤(r:Rat) := by
    apply Rat.le_of_mul_le_mul_right (c:=(V:Rat)) _ (Rat.natCast_pos.mpr vp)
    rw [e]; exact_mod_cast fit
  have mult := Rat.mul_le_mul_of_nonneg_right ur xn
  have sums := (log_mul J A V jp ap vp).2
  have sub := (log_mul J M V jp mp vp).1
  have cc : y+x≤meshLog J A-meshLog J M+1/(J:Rat) := by
    dsimp only [y,x,C,F]; grind only
  have ce := Rat.mul_le_mul_of_nonneg_left cc (Rat.natCast_nonneg (a:=r))
  change u*(x-1)≤(r:Rat)*(meshLog J A-meshLog J M-1)+_
  grind only

private theorem upper_mesh {l k r P W M : Nat} (jp : 0<J) (pp : 0<P) (wp : 0<W)
    (mp : 0<M) (rp : 0<r) (lp : 0<l)
    (test : (P^k*(r*W)^r)*l^l ≤ (W^k*M^r)*(l+r)^l) :
    (r:Rat)*(meshLog J (r*W)-meshLog J M-1)≤
      (k:Rat)*(meshLog J W-meshLog J P)+((k:Rat)+r+l+2)*(1/(J:Rat)) := by
  have price := end_cost J l r jp lp
  have bound := finite_tilt_log jp pp wp lp (by omega : 0<l+r) (Nat.mul_pos rp wp) mp test
  grind only

/-- Full upper read-k Chernoff inequality for real thresholds u and
heterogeneous real biases. The parameter is u=rθ, where r is an integer
upper rounding. For r=ceil(u), the tested event is exactly {Z≥u}. The
three indices refine the bias vector, the threshold and the log integral
independently. The strict hypothesis 0<μ<u gives the displayed eventual gap. -/
theorem upper_threshold {n l k : Nat} (p : Fin n→UnitReal) (lp : 0<l) (hk : 0<k)
    (r : Nat) (rp : 0<r) (mask : Fin l→Bits n) (I : Fin l→Bits n→Bool)
    (dep : ∀ i, UsesOnly (mask i) (I i)) (read : ∀ j, ones l (fun i=>mask i j)≤k)
    (θ : Name) (gap : ∃D, ∀ i j,D≤i → D≤j → 0<meanAt p I i ∧ meanAt p I i≤(r:Rat)*θ.val j) :
    let E := fun s=>r≤successes I s
    ∀ ε : Rat, 0<ε → ∃ D, ∀ i j J,D≤i → D≤j → D≤J →
      let v := sample p i
      let uv := weights θ j
      let U := r*uv.1
      let V := uv.1+uv.2
      event v E=0 ∨ ((r:Rat)*θ.val j)*(meshLog J (total v*U)-meshLog J (mean v I*V)-1)≤
        (k:Rat)*(meshLog J (total v)-meshLog J (event v E))+ε := by
  intro E ε ep
  obtain ⟨D,small⟩ := read_fine_mesh (k+r+r+l+2) ε ep
  obtain ⟨B,g⟩ := gap
  refine ⟨B+D,fun i j J hi hj hJ=>?_⟩
  let v := sample p i
  let uv := weights θ j
  let U := r*uv.1
  let V := uv.1+uv.2
  let W := total v
  let M := mean v I
  let P := event v E
  have wp := sample_positive p i
  have spec : 0<V ∧ (uv.1:Rat)/V=θ.val j := weights_spec θ j
  have eq : (r:Rat)*θ.val j*(V:Rat)=(U:Rat) := by
    rw [←spec.2,Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr spec.1)),Rat.natCast_mul]
  have me : meanAt p I i*(W:Rat)=(M:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr wp))
  obtain ⟨mp,cap⟩ := g i j (by omega) (by omega)
  have mpos : 0<M := by
    have h := Rat.mul_pos mp (Rat.natCast_pos.mpr wp); rw [me] at h; exact_mod_cast h
  have upos : 0<U := by
    have h := Rat.mul_pos (by grind only : 0<(r:Rat)*θ.val j) (Rat.natCast_pos.mpr spec.1); rw [eq] at h; exact_mod_cast h
  have fit : U≤r*V := Nat.mul_le_mul_left r (Nat.le_add_right ..)
  have cleared : M*V≤W*U := by
    have m := Rat.mul_le_mul_of_nonneg_right cap (Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (Rat.natCast_nonneg (a:=V)))
    change _*_≤_*_ at m
    have same : (r:Rat)*θ.val j*((W:Rat)*V)=(W:Rat)*((r:Rat)*θ.val j*V) := by grind only
    rw [←Rat.mul_assoc,me,same,eq] at m
    exact_mod_cast m
  by_cases zero : P=0
  · exact Or.inl zero
  right
  by_cases rl : r≤l
  · have rr : M≤r*W := by
      apply Nat.le_of_mul_le_mul_right (c:=V) _ spec.1
      exact Nat.le_trans cleared (Nat.le_trans (Nat.mul_le_mul_left _ fit) (Nat.le_of_eq (by ac_rfl)))
    have cut := upper_finite v wp hk r rp rl mask I dep read rr
    obtain ⟨jp,sz⟩ := small J (by omega)
    have step := upper_mesh jp (Nat.zero_lt_of_ne_zero zero) wp mpos rp lp cut
    have ord := log_rate_order J r U V W M jp rp wp mpos spec.1 upos fit cleared
    have frac : (U:Rat)/V=(r:Rat)*θ.val j := by rw [←eq,Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr spec.1))]
    dsimp only at ord; rw [frac] at ord
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at sz
    change ((r:Rat)*θ.val j)*(meshLog J (W*U)-meshLog J (M*V)-1)≤(k:Rat)*(meshLog J W-meshLog J P)+ε
    grind only
  · have empty : P=0 := by
      have bad (s : Bits n) : ¬E s := fun h=>rl (Nat.le_trans h (ones_le _))
      simp [P,event,bad,value_const]
    exact False.elim (zero empty)

end Bootstrap.HeterogeneousRead
