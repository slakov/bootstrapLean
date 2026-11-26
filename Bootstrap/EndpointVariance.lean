import Bootstrap.ConditionalLines

/-! The actual random count of box edge-lines with two healthy endpoints.
In dimension `d+1`, each line has at most `2*d` other dependent partners. -/
namespace Bootstrap.CornerEdges

open Bootstrap.Bernoulli Bootstrap.Witness

open Classical in
noncomputable def mask {d n : Nat} (hn : 2 ≤ n) (e : Line d) : Bits (sites n (d+1)).length :=
  fun i => decide (OnEnd hn e (sites n (d+1))[i])

private theorem count_disj {V : Type} (P Q : V → Prop) (disjoint : ∀ x, P x → ¬Q x) (xs : List V) :
    countOn (fun x => P x ∨ Q x) xs = countOn P xs + countOn Q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [countOn,hp,hq,ih] <;>
      first | omega | exact (disjoint _ hp hq).elim

private theorem none_count {V : Type} (xs : List V) (Q : V → Prop) (h : ∀ x ∈ xs, ¬Q x) :
    countOn Q xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [countOn,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

open Classical in
private theorem singleton_count {V : Type} (xs : List V) (nodup : xs.Nodup) (z : V) :
    countOn (fun x => x=z) xs = if z ∈ xs then 1 else 0 := by
  classical
  induction xs with
  | nil => simp [countOn]
  | cons x xs ih =>
    have unique := List.nodup_cons.mp nodup
    have h := ih unique.2
    by_cases hz : x=z
    · subst x
      simp [countOn,h,unique.1]
    · simp [countOn,h,hz,Ne.symm hz]

private theorem count_members {V : Type} (xs ys : List V) (unique : xs.Nodup)
    (distinct : ys.Nodup) (subset : ys ⊆ xs) :
    countOn (fun x => x ∈ ys) xs = ys.length := by
  classical
  induction ys with
  | nil => exact none_count xs _ (by simp)
  | cons z zs ih =>
    have h := List.nodup_cons.mp distinct
    have zi : z ∈ xs := subset (by simp)
    have recs :=  ih h.2 (fun y hy => subset (List.mem_cons_of_mem z hy))
    rw [countOn_congr (J := fun x => x=z ∨ x ∈ zs) xs (fun _ _ => List.mem_cons)]
    rw [count_disj _ _ (fun x hx => hx ▸ h.1),singleton_count xs unique z,if_pos zi,recs]
    simp [Nat.add_comm]

private theorem count_members_le {V : Type} (xs ys : List V) (unique : xs.Nodup) :
    countOn (fun x => x ∈ ys) xs ≤ ys.length := by
  classical
  induction ys with
  | nil => exact Nat.le_of_eq (none_count xs _ (by simp))
  | cons z zs ih =>
    have u := countOn_cover (P := fun x => x ∈ z::zs) (Q := fun x => x=z)
      (R := fun x => x ∈ zs) (fun _ => List.mem_cons.mp) xs
    rw [singleton_count xs unique z] at u
    simp only [List.length_cons]
    split at u <;> omega

private theorem mask_two {d n : Nat} (hn : 2 ≤ n) (e : Line d) :
    ones (sites n (d+1)).length (mask hn e)=2 := by
  classical
  let ends := [point hn e (low hn),point hn e (high hn)]
  have unique : ends.Nodup := by simp [ends,ends_differ hn e]
  have h := count_members (sites n (d+1)) ends (sites_nodup ..) unique (fun _ _ => mem_sites _)
  rw [show ones _ (mask hn e) = _ from ones_on_list (fun y => decide (OnEnd hn e y)) (sites n (d+1))]
  simpa [ends,OnEnd] using h

private theorem separate_four {d n : Nat} (hn : 2 ≤ n) (e f : Line d) (sep : ¬overlap hn e f) :
    ones (sites n (d+1)).length (unionMask (mask hn e) (mask hn f))=4 := by
  classical
  let u := point hn e (low hn)
  let v := point hn e (high hn)
  let x := point hn f (low hn)
  let y := point hn f (high hn)
  have ux : u≠x := fun h => sep ⟨u,Or.inl rfl,Or.inl h⟩
  have uy : u≠y := fun h => sep ⟨u,Or.inl rfl,Or.inr h⟩
  have vx : v≠x := fun h => sep ⟨v,Or.inr rfl,Or.inl h⟩
  have vy : v≠y := fun h => sep ⟨v,Or.inr rfl,Or.inr h⟩
  have uv : u≠v := ends_differ hn e
  have xy : x≠y := ends_differ hn f
  let ends := [u,v,x,y]
  have unique : ends.Nodup := by simp [ends,ux,uy,vx,vy,uv,xy]
  have h := count_members (sites n (d+1)) ends (sites_nodup ..) unique (fun _ _ => mem_sites _)
  let both z := decide (OnEnd hn e z) || decide (OnEnd hn f z)
  change ones _ (fun i => both (sites n (d+1))[i])=4
  rw [ones_on_list both (sites n (d+1))]
  simpa [both,ends,OnEnd,u,v,x,y,or_assoc] using h

private theorem partners_on {d n : Nat} (hn : 2≤n) (e : Line d) (xs : List (Line d)) :
    dependentPartners (xs.map (mask hn)) (mask hn e) ≤ countOn (overlap hn e) xs := by
  classical
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons f xs ih =>
    change (if ones _ (unionMask (mask hn e) (mask hn f))=4 then 0 else 1) +
      dependentPartners (xs.map (mask hn)) (mask hn e) ≤
      (if overlap hn e f then 1 else 0) + countOn (overlap hn e) xs
    by_cases h : overlap hn e f
    · rw [if_pos h]
      split <;> omega
    · rw [if_neg h,if_pos (separate_four hn e f h)]
      omega

theorem partner_bound {d n : Nat} (hn : 2 ≤ n) (e : Line d) :
    dependentPartners ((lines d).map (mask hn)) (mask hn e) ≤ 2*d+1 := by
  have cover := countOn_mono (Q := fun f => f ∈ e::neighbours hn e)
    (fun f (h : overlap hn e f) => List.mem_cons.mpr ((overlap_partner h).imp Eq.symm id)) (lines d)
  have cap := count_members_le (lines d) (e::neighbours hn e) (lines_nodup d)
  rw [List.length_cons,neighbours_length] at cap
  exact Nat.le_trans (partners_on _ _ _) (Nat.le_trans cover cap)

private theorem all_healthy {k : Nat} (mask s : Bits k) :
    healthyMask k mask s ↔ ∀ i, mask i=true → s i=false := by
  induction k with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => trivial⟩
  | succ k ih =>
    rw [healthyMask,ih]
    constructor
    · rintro ⟨hd,ht⟩
      intro j
      refine Fin.cases (motive := fun i => mask i=true → s i=false) ?_ ht j
      rcases hd with h|h
      · simp [h]
      · exact fun _ => h
    · intro all
      refine ⟨?_,fun i => all i.succ⟩
      cases h : mask 0
      · exact Or.inl rfl
      · exact Or.inr (all 0 h)

private theorem mask_iff {d n : Nat} (hn : 2≤n) (e : Line d) (s : Input d n) :
    healthyMask _ (mask hn e) s ↔ eligible hn (fun x => s (siteIndex x)) e=true := by
  classical
  rw [all_healthy]
  simp only [eligible,Bool.not_eq_true',Bool.or_eq_false_iff]
  constructor
  · intro all
    constructor
    · apply all
      exact decide_eq_true (by rw [siteIndex_spec]; exact Or.inl rfl : OnEnd hn e _)
    · apply all
      exact decide_eq_true (by rw [siteIndex_spec]; exact Or.inr rfl : OnEnd hn e _)
  · intro ⟨hl,hh⟩ i hmask
    have h : OnEnd hn e (sites n (d+1))[i] := of_decide_eq_true hmask
    have eq : siteIndex (sites n (d+1))[i] = i := by
      apply sample_indices_injective (sites n (d+1)) (sites_nodup ..)
      exact congrArg siteIndex (siteIndex_spec _)
    rcases h with h|h
    · rwa [←eq,h]
    · rwa [←eq,h]

/-- Number of the actual corner lines whose two distinguished endpoints
are healthy upon exposure of the canonical grid inputs. -/
noncomputable def endpointCount {d n : Nat} (hn : 2≤n) (s : Input d n) : Nat :=
  (activeLines hn (fun z => s (siteIndex z))).length

private theorem correct_count {d n : Nat} (hn : 2≤n) (s : Input d n) :
    survivorCount ((lines d).map (mask hn)) s=endpointCount hn s := by
  classical
  suffices ∀ xs : List (Line d), survivorCount (xs.map (mask hn)) s =
      (xs.filter (eligible hn (fun z => s (siteIndex z)))).length from this (lines d)
  intro xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    change (if healthyMask _ (mask hn e) s then 1 else 0)+survivorCount (xs.map (mask hn)) s=_
    rw [mask_iff,ih]
    cases flag : eligible hn (fun z => s (siteIndex z)) e <;> simp [flag,Nat.add_comm]

theorem endpoint_mean {d n : Nat} (hn : 2≤n) (a b : Nat) :
    let k := (sites n (d+1)).length
    weightedValue a b k (endpointCount hn) = (d+1)*2^d * (b^2*(a+b)^(k-2)) := by
  have two v (h : v ∈ (lines d).map (mask hn)) : ones _ v = 2 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact mask_two hn e
  have eq : survivorCount ((lines d).map (mask hn)) = endpointCount hn := funext (correct_count hn)
  simpa only [eq,List.length_map,lines_length] using endpoint_count_mean a b _ _ two

theorem endpoint_variance {d n : Nat} (hn : 2≤n) (a b : Nat) :
    let k := (sites n (d+1)).length
    let T := (a+b)^k
    let Y := endpointCount hn
    weightedValue a b k (fun s => Y s*Y s)*T ≤
      weightedValue a b k Y * weightedValue a b k Y + (d+1)*2^d*(2*d+1)*(T*T) := by
  have two v (h : v ∈ (lines d).map (mask hn)) : ones _ v = 2 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact mask_two hn e
  have deg v (h : v ∈ (lines d).map (mask hn)) : dependentPartners ((lines d).map (mask hn)) v ≤ 2*d+1 := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact partner_bound hn e
  have eq : survivorCount ((lines d).map (mask hn)) = endpointCount hn := funext (correct_count hn)
  simpa only [eq,List.length_map,lines_length] using endpoint_count_variance_le a b _ _ _ two deg


private theorem value_add {k : Nat} (a b : Nat) (f g : Bits k → Nat) :
    weightedValue a b k (fun s => f s+g s) = weightedValue a b k f + weightedValue a b k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [weightedValue,ih,Nat.mul_add]; omega

private theorem value_mul {k : Nat} (a b m : Nat) (f : Bits k → Nat) :
    weightedValue a b k (fun s => m*f s)=m*weightedValue a b k f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [weightedValue,ih,Nat.mul_add]; ac_rfl

private theorem value_const (a b k m : Nat) : weightedValue a b k (fun _ => m) = (a+b)^k*m := by
  induction k with
  | zero => simp [weightedValue]
  | succ k ih => simp only [weightedValue,ih,Nat.pow_succ,Nat.mul_add,Nat.add_mul]; ac_rfl

private theorem value_le {k : Nat} (a b : Nat) {f g : Bits k → Nat} (h : ∀ s, f s ≤ g s) :
    weightedValue a b k f ≤ weightedValue a b k g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun s => h (prepend false s))))
      (Nat.mul_le_mul_left _ (ih (fun s => h (prepend true s))))

open Classical in
private theorem value_indicator (a b k : Nat) (E : Bits k → Prop) :
    weightedValue a b k (fun s => if E s then 1 else 0)=weight a b k E := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [weightedValue,weight,ih]

/-- Integer absolute difference, used to clear the rational expectation. -/
def deviation (x y : Nat) := x-y+(y-x)

private theorem deviation_square (x y : Nat) :
    deviation x y * deviation x y + (2*x)*y = x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [deviation,Nat.sub_add_eq,Nat.sub_self,Nat.zero_sub,Nat.add_sub_cancel_left,
      Nat.zero_add,Nat.add_mul,Nat.mul_add,Nat.two_mul]
    ac_rfl
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [deviation,Nat.sub_add_eq,Nat.sub_self,Nat.zero_sub,Nat.add_sub_cancel_left,
      Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.two_mul]
    ac_rfl

/-- Finite, denominator-cleared Chebyshev bound on the exposed-corner
count. If `T=(a+b)^k` and `μ=Nq²`, the event is `|TY−Tμ|≥u`.
After normalization this yields `Pr(|Y−μ|≥v) ≤ N(2d+1)/v²`. -/
theorem endpoint_concentration {d n : Nat} (hn : 2≤n) (a b u : Nat) :
    let k := (sites n (d+1)).length
    let T := (a+b)^k
    let N := (d+1)*2^d
    let mean := N*(b^2*(a+b)^(k-2))
    u*u*weight a b k (fun s => u ≤ deviation (T*endpointCount hn s) mean) ≤
      N*(2*d+1)*(T*T)*T := by
  classical
  let k := (sites n (d+1)).length
  let T := (a+b)^k
  let Y := endpointCount (d := d) hn
  let M := weightedValue a b k Y
  let V := (d+1)*2^d*(2*d+1)
  let dev (s : Bits k) := deviation (T*Y s) M
  let cost s := dev s * dev s
  have mean : M = (d+1)*2^d*(b^2*(a+b)^(k-2)) := endpoint_mean hn a b
  have point : (fun s => cost s+(2*T*M)*Y s) = (fun s => (T*T)*(Y s*Y s)+M*M) := by
    funext s
    have eq := deviation_square (T*Y s) M
    calc
      _ = cost s+(2*(T*Y s))*M := by ac_rfl
      _ = (T*Y s)*(T*Y s)+M*M := eq
      _ = _ := by ac_rfl
  have summed := congrArg (weightedValue a b k) point
  change weightedValue a b k (fun s => cost s+(2*T*M)*Y s) =
    weightedValue a b k (fun s => (T*T)*(Y s*Y s)+M*M) at summed
  rw [value_add,value_mul,value_add,value_mul,value_const] at summed
  have raw := endpoint_variance (d := d) hn a b
  change weightedValue a b k (fun s => Y s*Y s)*T ≤ M*M+V*(T*T) at raw
  have rhs : (T*T)*weightedValue a b k (fun s => Y s*Y s) ≤ T*(M*M)+V*(T*T)*T := by
    calc
      _ = (weightedValue a b k (fun s => Y s*Y s)*T)*T := by ac_rfl
      _ ≤ (M*M+V*(T*T))*T := Nat.mul_le_mul_right _ raw
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  have extra : (2*T*M)*weightedValue a b k Y = T*(M*M)+T*(M*M) := by
    change (2*T*M)*M=_
    rw [Nat.two_mul,Nat.add_mul,Nat.add_mul]
    ac_rfl
  rw [extra] at summed
  change weightedValue a b k cost+(T*(M*M)+T*(M*M)) =
    (T*T)*weightedValue a b k (fun s => Y s*Y s)+T*(M*M) at summed
  have cap : weightedValue a b k cost ≤ V*(T*T)*T := by omega
  let E s := u ≤ dev s
  have mark (s : Bits k) : (u*u)*(if E s then 1 else 0) ≤ cost s := by
    by_cases h : E s
    · simp only [if_pos h,Nat.mul_one]
      exact Nat.mul_le_mul h h
    · simp [h]
  have prob := value_le a b mark
  rw [value_mul] at prob
  have ei : weightedValue a b k (fun s => if E s then 1 else 0)=weight a b k E := by
    rw [←value_indicator a b k E]
    congr 1
    funext s
    by_cases h : E s <;> simp [h]
  rw [ei] at prob
  change u*u*weight a b k (fun s => u ≤ deviation (T*Y s) _) ≤ V*(T*T)*T
  simpa only [E,dev,mean] using Nat.le_trans prob cap

end Bootstrap.CornerEdges
