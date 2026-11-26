import Bootstrap.InternalSchedule
import Bootstrap.ShortBoxes

/-! In every fixed dimension an ordinary cube internally spans with
probability tending to one at each fixed positive rational seed density.
The proof starts at dimension zero and grows independent candidate nuclei
by testing their internally seeded faces. -/
namespace Bootstrap.FixedInternal
open BoxSchedule Faces BlockGrowth CandidateCubes InternalTail Bernoulli

private theorem num_bound {A V e E q W Z C : Nat} (aPos : 0<A) (leV : A≤V)
    (Cpos : 0<C) (Epos : 0<E)
    (qlo : 2*C*V ≤ q*A) (qhi : q*A ≤ 4*C*V) (tail : 8*C*C*e ≤ E)
    (raw : W*(V^q*(V*E)) ≤ Z*((V-A)^q*(V*E)+q*A*e*V^q)) : W*C ≤ Z := by
  have uv := Nat.sub_add_cancel leV
  have hv : 0<V := by omega
  have no := disjoint_trials_rare (u:=V-A) (v:=A) (C:=2*C) (m:=q)
    (by simpa only [uv] using hv) (by simpa only [uv] using qlo)
  rw [uv] at no
  have h₁ := Nat.mul_le_mul_right (V*E) (Nat.le_of_lt no)
  have h₂ : (2*C)*(q*A*e) ≤ V*E := calc
    _ ≤ (2*C)*(4*C*V)*e := by
      rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qhi)
    _ = V*(8*C*C*e) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ tail
  let K := V^q*(V*E)
  have h₃ : 2*(C*((V-A)^q*(V*E)+q*A*e*V^q)) ≤ K+K := calc
    _ = (2*C*(V-A)^q)*(V*E)+((2*C)*(q*A*e))*V^q := by rw [Nat.mul_add,Nat.mul_add]; ac_rfl
    _ ≤ K+(V*E)*V^q := Nat.add_le_add h₁ (Nat.mul_le_mul_right _ h₂)
    _ = _ := by dsimp [K]; rw [Nat.mul_comm (V*E)]
  have u : C*((V-A)^q*(V*E)+q*A*e*V^q) ≤ K := by omega
  have right := Nat.le_trans (Nat.mul_le_mul_left C raw) (by
    rw [Nat.mul_left_comm C Z]; exact Nat.mul_le_mul_left Z u)
  apply Nat.le_of_mul_le_mul_right (c:=K) _ (Nat.mul_pos (Nat.pow_pos hv) (Nat.mul_pos hv Epos))
  calc (W*C)*K = C*(W*K) := by ac_rfl
       _ ≤ Z*K := right

/-- One dimension step at fixed p. A single lower-dimensional exponential
scale yields arbitrarily small failure for all sufficiently large bare cubes. -/
theorem induction_step (a b k R : Nat) (ha : 0<a) (hR : 0<R)
    (lower : ∀ r, R ≤ r → RareAt a b k r (2^(r/R))) (C : Nat) (hC : 0<C) :
    ∃ L₀, 0<L₀ ∧ ∀ L, L₀ ≤ L → bareFailure a b (k+1) L * C ≤ (a+b)^(L^(k+1)) := by
  let e := 2*(2*R)*(k+1)
  let B := 2*R
  let m := B*(8*C*C*e+1)
  let E := 2^(m/B)
  have hB : 0<B := by unfold B; omega
  have mB : m/B=8*C*C*e+1 := Nat.mul_div_cancel_left _ hB
  have hpow (t : Nat) : t+1 ≤ 2^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ,Nat.mul_two]; omega
  have Etail : 8*C*C*e ≤ E := by dsimp only [E]; rw [mB]; have := hpow (8*C*C*e+1); omega
  have mR : R ≤ m := by
    have h := Nat.mul_le_mul_left B (by omega : 1 ≤ 8*C*C*e+1)
    rw [Nat.mul_one] at h
    exact Nat.le_trans (by unfold B; omega : R≤B) h
  let A := a^(m^(k+1))
  let V := (a+b)^(m^(k+1))
  let q := (2*C)*(V/A+1)
  have hA : 0<A := Nat.pow_pos ha
  have hAV : A≤V := Nat.pow_le_pow_left (by omega) _
  have qlo : 2*C*V ≤ q*A := by
    rw [show q*A = (2*C)*(A*(V/A+1)) by dsimp [q]; ac_rfl]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_mul_div_succ V hA))
  have qhi : q*A ≤ 4*C*V := by
    have h : (V/A+1)*A ≤ V+V := by rw [Nat.succ_mul]; have := Nat.div_mul_le_self V A; omega
    calc
      _ = (2*C)*((V/A+1)*A) := Nat.mul_assoc .. 
      _ ≤ (2*C)*(V+V) := Nat.mul_le_mul_left _ h
      _ = _ := by grind
  refine ⟨max m (q*m),by omega,?_⟩
  intro L hL
  have hm : 0<m := by omega
  have mL : m≤L := by omega
  have long : q*m≤L := by omega
  let N := L+2
  let lo : Site (k+1) N := fun _ => ⟨1,by unfold N; omega⟩
  let hi : Site (k+1) N := fun _ => ⟨L,by unfold N; omega⟩
  let Q := along_first (q:=q) lo hi hm (fun _ => Nat.zero_lt_one)
    (fun _ => by dsimp [hi,N]; omega) (fun _ => by dsimp [lo,hi]; omega)
    (by dsimp [lo,hi]; omega)
  have width (j : Fin q) (i : Fin (k+1)) : ((Q.plan j).I i).size = L := by
    change L+1-1=L
    omega
  let H := internallySpans (rectangle lo hi)
  have raw := failure_bound_event Q a b e E (by omega : 0<a+b)
    (fun j => (Q.plan j).internalTests) (fun j => (Q.plan j).internal_off) (by
      intro j
      simp only [inputCount,Nat.zero_add,Nat.one_mul]
      exact (Q.plan j).internal_failure a b R L hR mR (by omega)
        (fun i => by rw [width]; omega) lower) H (by
      intro j bits full pass
      dsimp only [H]; rw [←Q.target j]
      apply (Q.plan j).internal_grows bits _ L (fun i => Nat.le_of_eq (width j i)) mL pass
      intro x hx
      refine ⟨0,?_⟩
      have ht : (Q.plan j).target x := by
        intro i; have h := hx i; have h' := (Q.plan j).fits i; have hl := ((Q.plan j).I i).lower_anchor
        omega
      simpa [faceProcess,Growth.faceRound,insideBits,ht,physical] using (full x hx))
  let W := modelWeight a b (fun s : Node (k+1) N 0 → Bool => ¬H s)
  have final : W*C ≤ (a+b)^(N^(k+1)) :=
    num_bound hA hAV hC (Nat.two_pow_pos _) qlo qhi Etail
      (by simpa only [inputCount,Nat.zero_add,Nat.one_mul] using raw)
  have eq : rectangle lo hi = @cube (k+1) N (fun _ => 1) L := by
    funext x; apply propext
    constructor <;> intro h i <;> have hh := h i <;> change _ ∧ _ <;> dsimp [lo,hi] at hh ⊢ <;> omega
  have law := cube_law (k:=k+1) (N:=N) (m:=L) a b (fun _ => 1) (fun _ => by change 1+L ≤ L+2; omega)
  dsimp only [W,H] at final
  rw [eq,law] at final
  have NN : L^(k+1) ≤ N^(k+1) := Nat.pow_le_pow_left (by unfold N; omega) _
  have split : (a+b)^(N^(k+1)) = (a+b)^(L^(k+1))*(a+b)^(N^(k+1)-L^(k+1)) := by
    rw [←Nat.pow_add,Nat.add_sub_of_le NN]
  rw [split,Nat.mul_right_comm _ _ C] at final
  exact Nat.le_of_mul_le_mul_right final (Nat.pow_pos (by omega))


/-- At every fixed positive rational seed density, failure of internal
spanning in fixed dimension has an exponential tail in the side length. -/
theorem exponential (a b : Nat) (ha : 0<a) (k : Nat) :
    ∃ R, 0<R ∧ ∀ r, R≤r → RareAt a b k r (2^(r/R)) := by
  induction k with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro r _ N lo hi _ _
    have all (s : Node 0 N 0 → Bool) : internallySpans (rectangle lo hi) s := by
      intro x hx
      exact ⟨1,Or.inr ⟨⟨rfl,hx⟩,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
    have z (s : Bits (enumNodes 0 N 0).length) :
        (¬internallySpans (rectangle lo hi) (fun x => s (idx x))) ↔ False :=
      ⟨fun h => h (all _),False.elim⟩
    unfold modelWeight
    rw [weight_congr z]; simp
  | succ k ih =>
    obtain ⟨R,hR,lower⟩ := ih
    let D := k+1
    let C := 2^D*2^(100*D)
    have hC : 0<C := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    obtain ⟨L,hL,all⟩ := induction_step a b k R ha hR lower C hC
    refine ⟨L,hL,?_⟩
    intro r hr
    have rare : RareAt a b D r (2^(5*D*(r/L+1))) := @exponential_from_cube a b D L r D (by omega : 0<a+b) hL hr (Nat.le_refl D) (all L (by omega))
    intro N lo hi ll hh
    have out := rare lo hi ll hh
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n:=2) (by decide) ?_)) out
    have hd : 1≤5*D := by dsimp [D]; omega
    exact Nat.le_trans (Nat.le_succ _) (by simpa using Nat.mul_le_mul_right (r/L+1) hd)

/-- Fixed-dimensional input for the separated slab argument in Lemma 3.4. -/
theorem eventually_spans_half (a b : Nat) (ha : 0<a) (k : Nat) :
    ∃ R, 0<R ∧ ∀ r, R≤r → AtLeastHalf (boxAdj (d:=k) (n:=r)) a b := by
  obtain ⟨R,hR,h⟩ := exponential a b ha k
  refine ⟨R,hR,?_⟩
  intro r hr
  have ratio : 1≤r/R := (Nat.le_div_iff_mul_le hR).2 (by simpa using hr)
  exact half_of_rareAt (by omega) (by omega) (Nat.pow_le_pow_right (n:=2) (by decide) ratio) (h r hr)

end Bootstrap.FixedInternal
