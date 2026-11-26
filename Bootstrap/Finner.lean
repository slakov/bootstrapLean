import Bootstrap.Holder
import Bootstrap.LinesProbability

/-! Finite read-`k` Hölder (Finner) inequality for Bernoulli product weights. -/
namespace Bootstrap.Bernoulli

private abbrev Row := Nat × Nat
private def productOn (f : Row → Nat) (xs : List Row) := listProduct (xs.map f)
private def mix (a b : Nat) (x : Row) := b*x.1+a*x.2

private theorem productOn_cons (f : Row → Nat) (x : Row) (xs : List Row) :
    productOn f (x::xs) = f x * productOn f xs := rfl

private theorem productOn_append (f : Row → Nat) (xs ys : List Row) :
    productOn f (xs++ys) = productOn f xs * productOn f ys := by
  induction xs with
  | nil => simp [productOn, listProduct]
  | cons x xs ih => rw [List.cons_append, productOn_cons, productOn_cons, ih, Nat.mul_assoc]

private theorem productOn_replicate (f : Row → Nat) (n : Nat) (x : Row) :
    productOn f (List.replicate n x) = (f x)^n := by
  induction n with
  | zero => simp [productOn, listProduct]
  | succ n ih => rw [List.replicate_succ, productOn_cons, ih, Nat.pow_succ, Nat.mul_comm]

private theorem productOn_fin (f : Row → Nat) (xs : List Row) :
    finProduct (fun i : Fin xs.length => f xs[i]) = productOn f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change finProduct (k := xs.length+1) _ = _
    rw [finProduct_succ, productOn_cons]
    exact congrArg (f x * ·) ih

private theorem holder_list (a b X Y : Nat) (xs : List Row)
    (hx : X^xs.length ≤ productOn Prod.fst xs) (hy : Y^xs.length ≤ productOn Prod.snd xs) :
    (b*X+a*Y)^xs.length ≤ productOn (mix a b) xs := by
  have h := two_point_holder a b X Y xs.length
    (fun i => xs[i].1) (fun i => xs[i].2) (by simpa only [productOn_fin] using hx)
    (by simpa only [productOn_fin] using hy)
  exact Nat.le_trans h (Nat.le_of_eq (productOn_fin (mix a b) xs))

/-- Common numerator and denominator factors need not have integral roots. -/
private theorem holder_scaled (a b X Y U V : Nat) (xs : List Row) (hn : 0<xs.length)
    (hx : X^xs.length*U ≤ V*productOn Prod.fst xs)
    (hy : Y^xs.length*U ≤ V*productOn Prod.snd xs) :
    (b*X+a*Y)^xs.length*U ≤ V*productOn (mix a b) xs := by
  by_cases hz : U=0
  · simp [hz]
  cases xs with
  | nil => simp at hn
  | cons x xs =>
    let g := V*U^xs.length
    let ys : List Row := (g*x.1,g*x.2)::xs
    have hscaled (z : Nat) (f : Row → Nat) (c : Nat) (hc : c = f x)
        (h : z^(xs.length+1)*U ≤ V*(f x*productOn f xs)) :
        (z*U)^(xs.length+1) ≤ g*c*productOn f xs := by
      have hh := Nat.mul_le_mul_right (U^xs.length) h
      calc
        _ = z^(xs.length+1)*U*U^xs.length := by rw [Nat.mul_pow, Nat.pow_succ U]; ac_rfl
        _ ≤ _ := hh
        _ = _ := by dsimp only [g]; rw [hc]; ac_rfl
    have h := holder_list a b (X*U) (Y*U) ys (hscaled X Prod.fst x.1 rfl hx)
      (hscaled Y Prod.snd x.2 rfl hy)
    have he : b*(X*U)+a*(Y*U)=(b*X+a*Y)*U := by rw [Nat.add_mul]; ac_rfl
    change (b*(X*U)+a*(Y*U))^(xs.length+1) ≤ mix a b (g*x.1,g*x.2)*productOn (mix a b) xs at h
    have hm : mix a b (g*x.1,g*x.2) = g*mix a b x := by simp [mix, Nat.mul_add]; ac_rfl
    rw [he, hm, Nat.mul_pow, Nat.pow_succ U] at h
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (n := xs.length) (by omega : 0<U))).mp
    calc
      _ = (b*X+a*Y)^(xs.length+1)*(U^xs.length*U) := by simp only [List.length_cons]; ac_rfl
      _ ≤ _ := h
      _ = _ := by simp only [productOn_cons,g]; ac_rfl

private theorem separate (a b l : Nat) (act : Bits l) (A B : Fin l → Nat)
    (same : ∀ i, act i = false → A i = B i) :
    ∃ (xs : List Row) (r c : Nat), xs.length = ones l act ∧ r+xs.length=l ∧
      finProduct A = c*productOn Prod.fst xs ∧ finProduct B = c*productOn Prod.snd xs ∧
      finProduct (fun i => b*A i+a*B i) = (a+b)^r * c * productOn (mix a b) xs := by
  induction l with
  | zero => exact ⟨[],0,1,by rfl,by rfl,by simp [productOn,listProduct],by simp [productOn,listProduct],by simp [productOn,listProduct]⟩
  | succ l ih =>
    obtain ⟨xs,r,c,hl,hr,hA,hB,hM⟩ := ih (fun i=>act i.succ) (fun i=>A i.succ)
      (fun i=>B i.succ) (fun i=>same i.succ)
    rw [finProduct_succ A, finProduct_succ B, finProduct_succ (fun i=>b*A i+a*B i), hA, hB, hM]
    cases h : act 0 with
    | true =>
      refine ⟨(A 0,B 0)::xs,r,c,?_,?_,?_,?_,?_⟩
      · simp [ones,h,hl,Nat.add_comm]
      · simp only [List.length_cons]; omega
      · rw [productOn_cons]; dsimp only; ac_rfl
      · rw [productOn_cons]; dsimp only; ac_rfl
      · rw [productOn_cons]; dsimp only [mix]; ac_rfl
    | false =>
      have h0 := same 0 h
      refine ⟨xs,r+1,A 0*c,?_,by omega,?_,?_,?_⟩
      · simpa [ones,h] using hl
      · ac_rfl
      · rw [← h0]; ac_rfl
      · rw [← h0, ← Nat.add_mul, Nat.pow_succ, Nat.add_comm b a]
        ac_rfl

private theorem sparse_holder (a b X Y U V k l : Nat) (hk : 0<k)
    (act : Bits l) (A B : Fin l → Nat) (hcount : ones l act ≤ k)
    (same : ∀ i, act i = false → A i=B i)
    (hx : X^k*U ≤ V*finProduct A) (hy : Y^k*U ≤ V*finProduct B) :
    (b*X+a*Y)^k*U*(a+b)^l ≤ V*(a+b)^k*finProduct (fun i => b*A i+a*B i) := by
  obtain ⟨xs,r,c,hl,hr,hA,hB,hM⟩ := separate a b l act A B same
  let t := k-xs.length
  let ys := xs++List.replicate t ((1,1):Row)
  have len : ys.length = k := by simp only [ys,List.length_append,List.length_replicate]; dsimp [t]; omega
  have pr (f : Row → Nat) : productOn f ys = productOn f xs * (f (1,1))^t := by
    dsimp only [ys]; rw [productOn_append,productOn_replicate]
  have hys := holder_scaled a b X Y U (V*c) ys (by rwa [len])
    (by simpa only [len, pr, Nat.one_pow, Nat.mul_one, Nat.mul_assoc, ← hA] using hx)
    (by simpa only [len, pr, Nat.one_pow, Nat.mul_one, Nat.mul_assoc, ← hB] using hy)
  rw [len,pr] at hys
  have hm : mix a b (1,1)=a+b := by simp [mix,Nat.add_comm]
  rw [hm] at hys
  have eq : (a+b)^t*(a+b)^l = (a+b)^k*(a+b)^r := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have he : t+l=k+r := by dsimp [t]; omega
    rw [he]
  calc
    _ ≤ _ := Nat.mul_le_mul_right ((a+b)^l) hys
    _ = (V*(a+b)^k)*finProduct (fun i => b*A i + a*B i) := by
      rw [hM]
      calc
        _ = (V*c*productOn (mix a b) xs)*((a+b)^t*(a+b)^l) := by ac_rfl
        _ = _ := by rw [eq]; ac_rfl

/-- A test depends only on the input positions at which its mask is true. -/
def UsesOnly {α : Type} (mask : Bits n) (F : Bits n → α) : Prop :=
  ∀ s t, (∀ j, mask j=true → s j=t j) → F s=F t

/-- Finner's inequality for `l` nonnegative integer-valued functions of `n`
independent Bernoulli bits. Each bit occurs in at most `k` masks. With
`W=(a+b)^n`, dividing both sides by `W^(k+l)` gives the normalized bound
`E[∏Fᵢ]^k ≤ ∏E[Fᵢ^k]` whenever the one-site weight is positive. -/
theorem finner_read_k (a b n l k : Nat) (hk : 0<k)
    (mask : Fin l → Bits n) (F : Fin l → Bits n → Nat)
    (dep : ∀ i, UsesOnly (mask i) (F i))
    (read : ∀ j, ones l (fun i => mask i j) ≤ k) :
    (weightedValue a b n (fun s => finProduct (fun i => F i s)))^k * ((a+b)^n)^l ≤
      ((a+b)^n)^k * finProduct (fun i => weightedValue a b n (fun s => (F i s)^k)) := by
  induction n with
  | zero =>
    simp only [weightedValue, Nat.pow_zero, Nat.one_pow, Nat.mul_one, Nat.one_mul]
    rw [finProduct_pow (fun i => F i (fun j => Fin.elim0 j)) k]
    exact Nat.le_refl _
  | succ n ih =>
    let tail := fun i (j : Fin n) => mask i j.succ
    let f (c : Bool) := fun i (s : Bits n) => F i (prepend c s)
    let M (c : Bool) := weightedValue a b n (fun s => finProduct (fun i => f c i s))
    let arm (c : Bool) (i : Fin l) := weightedValue a b n (fun s => (f c i s)^k)
    let W := (a+b)^n
    have hd (c : Bool) (i : Fin l) : UsesOnly (tail i) (f c i) := by
      intro s t hs
      apply dep i
      intro j
      exact Fin.cases (fun _ => rfl) (fun z hz => hs z hz) j
    have hI (c : Bool) : (M c)^k*W^l ≤ W^k*finProduct (arm c) :=
      ih tail (f c) (hd c) (fun j => read j.succ)
    have static (i : Fin l) (h : mask i 0=false) : arm false i=arm true i := by
      have he (s : Bits n) : f false i s = f true i s := by
        apply dep i
        intro j
        exact Fin.cases (fun hh => by simp [h] at hh) (fun _ _ => rfl) j
      apply congrArg (weightedValue a b n)
      funext s
      rw [he]
    have combined := sparse_holder a b (M false) (M true) (W^l) (W^k) k l hk
      (fun i => mask i 0) (arm false) (arm true) (read 0) static (hI false) (hI true)
    rw [Nat.pow_succ (a+b)]
    change (b*M false+a*M true)^k * (W*(a+b))^l ≤
      (W*(a+b))^k * finProduct (fun i => b*arm false i+a*arm true i)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
    exact combined

end Bootstrap.Bernoulli
