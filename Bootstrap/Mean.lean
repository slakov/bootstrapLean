import Std

namespace Bootstrap

def listProduct : List Nat → Nat
  | [] => 1
  | x::xs => x*listProduct xs

@[simp] theorem listProduct_cons (x : Nat) (xs : List Nat) :
    listProduct (x::xs) = x*listProduct xs := rfl

private theorem take_factor {x : Nat} (xs : List Nat) (hx : x ∈ xs) :
    ∃ ys : List Nat, xs.length = ys.length+1 ∧ xs.sum = x+ys.sum ∧ (listProduct xs) = x*(listProduct ys) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with he | hx
    · subst x; exact ⟨zs, rfl, rfl, rfl⟩
    · obtain ⟨ys, hl, hs, hp⟩ := ih hx
      refine ⟨z::ys, ?_, ?_, ?_⟩
      · simp [hl]
      · simp only [List.sum_cons, hs]; omega
      · simp only [listProduct_cons, hp]; ac_rfl

private theorem product_le_uniform (xs : List Nat) (y : Nat)
    (h : ∀ x, x ∈ xs → x ≤ y) : (listProduct xs) ≤ y^xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun t ht => h t (by simp [ht])))

private theorem uniform_le_sum (xs : List Nat) (y : Nat)
    (h : ∀ x, x ∈ xs → y ≤ x) : y*xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
    omega

/-- Integer arithmetic-geometric mean in the form used in finite Hölder.
When the geometric mean is at least the integer `y`, so is the arithmetic
mean. The empty case is included. -/
theorem product_ge_pow_implies_sum_ge (xs : List Nat) (y : Nat) (h : y^xs.length ≤ (listProduct xs)) :
    y*xs.length ≤ xs.sum := by
  classical
  suffices aux : ∀ n, ∀ X : List Nat, X.length = n → X.sum < y*n → (listProduct X) < y^n by
    by_cases ht : y*xs.length ≤ xs.sum
    · exact ht
    · have := aux xs.length xs rfl (by omega)
      omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X hn hs
    have hy : 0 < y := by
      by_cases hz : y = 0
      · simp [hz] at hs
      · omega
    have low : ∃ x, x ∈ X ∧ x < y := by
      apply Classical.byContradiction
      intro hnlow
      have hmin := uniform_le_sum X y (fun x hmem => by
        by_cases hx : y ≤ x
        · exact hx
        · exact False.elim (hnlow ⟨x, hmem, by omega⟩))
      rw [hn] at hmin
      omega
    obtain ⟨x, hx, hxy⟩ := low
    obtain ⟨Y, hL, hS, hP⟩ := take_factor X hx
    by_cases upper : ∃ z, z ∈ Y ∧ y < z
    · obtain ⟨z, hz, hyz⟩ := upper
      obtain ⟨Z, hL', hS', hP'⟩ := take_factor Y hz
      let j := z-y
      have hzj : z = y+j := by dsimp [j]; omega
      let X' := (x+j)::Z
      have ls : X'.length < n := by simp only [X', List.length_cons]; omega
      have eqn : n = X'.length+1 := by simp only [X', List.length_cons]; omega
      have sm : X'.sum < y*X'.length := by
        rw [eqn, Nat.mul_succ] at hs
        change (x+j)+Z.sum < y*X'.length
        omega
      have hm := ih X'.length ls X' rfl sm
      have pair : x*z ≤ y*(x+j) := by
        rw [hzj, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt hxy)) _
      calc
        (listProduct X) = (x*z)*(listProduct Z) := by rw [hP, hP']; ac_rfl
        _ ≤ (y*(x+j))*(listProduct Z) := Nat.mul_le_mul_right _ pair
        _ = y*(listProduct X') := by simp only [X', listProduct_cons]; ac_rfl
        _ < y*y^X'.length := Nat.mul_lt_mul_of_pos_left hm hy
        _ = _ := by rw [eqn, Nat.pow_succ]; ac_rfl
    · have hcap : (listProduct Y) ≤ y^Y.length := product_le_uniform Y y (fun z hz => by
        by_cases hh : z ≤ y
        · exact hh
        · exact False.elim (upper ⟨z, hz, by omega⟩))
      rw [← hn, hL, Nat.pow_succ, hP, Nat.mul_comm (y^Y.length) y]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x hcap)
        (Nat.mul_lt_mul_of_pos_right hxy (Nat.pow_pos hy))

private theorem product_le_from_sum (y : Nat) :
    ∀ n, ∀ X : List Nat, X.length = n → X.sum ≤ y*n → listProduct X ≤ y^n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X hn hs
    by_cases low : ∃ x, x ∈ X ∧ x < y
    case neg =>
      have all_ge : ∀ x, x ∈ X → y ≤ x := by
        intro x hx
        by_cases h : y ≤ x
        · exact h
        · exact False.elim (low ⟨x,hx,by omega⟩)
      rw [← hn]
      apply product_le_uniform
      intro x hx
      -- A single strictly larger summand would put the sum above its budget.
      have hall : ∀ Z : List Nat, (∀ t, t ∈ Z → y ≤ t) → x ∈ Z → y*Z.length + (x-y) ≤ Z.sum := by
        intro Z hZ hxZ
        induction Z with
        | nil => simp at hxZ
        | cons z zs ih =>
          have ht : ∀ t, t ∈ zs → y ≤ t := fun t h => hZ t (by simp [h])
          have hhead := hZ z (by simp)
          simp only [List.length_cons, Nat.mul_succ, List.sum_cons]
          rcases List.mem_cons.mp hxZ with e|he
          · subst z
            have := uniform_le_sum zs y ht
            omega
          · have := ih ht he
            omega
      have hh := hall X all_ge hx
      rw [hn] at hh
      omega
    obtain ⟨x, hx, hxy⟩ := low
    obtain ⟨Y, hL, hS, hP⟩ := take_factor X hx
    by_cases upper : ∃ z, z ∈ Y ∧ y < z
    · obtain ⟨z, hz, hyz⟩ := upper
      obtain ⟨Z, hL', hS', hP'⟩ := take_factor Y hz
      let j := z-y
      have hzj : z = y+j := by dsimp [j]; omega
      let X' := (x+j)::Z
      have ls : X'.length < n := by simp only [X', List.length_cons]; omega
      have eqn : n = X'.length+1 := by simp only [X', List.length_cons]; omega
      have sm : X'.sum ≤ y*X'.length := by
        rw [eqn, Nat.mul_succ] at hs
        change (x+j)+Z.sum ≤ y*X'.length
        omega
      have hm := ih X'.length ls X' rfl sm
      have pair : x*z ≤ y*(x+j) := by
        rw [hzj, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt hxy)) _
      calc
        (listProduct X) = (x*z)*(listProduct Z) := by rw [hP, hP']; ac_rfl
        _ ≤ (y*(x+j))*(listProduct Z) := Nat.mul_le_mul_right _ pair
        _ = y*(listProduct X') := by simp only [X', listProduct_cons]; ac_rfl
        _ ≤ y*y^X'.length := Nat.mul_le_mul_left _ hm
        _ = _ := by rw [eqn, Nat.pow_succ]; ac_rfl
    · have hcap : (listProduct Y) ≤ y^Y.length := product_le_uniform Y y (fun z hz => by
        by_cases hh : z ≤ y
        · exact hh
        · exact False.elim (upper ⟨z, hz, by omega⟩))
      rw [← hn, hL, Nat.pow_succ, hP, Nat.mul_comm (y^Y.length) y]
      exact Nat.mul_le_mul (Nat.le_of_lt hxy) hcap

private theorem listProduct_scale (xs : List Nat) (c : Nat) :
    listProduct (xs.map (fun x => c*x)) = c^xs.length * listProduct xs := by
  induction xs with
  | nil => simp [listProduct]
  | cons x xs ih => simp only [List.map_cons, listProduct_cons, ih, List.length_cons, Nat.pow_succ]; ac_rfl

private theorem listSum_scale (xs : List Nat) (c : Nat) :
    (xs.map (fun x => c*x)).sum = c*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem scaled_amgm (xs : List Nat) :
    xs.length^xs.length * listProduct xs ≤ xs.sum^xs.length := by
  rw [← listProduct_scale]
  apply product_le_from_sum
  · simp
  · rw [listSum_scale, Nat.mul_comm]; exact Nat.le_refl _

end Bootstrap
