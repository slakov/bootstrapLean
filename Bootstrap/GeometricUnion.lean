import Bootstrap.Growth

/-! A geometric union bound in exact integer weights. Events in the same
block of B time steps have comparable probability. Different steps need
not be independent. -/
namespace Bootstrap.GeometricUnion

open Bernoulli

theorem union_lt {a b k : Nat} (E : Nat → Bits k → Prop) (l scale cap : Nat)
    (hs : 0<scale) (h : ∀ i, i<l → weight a b k (E i)*scale ≤ cap) :
    weight a b k (fun x => ∃ i, i<l ∧ E i x)*scale ≤ l*cap := by
  have hu := Growth.weight_some_lt a b k E l (cap/scale)
    (fun i hi => (Nat.le_div_iff_mul_le hs).2 (h i hi))
  calc
    _ ≤ (l*(cap/scale))*scale := Nat.mul_le_mul_right _ hu
    _ = l*((cap/scale)*scale) := by ac_rfl
    _ ≤ l*cap := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

/-- Sum arbitrary dependent events indexed by successive dyadic decay
levels. If each group has mass ≤ c 2⁻ʲ, their union from level h onwards
has mass ≤ 2c 2⁻ʰ. -/
theorem dyadic_groups {a b k : Nat} (E : Nat → Bits k → Prop) (h n c : Nat)
    (bound : ∀ j, h≤j → j<h+n → weight a b k (E j)*2^j ≤ c) :
    weight a b k (fun x => ∃ j, h≤j ∧ j<h+n ∧ E j x)*2^h ≤ 2*c := by
  induction n generalizing h with
  | zero =>
    have he (x : Bits k) : (∃ j, h≤j ∧ j<h+0 ∧ E j x) ↔ False := ⟨fun ⟨_,hl,hr,_⟩ => by omega,False.elim⟩
    rw [weight_congr he]; simp
  | succ n ih =>
    let rest := fun x => ∃ j, h+1≤j ∧ j<(h+1)+n ∧ E j x
    have rem : weight a b k rest*2^(h+1) ≤ 2*c :=
      ih (h+1) (fun j hl hr => bound j (by omega) (by omega))
    rw [Nat.pow_succ,←Nat.mul_assoc] at rem
    have head := bound h (Nat.le_refl _) (by omega)
    have sub : weight a b k (fun x => ∃ j, h≤j ∧ j<h+(n+1) ∧ E j x) ≤
        weight a b k (E h) + weight a b k rest := by
      apply Nat.le_trans (weight_mono (F := fun x => E h x ∨ rest x) ?_) (weight_union_le ..)
      rintro x ⟨j,hj,js,hx⟩
      by_cases he : j=h
      · exact Or.inl (he ▸ hx)
      · exact Or.inr ⟨j,by omega,by omega,hx⟩
    have hu := Nat.mul_le_mul_right (2^h) sub
    rw [Nat.add_mul] at hu; omega

/-- Between successive decay levels there are B possible times. Events
outside the given time window have zero contribution. -/
theorem across_times {a b k : Nat} (E : Nat → Bits k → Prop) (B first last cap : Nat)
    (hB : 0<B) (bound : ∀ s, first≤s → s<last → weight a b k (E s)*2^(s/B) ≤ cap) :
    weight a b k (fun x => ∃ s, first≤s ∧ s<last ∧ E s x)*2^(first/B) ≤ 2*(B*cap) := by
  let H := fun j x => ∃ u, u<B ∧ first≤j*B+u ∧ j*B+u<last ∧ E (j*B+u) x
  have hgroup (j : Nat) : weight a b k (H j)*2^j ≤ B*cap := by
    apply union_lt _ B (2^j) cap (Nat.two_pow_pos _)
    intro u hu
    by_cases h : first≤j*B+u ∧ j*B+u<last
    · have inc : weight a b k (fun x => first≤j*B+u ∧ j*B+u<last ∧ E (j*B+u) x) ≤
          weight a b k (E (j*B+u)) := weight_mono fun _ hh => hh.2.2
      have div : (j*B+u)/B = j := by
        rw [Nat.mul_comm j B, Nat.mul_add_div hB]; simp [Nat.div_eq_of_lt hu]
      exact Nat.le_trans (Nat.mul_le_mul_right _ inc) (by simpa only [div] using bound _ h.1 h.2)
    · have empty (x : Bits k) : (first≤j*B+u ∧ j*B+u<last ∧ E (j*B+u) x) ↔ False :=
        ⟨fun z => h ⟨z.1,z.2.1⟩,False.elim⟩
      rw [weight_congr empty]; simp
  have inc : weight a b k (fun x => ∃ s, first≤s ∧ s<last ∧ E s x) ≤
      weight a b k (fun x => ∃ j, first/B≤j ∧ j<first/B+last ∧ H j x) := by
    apply weight_mono
    rintro x ⟨s,hl,hr,hx⟩
    have coord : (s/B)*B+s%B = s := Nat.div_add_mod' s B
    have sl : s/B < last := Nat.lt_of_le_of_lt (Nat.div_le_self s B) hr
    refine ⟨s/B,Nat.div_le_div_right hl,Nat.lt_of_lt_of_le sl (Nat.le_add_left _ _),s%B,
      Nat.mod_lt _ hB,?_,?_,?_⟩ <;> simpa only [coord]
  exact Nat.le_trans (Nat.mul_le_mul_right _ inc)
    (dyadic_groups H (first/B) last (B*cap) (fun j _ _ => hgroup j))

end Bootstrap.GeometricUnion
