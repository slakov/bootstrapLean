import Bootstrap.SubcriticalDensity
import Bootstrap.Transition
import Bootstrap.CriticalCut

/-! Uniformity in the side length and the rational seed density in the
lower half of the tower transition. A finite grid above each density
uses half the slack in the assumed gap. -/
namespace Bootstrap

open SubcriticalDensity

theorem uniform_cutoff (P : Nat → Nat → Prop) (K : Nat)
    (single : ∀ z, z ≤ K → ∃ D, ∀ d, D ≤ d → P z d) :
    ∃ D, ∀ z, z ≤ K → ∀ d, D ≤ d → P z d := by
  induction K with
  | zero =>
    obtain ⟨D,h⟩ := single 0 (Nat.le_refl _)
    refine ⟨D,?_⟩
    intro z hz d hd
    exact (by simpa only [Nat.eq_zero_of_le_zero hz] using h d hd)
  | succ K ih =>
    obtain ⟨D₁,h₁⟩ := ih (fun z hz => single z (by omega))
    obtain ⟨D₂,h₂⟩ := single (K+1) (Nat.le_refl _)
    refine ⟨max D₁ D₂,?_⟩
    intro z hz d hd
    by_cases he : z=K+1
    · subst z; exact h₂ d (by omega)
    · exact h₁ z (by omega) d (by omega)

private theorem at_grid {m z : Nat} (hm : 0<m) :
    ∃ D, ∀ d, D ≤ d → z ≤ 2*m-z → 0 < 2*m-z → ∀ n, 3 ≤ n →
      (2*m)*(z*(2*d)+(2*m-z)*height n)+1*((z+(2*m-z))*d) ≤ (2*m)*((z+(2*m-z))*d) →
      ¬AtLeastHalf (torusAdj (d:=d) (n:=n)) z (2*m-z) := by
  by_cases hvalid : z ≤ 2*m-z ∧ 0 < 2*m-z
  · obtain ⟨c,_,D,hc,_,bound⟩ := rational_torus_density z (2*m-z) 1 (2*m)
      hvalid.1 hvalid.2 (by decide) (by omega)
    refine ⟨D+2*c+1,?_⟩
    intro d hd _ _ n hn gap half
    have cost := (bound d n (by omega) hn gap).1
    have pos : 0 < (z+(2*m-z))^(sites n d).length := Nat.pow_pos (by omega)
    have h₁ : 1 ≤ d := by omega
    have h₂ : d ≤ d^3 := by
      calc
        _ = d*1*1 := by simp
        _ ≤ (d*d)*d := Nat.mul_le_mul (Nat.mul_le_mul_left d h₁) h₁
        _ = _ := by simp [Nat.pow_succ,Nat.mul_assoc]
    have he : 2 ≤ d^3/c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
    have four := Nat.pow_le_pow_right (n := 2) (by decide) he
    have small := Nat.le_trans (Nat.mul_le_mul_right _ four) cost
    have hh := half.2
    change 4 * _ ≤ _ at small
    omega
  · exact ⟨0,fun _ _ hl hp => (hvalid ⟨hl,hp⟩).elim⟩

private theorem grid_gap {m a den h s : Nat} (hden : 0<den)
    (gap : (m*a+den)*(h+s+s) < (m*s)*den) :
    let M := 2*m
    let z := M*a/den + 1
    M*a ≤ den*z ∧ 2*z < M ∧ z*(h+s+s)+(h+s) ≤ M*s := by
  let M := 2*m
  let z := M*a/den+1
  let B := h+s+s
  have lo : M*a ≤ den*z := by
    have hb := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (M*a/den)) hden
    change M*a ≤ den*((M*a/den)+1)
    exact Nat.le_of_lt (by simpa only [Nat.mul_comm den _] using hb)
  have hi : z*den ≤ M*a+den := by
    dsimp only [z]
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have old : (M*a+2*den)*B < (M*s)*den := by
    have twice := Nat.mul_lt_mul_of_pos_left gap (by decide : 0<2)
    calc
      _ = (2*(m*a+den))*B := by rw [Nat.mul_add 2 (m*a) den,← Nat.mul_assoc 2 m a]
      _ = 2*((m*a+den)*B) := Nat.mul_assoc ..
      _ < _ := by simpa only [M,B,Nat.mul_assoc] using twice
  have tighter : (z+1)*B < M*s := by
    apply Nat.lt_of_mul_lt_mul_right (a := den)
    calc
      _ = ((z*den)+den)*B := by rw [← Nat.succ_mul z den]; ac_rfl
      _ ≤ (M*a+2*den)*B := Nat.mul_le_mul_right _ (by omega)
      _ < _ := old
  have hs : 0 < s := by
    by_cases e : s=0
    · simp [e] at gap
    · omega
  have hz : 2*z < M := by
    apply Nat.lt_of_mul_lt_mul_right (a := s)
    calc
      _ = z*(s+s) := by rw [Nat.two_mul z,Nat.add_mul z z s,Nat.mul_add z s s]
      _ ≤ (z+1)*B := Nat.mul_le_mul (by omega) (by dsimp only [B]; omega)
      _ < _ := tighter
  refine ⟨lo,hz,?_⟩
  rw [Nat.succ_mul] at tighter
  change z*B+(h+s) ≤ M*s
  dsimp only [B] at tighter ⊢
  omega

/-- The lower half of the uniform tower transition holds over all side
lengths and all rational seed densities, including zero. -/
theorem uniformLower_torus : UniformLower .torus := by
  intro m hm
  let M := 2*m
  let P z d := z ≤ M-z → 0 < M-z → ∀ n, 3 ≤ n →
    M*(z*(2*d)+(M-z)*height n)+1*((z+(M-z))*d) ≤ M*((z+(M-z))*d) →
    ¬AtLeastHalf (torusAdj (d:=d) (n:=n)) z (M-z)
  obtain ⟨D,all⟩ := uniform_cutoff P M (fun _ _ => at_grid hm)
  refine ⟨D,?_⟩
  intro d hd hpos n hadm a b hden test
  let h := min (height n) d
  let s := d-h
  have hsd : h+s=d := Nat.add_sub_of_le (Nat.min_le_right ..)
  have delta : (m*a+(a+b))*(h+s+s) < m*s*(a+b) := by
    have shape : 2*d - h = h+s+s := by omega
    simpa only [belowBy,towerCurve, h,s,shape] using test
  let z := M*a/(a+b) + 1
  obtain ⟨lower,hz,slack⟩ := grid_gap hden delta
  change M*a ≤ (a+b)*z at lower
  change 2*z < M at hz
  change z*(h+s+s)+(h+s) ≤ M*s at slack
  have ss : 0 < s := by by_cases e : s=0; simp [e] at delta; omega
  have heq : h = height n := Nat.min_eq_left (by dsimp [h,s] at ss; omega)
  have zm : z+(M-z)=M := by omega
  have gridtest : M*(z*(2*d)+(M-z)*height n)+1*((z+(M-z))*d) ≤ M*((z+(M-z))*d) := by
    rw [zm,Nat.one_mul,←heq,←hsd]
    have zsplit : M*h=z*h+(M-z)*h := by rw [← Nat.add_mul,zm]
    have hlin : z*(2*(h+s))+(M-z)*h+(h+s) ≤ M*(h+s) := by
      simp only [Nat.mul_add,Nat.two_mul] at slack ⊢
      omega
    have hscaled := Nat.mul_le_mul_left M hlin
    simpa only [Nat.mul_add,Nat.add_assoc] using hscaled
  have except := all z (by omega) d hd (by omega) (by omega) n hadm.1 gridtest
  intro half
  exact except (atLeastHalf_mono_rational torusAdj a b z (M-z) (by omega)
    (by simpa only [zm] using lower) half)

theorem uniformLower_box : UniformLower .box := by
  intro m hm
  obtain ⟨D,lower⟩ := uniformLower_torus m hm
  refine ⟨D,?_⟩
  intro d hd hpos n hn a b hden gap half
  exact lower d hd hpos n ⟨hn.1,by simp⟩ a b hden gap (box_half_implies_torus half)

end Bootstrap
