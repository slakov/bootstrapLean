import Bootstrap.EndpointVariance
import Bootstrap.ProductPolynomial

/-! Integrating the conditional empty-line law over the actual corner bits. -/
namespace Bootstrap.CornerEdges
open Bernoulli ProductPolynomial

theorem conditional_probability {d n : Nat} (hn : 2≤n) (a b : Nat) (mass : 0<a+b)
    (c : Site (d+1) n → Bool) (test : Nat → Prop) :
    let k := (sites n (d+1)).length
    let m := (activeLines hn c).length
    let p := (a:Rat)/((a+b:Nat):Rat)
    let t := (b^(n-2):Nat)/(((a+b)^(n-2):Nat):Rat)
    eval p k (fun s => exposed c s ∧ test (emptyCount hn s)) =
      eval p k (exposed c) * eval t m (fun u => test (ones m u)) := by
  let k := (sites n (d+1)).length
  let xs := activeLines hn c
  let m := xs.length
  let W := (a+b)^k
  let A := b^(n-2)
  let B := (a+b)^(n-2)-A
  let Q := ((a+b)^(n-2))^m
  let P := (a+b)^(k-lineLayout 0 (n-2) m)
  have total : A+B=(a+b)^(n-2) := Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) _)
  have pos : 0<A+B := by rw [total]; exact Nat.pow_pos mass
  have room : Q*P=W := by
    have h := interior_law hn a b xs (List.Nodup.sublist List.filter_sublist (lines_nodup d)) (fun _ => True)
    change weight a b k (fun _ => True) = weight A B m (fun _ => True)*P at h
    rw [weight_univ,weight_univ,total] at h
    exact h.symm
  let p := (a:Rat)/((a+b:Nat):Rat)
  let t := (A:Rat)/((A+B:Nat):Rat)
  change eval p k _ = eval p k _ * eval _ m _
  rw [←total]
  have law := conditional_empty_count hn a b c test
  have eq₁ := eval_eq_weight a b k mass (fun s => exposed c s ∧ test (emptyCount hn s))
  have eq₂ := eval_eq_weight a b k mass (exposed c)
  have eq₃ := eval_eq_weight A B m pos (fun u => test (ones m u))
  let S := eval p k (fun s => exposed c s ∧ test (emptyCount hn s))
  let E := eval p k (exposed c)
  let F := eval t m (fun u => test (ones m u))
  have m₁ : (W:Rat)*S = weight a b k (fun s => exposed c s ∧ test (emptyCount hn s)) := by
    simpa only [W,Rat.natCast_pow] using eq₁
  have m₂ : (W:Rat)*E = weight a b k (exposed c) := by simpa only [W,Rat.natCast_pow] using eq₂
  have m₃ : (Q:Rat)*F = weight A B m (fun u => test (ones m u)) := by
    dsimp only [Q]; rw [←total]; simpa only [Rat.natCast_pow] using eq₃
  have hl : ((weight a b k (fun s => exposed c s ∧ test (emptyCount hn s)):Nat):Rat)*(W:Rat) =
      ((weight a b k (exposed c):Nat):Rat)*(((weight A B m (fun u => test (ones m u)):Nat):Rat)*(P:Rat)) :=
    by exact_mod_cast law
  rw [←m₁,←m₂,←m₃] at hl
  have r : (Q:Rat)*(P:Rat)=W := by exact_mod_cast room
  have nz : (W:Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.pow_pos (n:=k) mass))
  change S=E*F
  grind

private theorem eval_congr (p : Rat) (k : Nat) {E F : Bits k → Prop} (h : ∀ s, E s ↔ F s) :
    eval p k E = eval p k F := congrArg (eval p k) (funext (fun s => propext (h s)))

private theorem eval_split (p : Rat) {k : Nat} (E H : Bits k → Prop) :
    eval p k E = eval p k (fun s => H s ∧ E s) + eval p k (fun s => ¬H s ∧ E s) := by
  induction k with
  | zero => by_cases a : H (fun i => Fin.elim0 i) <;> by_cases b : E (fun i => Fin.elim0 i) <;> simp [eval,a,b] <;> grind
  | succ k ih =>
    change blend p _ _ = blend p _ _ + blend p _ _
    rw [ih (fun s => E (prepend false s)) (fun s => H (prepend false s)),
        ih (fun s => E (prepend true s)) (fun s => H (prepend true s))]
    unfold blend; grind

open Classical in
private noncomputable def colour {d n : Nat} (s : Input d n) (x : Site (d+1) n) :=
  if Box.IsCorner x then s (siteIndex x) else false

private theorem colour_exposed {d n : Nat} (s u : Input d n) :
    colour u = colour s ↔ exposed (colour s) u := by
  constructor
  · intro eq x hx; simpa [colour,hx] using congrFun eq x
  · intro h; funext x; by_cases hx : Box.IsCorner x
    · simpa [colour,hx] using h x hx
    · simp [colour,hx]

private def patterns : (k : Nat) → List (Bits k)
  | 0 => [fun i => Fin.elim0 i]
  | k+1 => (patterns k).map (prepend false) ++ (patterns k).map (prepend true)

private theorem mem_patterns {k : Nat} (s : Bits k) : s∈patterns k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext (fun i => Fin.elim0 i))
  | succ k ih =>
    let u := fun i : Fin k => s i.succ
    have eq : prepend (s 0) u = s := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    cases h : s 0 <;> rw [h] at eq <;> apply List.mem_append.mpr
    · exact Or.inl (List.mem_map.mpr ⟨u,ih u,eq⟩)
    · exact Or.inr (List.mem_map.mpr ⟨u,ih u,eq⟩)


private theorem eval_or (p : Rat) {k : Nat} {F G : Bits k → Prop} (disj : ∀ s, F s → ¬G s) :
    eval p k (fun s => F s ∨ G s) = eval p k F + eval p k G := by
  rw [eval_split p (fun s => F s ∨ G s) F]
  congr 1
  · exact eval_congr _ _ (fun _ => ⟨And.left,fun h => ⟨h,Or.inl h⟩⟩)
  · apply eval_congr
    exact fun s => ⟨fun ⟨nf,h⟩ => h.resolve_left nf,fun h => ⟨fun f => disj s f h,Or.inr h⟩⟩

private theorem finite_profiles {d n : Nat} (R : (Input d n → Prop) → Prop)
    (congruent : ∀ D E, (∀ s, D s ↔ E s) → R D → R E)
    (empty : R (fun _ => False))
    (add : ∀ D E, (∀ s, D s → ¬E s) → R D → R E → R (fun s => D s ∨ E s))
    (atom : ∀ u, R (exposed (colour u))) : R (fun _ => True) := by
  classical
  have list (xs : List (Input d n)) : R (fun s => colour s ∈ xs.map colour) := by
    induction xs with
    | nil => exact congruent _ _ (by simp) empty
    | cons u xs ih =>
      by_cases occurs : colour u∈xs.map colour
      · apply congruent _ _ _ ih
        intro s; simp only [List.map_cons,List.mem_cons]
        exact ⟨Or.inr,fun h => h.elim (fun eq => eq ▸ occurs) id⟩
      · have seed := congruent _ (fun s => colour s = colour u) (fun s => (colour_exposed u s).symm) (atom u)
        apply congruent _ _ _ (add _ _ (by intro s h; rwa [h]) seed ih)
        intro s; simp
  exact congruent _ _ (fun s => ⟨fun _ => trivial,fun _ => List.mem_map.mpr ⟨s,mem_patterns s,rfl⟩⟩)
    (list (patterns _))

private theorem combine_errors (A B U V e v x y : Rat)
    (h : Close (e*x+U) A (v*x)) (h' : Close (e*y+V) B (v*y)) :
    Close (e*(x+y)+(U+V)) (A+B) (v*(x+y)) := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨h₃,h₄⟩ := h'
  unfold Close; grind

private theorem same_endpoints {d n : Nat} (hn : 2≤n) {c : Site (d+1) n → Bool}
    {s : Input d n} (he : exposed c s) : endpointCount hn s = (activeLines hn c).length := by
  unfold endpointCount activeLines
  congr 1
  apply List.filter_congr
  intro e _
  dsimp only [eligible]
  rw [he _ (end_is_corner (hn:=hn) (e:=e) (Or.inl rfl)),he _ (end_is_corner (hn:=hn) (e:=e) (Or.inr rfl))]

/-- Uniform approximation of conditional binomial laws on good endpoint
counts implies the same approximation of the unconditional edge-line law,
with additive error equal to the probability of a bad endpoint count. -/
theorem integrate_conditional {d n : Nat} (hn : 2≤n) (a b : Nat) (mass : 0<a+b)
    (p : Rat) (pdef : p=(a:Rat)/((a+b:Nat):Rat)) (hp : Unit p)
    (v e : Rat) (hv : Unit v) (he : 0≤e) (test good : Nat → Prop)
    (conditional : ∀ m, good m →
      Close e (eval ((b^(n-2):Nat)/(((a+b)^(n-2):Nat):Rat)) m (fun u => test (ones m u))) v) :
    let k := (sites n (d+1)).length
    Close (e + eval p k (fun s => ¬good (endpointCount hn s)))
      (eval p k (fun s => test (emptyCount hn s))) v := by
  classical
  let k := (sites n (d+1)).length
  let E := fun s : Input d n => test (emptyCount hn s)
  let Bad := fun s : Input d n => ¬good (endpointCount hn s)
  let ev := eval p k
  let R (D : Input d n → Prop) := Close (e*ev D+ev (fun s => D s ∧ Bad s))
    (ev (fun s => D s ∧ E s)) (v*ev D)
  have zero : ev (fun _ => False) = 0 := by
    have h := eval_eq_weight a b k mass (fun _ => False)
    have pos : ((a+b:Nat):Rat)^k ≠ 0 := by
      rw [←Rat.natCast_pow]; exact_mod_cast (Nat.ne_of_gt (Nat.pow_pos (n:=k) mass))
    simp only [weight_empty] at h
    dsimp only [ev]; rw [pdef]; grind
  have one : ev (fun _ => True) = 1 := by
    have h := eval_eq_weight a b k mass (fun _ => True)
    rw [weight_univ,Rat.natCast_pow] at h
    have pos : ((a+b:Nat):Rat)^k ≠ 0 := by
      rw [←Rat.natCast_pow]; exact_mod_cast (Nat.ne_of_gt (Nat.pow_pos (n:=k) mass))
    dsimp only [ev]; rw [pdef]; grind
  have all : R (fun _ => True) := by
    apply finite_profiles R
    · intro D F eq h; exact (funext (fun s => propext (eq s))) ▸ h
    · change Close _ _ _
      simp only [false_and]
      change Close (e*ev (fun _ => False)+ev (fun _ => False)) (ev (fun _ => False)) (v*ev (fun _ => False))
      rw [zero]; unfold Close; grind
    · intro D F disj rd rf
      have split (A : Input d n → Prop) :
          ev (fun s => (D s ∨ F s) ∧ A s) = ev (fun s => D s ∧ A s) + ev (fun s => F s ∧ A s) := by
        dsimp only [ev]
        rw [eval_congr p k (E:=fun s => (D s ∨ F s) ∧ A s) (fun s => or_and_right)]
        exact eval_or _ (fun s h f => disj s h.1 f.1)
      have r₁ := split E; have r₂ := split Bad; have r₃ := eval_or p disj
      change ev (fun s => D s ∨ F s) = ev D + ev F at r₃
      change Close _ _ _ at rd rf ⊢
      rw [r₁,r₂,r₃]
      exact combine_errors _ _ _ _ _ _ _ _ rd rf
    · intro u
      let D := @exposed d n (colour u)
      let m := (activeLines hn (colour u)).length
      let t := ((b^(n-2):Nat):Rat)/(((a+b)^(n-2):Nat):Rat)
      let f := eval t m (fun bits => test (ones m bits))
      have agree (s : Input d n) (hs : D s) : endpointCount hn s=m := same_endpoints hn hs
      have h₁ : ev (fun s => D s ∧ E s) = ev D*f := by
        dsimp only [ev,D,E,f,t,m]; rw [pdef]; exact conditional_probability hn a b mass _ test
      have prob := eval_unit hp D
      change Unit (ev D) at prob
      dsimp only [R]; rw [h₁]
      by_cases gm : good m
      · have no : ev (fun s => D s ∧ Bad s) = 0 := by
          exact (eval_congr p k (E:=fun s => D s ∧ Bad s) (F:=fun _ => False) (fun s => ⟨fun ⟨hs,bad⟩ => bad ((agree s hs).symm ▸ gm),False.elim⟩)).trans zero
        have clos : Close e f v := conditional m gm
        have h₂ := Rat.mul_le_mul_of_nonneg_left clos.1 prob.1
        have h₃ := Rat.mul_le_mul_of_nonneg_left clos.2 prob.1
        dsimp [Close]; rw [no]; grind
      · have bad : ev (fun s => D s ∧ Bad s) = ev D := eval_congr p k (fun s =>
            ⟨And.left,fun hs => ⟨hs,fun g => gm (agree s hs ▸ g)⟩⟩)
        have nonneg := Rat.mul_nonneg he prob.1
        have pp : Unit t := by
          have out : b^(n-2)≤(a+b)^(n-2) := Nat.pow_le_pow_left (by omega) _
          have lt : 0<((a+b)^(n-2):Nat) := Nat.pow_pos mass
          have r₁ : (0:Rat)<(((a+b)^(n-2):Nat):Rat) := by exact_mod_cast lt
          have r₂ : ((b^(n-2):Nat):Rat)≤(((a+b)^(n-2):Nat):Rat) := by exact_mod_cast out
          have r₃ : (0:Rat)≤((b^(n-2):Nat):Rat) := by exact_mod_cast (Nat.zero_le (b^(n-2)))
          have eq : t*(((a+b)^(n-2):Nat):Rat) = ((b^(n-2):Nat):Rat) := Rat.div_mul_cancel (Rat.ne_of_gt r₁)
          dsimp only [ProductPolynomial.Unit]; constructor
          · apply Rat.le_of_mul_le_mul_right _ r₁; rw [eq,Rat.zero_mul]; exact r₃
          · apply Rat.le_of_mul_le_mul_right _ r₁; rw [eq,Rat.one_mul]; exact r₂
        have h₀ := eval_unit pp (fun bits => test (ones m bits))
        change Unit f at h₀
        have ub := Rat.mul_le_mul_of_nonneg_left h₀.2 prob.1
        have vb := Rat.mul_le_mul_of_nonneg_left hv.2 prob.1
        have lb := Rat.mul_nonneg prob.1 h₀.1
        have vl := Rat.mul_nonneg prob.1 hv.1
        rw [bad]; unfold Close; grind
  dsimp only [R] at all
  simp only [true_and] at all
  change Close (e*ev (fun _ => True)+ev Bad) (ev E) (v*ev (fun _ => True)) at all
  rw [one,Rat.mul_one,Rat.mul_one] at all; exact all

end Bootstrap.CornerEdges
