import Bootstrap.OneSidedReal

/-! The finite Bernoulli polynomials are uniformly continuous over every
event on the same finite space. Consequently a single approximation index
works simultaneously for any chosen collection of closed event bounds. -/
namespace Bootstrap.ProductPolynomial
open Bernoulli

theorem events_cauchy (p : Name) (k : Nat) (e : Rat) (ep : 0<e) :
    ∃ D, ∀ i j, D≤i → D≤j → ∀ E : Bits k→Prop, Close e (eval (p.val i) k E) (eval (p.val j) k E) := by
  induction k generalizing e with
  | zero => exact ⟨0,fun i j _ _ E => by change Close e (eval (p.val i) 0 E) (eval (p.val i) 0 E); unfold Close; exact ⟨by grind only,by grind only⟩⟩
  | succ k ih =>
    have qr : 0<e/4 := (Rat.lt_div_iff (by decide)).2 (by simpa using ep)
    obtain ⟨U,pm⟩ := p.cauchy _ qr
    obtain ⟨D,ev⟩ := ih _ qr
    refine ⟨D+U,fun i j left right E => ?_⟩
    have h := blend_close (Rat.le_of_lt qr) (p.unit i) (p.unit j) (eval_unit (p.unit i) _)
      (eval_unit (p.unit j) _) (eval_unit (p.unit i) _) (eval_unit (p.unit j) _)
      (pm i j (by omega) (by omega)) (ev i j (by omega) (by omega) (fun s=>E (prepend false s)))
      (ev i j (by omega) (by omega) (fun s=>E (prepend true s)))
    rwa [Rat.mul_comm (4:Rat),Rat.div_mul_cancel (by decide : (4:Rat)≠0)] at h

theorem uniform_event_cut (p : Name) (k : Nat) (r ε : Rat) (ep : 0<ε) :
    ∃ D, ∀ i, D≤i → ∀ E : Bits k→Prop,
      AtMost (probability (Quotient.mk _ p) k E) r → eval (p.val i) k E≤r+ε := by
  have pos : 0<ε/2 := (Rat.lt_div_iff (by decide)).2 (by simpa using ep)
  have eq := Rat.div_mul_cancel (a:=ε) (b:=2) (by decide)
  obtain ⟨D,ev⟩ := events_cauchy p k _ pos
  refine ⟨D,fun i hi E h => ?_⟩
  obtain ⟨M,hm⟩ := h _ pos
  have val := hm (D+M) (by omega)
  change (eventName p k E).val (D+M)≤r+ε/2 at val
  rw [eventName_val] at val
  have near := (ev i (D+M) hi (by omega) E).1
  grind only

/-- Compare two event polynomials after clearing a common Bernoulli mass. -/
theorem eval_mul_le {a b k C : Nat} (mass : 0<a+b) {E F : Bits k→Prop}
    (h : weight a b k E≤C*weight a b k F) :
    eval ((a:Rat)/((a+b:Nat):Rat)) k E≤(C:Rat)*eval ((a:Rat)/((a+b:Nat):Rat)) k F := by
  have tp : (0:Rat)<((a+b)^k:Nat) := by exact_mod_cast Nat.pow_pos (n:=k) mass
  have ew := eval_eq_weight a b k mass E
  have fw := eval_eq_weight a b k mass F
  rw [←Rat.natCast_pow] at ew fw
  apply Rat.le_of_mul_le_mul_left (c:=((a+b)^k:Nat)) _ tp
  rw [ew,←Rat.mul_assoc,Rat.mul_comm (↑((a+b)^k):Rat),Rat.mul_assoc,fw]
  exact_mod_cast h

theorem cut_scaled {v : Rat} {c j : Nat} (hc : 0<c) (h : (c:Rat)*v≤(j:Rat)) : v≤(j:Rat)/c := by
  have pos : (0:Rat)<c := by exact_mod_cast hc
  apply Rat.le_of_mul_le_mul_right (c:=(c:Rat)) _ pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),Rat.mul_comm]
  exact h

end Bootstrap.ProductPolynomial
