import Bootstrap.RealFixedRate

/-! The real-valued boundary face inequality. Each rectangle probability
is evaluated on the original Bernoulli parameter; the maximum ranges
over the finite set of all possible side vectors. -/
namespace Bootstrap.RealFaces
open RealFixedRate Faces Bernoulli ProductPolynomial

private def join (p q : Name) : Name where
  val i := if p.val i≤q.val i then q.val i else p.val i
  unit i := by split <;> first | exact p.unit i | exact q.unit i
  cauchy := by
    intro e he
    obtain ⟨P,pc⟩ := p.cauchy e he
    obtain ⟨Q,qc⟩ := q.cauchy e he
    refine ⟨P+Q,?_⟩
    intro i j hi hj
    obtain ⟨a,b⟩ := pc i j (by omega) (by omega)
    obtain ⟨c,d⟩ := qc i j (by omega) (by omega)
    split <;> split <;> unfold Close <;> grind

private def maximum : List Name → Name
  | [] => RealCritical.constant 0 ⟨by decide,by decide⟩
  | p::ps => join p (maximum ps)

private theorem below_maximum (ps : List Name) (p : Name) (hp : p∈ps) (i : Nat) :
    p.val i ≤ (maximum ps).val i := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    change _≤if q.val i≤_ then _ else _
    rcases List.mem_cons.mp hp with eq|rest
    · subst q; split <;> grind
    · have le := ih rest; split <;> grind

noncomputable def worst (p : Name) (j ell m : Nat) : Name :=
  maximum ((sites (m+1) j).map fun w => eventName p _ (failure ell w))

def sum (f : Nat→Rat) : Nat → Rat
  | 0 => 0
  | d+1 => sum f d+f (d+1)

private theorem sum_le {z : Rat} (f : Nat→Nat) (g : Nat→Rat) (d : Nat)
    (h : ∀j,0<j → j≤d → (f j:Rat)≤z*g j) :
    (positiveSum f d:Rat)≤z*sum g d := by
  induction d with
  | zero => simp [positiveSum,sum,Rat.mul_zero,Rat.le_refl]
  | succ d ih =>
    have a := ih (fun j pos upper=> h j pos (by omega))
    have b := h (d+1) (by omega) (by omega)
    simp only [positiveSum,sum,Rat.natCast_add]; grind

/-- Lemma 3.1 for every real parameter, expressed pointwise on any
Cauchy representative. Finite sums and maxima preserve their limits. -/
theorem boundary (p : Name) (d n : Nat) (hn : 4≤n) (i : Nat) :
    (eventName p _ (fun s => ¬fillEvent (boxAdj (d:=d) (n:=n)) s)).val i ≤
      sum (fun j => ((choose d j*2^(d-j):Nat):Rat)*(worst p j 0 (n-2)).val i) d := by
  let m := n-2
  let T := (2*m+2)^d
  let Z := fun a b : Nat => (a+b)^T
  obtain ⟨a,b,pos,eq⟩ := weights_of_rat (p.unit i).1 (p.unit i).2
  let E := fun s => ¬fillEvent (boxAdj (d:=d) (n:=n)) s
  have raw := boundary_face_maximum d n a b hn
  let f := fun j => choose d j*2^(d-j)*maxFailure a b j 0 m T
  let g := fun j => ((choose d j*2^(d-j):Nat):Rat)*(worst p j 0 m).val i
  have hT : n^d≤T := Nat.pow_le_pow_left (by dsimp [m]; omega) _
  have ev := eval_eq_weight a b _ pos E
  rw [eq] at ev; simp only [←Rat.natCast_pow] at ev
  have eqmass : (Z a b:Rat)*eval (p.val i) _ E =
      ((weight a b _ E*(a+b)^(T-n^d):Nat):Rat) := by
    have pow : Z a b=(a+b)^(T-n^d)*(a+b)^(sites n d).length := by
      rw [sites_length,←Nat.pow_add,Nat.sub_add_cancel hT]
    rw [pow,Rat.natCast_mul,Rat.mul_assoc,ev,Rat.natCast_mul,Rat.mul_comm]
  have total := sum_le (z:=(Z a b:Rat)) f g d (by
    intro j _ jd
    obtain ⟨w,att⟩ := RealFixedRate.attains a b j 0 m T
    have fit : (0+1)*(2*m+2)^j≤T := by simpa only [Nat.zero_add,Nat.one_mul] using Nat.pow_le_pow_right (n:=2*m+2) (by omega) jd
    have rect := evaluated a b j 0 m T pos fit w
    have mem : eventName p _ (failure 0 w) ∈ (sites (m+1) j).map (fun v => eventName p _ (failure 0 v)) :=
      List.mem_map.mpr ⟨w,mem_sites w,rfl⟩
    have le := below_maximum _ (eventName p _ (failure 0 w)) mem i
    change _ ≤ (worst p j 0 m).val i at le
    rw [eventName_val] at le
    rw [eq] at rect
    change (Z a b:Rat)*eval (p.val i) _ _=_ at rect
    have mz := Rat.natCast_nonneg (a:=Z a b)
    have le' := Rat.mul_le_mul_of_nonneg_left le mz
    rw [rect] at le'
    have a' : (maxFailure a b j 0 m T:Rat)≤(rectangleFailure a b 0 T w:Rat) := by exact_mod_cast att
    have pos' := Rat.natCast_nonneg (a:=choose d j*2^(d-j))
    have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a' le') pos'
    change ((choose d j*2^(d-j)*maxFailure a b j 0 m T:Nat):Rat)≤_ * (_*_) 
    rw [Rat.natCast_mul]; grind only)
  change weight a b _ E*(a+b)^(T-n^d)≤positiveSum f d at raw
  have rat : ((weight a b _ E*(a+b)^(T-n^d):Nat):Rat)≤(positiveSum f d:Rat) := by exact_mod_cast raw
  rw [eventName_val]
  change eval (p.val i) _ E≤sum g d
  apply Rat.le_of_mul_le_mul_left (c:=(Z a b:Rat)) _ (Rat.natCast_pos.mpr (Nat.pow_pos pos))
  rw [eqmass]; exact Rat.le_trans rat total

end Bootstrap.RealFaces
