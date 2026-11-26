import Bootstrap.ModerateTail

/-! A finite Mills-ratio estimate. Summation by parts twice controls the
mean overshoot, uniformly in the starting probability and lattice threshold. -/
namespace Bootstrap.MillsRatio
open Bernoulli ModerateTail

private theorem tail_contract (a b r t j : Nat) :
    (b*r)*binomialTailWeight a b (r+t) (r+j+1) ≤
      (a*t)*binomialTailWeight a b (r+t) (r+j) := by
  let n:=r+t
  let T:=binomialTailWeight a b n
  let P:=pointMass a b n
  have atom (i : Nat) : (b*r)*P (r+i+1)≤(a*t)*P (r+i) := by
    calc _ ≤ (b*(r+i+1))*P (r+i+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
         _ = (a*(n-(r+i)))*P (r+i) := by
           simpa only [P,Nat.mul_comm (b*(r+i+1)),Nat.mul_comm (a*(n-(r+i)))] using
             pointMass_successive a b n (r+i)
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by dsimp [n]; omega))
  have aux (v i : Nat) (endpt : n<r+i+v) : (b*r)*T (r+i+1)≤(a*t)*T (r+i) := by
    induction v generalizing i with
    | zero =>
      have z : T (r+i+1)=0 := by
        unfold T binomialTailWeight
        rw [←weight_empty a b n]
        exact weight_congr (fun s=>⟨fun h=>by have:=ones_le s; omega,False.elim⟩)
      simp [z]
    | succ v ih =>
      have later:=ih (i+1) (by omega)
      have now:=atom i
      have e₀:=tail_split a b n (r+i)
      have e₁:=tail_split a b n (r+i+1)
      change T (r+i)=P (r+i)+T (r+i+1) at e₀
      change T (r+i+1)=P (r+i+1)+T (r+i+2) at e₁
      change (b*r)*T (r+i+2)≤(a*t)*T (r+i+1) at later
      calc _ = (b*r)*P (r+i+1)+(b*r)*T (r+i+2) := by rw [e₁,Nat.mul_add]
           _ ≤ (a*t)*P (r+i)+(a*t)*T (r+i+1) := Nat.add_le_add now later
           _ = _ := by rw [←Nat.mul_add,←e₀]
  exact aux (n+1) j (by omega)

private theorem overshoot (a b r t : Nat) (above : a*t≤b*r) :
    (b*r-a*t)*excess a b (r+t) r ≤ (a*t)*binomialTailWeight a b (r+t) r := by
  let G:=b*r-a*t
  let E:=excess a b (r+t)
  let T:=binomialTailWeight a b (r+t)
  have aux (v j : Nat) (finish : t≤j+v) : G*E (r+j) ≤ (a*t)*T (r+j) := by
    induction v generalizing j with
    | zero =>
      have empty:=excess_zero a b (r+t) (r+j) (by omega)
      simp [E,empty]
    | succ v ih =>
      have next:=ih (j+1) (by omega)
      have move:=tail_contract a b r t j
      have split:=excess_split a b (r+t) (r+j)
      change E (r+j)=E (r+j+1)+T (r+j+1) at split
      rw [split,Nat.mul_add]
      apply Nat.le_trans (Nat.add_le_add_right next _)
      rw [←Nat.add_assoc r j 1] at next
      change (a*t)*T (r+j+1)+G*T (r+j+1)≤_
      rw [←Nat.add_mul,show a*t+G=b*r by dsimp [G]; omega]
      exact move
  simpa using aux t 0 (by omega)

/-- With G = br−at and T the upper tail at r, its first atom M satisfies
G T ≤ br M. The relative error of this approximation is bounded by
(a+b)at/G². Thus the tail/atom ratio is asymptotic to br/G in the
moderate regime, uniformly even for triangular arrays of rational laws. -/
theorem sandwich (a b r t : Nat) (above : a*t≤b*r) :
    let G:=b*r-a*t; let T:=binomialTailWeight a b (r+t) r
    let P:=pointMass a b (r+t) r
    G*T≤b*r*P ∧ G*(b*r*P)≤(G^2+(a+b)*(a*t))*T := by
  intro G T P
  refine ⟨first_atom_upper ..,?_⟩
  have e:=excess_identity a b (r+t) r
  rw [Nat.add_sub_cancel_left] at e
  let E:=excess a b (r+t) r
  change b*r*T+(a+b)*E=b*r*P+a*t*T at e
  have decomp : G+a*t=b*r:=Nat.sub_add_cancel above
  rw [←decomp,Nat.add_mul] at e
  have id : b*r*P=G*T+(a+b)*E := by
    rw [←decomp]
    omega
  have over:=overshoot a b r t above
  calc
    _ = G^2*T+(a+b)*(G*E) := by rw [id,Nat.mul_add,Nat.pow_two]; ac_rfl
    _ ≤ G^2*T+(a+b)*((a*t)*T) := Nat.add_le_add_left (Nat.mul_le_mul_left _ over) _
    _ = _ := by rw [Nat.add_mul (G^2)]; ac_rfl

/-- The explicit precision condition K(a+b)at ≤ G² gives a relative
error at most 1/K. In particular G²/(N(a+b)²)→∞ suffices. -/
theorem relative (a b r t K : Nat) (above : a*t<b*r)
    (precision : K*((a+b)*(a*t))≤(b*r-a*t)^2) :
    let G:=b*r-a*t; let T:=binomialTailWeight a b (r+t) r
    let P:=pointMass a b (r+t) r
    G*T≤b*r*P ∧ K*(b*r*P)≤(K+1)*(G*T) := by
  intro G T P
  obtain ⟨lo,hi⟩:=sandwich a b r t (Nat.le_of_lt above)
  refine ⟨lo,?_⟩
  have gp : 0<G:=Nat.sub_pos_of_lt above
  have scalar : K*(G^2+(a+b)*(a*t)) ≤ (K+1)*G^2 := by
    rw [Nat.mul_add,Nat.add_mul K 1,Nat.one_mul]
    exact Nat.add_le_add_left precision _
  apply (Nat.mul_le_mul_left_iff gp).mp
  calc _ = K*(G*(b*r*P)) := by ac_rfl
       _ ≤ K*((G^2+(a+b)*(a*t))*T) := Nat.mul_le_mul_left _ hi
       _ = (K*(G^2+(a+b)*(a*t)))*T := (Nat.mul_assoc ..).symm
       _ ≤ ((K+1)*G^2)*T := Nat.mul_le_mul_right _ scalar
       _ = _ := by rw [Nat.pow_two]; ac_rfl

end Bootstrap.MillsRatio
