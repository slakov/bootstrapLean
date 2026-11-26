import Bootstrap.FineLowerBalance
import Bootstrap.FineScale
import Bootstrap.Transition

/-! The lower half of the common balance criterion used to invert the
critical curve. Its constants are independent of the rational denominator. -/
namespace Bootstrap.BalanceLower
open FineScale FineInversion FineLower FineLowerBalance

private theorem scales : ∃D,∀d,D≤d → 0<unit d ∧ L d≤unit d ∧ shiftScale d≤4*unit d ∧ 2≤(shiftScale d)^5/32 := by
  obtain ⟨P,hp⟩ := shift_budgets 64
  obtain ⟨E,loglarge⟩ := LogScale.diverges 1
  obtain ⟨U,unitlarge⟩ := unit_dominates 1 1
  refine ⟨P+E+U+1,?_⟩
  intro d hd
  obtain ⟨big,_,_,_,wide,_,lo,_⟩ := hp d (by omega)
  have sm := unitlarge d (by omega)
  simp only [Nat.one_mul,Nat.pow_one] at sm
  have log := log_cap d
  have pos : 0<unit d := by omega
  have ln := loglarge d (by omega)
  have du := (unit_window d ln pos).2
  let f := shiftScale d
  let j := d.log2+1
  have db : d≤8*(unit d)^2*j := by
    have lim := Nat.mul_le_mul_left ((unit d)^2) (by dsimp [j]; omega : L d≤2*j)
    calc _ ≤ 4*((unit d)^2*L d) := du
         _ ≤ 4*((unit d)^2*(2*j)) := Nat.mul_le_mul_left _ lim
         _ = _ := by grind
  have ss : f^2*j≤(4*unit d)^2*j := by
    apply Nat.le_trans (by simpa only [f,j,Nat.pow_two] using lo : f^2*j≤2*d)
    apply Nat.le_trans (Nat.mul_le_mul_left 2 db)
    rw [Nat.mul_pow]; grind
  have lt := Nat.le_of_mul_le_mul_right ss (show 0<j by dsimp [j]; omega)
  have last : 2≤f^5/32 := by
    have pow : 1≤d*d := Nat.mul_pos (by omega) (by omega)
    have large := Nat.mul_le_mul_left 64 pow
    change 64*(d*d)≤f^5/2 at wide
    omega
  exact ⟨pos,by omega,(Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp lt,last⟩

private theorem variance_test {a b d H : Nat} (ha : 0<a) (ab : a≤b)
    (Hfit : H≤d) (up : 0<unit d) (floorLog : L d≤unit d) (shift : shiftScale d≤4*unit d)
    (bal : b*H+correction a b d (L d)+100000*(a+b)*unit d≤(b-a)*d) :
    a*(2*d-H)+root ((2*d-H)*a*b*L d)+5000*(a+b)*shiftScale d≤(a+b)*(d-H) := by
  let S := correction a b d (L d)
  let X := 5000*(a+b)*shiftScale d
  let D := (b-a)*d-b*H
  let U := (a+b)*unit d
  let T := a*L d
  have loss : X≤20000*U := by
    calc _ ≤ 5000*(a+b)*(4*unit d) := Nat.mul_le_mul_left _ shift
         _ = _ := by dsimp [U]; grind
  have tl : T≤U := Nat.mul_le_mul (by omega) floorLog
  have ub : 1≤U := Nat.mul_pos (by omega) up
  have big : S+100000*U≤D := by
    change b*H+S+100000*(a+b)*unit d≤(b-a)*d at bal
    rw [Nat.mul_assoc] at bal
    change b*H+S+100000*U≤(b-a)*d at bal
    dsimp only [D]; omega
  have den : D+b*H=(b-a)*d := Nat.sub_add_cancel (by omega)
  have abeq := Nat.sub_add_cancel ab
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le Hfit
  have deq : b*(2*(H+h)-H)=(a+b)*(H+h)+D := by
    have id := congrArg (·*(H+h)) abeq
    dsimp only at id; rw [Nat.add_mul] at id
    rw [show 2*(H+h)-H=H+2*h by omega]
    grind
  have num : (a+b)*(H+h-H)=a*(2*(H+h)-H)+D := by
    rw [show H+h-H=h by omega,show 2*(H+h)-H=H+2*h by omega] at *
    grind
  let l := L (H+h)
  let y := D-X-T
  have res : y+T+X=D := by dsimp [y]; omega
  have large : S+1≤y := by dsimp [y]; omega
  have room : X≤y := by dsimp [y]; omega
  have side : a*(a+b)*(H+h)*l≤y^2 := Nat.le_trans (Nat.le_of_lt (root_spec _).2) (Nat.pow_le_pow_left large 2)
  have err := Nat.mul_le_mul_right T room
  have desired : (2*(H+h)-H)*a*b*l≤(y+T)^2 := by
    calc _ = (b*(2*(H+h)-H))*a*l := by ac_rfl
         _ = a*(a+b)*(H+h)*l+D*T := by rw [deq]; dsimp [T,l]; grind
         _ ≤ y^2+D*T := Nat.add_le_add_right side _
         _ ≤ _ := by rw [←res,Nat.pow_two,Nat.pow_two]; grind
  have rt : root ((2*(H+h)-H)*a*b*l)≤y+T := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (Nat.le_trans (root_spec _).1 desired)
  change a*(2*(H+h)-H)+root ((2*(H+h)-H)*a*b*l)+X≤(a+b)*(H+h-H)
  omega

theorem below (K : Nat) : ∃D,∀d n a b,D≤d → 3≤n → 0<a → a≤b → a+b≤K*a →
    b*height n+correction a b d (L d)+100000*(a+b)*unit d≤(b-a)*d →
    ∀ g : GridKind, ¬AtLeastHalf (g.adj d n) a b := by
  obtain ⟨D,test⟩ := compensated_lower K 0
  obtain ⟨S,lim⟩ := scales
  refine ⟨S+D,?_⟩
  intro d n a b large hn ha ab dens bal g
  obtain ⟨u,l,w,t⟩ := lim d (by omega)
  have hd : height n≤d := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ (by omega)
    have le := Nat.mul_le_mul_right d (Nat.sub_le b a)
    omega
  have v := variance_test ha ab hd u l w bal
  have prob := (test d n (height n) a b (by omega) hn hd (by simpa only [Nat.pow_zero] using le_tower_height n) ha ab dens v
    (g.adj d n) (by cases g <;> simp [GridKind.adj])).1
  have four := Nat.pow_le_pow_right (n:=2) (by decide) t
  intro half
  have tot := Nat.pow_pos (n:=(sites n d).length) (by omega : 0<a+b)
  have upper := half.2
  have low := Nat.le_trans (Nat.mul_le_mul_right (fillWeight (g.adj d n) a b) four) prob
  omega

end Bootstrap.BalanceLower
