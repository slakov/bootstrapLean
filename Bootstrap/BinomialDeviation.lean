import Bootstrap.BinomialRatios
import Bootstrap.ReadLower

/-! A uniform quadratic lower-deviation bound for the final root test.
Comparing each atom below its threshold with an atom w sites to the right
avoids any normal approximation, and all constants hold at finite size. -/
namespace Bootstrap.Bernoulli

noncomputable def lowerMass (a b N r : Nat) := weight a b N (fun s => ones N s<r)

private theorem low_partition (a b N r : Nat) : lowerMass a b N r+binomialTailWeight a b N r=(a+b)^N := by
  have hh := weight_add_compl a b N (fun s => ones N s < r)
  simpa only [lowerMass,binomialTailWeight,Nat.not_lt] using hh

private theorem low_succ (a b N r : Nat) : lowerMass a b N (r+1)=lowerMass a b N r+pointMass a b N r := by
  have old := low_partition a b N r
  have next := low_partition a b N (r+1)
  rw [tail_split] at old
  omega

/-- For threshold r at least 2w below the mean, a binomial lower tail is
at most 2^-H whenever 2HN≤w². -/
theorem quadratic_lower (a b N r w H : Nat) (hb : 0<b) (hw : 0<w)
    (below : (a+b)*(r+2*w)≤a*N) (slope : 2*H*N≤w*w) :
    lowerMass a b N r * 2^H ≤ (a+b)^N := by
  let U := b*(r+w)
  let D := (a+b)*w
  let p := pointMass a b N
  have bp : 0<a+b := by omega
  have up : 0<U := Nat.mul_pos hb (by omega)
  have dp : 0<D := Nat.mul_pos bp hw
  have fit : r+2*w≤N := Nat.le_of_mul_le_mul_left (Nat.le_trans below
    (Nat.mul_le_mul_right N (by omega : a≤a+b))) bp
  have ratio (j : Nat) (hj : j<r+w) : p j*(U+D) ≤ p (j+1)*U := by
    let u := b*(j+1)
    have uj : 0<u := Nat.mul_pos hb (by omega)
    have uU : u≤U := Nat.mul_le_mul_left _ hj
    have gap : u+D ≤ a*(N-j) := by
      have tj := Nat.mul_le_mul_left (a+b) (show j+1+w≤r+2*w by omega)
      have tot := Nat.le_trans tj below
      have decomp : a*(N-j)+a*j=a*N := by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
      dsimp only [u,D]; rw [Nat.mul_add,Nat.add_mul] at tot
      rw [Nat.add_mul] at tot
      rw [Nat.mul_succ a] at tot
      rw [Nat.add_mul]
      omega
    have increment := Nat.le_trans (Nat.mul_le_mul_left (p j) gap) (Nat.le_of_eq (pointMass_successive a b N j).symm)
    have monotone : p j≤p (j+1) := Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left (p j) (Nat.le_add_right u D)) increment) uj
    have extra := Nat.mul_le_mul_right (U-u) monotone
    have dec : U=u+(U-u) := (Nat.add_sub_of_le uU).symm
    calc
      _ = p j*(u+D)+p j*(U-u) := by rw [←Nat.mul_add]; exact congrArg (p j * ·) (by omega)
      _ ≤ p (j+1)*u+p (j+1)*(U-u) := Nat.add_le_add increment extra
      _ = _ := by rw [←Nat.mul_add,←dec]
  have point (j : Nat) (hj : j<r) : ∀ i, i≤w → p j*(U+D)^i ≤ p (j+i)*U^i := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have prev := ih (by omega)
      have step := ratio (j+i) (by omega)
      calc
        _ = (p j*(U+D)^i)*(U+D) := by rw [Nat.pow_succ,Nat.mul_assoc]
        _ ≤ (p (j+i)*U^i)*(U+D) := Nat.mul_le_mul_right _ prev
        _ = (p (j+i)*(U+D))*U^i := by ac_rfl
        _ ≤ (p (j+i+1)*U)*U^i := Nat.mul_le_mul_right _ step
        _ = _ := by rw [Nat.pow_succ U]; ac_rfl
  have shifted (v : Nat) (hv : v≤r) :
      lowerMass a b N v*(U+D)^w ≤ lowerMass a b N (v+w)*U^w := by
    induction v with
    | zero => simp [lowerMass]
    | succ v ih =>
      have prev := ih (by omega)
      have atom := point v (by omega) w (Nat.le_refl _)
      rw [low_succ,Nat.add_mul,Nat.succ_add,low_succ _ _ _ (v+w),Nat.add_mul]
      exact Nat.add_le_add prev atom
  have capacity : U+D≤(a+b)*N := by
    have hi := Nat.mul_le_mul_right (r+w) (show b≤a+b by omega)
    apply Nat.le_trans (Nat.add_le_add_right hi _) _
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have groups : 2*H*(U+D)≤w*D := by
    calc
      _ ≤ 2*H*((a+b)*N) := Nat.mul_le_mul_left _ capacity
      _ = (a+b)*(2*H*N) := by ac_rfl
      _ ≤ (a+b)*(w*w) := Nat.mul_le_mul_left _ slope
      _ = _ := by dsimp only [D]; ac_rfl
  have absorb := misses_dyadic (x:=D) (H:=U+D) (l:=w) (b:=H) (by omega) (by omega) groups
  rw [Nat.add_sub_cancel] at absorb
  have upper := Nat.le_trans (shifted r (Nat.le_refl _)) (Nat.mul_le_mul_right _ (weight_le_total a b N _))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos up (n:=w))
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ absorb) upper

end Bootstrap.Bernoulli
