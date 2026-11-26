import Bootstrap.UniformMarks
import Bootstrap.RelativeLateError

/-! Denominator-independent concentration constants on compact subintervals
of `(0,1/2)`. -/
namespace Bootstrap.LateInfections
open Bernoulli Multiscale

/-- A compact range bounded away from both 0 and 1/2 by fixed reciprocal
tolerances. All three inequalities are invariant under scaling `a,b`. -/
structure CompactLaw (H a b : Nat) : Prop where
  pos : 0<a
  subcritical : a<b
  low : a+b≤H*a
  high : a+b≤H*(b-a)

theorem relaxed_mass {H a b : Nat} (law : CompactLaw H a b) (d u : Nat) :
    2^(2*d)*(a^(d-u)*b^(2*d-(d-u)))≤(4*a*b)^d*H^u := by
  let r:=d-u
  let v:=d-r
  have le : r≤d:=Nat.sub_le _ _
  have e : 2*d-(d-u)=d+v := by dsimp [v,r]; omega
  have cap:=law.low
  have h : b≤H*a := by omega
  have pos : 0<H := by
    by_cases zero : H=0
    · rw [zero,Nat.zero_mul] at cap; have:=law.pos; omega
    · omega
  have g:=Nat.pow_le_pow_left h v
  change 2^(2*d)*(a^r*b^(2*d-(d-u)))≤_
  rw [e,Nat.pow_add,Nat.pow_mul,Nat.mul_pow,Nat.mul_pow]
  calc
    _ ≤ 4^d*(a^r*(b^d*(H*a)^v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g))
    _ = (4^d*a^d*b^d)*H^v := by
      rw [Nat.mul_pow,show a^d=a^r*a^v by rw [←Nat.pow_add, Nat.add_sub_of_le le]]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by dsimp [v,r]; omega))

private theorem compact_rate {H a b : Nat} (law : CompactLaw H a b) :
    (4*a*b)*H^2 ≤ (a+b)^2*(H^2-1) := by
  let s:=a+b
  let c:=b-a
  have eh : 0<H := by
    by_cases z : H=0
    · have lim:=law.low; simp [z] at lim; have:=law.pos; omega
    · omega
  have adj : H^2-1+1=H^2 := Nat.sub_add_cancel (Nat.pow_pos eh)
  have e := Nat.pow_le_pow_left law.high 2
  have hb : a+c=b := Nat.add_sub_of_le (Nat.le_of_lt law.subcritical)
  have id : 4*a*b+c^2=s^2 := by dsimp only [s]; rw [←hb]; grind only
  rw [Nat.mul_pow] at e
  change s^2≤H^2*c^2 at e
  change 4*a*b*H^2≤s^2*(H^2-1)
  have h := congrArg (H^2*·) id
  have z := congrArg (s^2*·) adj
  dsimp only at h z
  rw [Nat.mul_add] at h z
  rw [Nat.mul_comm (H^2) (4*a*b),Nat.mul_comm (H^2) (s^2)] at h
  rw [Nat.mul_one] at z
  omega

/-- Uniform absorption of a fixed polynomial and a slowly growing threshold
shift into the large-deviation rate, independent of the denominator of the
seed density. -/
theorem compact_boost (H z : Nat) (posH : 0<H) (posZ : 0<z) :
    ∃ L, 0<L ∧ ∀ K l, ∃ D, ∀ d u, D≤d → L*u≤d → ∀ a b, CompactLaw H a b →
      K*(d+1)^l*z^u*(4*a*b)^d≤((a+b)^2)^d := by
  have positive : 0<H^2:=Nat.pow_pos posH
  obtain ⟨L,hL,boost⟩:=poly_boost (H^2-1) (H^2) z (by omega) posZ
  refine ⟨L,hL,?_⟩
  intro K l
  obtain ⟨D,go⟩:=boost K l
  refine ⟨D,?_⟩
  intro d u hd hu a b law
  have rq:=Nat.pow_le_pow_left (compact_rate law) d
  rw [Nat.mul_pow (4*a*b) (H^2),Nat.mul_pow ((a+b)^2) (H^2-1)] at rq
  have bnd:=go d u hd hu
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos positive (n:=d))).mp
  calc
    _ = (K*(d+1)^l*z^u)*((4*a*b)^d*(H^2)^d) := by ac_rfl
    _ ≤ (K*(d+1)^l*z^u)*(((a+b)^2)^d*(H^2-1)^d) := Nat.mul_le_mul_left _ rq
    _ = ((a+b)^2)^d*(K*(d+1)^l*z^u*(H^2-1)^d) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ bnd

/-- The rate `4pq` is uniformly bounded below on this compact range. -/
theorem compact_floor {H a b : Nat} (law : CompactLaw H a b) :
    (a+b)^2≤H^2*(4*a*b) := by
  have slim:=Nat.pow_le_pow_left law.low 2
  rw [Nat.mul_pow] at slim
  apply Nat.le_trans slim (Nat.mul_le_mul_left _ ?_)
  have hat:=Nat.mul_le_mul_left a (Nat.le_of_lt law.subcritical)
  rw [Nat.pow_two]
  exact Nat.le_trans hat (by grind only)

theorem compact_three (H : Nat) (hH : 0<H) :
    ∃ L, 0<L ∧ ∀ f, L≤f → ∀ R K l, ∃ D, ∀ a b, CompactLaw H a b → ∀ d n, D≤d → 3≤n → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      let P:=4*a*b
      let Q:=(a+b)^2
      let W:=(a+b)^(sites n d).length
      let B:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G R).length)
      K*(d+1)^l * B * Q^(2*d) ≤ W*P^(2*d) := by
  obtain ⟨L,hL,poly⟩:=compact_boost H H hH hH
  refine ⟨L,hL,?_⟩
  intro f hf R K l
  let R3:=3*R
  obtain ⟨D,boost⟩:=poly (K*2^R3*H^12) (l+R3)
  refine ⟨D,?_⟩
  intro a b law d n hd hn x
  let P:=4*a*b
  let Q:=(a+b)^2
  have ha:=law.pos
  have p:=law.subcritical
  let G:=2*(d/(8*f))
  let W:=(a+b)^(sites n d).length
  let m:=d/(8*f)
  let B:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G R).length)
  have raw:=many_centres_exponential hn a b G R 3 (by omega) (Nat.le_of_lt p) x
  have one:=relaxed_mass law d (G+4)
  change B*((a+b)^(2*d))^3 ≤ W*((2*d+1)^R*(2^(2*d)*(a^(d-(G+4))*b^(2*d-(d-(G+4))))))^3 at raw
  have trim := Nat.le_trans raw (Nat.mul_le_mul_left W (Nat.pow_le_pow_left (Nat.mul_le_mul_left ((2*d+1)^R) one) 3))
  have reduce : B*(Q^(2*d)*Q^d) ≤ W*P^(2*d)*((2*d+1)^R3*(H^12*H^(3*G))*P^d) := by
    calc
      _ = B*((a+b)^(2*d))^3 := by
        dsimp only [Q]
        rw [←Nat.pow_add,←Nat.pow_mul,←Nat.pow_mul]
        congr 2 <;> omega
      _ ≤ _ := trim
      _ = _ := by
        dsimp only [P,R3]
        rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
          show (G+4)*3=12+3*G by omega,Nat.pow_add H,show d*3=2*d+d by omega,
          Nat.pow_add (4*a*b),Nat.mul_comm R 3]
        ac_rfl
  have val : L*(3*G)≤d := by
    have v:=Nat.mul_div_le d (8*f)
    change 8*f*m≤d at v
    have h : 6*L≤8*f := by omega
    calc
      _ = (6*L)*m := by dsimp [G,m]; grind only
      _ ≤ (8*f)*m := Nat.mul_le_mul_right _ h
      _ ≤ d := v
  have budget:=boost d (3*G) hd val a b law
  have ball : (2*d+1)^R3≤2^R3*(d+1)^R3 := by
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have scale : (K*(d+1)^l)*((2*d+1)^R3*(H^12*H^(3*G))*P^d) ≤ Q^d := by
    apply Nat.le_trans _ budget
    rw [Nat.pow_add]
    calc
      _ = ((2*d+1)^R3)*(K*(d+1)^l*H^12*H^(3*G)*P^d) := by ac_rfl
      _ ≤ (2^R3*(d+1)^R3)*(K*(d+1)^l*H^12*H^(3*G)*P^d) := Nat.mul_le_mul_right _ ball
      _ = _ := by dsimp only [P]; ac_rfl
  change K*(d+1)^l*B*Q^(2*d)≤W*P^(2*d)
  have qpos : 0<Q^d:=Nat.pow_pos (Nat.pow_pos (show 0<a+b by omega))
  apply (Nat.mul_le_mul_right_iff qpos).mp
  calc
    _ = K*(d+1)^l*(B*(Q^(2*d)*Q^d)) := by ac_rfl
    _ ≤ K*(d+1)^l*(W*P^(2*d)*((2*d+1)^R3*(H^12*H^(3*G))*P^d)) := Nat.mul_le_mul_left _ reduce
    _ = (W*P^(2*d))*((K*(d+1)^l)*((2*d+1)^R3*(H^12*H^(3*G))*P^d)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ scale

private theorem compact_uncovered (A B H f R K l : Nat) (ab : A≤B) (hb : 0<B) (hf : 0<f) :
    ∃ D, ∀ d n, D≤d → 3≤n → HeightDeficit A B 1 f d n →
    ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G R 1)
      K*(d+1)^l*U*((a+b)^2)^(2*d) ≤ (a+b)^(sites n d).length*(4*a*b)^(2*d) := by
  let B₀:=H^2
  obtain ⟨D,bound⟩:=uncovered_uniform A B f R (1+2*B₀) ab hb hf
  obtain ⟨S,poly⟩:=eventual_poly_le_two_pow K l
  refine ⟨max S D,?_⟩
  intro d n hd hn gap a b law order x
  let P:=4*a*b
  let Q:=(a+b)^2
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) (2*(d/(8*f))) R 1)
  have ha:=law.pos
  have rare:=bound d n (by omega) hn gap a b order (by omega) x
  have first : K*(d+1)^l*B₀^(2*d)≤2^((1+2*B₀)*d) := by
    apply Nat.le_trans (Nat.mul_le_mul (poly d (by omega))
      (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=B₀))) (2*d)))
    rw [←Nat.pow_mul,←Nat.pow_add,show d+B₀*(2*d)=(1+2*B₀)*d by grind only]
    exact Nat.le_refl _
  have h:=Nat.pow_le_pow_left (compact_floor law) (2*d)
  rw [Nat.mul_pow (H^2)] at h
  change K*(d+1)^l*U*Q^(2*d)≤_*P^(2*d)
  calc
    _ ≤ K*(d+1)^l*U*(B₀^(2*d)*P^(2*d)) := Nat.mul_le_mul_left _ h
    _ = ((K*(d+1)^l*B₀^(2*d))*U)*P^(2*d) := by ac_rfl
    _ ≤ (2^((1+2*B₀)*d)*U)*P^(2*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ first)
    _ ≤ _ := Nat.mul_le_mul_right _ rare

theorem compact_large_component (A B H : Nat) (hA : A≤B) (hB : 0<B) (hH : 0<H) (n : Nat→Nat)
    (side : ∀ d, 3≤n d) (gap : StrictHeightGap A B n) (K l : Nat) :
    ∃ D, ∀ a b, CompactLaw H a b → (A+B)*a≤(a+b)*A → ∀ d, D≤d → ∀ x : Site d (n d),
      let B:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
      K*(d+1)^l * B * ((a+b)^2)^(2*d) ≤ (a+b)^(sites (n d) d).length*(4*a*b)^(2*d) := by
  obtain ⟨L,hL,many⟩:=compact_three H hH
  obtain ⟨u,v,S,hv,gap,height⟩:=gap
  let f₀:=v*(A+B)
  let f:=L*f₀
  have pos₀ : 0<f₀:=Nat.mul_pos hv (by omega)
  have pos : 0<f:=Nat.mul_pos hL pos₀
  have fL : L≤f := Nat.le_mul_of_pos_right _ pos₀
  obtain ⟨S₁,few⟩:=many f fL 7 (2*K) l
  obtain ⟨S₂,uncovered⟩:=compact_uncovered A B H f 6 (2*K) l hA hB pos
  refine ⟨S+S₁+S₂+8*f,?_⟩
  intro a b law order d hd x
  have df:=gap_gives_deficit gap (height d (by omega))
  have gf : HeightDeficit A B 1 f d (n d) := by
    unfold HeightDeficit at *
    have scaled:=Nat.mul_le_mul_left L df
    rw [Nat.mul_add] at scaled
    have err:=Nat.le_mul_of_pos_left (1*((A+B)*d)) hL
    change L*f₀*_+_≤L*f₀*_
    rw [Nat.mul_assoc L f₀,Nat.mul_assoc L f₀]
    exact Nat.le_trans (Nat.add_le_add_left err _) scaled
  have hi:=few a b law d (n d) (by omega) (side d) x
  have lo:=uncovered d (n d) (by omega) (side d) gf a b law order x
  let G:=2*(d/(8*f))
  have hG : 2≤G := by
    have one : 1≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let Q:=((a+b)^2)^(2*d)
  let target:=(a+b)^(sites (n d) d).length*(4*a*b)^(2*d)
  let E:=weight a b _ (fun s=>LargeComponent (seedSet s) x)
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G 6 1)
  let M:=weight a b _ (fun s=>3≤(nearCentres x (seedSet s) G 7).length)
  have h : E≤U+M:=local_error_weight (side d) x a b 1 G hG
  change (2*K)*(d+1)^l*U*Q≤target at lo
  change (2*K)*(d+1)^l*M*Q≤target at hi
  change K*(d+1)^l*E*Q≤target
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = ((2*K)*(d+1)^l*E)*Q := by ac_rfl
    _ ≤ ((2*K)*(d+1)^l*(U+M))*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = ((2*K)*(d+1)^l*U*Q)+((2*K)*(d+1)^l*M*Q) := by rw [Nat.mul_add,Nat.add_mul]
    _ ≤ target+target := Nat.add_le_add lo hi
    _ = _ := (Nat.two_mul _).symm

end Bootstrap.LateInfections
