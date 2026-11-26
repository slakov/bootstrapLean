import Bootstrap.RelativeLateError

/-! Arbitrarily strong exponential tail for the size of the component
of new infections at a specified site. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale Backward Witness

def Exceeds {d n : Nat} (A : Site d n→Prop) (x : Site d n) (M : Nat) :=
  ¬∃ xs : List (Site d n), xs.length≤M ∧ ∀ y, Joined A x y → y∈xs

theorem exceeds_weight_radius {d n M G : Nat} (hn : 3≤n) (x : Site d n) (a b r : Nat)
    (hG : M≤G) :
    let A:=seedSet (d:=d) (n:=n)
    let W:=weight a b (sites n d).length
    W (fun s=>Exceeds (A s) x M)≤W (fun s=>Uncovered x (A s) G ((2*r+1)*M) r)+
      W (fun s=>M+1≤(nearCentres x (A s) G ((2*r+1)*M+r)).length) := by
  classical
  apply Nat.le_trans _ (weight_union_le _ _ _ _ _)
  apply weight_mono
  intro s big
  let A:=seedSet s
  let vs:=nearCentres x A G ((2*r+1)*M+r)
  have mem (z) : z∈vs ↔ distance x z≤(2*r+1)*M+r ∧ d-G≤countOn A (neighbours z) := by
    simp [vs,nearCentres,mem_sites]
  by_cases hit : Uncovered x A G ((2*r+1)*M) r
  · exact Or.inl hit
  · apply Or.inr
    apply Nat.le_of_not_gt
    intro small
    apply big
    have cap : vs.length≤M := by change vs.length < M+1 at small; omega
    have cover (z) (hz : Joined A x z) (dist : distance x z≤(2*r+1)*M) : ∃ c∈vs, distance z c≤r := by
      obtain ⟨c,hc,rad⟩:=Classical.byContradiction (fun f=>hit ⟨z,hz,dist,f⟩)
      have tri:=distance_triangle x z c
      exact ⟨c,(mem c).mpr ⟨by omega,hc⟩,rad⟩
    exact ⟨vs,cap,fun y path=>(component_in_centres (a:=r) hn hG x vs cap cover
      (fun z hr degeneracy=>(mem z).mpr ⟨by change distance x z<(2*r+1)*M at hr; omega,degeneracy⟩) y path).2⟩

theorem exceeds_weight {d n M G : Nat} (hn : 3≤n) (x : Site d n) (a b : Nat)
    (hG : M≤G) :
    let A:=seedSet (d:=d) (n:=n)
    let W:=weight a b (sites n d).length
    W (fun s=>Exceeds (A s) x M)≤W (fun s=>Uncovered x (A s) G (3*M) 1)+
      W (fun s=>M+1≤(nearCentres x (A s) G (3*M+1)).length) := exceeds_weight_radius hn x a b 1 hG

theorem many_strong (a b Z : Nat) (ha : 0<a) (p : a<b) :
    ∃ L M, 0<L ∧ 2≤M ∧ ∀ f, L≤f → ∀ R, ∃ D, ∀ d n, D≤d → 3≤n → ∀ x : Site d n,
      let G:=2*(d/(8*f))
      2^(Z*d)*weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G R).length)≤
        (a+b)^(sites n d).length := by
  let P:=4*a*b
  let Q:=(a+b)^2
  have gap : P<Q := by
    obtain ⟨v,ev⟩:=Nat.exists_eq_add_of_le (show a+1≤b by omega)
    dsimp [P,Q]; rw [ev]; grind only
  have hb:=Nat.lt_trans ha p
  obtain ⟨L,hL,boost⟩:=poly_boost P Q (2*b) gap (Nat.mul_pos (by decide) hb)
  let M:=2*L*(Z+1)+2
  refine ⟨L,M,hL,by dsimp only [M]; omega,?_⟩
  intro f hf R
  obtain ⟨D,poly⟩:=boost (2^R*b^(2*M)) R
  refine ⟨D+L,?_⟩
  intro d n hd hn x
  let G:=2*(d/(8*f))
  let B:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G R).length)
  let W:=(a+b)^(sites n d).length
  let u:=d/L
  have gsmall : G≤u := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    have hm:=Nat.mul_div_le d (8*f)
    change 8*f*(d/(8*f))≤d at hm
    calc
      _ = (2*L)*(d/(8*f)) := by dsimp only [G]; ac_rfl
      _ ≤ (8*f)*(d/(8*f)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ d := hm
  have budget:=poly d u (by omega) (Nat.mul_div_le _ _)
  have rate : (2*d+1)^R*(P^d*b^(G+2*M))*2^u ≤ Q^d := by
    apply Nat.le_trans _ budget
    rw [Nat.mul_pow 2 b]
    have ball : (2*d+1)^R≤2^R*(d+1)^R := by rw [←Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have small:=Nat.pow_le_pow_right hb gsmall
    rw [Nat.pow_add b]
    calc
      _ = ((2*d+1)^R*b^G)*(b^(2*M)*P^d*2^u) := by ac_rfl
      _ ≤ ((2^R*(d+1)^R)*b^u)*(b^(2*M)*P^d*2^u) := Nat.mul_le_mul_right _ (Nat.mul_le_mul ball small)
      _ = _ := by ac_rfl
  have raw:=many_centres_exponential hn a b G R (M+1) (by omega) (Nat.le_of_lt p) x
  simp only [Nat.add_sub_cancel] at raw
  have one:=single_relax a b d (G+2*M) ha hb
  have fine:=Nat.le_trans raw (Nat.mul_le_mul_left W (Nat.pow_le_pow_left (Nat.mul_le_mul_left ((2*d+1)^R) one) (M+1)))
  let V:=(2*d+1)^R*(P^d*b^(G+2*M))
  have final : B*(2^u)^(M+1)≤W := by
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (Nat.pow_pos (show 0<Q by dsimp [Q]; exact Nat.pow_pos (by omega)) (n:=d)) (n:=M+1))).mp
    rw [Nat.pow_mul] at fine
    change B*(Q^d)^(M+1)≤W*V^(M+1) at fine
    calc
      _ = (B*(Q^d)^(M+1))*(2^u)^(M+1) := by ac_rfl
      _ ≤ (W*V^(M+1))*(2^u)^(M+1) := Nat.mul_le_mul_right _ fine
      _ = W*(V*2^u)^(M+1) := by rw [Nat.mul_pow V (2^u)]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rate (M+1))
  have u1 : 1≤u := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have tw : d≤2*L*u := by
    have q:=Nat.lt_mul_div_succ d hL
    change d<L*(u+1) at q
    apply Nat.le_trans (Nat.le_of_lt q)
    rw [Nat.mul_assoc 2 L u,show 2*(L*u)=L*(2*u) by ac_rfl]
    exact Nat.mul_le_mul_left _ (by omega)
  have ex : Z*d ≤ u*(M+1) := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ tw)
    dsimp only [M]
    grind only
  apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0<2) ex))
  rwa [Nat.pow_mul,Nat.mul_comm]

/-- Uniformly in the site, for each requested exponential rate there is a
fixed component cap whose failure probability has at most that rate. -/
theorem component_arbitrary_exponential (a b Z : Nat) (ha : 0<a) (p : a<b)
    (n : Nat→Nat) (side : ∀ d, 3≤n d) (gap : StrictHeightGap a b n) :
    ∃ M D, 2≤M ∧ ∀ d, D≤d → ∀ x : Site d (n d),
      2^(Z*d)*weight a b _ (fun s=>Exceeds (seedSet s) x M)≤(a+b)^(sites (n d) d).length := by
  obtain ⟨L,M,hL,hM,many⟩:=many_strong a b (Z+1) ha p
  obtain ⟨u,v,S,hv,gp,height⟩:=gap
  let f₀:=v*(a+b)
  let f:=L*f₀
  have pf : 0<f₀:=Nat.mul_pos hv (by omega)
  have pos : 0<f:=Nat.mul_pos hL pf
  have lf : L≤f := Nat.le_mul_of_pos_right _ pf
  obtain ⟨S₁,few⟩:=many f lf (3*M+1)
  obtain ⟨S₂,uncovered⟩:=uncovered_arbitrary_exponential a b f (3*M) (Z+1) (Nat.lt_trans ha p) pos
  refine ⟨M,S+S₁+S₂+M*(8*f)+1,hM,?_⟩
  intro d hd x
  have df:=gap_gives_deficit gp (height d (by omega))
  have gf : HeightDeficit a b 1 f d (n d) := by
    unfold HeightDeficit at *
    have scaled:=Nat.mul_le_mul_left L df
    rw [Nat.mul_add] at scaled
    have err:=Nat.le_mul_of_pos_left (1*((a+b)*d)) hL
    change L*f₀*_+_≤L*f₀*_
    rw [Nat.mul_assoc L f₀,Nat.mul_assoc L f₀]
    exact Nat.le_trans (Nat.add_le_add_left err _) scaled
  let G:=2*(d/(8*f))
  have hG : M≤G := by
    have mm : M≤d/(8*f):=(Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    dsimp [G]; omega
  let W:=(a+b)^(sites (n d) d).length
  let U:=weight a b _ (fun s=>Uncovered x (seedSet s) G (3*M) 1)
  let C:=weight a b _ (fun s=>M+1≤(nearCentres x (seedSet s) G (3*M+1)).length)
  let B:=weight a b _ (fun s=>Exceeds (seedSet s) x M)
  have err : B≤U+C:=exceeds_weight (side d) x a b hG
  have bb : 2^((Z+1)*d)*C≤W:=few d (n d) (by omega) (side d) x
  have uu : 2^((Z+1)*d)*U≤W:=uncovered d (n d) (by omega) (side d) gf x
  have sc : 2*2^(Z*d)≤2^((Z+1)*d) := by
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change 2^(Z*d)*B≤W
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  calc
    _ = (2*2^(Z*d))*B := by ac_rfl
    _ ≤ 2^((Z+1)*d)*(U+C) := Nat.mul_le_mul sc err
    _ = _ := Nat.mul_add _ _ _
    _ ≤ W+W := Nat.add_le_add uu bb
    _ = _ := (Nat.two_mul _).symm

end Bootstrap.LateInfections
