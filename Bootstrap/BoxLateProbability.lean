import Bootstrap.BoxLateGeometry
import Bootstrap.ComponentRarity

/-! Exact disjoint-seed estimate for the boundary pairs in Proposition 2.5. -/
namespace Bootstrap.LateInfections

open Bernoulli Multiscale Witness Backward LocalIndependence

def boxTest {d n : Nat} (x : Site d n) (r : Nat) (s : Inputs d n) :=
  r≤countOn (seedSet s) (boxList x)

theorem box_test_depends {d n : Nat} (x : Site d n) (r : Nat) :
    DependsOn (boxTest x r) (fun j : Fin (sites n d).length=>boxAdj x (sites n d)[j]) := by
  intro s t eq
  apply iff_of_eq
  apply congrArg (fun c=>r≤c)
  apply countOn_congr
  intro y hy
  have e:=eq (siteIndex y) (by simpa only [siteIndex_spec] using mem_gridNeighbours.mp hy)
  simp only [seedSet,seedsOn_iff_siteIndex,e]

theorem box_test_marginal {d n : Nat} (a b r : Nat) (x : Site d n) :
    weight a b _ (boxTest x r)=binomialTailWeight a b (boxList x).length r*
      (a+b)^((sites n d).length-(boxList x).length) := by
  let N:=boxList x
  let f (i : Fin N.length):=siteIndex N[i]
  let E (s : Bits N.length):=r≤ones N.length s
  calc
    _ = weight a b _ (fun s=>E (fun i=>s (f i))) := by
      apply weight_congr
      intro s
      have h:=ones_on_list (fun y=>s (siteIndex y)) N
      rw [countOn_congr (J:=seedSet s) N (fun y _=>(seedsOn_iff_siteIndex y s).symm)] at h
      exact (congrArg (fun c=>r≤c) h.symm).to_iff
    _ = _ := weight_projection _ _ _ _ _ (sample_indices_injective N (boxList_nodup x)) E

theorem box_sample_size {d n : Nat} (x : Site d n) : (boxList x).length+1≤(sites n d).length := by
  have nd : (x::boxList x).Nodup := List.nodup_cons.mpr ⟨fun h=>boxAdj_irrefl x (mem_gridNeighbours.mp h),boxList_nodup x⟩
  have q:=Concentration.transfer_count x (P:=fun _=>True) (Q:=fun _=>True)
    (ys:=sites n d) nd (fun z _ _=>⟨mem_sites z,trivial⟩)
  simpa only [Concentration.count_true,List.length_cons] using q

private theorem shifted_box_site {d n M : Nat} (hn : 2≤n) (a b : Nat) (ha : 0<a) (hb : 0<b)
    (x : Site d n) :
    weight a b _ (boxTest x (d-M))≤(a+b)*(a+b*d)^M*firstRoundWeight boxAdj d x a b := by
  let k:=(boxList x).length
  let W:=(sites n d).length
  have h:=box_shifted_tail a b k d M (box_degree_lower hn x)
  have card : k+1≤W:=box_sample_size x
  have fac : (a+b)^(W-k)=(a+b)*(a+b)^(W-(k+1)) := by
    rw [show W-k=(W-(k+1))+1 by omega,Nat.pow_succ,Nat.mul_comm]
  rw [box_test_marginal,box_firstRoundWeight,←sites_length n d]
  change binomialTailWeight a b k (d-M)*(a+b)^(W-k)≤(a+b)*(a+b*d)^M*(b*binomialTailWeight a b k d*(a+b)^(W-(k+1)))
  rw [fac]
  have first:=Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)) h
  have second:=Nat.le_mul_of_pos_left (binomialTailWeight a b k d) hb
  calc
    _ ≤ ((a+b*d)^M*binomialTailWeight a b k d)*((a+b)*(a+b)^(W-(k+1))) := Nat.mul_le_mul_right _ first
    _ ≤ ((a+b*d)^M*(b*binomialTailWeight a b k d))*((a+b)*(a+b)^(W-(k+1))) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ second)
    _ = _ := by ac_rfl

private theorem box_test_exponential {d n M : Nat} (hn : 3≤n) (a b : Nat) (ha : 0<a) (p : a≤b)
    (y : Site d n) :
    weight a b _ (boxTest y (d-M))*((a+b)^2)^d ≤
      (a+b)^(sites n d).length*((4*a*b)^d*b^M) := by
  let W:=(sites n d).length
  have incl (s : Inputs d n) : countOn (seedSet s) (boxList y)≤countOn (seedSet s) (neighbours y) :=
    Concentration.transfer_count y (boxList_nodup y)
      (fun z h hz=>⟨(mem_neighbours hn y z).mpr (Or.inl (mem_gridNeighbours.mp h)),hz⟩)
  have h:=weight_mono (a:=a) (b:=b) (E:=boxTest y (d-M))
    (F:=fun s=>d-M≤countOn (seedSet s) (neighbours y))
    (fun s ht=>Nat.le_trans ht (incl s))
  rw [show (fun s=>d-M≤countOn (seedSet s) (neighbours y))=(fun s=>d-M≤countOn (seedsOn (sites n d) s) (neighbours y)) from rfl,
    full_marginal hn] at h
  have t:=Nat.le_trans (binomial_tail_le a b (2*d) (d-M) p) (single_relax a b d M ha (Nat.lt_of_lt_of_le ha p))
  have card : 2*d≤W := by
    have all:=Concentration.transfer_count y (P:=fun _=>True) (Q:=fun _=>True)
      (ys:=sites n d) (neighbours_nodup hn y) (fun z _ _=>⟨mem_sites z,trivial⟩)
    simpa only [Concentration.count_true,neighbours_length] using all
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  change (binomialTailWeight a b (2*d) (d-M)*(a+b)^(W-2*d))*((a+b)^2)^d≤_
  rw [Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_add,Nat.sub_add_cancel card,Nat.mul_comm (binomialTailWeight ..)]
  exact Nat.mul_le_mul_left _ t

/-- A specified adjacent box pair has independent seed neighbourhoods. The
first test costs a polynomial multiple of the actual site's first-round
probability and the second costs an additional exponential factor. -/
theorem box_pair_exponential {d n M : Nat} (hn : 3≤n) (a b : Nat) (ha : 0<a) (p : a≤b)
    {x y : Site d n} (edge : boxAdj x y) :
    weight a b _ (fun s=>boxTest x (d-M) s ∧ boxTest y (d-M) s)*((a+b)^2)^d ≤
      ((a+b)*(a+b*d)^M*firstRoundWeight boxAdj d x a b)*((4*a*b)^d*b^M) := by
  let W:=(a+b)^(sites n d).length
  let X:=weight a b _ (boxTest x (d-M))
  let Y:=weight a b _ (boxTest y (d-M))
  let I:=weight a b _ (fun s=>boxTest x (d-M) s ∧ boxTest y (d-M) s)
  have dep : I*W=X*Y := disjoint_factor (box_test_depends x _) (box_test_depends y _)
    (fun _ hx hy=>box_neighbours_disjoint edge hx hy)
  have first:=shifted_box_site (by omega) a b ha (Nat.lt_of_lt_of_le ha p) x (M:=M)
  have second:=box_test_exponential (M:=M) hn a b ha p y
  have wp : 0<W := Nat.pow_pos (by omega)
  apply (Nat.mul_le_mul_right_iff wp).mp
  change (I*((a+b)^2)^d)*W≤_
  calc
    _ = (I*W)*((a+b)^2)^d := by ac_rfl
    _ = X*(Y*((a+b)^2)^d) := by rw [dep,Nat.mul_assoc]
    _ ≤ ((a+b)*(a+b*d)^M*firstRoundWeight boxAdj d x a b)*(W*((4*a*b)^d*b^M)) := Nat.mul_le_mul first second
    _ = _ := by ac_rfl

private theorem prefix_seeds (a b r m : Nat) :
    a^r*(a+b)^m ≤ binomialTailWeight a b (r+m) r := by
  induction r with
  | zero =>
    rw [Nat.zero_add,Nat.pow_zero,Nat.one_mul,←weight_univ]
    exact weight_mono (fun _ _=>Nat.zero_le _)
  | succ r ih =>
    rw [Nat.succ_add,Nat.pow_succ,Nat.mul_comm (a^r),Nat.mul_assoc]
    have ht:=Nat.mul_le_mul_left a ih
    apply Nat.le_trans ht
    unfold binomialTailWeight
    rw [weight]
    have ee : (fun s=>r+1≤ones ((r+m)+1) (prepend true s))=(fun s=>r≤ones (r+m) s) := by
      funext s
      apply propext
      change r+1≤1+ones (r+m) s ↔ r≤ones (r+m) s
      omega
    rw [ee]
    exact Nat.le_add_left _ _

/-- At every box site the first-round probability is at least
`(1-p)*p^d`, including corners. -/
theorem box_first_round_floor {d n : Nat} (hn : 2≤n) (a b : Nat) (x : Site d n) :
    b*a^d*(a+b)^(sites n d).length≤(a+b)^(d+1)*firstRoundWeight boxAdj d x a b := by
  let N:=(boxList x).length
  let W:=(sites n d).length
  have deg : d≤N:=box_degree_lower hn x
  have card : N+1≤W:=box_sample_size x
  have seeds:=prefix_seeds a b d (N-d)
  rw [Nat.add_sub_of_le deg] at seeds
  rw [box_firstRoundWeight,←sites_length n d]
  change b*a^d*(a+b)^W≤(a+b)^(d+1)*(b*binomialTailWeight a b N d*(a+b)^(W-(N+1)))
  calc
    _ = ((a+b)^(d+1)*b)*(a^d*(a+b)^(N-d))*(a+b)^(W-(N+1)) := by
      have exp : (d+1)+(N-d)+(W-(N+1))=W := by omega
      rw [←exp, Nat.pow_add (a+b) (d+1+(N-d)),Nat.pow_add (a+b) (d+1)]
      rw [exp]
      ac_rfl
    _ ≤ ((a+b)^(d+1)*b)*binomialTailWeight a b N d*(a+b)^(W-(N+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ seeds)
    _ = _ := by ac_rfl

end Bootstrap.LateInfections
