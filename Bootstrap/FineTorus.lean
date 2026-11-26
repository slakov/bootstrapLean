import Bootstrap.FineScale
import Bootstrap.SurvivorAmplification

/-! On every torus, the weak local estimate pays for the short-path test,
uniformly over the side. At private count zero the model and the original
labelled Bernoulli graph sample have exactly the same law. -/
namespace Bootstrap.FineTorus

open Faces Bernoulli Backward FineScale FineSchedule TorusSurvival SurvivorAmplification

private theorem physical_zero {d n : Nat} (z : Node d n 0) : physical 0 z.2=z :=
  Prod.ext (Fin.ext (by have := z.1.isLt; change 0=z.1.val; omega)) rfl

theorem bare_process {d n : Nat} (s : Node d n 0 → Bool) (t : Nat) (x : Site d n) :
    BaseEstimate.torusProcess s t (physical 0 x) ↔ round torusAdj d (fun y => s (physical 0 y)=true) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    constructor
    · rintro (old|⟨_,f,inj,help⟩)
      · exact Or.inl ((ih _).1 old)
      · refine Or.inr ⟨fun i => (f i).2,fun i j e => inj _ _ (by rw [←physical_zero (f i),←physical_zero (f j)]; exact congrArg (physical 0) e),?_⟩
        intro i
        have hit := (help i).2
        rw [← physical_zero (f i)] at hit
        refine ⟨?_,(ih _).1 hit⟩
        rcases (help i).1.2 with ⟨_,adj⟩ | ⟨bad,_⟩
        · exact adj
        · omega
    · rintro (old|⟨f,inj,help⟩)
      · exact Or.inl ((ih _).2 old)
      · exact Or.inr ⟨⟨rfl,trivial⟩,fun i => physical 0 (f i),fun i j e => inj _ _ (congrArg Prod.snd e),
          fun i => ⟨⟨rfl,Or.inl ⟨rfl,(help i).1⟩⟩,(ih _).2 (help i).2⟩⟩

theorem bare_weight {d n : Nat} (a b t : Nat) (x : Site d n) :
    modelWeight a b (fun s : Node d n 0 → Bool => ¬BaseEstimate.torusProcess s t (physical 0 x)) =
      survivorWeight a b t x := by
  let E (p : Site d n → Bool) := ¬round torusAdj d (fun y => p y=true) t x
  have eq : (fun s : Node d n 0 → Bool => ¬BaseEstimate.torusProcess s t (physical 0 x)) =
      fun s => E (fun y => s (physical 0 y)) := by
    funext s; exact propext (not_congr (bare_process s t x))
  rw [eq,FaceTwoRounds.physical_projection]
  simp only [inputCount,Nat.zero_add,Nat.one_mul,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  apply weight_congr
  intro s
  have law : (fun y : Site d n => s (siteIndex y)=true) = seedsOn (sites n d) s := by
    funext y; exact propext (seedsOn_iff_siteIndex y s).symm
  change (¬ round torusAdj d (fun y => s (siteIndex y)=true) t x) ↔ _
  rw [law]

theorem log_compare {s : Nat} (hs : 0<s) : s.log2 ≤ 2*L s+1 := by
  let j := s.log2
  have h := LogScale.harmonic_mono (Nat.log2_self_le (Nat.ne_of_gt hs))
  have lo := (LogScale.two_bounds j).1
  have rounded := (LogScale.floor_range s).2
  change LogScale.harmonic (2^j)≤LogScale.harmonic s at h
  change LogScale.harmonic s < (L s : Rat)+1 at rounded
  have rat : (j : Rat) ≤ 2*(L s:Rat)+1 := by grind
  exact_mod_cast rat

/-- At the canonical time t, the weak exponent exceeds the path-counting
cost 56t log₂(2d+1), uniformly from some absolute dimension onward. -/
theorem path_budget : ∃ S, ∀ d, S≤d →
    (2*d+1)^(56*(stages (L d)+1)) ≤ 2^errorExponent d := by
  obtain ⟨S,large⟩ := LogScale.diverges 65536
  refine ⟨max S 1,?_⟩
  intro d hd
  let l := L d
  let j := d.log2
  have hl : 65536≤l := large d (by omega)
  have jbound := log_compare (s:=d) (by omega)
  change j≤2*l+1 at jbound
  have lt2 : d<2^(j+1) := Nat.lt_log2_self
  have b : 2*d+1≤2^(j+3) := by rw [show j+3=(j+1)+2 by omega,Nat.pow_add]; omega
  have st := (schedule_time l (cap l) (Nat.le_refl _)).2
  have := Nat.log2_le_self l
  have := Nat.log2_le_self (l.log2+1)
  have t : stages l+1≤2*l := by omega
  have ht : (j+3)*(56*(stages l+1))≤errorExponent d := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr
    have both := Nat.mul_le_mul (show j+3≤4*l by omega) (Nat.mul_le_mul_left 56 t)
    calc
      _ ≤ (4*l*(56*(2*l)))*128 := Nat.mul_le_mul_right _ both
      _ = 57344*(l*l) := by grind
      _ ≤ l*(l*l) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by change l*(l*l)=l^3; rw [Nat.pow_succ,Nat.pow_two]; ac_rfl
  apply Nat.le_trans (Nat.pow_le_pow_left b _)
  rw [←Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) ht

/-- The short-path bound with enough entropy budget to obtain 4^-d. -/
theorem rare_fills {a b d n t : Nat} (hd : 0<d) (hn : 3≤n) (ht : 0<t) (ab : 0<a+b)
    (site : ∀ x : Site d n, survivorWeight a b t x*(2*d+1)^(56*t) ≤ (a+b)^(n^d)) :
    weight a b (sites n d).length (fun s => ¬fillEvent torusAdj s)*4^d ≤ (a+b)^(n^d) := by
  let W := weight a b (sites n d).length (fun s => ¬fillEvent torusAdj s)
  let Y := (a+b)^(n^d)
  let B := 2*d+1
  let M := B^(56*t)
  let R := diameterBound d n
  let e := 8*t
  have bp : 0<B := by dsimp [B]; omega
  have path : W^e*M^R ≤ (n^d*Y)^e := by
    have bound := torus_path_bound a b d n t 1 M hn ht ab (Nat.pow_pos bp) (by
      rw [Nat.mul_one,←Nat.pow_mul]
      exact Nat.pow_le_pow_right bp (by omega : 2*t*4≤56*t)) (fun x => by simpa [sites_length] using site x)
    simpa only [Nat.one_pow,Nat.mul_one] using bound
  have dr : d≤2*R := by have hh := Nat.le_max_left ((d+1)/2) (n/2); dsimp [R,diameterBound]; omega
  have cost : n^d*4^d ≤ B^(7*R) := by
    have c₂ : 2^d≤B^(2*R) := Nat.le_trans (Nat.pow_le_pow_left (by dsimp [B]; omega) _) (Nat.pow_le_pow_right bp dr)
    calc
      _ = (n^d*2^d)*2^d := by rw [show 4=2*2 by decide,Nat.mul_pow,Nat.mul_assoc]
      _ ≤ B^(5*R)*B^(2*R) := Nat.mul_le_mul (volume_cost d n hd hn) c₂
      _ = _ := by rw [←Nat.pow_add]; congr 1 <;> omega
  have he : (n^d*4^d)^e≤M^R := by
    apply Nat.le_trans (Nat.pow_le_pow_left cost e)
    dsimp only [M,e]
    rw [←Nat.pow_mul,←Nat.pow_mul]; exact Nat.le_of_eq (by congr 1; grind)
  have res := Nat.le_trans (Nat.mul_le_mul_left (W^e) he) path
  apply (Nat.pow_le_pow_iff_left (by dsimp [e]; omega : e≠0)).mp
  apply Nat.le_of_mul_le_mul_right (c:=(n^d)^e) _ (Nat.pow_pos (Nat.pow_pos (by omega)))
  calc
    _ = W^e*((n^d*4^d)^e) := by simp only [Nat.mul_pow,W]; ac_rfl
    _ ≤ (n^d*Y)^e := res
    _ = _ := by simp only [Nat.mul_pow,Y]; ac_rfl

/-- The subcritical-height branch of Proposition 4.5 on tori of all side
lengths, conditional only on the sharp one-child binomial gain estimate. -/
theorem all_sides (K : Nat) (hK : 0<K) : ∃ D, ∀ d n a b r, D≤d → 3≤n → 0<a → 0<b →
    a+b≤K*a → d≤r → ((a+b)*r-a*(2*d))^2≤a*b*(2*d)*L d →
    FineLocalOutcome.GainCondition a b d 0 r (A d) (L d) →
    weight a b (sites n d).length (fun s => ¬fillEvent (torusAdj (d:=d) (n:=n)) s)*4^d ≤ (a+b)^(n^d) := by
  obtain ⟨E,loc⟩ := weak_local K hK
  obtain ⟨J,cost⟩ := path_budget
  refine ⟨max 1 (max E J),?_⟩
  intro d n a b r large hn ha hb density kr hypo gains
  have room : d≤K*d := Nat.le_mul_of_pos_left _ hK
  obtain ⟨_,_,localBound,_⟩ := loc d d 0 a b r (by omega) rfl room ha hb density kr (by simpa using hypo) gains
  apply rare_fills (t:=stages (L d)+1) (by omega) hn (by omega) (by omega)
  intro x
  have hs := localBound n hn x
  rw [bare_weight] at hs
  simp only [inputCount,Nat.zero_add,Nat.one_mul] at hs
  exact Nat.le_trans (Nat.mul_le_mul_left _ (cost d (by omega))) hs

end Bootstrap.FineTorus
