import WUP.FermionicPool.Table3DedicatedBase
import WUP.FermionicPool.Table3BellDispatch

/-! Dedicated row 2. The adaptive screen and grouping use the bit controllers.
The numerical Bell outputs are stored as offset sums with a fixed denominator.
Stage two retains its empirical signs, including on the abort path. -/
noncomputable section
namespace WUP.FermionicPool.Dedicated
open WUP.Foundations Table3Schedule BellRouting

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def pairsSelPost (n D N : ℕ) :=
  row2FixedPost n D N + (2*(2*n)^3+1) * bellFilterSteps n D N

theorem pairsSelPost_mono {n D N n' D' N' : ℕ} (hn : n ≤ n') (hd : D ≤ D') (hN : N ≤ N') :
    pairsSelPost n D N ≤ pairsSelPost n' D' N' := by
  refine Nat.add_le_add (row2FixedPost_mono hn hd hN) ?_
  unfold bellFilterSteps
  dsimp only
  gcongr

variable {n k m N : ℕ}

private def bellMeans (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) : BitComp (Finset (Fin (2*n)) → ℝ) :=
  (BitComp.mapFin k fun j => accum fun t => code (2*m+2) H i L j (out t)).map fun sums x =>
    if h : x ∈ poolDomain n i then
      (m : ℝ)⁻¹ * ((wordToNat (sums (r ⟨x,h⟩)) : ℝ) - m)
    else 0

private lemma bellMeans_steps (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) (hk : k ≤ 2*(2*n)^3) (hm : m ≤ N) :
    (bellMeans H i L r out).steps ≤ (2*(2*n)^3+1) * bellFilterSteps n (Fintype.card H.ι) N := by
  rw [bellMeans,BitComp.map_steps]
  refine (BitComp.mapFin_steps_le _ _ _ (fun j =>
    accum_steps _ _ (fun t => code_steps (2*m+2) H i L j (out t)))).trans
      (Nat.mul_le_mul (by omega) (le_trans ?_ (bellFilterSteps_mono hm)))
  exact Nat.le_add_right _ _

private lemma bellMeans_val (H : FermionicObjective n) (i : Fin (2*n))
    (L : Fin k → Finset (Fin (2*n))) (r : ↥(poolDomain n i) → Fin k)
    (out : Fin m → Outcome H k) :
    (bellMeans H i L r out).val = fun x => if h : x ∈ poolDomain n i then
      (m : ℝ)⁻¹ * ∑ t, shiftedBellSample H i L (r ⟨x,h⟩) (out t) else 0 := by
  funext x
  simp only [bellMeans, BitComp.map_val, BitComp.mapFin_val]
  split_ifs with h
  · let j := r ⟨x,h⟩
    let w := 2*m+2
    let f := fun t => code w H i L j (out t)
    have hpow : 2*m+2 < 2^w := Nat.lt_two_pow_self
    have hv (t) : (wordToNat (f t).val : ℝ) = 1 + shiftedBellSample H i L j (out t) :=
      code_val (by omega) H i L j (out t)
    have hsum : ∑ t, wordToNat (f t).val ≤ 2*m := by
      calc _ ≤ ∑ _ : Fin m, 2 := by
             refine Finset.sum_le_sum fun t _ => ?_
             have hh : (wordToNat (f t).val : ℝ) ≤ 2 := by
               linarith [hv t, (shiftedBellSample_bounds H i L j (out t)).2]
             exact_mod_cast hh
           _ = _ := by simp [Nat.mul_comm]
    change (m:ℝ)⁻¹ * ((wordToNat (accum f).val : ℝ) - m) = _
    rw [accum_val f (by omega), Nat.cast_sum]
    simp only [hv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, add_sub_cancel_left, j]
  · rfl

private lemma bindMapIdeal {H : FermionicObjective n} {X Y Z : Type}
    (S : Table3Schedule H X 2) (f : X → Y) (p : ℕ) (K : Y → Table3Schedule H Z 2) :
    (schedBind (schedMap f p S) K).toIdeal =
      (schedBind S (fun x => K (f x))).toIdeal := by
  rw [← scoreBind_map f S K, schedBind_toIdeal, schedBind_toIdeal,
    schedMap_toIdeal, schedMap_toIdeal]

private abbrev Result (n N : ℕ) :=
  (Finset (Fin (2*n)) → ℝ) × (Finset (Fin (2*n)) → EmpiricalScore (2*N))

private theorem acquire (hn : 1 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (hi : 0 < H.commonWeight i) (L : Fin k → Finset (Fin (2*n)))
    (r : ↥(poolDomain n i) → Fin k) (η : ℝ) (sc s T m N p : ℕ) (hp : 1 ≤ p)
    (hm : 0 < m) (hk : k ≤ 2*(2*n)^3) (hs : s ≤ N) (hN : 2*m + (sc*s+T) = N) :
    let raw := schedSeqBellSteps H i hi L m
    let mean := fun (out : Fin m → Outcome H k) x => if h : x ∈ poolDomain n i then
      (m : ℝ)⁻¹ * ∑ t, shiftedBellSample H i L (r ⟨x,h⟩) (out t) else 0
    let K := fun (est : Finset (Fin (2*n)) → ℝ) =>
      let A := (singletonsAt n i).filter (fun x => η^2/2 < est x)
      let E := (triplesAt n i).filter (fun x => η^2/2 < est (insert i x))
      let pick := pickHeavyExplicit hn (triplesAt n i) E
      if A.card ≤ sc ∧ ∀ e ∈ E, s ≤ (Finset.univ.filter
          (fun t : Fin T => e ∈ halvingGroup pick t.val)).card then
        schedMap (fun a => (est,a)) (8*(2*n)^3)
          (explicitStage2Sched hn H i hi A E (Finset.filter_subset _ _) s T)
      else .halt (est,fun _ => 0) 0
    ∃ S : Table3Schedule H (Result n N) 2,
      S.Executed p N (2*(2*n)^3+1) (pairsSelPost n (Fintype.card H.ι) N) ∧
      (schedMap (fun y => (y.1,fun x => (y.2 x).mean)) 0 S).toIdeal =
        (schedBind (schedMap mean (8*(2*n)^3*(m+1)) raw) K).toIdeal := by
  intro raw mean K
  have hmN : m ≤ N := by omega
  have ht : T ≤ N := by omega
  let C := fun (est : Finset (Fin (2*n)) → ℝ) =>
    let A := (singletonsAt n i).filter (fun x => η^2/2 < est x)
    let E := (triplesAt n i).filter (fun x => η^2/2 < est (insert i x))
    let pick := pickHeavyExplicit hn (triplesAt n i) E
    if _ : A.card ≤ sc ∧ ∀ e ∈ E, s ≤ (Finset.univ.filter
        (fun t : Fin T => e ∈ halvingGroup pick t.val)).card then
      pairsStage2Scores hn H i hi A E (Finset.filter_subset _ _) s T N hs ht
    else .halt (fun _ => emptyScore) 0
  let next := fun out => schedMap (fun a => (mean out,a)) (8*(2*n)^3) (C (mean out))
  refine ⟨schedBind raw next, ?_, ?_⟩
  · have hb : raw.Executed p (2*m) (2*(2*n)^3+1) 0 :=
      Executed.raw hp ((schedSeqBellSteps_bounded H i hi L m).mono le_rfl (by omega) le_rfl)
    have hc : ∀ out, (next out).Executed p (sc*s+T) (2*(2*n)^3+1)
        (pairsSelPost n (Fintype.card H.ι) N) := by
      intro out
      have hm' : (bellMeans H i L r out).val = mean out := bellMeans_val _ _ _ _ _
      exact (bellContinuation hn H i hi L r out η sc s T N hm hk hmN hs ht hp).map
        (fun a => (bellMeans H i L r out).map (fun b => (b,a)))
        (fun a => by rw [BitComp.map_val,hm'])
        (fun _ => by rw [BitComp.map_steps]; exact bellMeans_steps _ _ _ _ _ hk hmN) _
    have hb' := hb.bind hc
    rw [max_self, zero_add, hN] at hb'
    exact hb'
  · rw [bindMapIdeal,scoreMap_bind,schedBind_toIdeal,schedBind_toIdeal]
    congr 1
    funext out
    unfold next
    rw [scoreMap_map]
    dsimp only [K,C]
    split_ifs
    · rw [← pairsStage2Scores_exact hn H i hi _ _ _ s T N hs ht]
      exact congrArg Table3Schedule.toIdeal (scoreBind_map (fun (a : Finset (Fin (2*n)) → EmpiricalScore (2*N)) x => (a x).mean) (pairsStage2Scores hn H i hi _ _ _ s T N hs ht)
        (fun a => .halt (mean out,a) (8*(2*n)^3))).symm
    · simp [schedMap_toIdeal,protocolMap,protocolBind,Table3Schedule.toIdeal, emptyScore_mean]

/-- The witnessed controller recovers the original ideal transcript tree after decoding
the empirical signs. No screen or cap is assumed to pass. -/
theorem pairsSelIndexExecuted (hn : 2 ≤ n) (H : FermionicObjective n) (i : Fin (2*n))
    (ε L δ : ℝ) (p : ℕ) (hp : 1 ≤ p) :
    ∃ S : Table3Schedule H ((Finset (Fin (2*n)) → ℝ) ×
        (Finset (Fin (2*n)) → EmpiricalScore (2*pairsSelIndexCopies H i ε L δ))) 2,
      S.Executed p (pairsSelIndexCopies H i ε L δ) (2*(2*n)^3+1)
        (pairsSelPost n (Fintype.card H.ι) (pairsSelIndexCopies H i ε L δ)) ∧
      (schedMap (fun y => (y.1, fun T => (y.2 T).mean)) 0 S).toIdeal =
        (pairsSelIndexSched (by omega) H i ε L δ).toIdeal := by
  have hn1 : 1 ≤ n := by omega
  unfold pairsSelIndexSched pairsSelIndexCopies
  split_ifs with hact
  · rw [ite_eq_left hact]
    have hui : 0 < H.commonWeight i := by have := (lt_div_iff₀ hact.2.1).mp hact.1; linarith
    let η := ε / (32 * H.commonWeight i)
    let li := H.commonWeight i / ε
    let pi := (1 / 100000 : ℝ) * δ * (li / (n : ℝ)) ^ 4
    let m := Nat.ceil (32 * η ^ (-4 : ℤ) * Real.log (2 / pi))
    let s := Nat.ceil (2 * η ^ (-2 : ℤ) * Real.log (2 / pi))
    let sc := Nat.floor (4 / η ^ 2) + min (Nat.floor (L^4 / (n:ℝ))) (2 * n)
    let T := Nat.ceil (50000 * L ^ 2 * ((s : ℝ) * Real.log 2 + 3 * Real.log (2 * (n : ℝ)) + 1))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hli_pos : 0 < li := by dsimp [li]; linarith [hact.1]
    have hη0 : 0 < η := div_pos hact.2.1 (mul_pos (by norm_num) hui)
    have hη : η < 1 := by
      unfold η
      rw [div_lt_one (by positivity)]
      linarith [(lt_div_iff₀ hact.2.1).mp hact.1]
    have hpi_pos : 0 < pi := by dsimp [pi]; have := hact.2.2.2.2.1; positivity
    have hpi_lt1 : pi < 1 := by
      dsimp only [pi]
      have hrat : li / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (hact.2.2.2.2.2.2.trans hact.2.2.2.1.le)
      have hpow : (li / (n : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg hli_pos.le hn_pos.le) hrat
      nlinarith only [hpow, hact.2.2.2.2.1, hact.2.2.2.2.2.1]
    have hm : 0 < m := Nat.ceil_pos.mpr (mul_pos (mul_pos (by norm_num) (zpow_pos hη0 _))
      (Real.log_pos (by rw [one_lt_div hpi_pos]; linarith)))
    have hsc : 1 ≤ sc := by
      refine le_trans (Nat.le_floor ?_) (Nat.le_add_right _ _)
      push_cast
      rw [le_div_iff₀ (pow_pos hη0 2)]
      nlinarith
    have hs : s ≤ 2*m + (sc*s+T) := by
      have := Nat.mul_le_mul_right s hsc
      omega
    have hk : (poolDomain n i).card ≤ 2*(2*n)^3 := by
      have ha : (poolDomain n i).card ≤ 2*n + (2*n)^3 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add (card_singletonsAt_le n i)
          (Finset.card_image_le.trans (card_triplesAt_le n i)))
      have h₁ : 2*n ≤ (2*n)^3 := by
        calc 2*n = 2*n*1 := by ring
             _ ≤ 2*n*(2*n)^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
             _ = (2*n)^3 := by ring
      omega
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (poolDomain n i))).symm
    exact acquire hn1 H i hui (fun j => (e j).val) e.symm η sc s T m _ p hp hm hk hs rfl

  · rw [ite_eq_right hact]
    refine ⟨.halt (fun _ => 0,fun _ => emptyScore) 0,.halt _ _,?_⟩
    change AdaptiveBatchProtocol.halt (fun _ => 0,fun _ => (emptyScore (N:=2*0)).mean) = _
    simp only [emptyScore_mean,Table3Schedule.toIdeal]

end WUP.FermionicPool.Dedicated



