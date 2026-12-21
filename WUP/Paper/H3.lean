/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import WUP.GeneralTomography.StructuralSynthesisTracedFresh

/-! # Proposition H.3, one finite fresh run

We keep the existing 12-bit base offset and the H.5 circuit unchanged.
The fresh replay tail and drift each cost at most M/X. Keeping their sum
at 2 M/X in the fresh specialization of Peeling gives an additive 4 M/X
in the potential recursion. Thus the ideal law fits the revised 1/(20 M²)
share of the error budget even with this smaller offset.
-/

noncomputable section
namespace WUP.GeneralTomography
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

/-- Fresh contraction with the separate replay tail and drift charges. -/
theorem mistake_contraction_step_fresh_H3 {M L q X K : ℕ} {w C_fresh : ℝ} {d Y : Type}
    [Fintype d] [DecidableEq d] [Nonempty d] [Fintype Y] [DecidableEq Y]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (hq : 2 ≤ q)
    (hX : 256 ≤ X)
    (hK_bound : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (p_read : Fin M → ProbDistribution Y) (z : Y → ℝ)
    (hcouple : ∀ i : Fin M,
      ∃ π : ProbDistribution (Y × (Fin K → d)),
        probMap Prod.fst π = p_read i ∧
        probMap Prod.snd π = probProdPi (fun _ : Fin K => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (K : ℝ)) <
            |z q.1 - copyAvgEig K (O i) q.2|) ≤ 1 / (X : ℝ))
    (p : Fin M → ℝ) (k : ℕ) (σ : PeelingSigns M)
    (E : Fin M → HermitianMat (Fin K → d) ℂ)
    (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hE_exp : ∀ i, (ρ ⊗ᴹ^ K).exp_val (E i) =
      stageAlarmProb p_read z p (w / (4 * ((L : ℝ) + 1))) k (signsToReal σ) i)
    (eng : FreshL2EngineProtocol (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
      (X : ℝ) (1 / (64 * (q : ℝ))) 1 C_fresh) :
    let Δ : ℝ := w / (4 * ((L : ℝ) + 1))
    let Φ_k : ℝ := stagePotential p_read z p Δ k (signsToReal σ)
    let α : Fin M → ℝ := stageAlarmProb p_read z p Δ k (signsToReal σ)
    let trLaw := AdaptiveBatchProtocol.transcriptLaw eng.proto (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K))
    probExpect trLaw (fun tr =>
      ((Finset.univ.filter (fun i : Fin M =>
        (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ)) ≤
        Φ_k / (2 * (q : ℝ)) + 2 * (M : ℝ) / (X : ℝ) ∧
    probExpect trLaw (fun tr =>
      stagePotential p_read z p Δ (k + 1)
        (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr)))) ≤
        Φ_k / (q : ℝ) + 4 * (M : ℝ) / (X : ℝ) := by
  intro Δ Φ_k α trLaw
  let ω := ρ ⊗ᴹ^ K
  let R : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 2 : ℝ) • E i
  let D : Fin M → HermitianMat (Fin K → d) ℂ := fun i => (1 / 4 : ℝ) • E i
  let η : ℝ := 1 / (64 * (q : ℝ))
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hη_pos : 0 < η := by positivity
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]; rw [div_le_one (by positivity)]; linarith
  have hsqrt_le : Real.sqrt η / 32 ≤ 1 / 32 := by
    have h1 : Real.sqrt η ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hη_le1
    linarith
  have heff := effect_half_bounds E hE0 hE1 ω
  rcases heff with ⟨hop, _, htest_le, hsumD, _⟩
  have hmin_nn : 0 ≤ minTestVar R D := minTestVar_nonneg R D (fun i => (hop i).2.2.2)
  have hsumE_eq : ∑ i : Fin M, ω.exp_val (E i) = Φ_k := by
    unfold Φ_k stagePotential; exact Finset.sum_congr rfl fun i _ => hE_exp i
  have hb_eq : ∀ i, ω.exp_val (R i) = α i / 2 := by
    intro i; dsimp only [R]; rw [ω.exp_val_smul, hE_exp i]; ring
  have hpt : ∀ tr : AdaptiveBatchProtocol.Transcript eng.proto,
      ((Finset.univ.filter (fun i : Fin M =>
        (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) ≤
        (∑ i : Fin M, if (1 / 32 : ℝ) <
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then (1 : ℝ) else 0) +
        64 * ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by
    intro tr
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases herr : (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|
    · simp only [herr, ↓reduceIte, Nat.cast_one]
      by_cases hread : (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
      · simp only [hread, ↓reduceIte]
        have hsq : 0 ≤ 64 * (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by positivity
        linarith
      · simp only [hread, ↓reduceIte, zero_add]
        push Not at hread
        have htri : |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2| ≤
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)| +
            |((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)| := by
          rw [hb_eq i]
          simpa [sub_add_sub_cancel] using abs_add_le
            (AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i))
            (((eng.replay tr).apply ω).exp_val (R i) - α i / 2)
        have hdiff : (3 / 16 : ℝ) ≤ |((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)| := by
          linarith
        have hsq : (9 / 256 : ℝ) ≤ (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 16) hdiff 2
          rw [sq_abs] at this; norm_num at this; exact this
        linarith
    · simp only [herr, ↓reduceIte, Nat.cast_zero]
      have h1 : (0 : ℝ) ≤ if (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then 1 else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ 64 * (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2 := by positivity
      linarith
  have hNerr_le :
      probExpect trLaw (fun tr =>
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ)) ≤
        Φ_k / (2 * (q : ℝ)) + 2 * (M : ℝ) / (X : ℝ) := by
    have h1 := probExpect_mono trLaw hpt
    rw [probExpect_add, probExpect_smul] at h1
    have hread_sum : probExpect trLaw (fun tr =>
        ∑ i : Fin M, if (1 / 32 : ℝ) <
          |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
          then (1 : ℝ) else 0) ≤ (M : ℝ) / (X : ℝ) := by
      have hswap : probExpect trLaw (fun tr =>
          ∑ i : Fin M, if (1 / 32 : ℝ) <
            |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|
            then (1 : ℝ) else 0) =
          ∑ i : Fin M, probEvent trLaw (fun tr =>
            (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|) := by
        unfold probExpect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [probEvent_eq_expect]; rfl
      rw [hswap]
      calc ∑ i : Fin M, probEvent trLaw (fun tr =>
              (1 / 32 : ℝ) < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|)
          ≤ ∑ i : Fin M, probEvent trLaw (fun tr =>
              Real.sqrt η / 32 < |AdaptiveBatchProtocol.transcriptOut tr i - ((eng.replay tr).apply ω).exp_val (R i)|) :=
            Finset.sum_le_sum fun i _ => probEvent_mono _ fun tr htr => lt_of_le_of_lt hsqrt_le htr
        _ ≤ ∑ _i : Fin M, (1 / (X : ℝ)) := Finset.sum_le_sum fun i _ => eng.htail ω i
        _ = (M : ℝ) / (X : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    have hdrift_bd :
        probExpect trLaw (fun tr => ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2) ≤
        η * (Φ_k / 2 + (M : ℝ) / (X : ℝ)) := by
      refine (eng.hdrift ω).trans ?_
      rw [one_mul, hsumD, hsumE_eq]
      rw [hsumE_eq] at htest_le
      refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
      linarith
    have h64_drift :
        64 * probExpect trLaw (fun tr =>
          ∑ i : Fin M, (((eng.replay tr).apply ω).exp_val (R i) - ω.exp_val (R i)) ^ 2) ≤
        Φ_k / (2 * (q : ℝ)) + (M : ℝ) / (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hdrift_bd (by norm_num : (0 : ℝ) ≤ 64)
      have hrhs : 64 * (η * (Φ_k / 2 + (M : ℝ) / (X : ℝ))) =
          Φ_k / (2 * (q : ℝ)) + ((M : ℝ) / (X : ℝ)) / (q : ℝ) := by
        dsimp only [η]; field_simp [hq_pos.ne', hX_pos.ne']
      have hdivq : ((M : ℝ) / (X : ℝ)) / (q : ℝ) ≤ (M : ℝ) / (X : ℝ) :=
        div_le_self (by positivity) (by linarith)
      linarith
    have hsum : (M : ℝ) / (X : ℝ) + (M : ℝ) / (X : ℝ) = 2 * (M : ℝ) / (X : ℝ) := by ring
    linarith only [hsum, h1, hread_sum, h64_drift]
  refine ⟨hNerr_le, ?_⟩
  have hstage := (lem_interval_stage_quantum hw0 hw2 hq hX hK_bound ρ O hO p_read z hcouple p).2
  have hpt_phi : ∀ tr : AdaptiveBatchProtocol.Transcript eng.proto,
      stagePotential p_read z p Δ (k + 1)
        (signsToReal (nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr))) ≤
        Φ_k / (2 * (q : ℝ)) +
        ((Finset.univ.filter (fun i : Fin M =>
          (7 / 32 : ℝ) ≤ |AdaptiveBatchProtocol.transcriptOut tr i - α i / 2|)).card : ℝ) +
        2 * (M : ℝ) / (X : ℝ) := by
    intro tr
    rw [signsToReal_nextPeelingSigns]
    exact hstage k (signsToReal σ) (AdaptiveBatchProtocol.transcriptOut tr) (signsToReal_pm1 σ)
  have hexp_phi := probExpect_mono trLaw hpt_phi
  rw [probExpect_add, probExpect_add, probExpect_const, probExpect_const] at hexp_phi
  have hhalf : Φ_k / (2 * (q : ℝ)) + Φ_k / (2 * (q : ℝ)) = Φ_k / (q : ℝ) := by ring
  have h4 : 2 * (M : ℝ) / (X : ℝ) + 2 * (M : ℝ) / (X : ℝ) = 4 * (M : ℝ) / (X : ℝ) := by ring
  linarith

/-- A 4 M/X stage charge gives a 9 M/X final expected potential. -/
theorem peeling_multi_level_fail_le_H3 {M k_q : ℕ} {ε : ℝ} {d : Type}
    [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q)
    (hkq_le : ∀ j : Fin (peelingLevels ε),
      k_q ≤ peelingAExp M (peelingLevels ε - 1 - j.val))
    (ρ : MState d) (O : Fin M → HermitianMat d ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    -- Per-level coupled readout `(Y_j, p_read_j, z_j)` and `L_j`-stage sign Markov kernels
    (Y : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]
    (p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Y j))
    (z : (j : Fin (peelingLevels ε)) → Y j → ℝ)
    (hcouple : ∀ (j : Fin (peelingLevels ε)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Y j × (Fin (peelingK M k_q j.val l) → d)),
        probMap Prod.fst π = p_read j i ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun q => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z j q.1 - copyAvgEig (peelingK M k_q j.val l) (O i) q.2|) ≤
          1 / (peelingX M l : ℝ))
    (stageK : (j : Fin (peelingLevels ε)) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val)) →
      PeelingSigns M → ProbDistribution (PeelingSigns M))
    (hcontract : ∀ (j : Fin (peelingLevels ε)) (hist : Fin j.val → PeelingSigns M)
      (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M),
      let l := peelingLevels ε - 1 - j.val
      let Δ := peelingDelta M k_q j.val l
      let p_mid := peelingMidAt j.val hist
      probExpect (stageK j hist k σ)
        (fun σ' => stagePotential (p_read j) (z j) p_mid Δ (k.val + 1) (signsToReal σ')) ≤
        stagePotential (p_read j) (z j) p_mid Δ k.val (signsToReal σ) / ((2 ^ k_q : ℕ) : ℝ) +
        4 * (M : ℝ) / (peelingX M l : ℝ)) :
    let J := peelingLevels ε
    let levelK : (j : Fin J) → (Fin j.val → PeelingSigns M) → ProbDistribution (PeelingSigns M) :=
      fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)
    probEvent (pathLaw J levelK)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
      1 / (20 * (M : ℝ) ^ 2) := by
  intro J levelK
  have hq : 2 ≤ 2 ^ k_q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    simpa using this
  have hqR : (2 : ℝ) ≤ ((2 ^ k_q : ℕ) : ℝ) := by exact_mod_cast hq
  -- Coverage invariant: `|μ_i - peelingMidAt j hist i| ≤ peelingWidth j / 2`
  let Covered : (k : ℕ) → (Fin k → PeelingSigns M) → Prop :=
    fun k hist => ∀ i : Fin M, |ρ.exp_val (O i) - peelingMidAt k hist i| ≤ peelingWidth k / 2
  let GoodStep : (j : Fin J) → (Fin j.val → PeelingSigns M) → PeelingSigns M → Prop :=
    fun j hist σ => ∀ i : Fin M,
      ¬ (peelingWidth j.val / 4 < signsToReal σ i * (ρ.exp_val (O i) - peelingMidAt j.val hist i))
  have hcov0 : Covered 0 Fin.elim0 := by
    intro i
    simp only [peelingMidAt, sub_zero, peelingWidth, pow_zero, mul_one]
    norm_num
    have hspec := spectralLaw_expect (O i) ρ
    rw [← hspec]
    have hval := eigenvalues_abs_le_one_of_opNorm_le_one (O i) (hO i)
    calc |probExpect (spectralLaw (O i) ρ) (O i).H.eigenvalues|
        ≤ ∑ e : d, |(spectralLaw (O i) ρ e : ℝ) * (O i).H.eigenvalues e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : d, (spectralLaw (O i) ρ e : ℝ) * 1 := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul, abs_of_nonneg (prob_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr (hval e)) (prob_nonneg _ _)
      _ = 1 := by simp [(spectralLaw (O i) ρ).normalized]
  have hstep_cov : ∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (σ : PeelingSigns M),
      Covered j.val hist → GoodStep j hist σ → Covered (j.val + 1) (Fin.snoc hist σ) := by
    intro j hist σ hcov hgood i
    rw [peelingMidAt_snoc]
    have h34 : peelingWidth (j.val + 1) = 3 / 4 * peelingWidth j.val := by
      unfold peelingWidth; rw [pow_succ]; ring
    rw [h34]
    exact peelingNextMid_covers (p := peelingMidAt j.val hist) (s := signsToReal σ)
      (μ := fun r => ρ.exp_val (O r)) (w := peelingWidth j.val) i
      (signsToReal_pm1 σ i) (hcov i) (hgood i)
  -- Per-level first-loss probability `≤ (16 / 15) * 9 * M / X_l`
  let p_fail : Fin J → ℝ := fun j =>
    (16 / 15 : ℝ) * (9 * (M : ℝ) / (peelingX M (J - 1 - j.val) : ℝ))
  have hp_nn : ∀ j : Fin J, 0 ≤ p_fail j := fun j => by dsimp only [p_fail]; positivity
  have hstep_prob : ∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M),
      Covered j.val hist → probEvent (levelK j hist) (fun σ => ¬ GoodStep j hist σ) ≤ p_fail j := by
    intro j hist _
    set l := J - 1 - j.val
    set L_j := peelingStages M k_q l
    set X_j := peelingX M l
    set K_j := peelingK M k_q j.val l
    set Δ_j := peelingDelta M k_q j.val l
    set p_mid := peelingMidAt j.val hist
    have hw := peelingLevels_width_bounds hε0 j.isLt
    have hX_bd := peelingX_ge_bounds M l
    have hL_bd := peelingStages_bounds hkq (hkq_le j)
    have hK_bd := peelingK_bounds hε0 j.isLt hkq (hkq_le j)
    have hX_pos : (0 : ℝ) < (X_j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqL_pos : (0 : ℝ) < ((2 ^ k_q : ℕ) : ℝ) ^ L_j := by positivity
    -- Lemma H.2 Part (1): `¬ GoodStep → 15/16 ≤ Φ_{L_j}`
    have hcommit := (lem_interval_stage_quantum hw.2.1 hw.2.2 hq hX_bd.2.1 hK_bd.2.1
      ρ O hO (p_read j) (z j) (hcouple j) p_mid).1
    -- Telescoping expectation: `E Φ_{L_j} ≤ M / q^{L_j} + 8 M / X_j ≤ 9 M / X_j`
    have hΦ0_le : stagePotential (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) ≤ (M : ℝ) := by
      unfold stagePotential
      calc ∑ i : Fin M, stageAlarmProb (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) i
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => probEvent_le_one _ _
        _ = (M : ℝ) := by simp
    have htele := peeling_potential_telescope (fun _ : Fin M => true) L_j (stageK j hist)
      (fun k σ => stagePotential (p_read j) (z j) p_mid Δ_j k (signsToReal σ))
      hqR (by positivity : (0 : ℝ) ≤ 4 * (M : ℝ) / (X_j : ℝ)) hΦ0_le (hcontract j hist)
    have hMqL : (M : ℝ) / ((2 ^ k_q : ℕ) : ℝ) ^ L_j ≤ (M : ℝ) / (X_j : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg M) hX_pos
      have : (X_j : ℝ) ≤ (((2 ^ k_q) ^ L_j : ℕ) : ℝ) := by exact_mod_cast hL_bd.2.1
      simpa [Nat.cast_pow] using this
    have hEΦ_le : probExpect (levelK j hist)
        (fun σ => stagePotential (p_read j) (z j) p_mid Δ_j L_j (signsToReal σ)) ≤
        9 * (M : ℝ) / (X_j : ℝ) := by
      have h9 : (M : ℝ) / (X_j : ℝ) + 2 * (4 * (M : ℝ) / (X_j : ℝ)) = 9 * (M : ℝ) / (X_j : ℝ) := by ring
      change probExpect (markovChainLaw (fun _ => true) L_j (stageK j hist)) _ ≤ _
      linarith
    -- Markov inequality: `(15 / 16) * Pr[¬ GoodStep] ≤ E[Φ_{L_j}]`
    have hmarkov : (15 / 16 : ℝ) * probEvent (levelK j hist) (fun σ => ¬ GoodStep j hist σ) ≤
        probExpect (levelK j hist)
          (fun σ => stagePotential (p_read j) (z j) p_mid Δ_j L_j (signsToReal σ)) := by
      rw [probEvent_eq_expect, ← probExpect_smul]
      refine probExpect_mono _ fun σ => ?_
      by_cases hg : GoodStep j hist σ
      · simp only [hg, not_true_eq_false, ↓reduceIte, mul_zero]
        exact Finset.sum_nonneg fun i _ => probEvent_nonneg (p_read j i) _
      · simp only [hg, not_false_eq_true, ↓reduceIte, mul_one]
        dsimp only [GoodStep] at hg
        push Not at hg
        exact hcommit (signsToReal σ) (signsToReal_pm1 σ) hg
    dsimp only [p_fail]
    linarith
  -- Apply `probEvent_pathLaw_first_bad` and sum the geometric tail
  have hfail_le_notcov :
      probEvent (pathLaw J levelK)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
      probEvent (pathLaw J levelK) (fun traj => ¬ Covered J traj) := by
    refine probEvent_mono _ fun traj ⟨i, hi⟩ hcov => ?_
    have hspec := (peelingLevels_spec hε0).2
    have hci := hcov i
    rw [abs_sub_comm] at hci
    linarith
  refine hfail_le_notcov.trans ((probEvent_pathLaw_first_bad J levelK Covered GoodStep
    p_fail hp_nn hcov0 hstep_cov hstep_prob).trans ?_)
  -- Reindex `∑_{j : Fin J} p_fail j` by `l = J - 1 - j.val` and bound by `1 / (20 M^2)`
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ j : Fin J,
      p_fail j ≤ (144 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
    intro j
    set l := J - 1 - j.val
    have hX_ge : (4096 : ℝ) * (M : ℝ) ^ 3 * (2 : ℝ) ^ l ≤ (peelingX M l : ℝ) := by
      have hnat := (peelingX_ge_bounds M l).1
      have hcast : ((2 ^ 12 * M ^ 3 * 2 ^ l : ℕ) : ℝ) ≤ (peelingX M l : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      have h4096 : (2 : ℝ) ^ (12 : ℕ) = 4096 := by norm_num
      linarith [show (4096 : ℝ) * (M : ℝ) ^ 3 * (2 : ℝ) ^ l = (2 : ℝ) ^ 12 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l by rw [h4096]]
    have hdiv : (M : ℝ) / (peelingX M l : ℝ) ≤
        (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l := by
      have hX_pos : (0 : ℝ) < (peelingX M l : ℝ) := by unfold peelingX; positivity
      rw [div_le_iff₀ hX_pos]
      have h1 : (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l *
          (4096 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l) = (M : ℝ) := by
        have h2l : (1 / 2 : ℝ) ^ l * (2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
        calc (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l * (4096 * (M : ℝ) ^ 3 * (2 : ℝ) ^ l)
            = ((1 / (4096 * (M : ℝ) ^ 2)) * (4096 * (M : ℝ) ^ 3)) * ((1 / 2 : ℝ) ^ l * (2 : ℝ) ^ l) := by ring
          _ = (M : ℝ) * 1 := by rw [h2l]; field_simp [hMpos.ne']
          _ = (M : ℝ) := mul_one _
      have h2 := mul_le_mul_of_nonneg_left hX_ge
        (by positivity : (0 : ℝ) ≤ (1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l)
      linarith
    dsimp only [p_fail]
    have hrew : (16 / 15 : ℝ) * (9 * (M : ℝ) / (peelingX M l : ℝ)) =
        (144 / 15 : ℝ) * ((M : ℝ) / (peelingX M l : ℝ)) := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 144 / 15)
    have hrhs : (144 / 15 : ℝ) * ((1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l) =
        (144 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l := by ring
    linarith
  have hsum_geom : ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) ≤ 2 := by
    have hrev : ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) = ∑ l ∈ Finset.range J, (1 / 2 : ℝ) ^ l := by
      refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_range.mpr (by omega)
      · intro j₁ _ j₂ _ h; ext; omega
      · intro l hl
        have hlJ : l < J := Finset.mem_range.mp hl
        refine ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    rw [hrev]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
    have heq : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ J := by ring
    linarith
  calc ∑ j : Fin J, p_fail j
      ≤ ∑ j : Fin J, (144 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) :=
        Finset.sum_le_sum fun j _ => hterm_le j
    _ = (144 / (15 * 4096 * (M : ℝ) ^ 2)) * ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
        rw [← Finset.mul_sum]
    _ ≤ (144 / (15 * 4096 * (M : ℝ) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ ≤ 1 / (20 * (M : ℝ) ^ 2) := by
        have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
        have hrew : (144 / (15 * 4096 * (M : ℝ) ^ 2)) * 2 = 288 / (15 * 4096 * (M : ℝ) ^ 2) := by ring
        rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

open BigOperators Matrix Matrix.Norms.L2Operator

private lemma realizedFreshIdealStageLaw_contract_H3 {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (q X : ℕ) (hq2 : 2 ≤ q) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (freshIdealStageLaw hM q X hq2 hXM (by omega) V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / (q : ℝ) + 4 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold freshIdealStageLaw AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  dsimp only
  rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
    (h := fun s => stagePotential p_read z p_mid (w / (4 * ((L : ℝ) + 1))) (k + 1) (signsToReal s))]
  exact (mistake_contraction_step_fresh_H3 hM hw0 hw2 hq2 hX256 hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i) _).2

/-- Exact ideal failure bound `≤ 1 / (20 M²)` for the public named `freshIdealProcessOfRealized`. -/
theorem thm_freshIdealProcessOfRealized_fail_le_H3 {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (S_of : (j : Fin (peelingLevels ε)) →
      RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    probEvent (freshIdealProcessOfRealized hM hkq O fsk C S_of ρ)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (20 * (M : ℝ) ^ 2) := by
  unfold freshIdealProcessOfRealized
  have hq2 : 2 ≤ 2 ^ k_q := Nat.le_self_pow (by omega) 2
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (2 ^ (S_of j).q_D)) := fun j i =>
    (samplerPOVM ((S_of j).V_real i) ((S_of j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le_H3 hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (2 ^ (S_of j).q_D)) p_read (fun j => (S_of j).z)
    (fun j => (S_of j).hcouple ρ)
    (fun j hist k σ => freshIdealStageLaw hM (2 ^ k_q) (peelingX M (peelingLevels ε - 1 - j.val)) hq2
      (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.1; omega)
      (S_of j).V_real (S_of j).hV_u (S_of j).z
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact realizedFreshIdealStageLaw_contract_H3 (L := peelingStages M k_q l) hM hw.2.1 hw.2.2
    (2 ^ k_q) (peelingX M l) hq2 hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (S_of j).V_real (S_of j).hV_u (S_of j).z
    ((S_of j).hcouple ρ) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ

open WUP.PauliTomography.UniformPair SynthesisWork WUP.Foundations.CostedBatchProtocol

/- All H.5 resource and synthesis guarantees refer to this same finite run. -/
open Classical in
theorem thm_traced_source_generatedFresh_H3 :
    ∃ A d exp expA expS : ℕ, ∀ {n M S k_q : ℕ} {a : Fin M → ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (model : InputModel) (c : (i : Fin M) → SourceCircuit (a i) n S)
    (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (h : model.Supplies c E ε) (hz : ∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat),
    model.work c k_q ε ≤ model.cap (h3Size M n S ε) ∧
    let C := fun i => (E i).padToBudget
    let fsk := unconditionalFiniteSynthSpec
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let B := sharpFreshBatchSize M k_q ε
    let D := ⌊structuralFreshDepth n M S k_q ε⌋₊
    let W := D + M * J + 1
    (B : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 /
      (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
    ∃ (cap : ℕ) (s : (j : Fin J) → FreshLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (t : FreshTree n B (Fin J → PeelingSigns M)),
      have h : J * M ≤ W := by rw [Nat.mul_comm]; omega
      let P := t.lower (M := D) (packSigns h)
      let decode := readSigns h
      t = FreshTree.iterLevels J (fun j hist =>
        FreshTree.iterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (generatedStages hM hkq C O s j hist)) ∧
      (cap:ℝ) ≤ ((M:ℝ)/ε)^exp ∧
      (∀ j, IsFiniteSamplerWithZ j (s j) ∧ IsSourceSampler model.machine (fun i => (c i).pad) j (s j)) ∧
      (∀ j : Fin J, LevelCacheReady (ε := ε) M n S k_q j) ∧
      (∀ (j : Fin (peelingLevels ε)) (P:ℕ) (L:ℝ),
          let q : ℕ := 2^k_q
          let X := peelingX M (peelingLevels ε - 1 - j.val)
          let L_tot := paperLog (max 2 ((M:ℝ)*X*q/stageTVBudget M k_q ε j))
          1 ≤ P → (P:ℝ) ≤ 2048*L_tot → 1 ≤ L → L ≤ 2^140*L_tot → FreshWorkOK M q X P L cap) ∧
      (∀ j : Fin J, LevelRuns C k_q j) ∧
      freshGenerationCost s cap + ((∑ j : Fin J, levelExtra C k_q j : ℕ) : ℝ) ≤ (peelingLevels ε : ℝ) * budget (budgetArg M n S ε) +
        freshTotalShots M k_q ε * ((finiteAccR M n S ε : ℝ)^17 + cap) +
        ((J * budget (budgetArg M n S ε) * (A * (budget (budgetArg M n S ε)+1)^d) : ℕ) : ℝ) ∧
      (let G := ⌊structuralFreshGates fsk n M S k_q ε⌋₊
       let Q := ⌊structuralFreshWidth n M S k_q ε⌋₊
       t.Buffered G Q (D * GateBuffer.cost G Q 1)) ∧
      (∑ j : Fin J, (PublicSchedule.freshScheduleWork M k_q J j.val : ℝ)) ≤ ((M:ℝ)/ε)^expS ∧
      freshArithmeticCost M k_q ε (generatedPrecision M k_q ε) ≤
        freshTotalShots M k_q ε * ((M:ℝ)/ε)^expA ∧
      ReportsThrough (ε := ε) t (structuralFreshCopies M k_q ε) (structuralFreshGates fsk n M S k_q ε)
        (structuralFreshWidth n M S k_q ε) (structuralFreshDepth n M S k_q ε) k_q ∧
      (P.worstCopies : ℝ) ≤ structuralFreshCopies M k_q ε ∧
      (P.worstGates : ℝ) ≤ structuralFreshGates fsk n M S k_q ε ∧
      (P.worstPeakQubits : ℝ) ≤ structuralFreshWidth n M S k_q ε ∧
      (P.worstBitOps : ℝ) ≤ 16 * ((D : ℝ) + 1) * W ∧
      ∀ st ρ,
        let realLaw := (P.toCostedK st (FreshTree.decodeK decode)).protocolLaw ρ
        let ideal := freshIdealProcessOfRealized hM hkq O fsk C (fun j => (s j).base) ρ
        let fail := fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|
        tvDist realLaw ideal ≤ 1 / (20 * (M : ℝ)^2) ∧
        probEvent ideal fail ≤ 1 / (20 * (M : ℝ)^2) ∧
        probEvent realLaw fail ≤ 1 / (10 * (M : ℝ)^2) := by
  obtain ⟨A,d,exp,expA,expS,hspec⟩ := thm_traced_source_generatedFresh_H5
  refine ⟨A,d,exp,expA,expS,?_⟩
  intro n M S k_q a ε hM hS hε0 hε1 hMeps2 hkq hkq_le model c E O hs hz
  obtain ⟨hw,hb,cap,s,t,htree,hcap,hfinite,hready,hwork,hruns,hgen,hbuf,hsched,harith,
    hreports,hcopies,hgates,hwidth,hbit,hlaw⟩ :=
    hspec hM hS hε0 hε1 hMeps2 hkq hkq_le model c E O hs hz
  refine ⟨hw,hb,cap,s,t,htree,hcap,hfinite,hready,hwork,hruns,hgen,hbuf,hsched,harith,
    hreports,hcopies,hgates,hwidth,hbit,?_⟩
  intro st ρ realLaw ideal fail
  have ht : tvDist realLaw ideal ≤ 1 / (20 * (M : ℝ)^2) := (hlaw st ρ).1
  have hi : probEvent ideal fail ≤ 1 / (20 * (M : ℝ)^2) :=
    thm_freshIdealProcessOfRealized_fail_le_H3 hM hε0 hkq hkq_le O
      (InputModel.norm_of_zero hz) unconditionalFiniteSynthSpec
      (fun i => (E i).padToBudget) (fun j => (s j).base) ρ
  refine ⟨ht,hi,?_⟩
  have hh := (le_abs_self _).trans ((abs_event_diff_le_tvDist realLaw ideal fail).trans ht)
  calc
    _ ≤ 1 / (20 * (M : ℝ)^2) + 1 / (20 * (M : ℝ)^2) := by linarith only [hi,hh]
    _ = _ := by ring

end WUP.GeneralTomography
