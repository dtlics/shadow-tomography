import WUP.GeneralTomography.SharpRetainedH3

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol
set_option maxHeartbeats 800000

private lemma retained_inv_pow_geom_sum_le_two {q : ℝ} (hq : 2 ≤ q) (L : ℕ) :
    ∑ t ∈ Finset.range L, (q⁻¹) ^ t ≤ 2 := by
  have hle : ∑ t ∈ Finset.range L, (q⁻¹) ^ t ≤ ∑ t ∈ Finset.range L, ((1 / 2 : ℝ)) ^ t := by
    refine Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) ?_ t
    rw [one_div]; exact inv_anti₀ (by norm_num) hq
  refine hle.trans ?_
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
  have heq : ((1 / 2 : ℝ) ^ L - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L := by ring
  linarith


/-- Retain the geometric-series constant before rounding in peeling_multi_level_fail_le_tight. -/
theorem peeling_multi_level_fail_le_tight {M k_q : ℕ} {ε : ℝ} {d : Type}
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
        66 * (M : ℝ) / (peelingX M l : ℝ)) :
    let J := peelingLevels ε
    let levelK : (j : Fin J) → (Fin j.val → PeelingSigns M) → ProbDistribution (PeelingSigns M) :=
      fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)
    probEvent (pathLaw J levelK)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
      4256 / (15 * 4096 * (M : ℝ) ^ 2) := by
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
  -- Per-level first-loss probability `≤ (16 / 15) * 133 * M / X_l`
  let p_fail : Fin J → ℝ := fun j =>
    (16 / 15 : ℝ) * (133 * (M : ℝ) / (peelingX M (J - 1 - j.val) : ℝ))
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
    -- Telescoping expectation: `E Φ_{L_j} ≤ M / q^{L_j} + 132 M / X_j ≤ 133 M / X_j`
    have hΦ0_le : stagePotential (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) ≤ (M : ℝ) := by
      unfold stagePotential
      calc ∑ i : Fin M, stageAlarmProb (p_read j) (z j) p_mid Δ_j 0 (signsToReal fun _ => true) i
          ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => probEvent_le_one _ _
        _ = (M : ℝ) := by simp
    have htele := peeling_potential_telescope (fun _ : Fin M => true) L_j (stageK j hist)
      (fun k σ => stagePotential (p_read j) (z j) p_mid Δ_j k (signsToReal σ))
      hqR (by positivity : (0 : ℝ) ≤ 66 * (M : ℝ) / (X_j : ℝ)) hΦ0_le (hcontract j hist)
    have hMqL : (M : ℝ) / ((2 ^ k_q : ℕ) : ℝ) ^ L_j ≤ (M : ℝ) / (X_j : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg M) hX_pos
      have : (X_j : ℝ) ≤ (((2 ^ k_q) ^ L_j : ℕ) : ℝ) := by exact_mod_cast hL_bd.2.1
      simpa [Nat.cast_pow] using this
    have hEΦ_le : probExpect (levelK j hist)
        (fun σ => stagePotential (p_read j) (z j) p_mid Δ_j L_j (signsToReal σ)) ≤
        133 * (M : ℝ) / (X_j : ℝ) := by
      have h133 : (M : ℝ) / (X_j : ℝ) + 2 * (66 * (M : ℝ) / (X_j : ℝ)) = 133 * (M : ℝ) / (X_j : ℝ) := by ring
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
  -- Reindex `∑_{j : Fin J} p_fail j` by `l = J - 1 - j.val` and bound by `4256 / (15 * 4096 M^2)`
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ j : Fin J,
      p_fail j ≤ (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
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
    have hrew : (16 / 15 : ℝ) * (133 * (M : ℝ) / (peelingX M l : ℝ)) =
        (2128 / 15 : ℝ) * ((M : ℝ) / (peelingX M l : ℝ)) := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2128 / 15)
    have hrhs : (2128 / 15 : ℝ) * ((1 / (4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l) =
        (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ l := by ring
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
    simpa [one_div] using retained_inv_pow_geom_sum_le_two (q := 2) le_rfl J
  calc ∑ j : Fin J, p_fail j
      ≤ ∑ j : Fin J, (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ (J - 1 - j.val) :=
        Finset.sum_le_sum fun j _ => hterm_le j
    _ = (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * ∑ j : Fin J, (1 / 2 : ℝ) ^ (J - 1 - j.val) := by
        rw [← Finset.mul_sum]
    _ ≤ (2128 / (15 * 4096 * (M : ℝ) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ = 4256 / (15 * 4096 * (M : ℝ) ^ 2) := by ring

def structuralRetainedIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (X : ℕ)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepSteps (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoff T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
    (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) (ρ ⊗ᴹ^ K)

private lemma structuralRetainedIdealStageK_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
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
    probExpect (structuralRetainedIdealStageK X V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ 1 : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ; intro p_read; unfold structuralRetainedIdealStageK; rw [pow_one]
  exact mistake_contraction_step_retained hM hw0 hw2 (q := 2) le_rfl hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i)

lemma structuralRetainedIdealPathLaw_fail_le {n M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M 1 j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M 1 j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M 1 j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (ρ : MState (QubitVec n)) :
    probEvent
      (pathLaw (peelingLevels ε) (fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M 1 (peelingLevels ε - 1 - j.val)) (fun k σ =>
          structuralRetainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      4256 / (15 * 4096 * (M : ℝ) ^ 2) := by
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le_tight hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => structuralRetainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
  have hK_bd' : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤
      (peelingK M 1 j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M 1 l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta, pow_one] using hK_bd.2.1
  exact structuralRetainedIdealStageK_contract (L := peelingStages M 1 l) hM hw.2.1 hw.2.2
    (peelingX M l) hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j ρ) (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) rfl k.val σ


lemma sum_structuralRetainedTVBudget_le {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) :
    ∑ j : Fin (peelingLevels ε), (peelingStages M 1 (peelingLevels ε - 1 - j.val) : ℝ) *
      (stageTVBudget M 1 ε j / 2) ≤ 1 / (40 * (M : ℝ) ^ 2) := by
  have h1 : 2 ^ 1 ≤ max 2 M := by omega
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right (sum_stageTVBudget_le (ε := ε) hM le_rfl h1)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

theorem structuralRetained_actual_fail_le {M : ℕ} {α : Type*} [Fintype α] (hM : 1 ≤ M)
    (p q : ProbDistribution α) (E : α → Prop) [DecidablePred E]
    (htv : tvDist p q ≤ 1 / (40 * (M : ℝ) ^ 2))
    (hideal : probEvent q E ≤ 4256 / (15 * 4096 * (M : ℝ) ^ 2)) :
    probEvent p E ≤ 181 / (1920 * (M : ℝ) ^ 2) := by
  have hd := (le_abs_self _).trans ((abs_event_diff_le_tvDist p q E).trans htv)
  have hm : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt (show 0 < M from hM)
  exact (sub_le_iff_le_add.mp hd).trans ((add_le_add le_rfl hideal).trans_eq (by field_simp; ring))

theorem structuralRetained_actual_fail_lt {M : ℕ} {α : Type*} [Fintype α] (hM : 1 ≤ M)
    (p q : ProbDistribution α) (E : α → Prop) [DecidablePred E]
    (htv : tvDist p q ≤ 1 / (40 * (M : ℝ) ^ 2))
    (hideal : probEvent q E ≤ 4256 / (15 * 4096 * (M : ℝ) ^ 2)) :
    probEvent p E < 1 / (10 * (M : ℝ) ^ 2) := by
  refine (structuralRetained_actual_fail_le hM p q E htv hideal).trans_lt ?_
  have hm : (0 : ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt (show 0 < M from hM)
  field_simp
  norm_num


def structuralRetainedStageCore {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ) :
    CostedBatchProtocol d (PeelingSigns M) (B_blk * h_avg) :=
  -- Step 1: 0-copy uniform cell draw `c : Fin (2 ^ (T * p_bits))`
  CostedBatchProtocol.measure (k := 0) (Nat.zero_le _)
    (classicalZeroCopyPOVM (d := d) (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _)))
    0 0 (T * p_bits + step2BitOps) 0 fun c =>
    let u_hat : Fin T → ℝ := gridVec T p_bits c
    match keepCrossing T b_star u_hat with
    | none => .halt (nextPeelingSigns σ (fun _ => 0)) 0 0
    | some j_star =>
        haveI : Nonempty (Fin M → Fin (N_cnt + 1)) := ⟨fun _ => ⟨0, Nat.succ_pos N_cnt⟩⟩
        let β_num_w : BitWord w_ram :=
          natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
        let β_den_w : BitWord w_ram :=
          natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
        CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl (Λ c j_star)
          step2Gates 0 0 postBitOps step2Qubits
          (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w
            (fun i => natToWord w_ram (m i).val)).val)


def structuralIdealCountLaw {M B_blk T : ℕ} {d_reg : Type} [Fintype d_reg] [DecidableEq d_reg]
    (P_comp N_cnt : ℕ) (Rbar : Fin M → HermitianMat d_reg ℂ) (b_star : ℝ)
    (ρ_data : MState (Fin B_blk → d_reg)) (p_bits : ℕ) (c : Fin (2 ^ (T * p_bits))) (j_star : Fin T) :
    ProbDistribution (Fin M → Fin (N_cnt + 1)) :=
  let β_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepBetaRaw T (gridVec T p_bits c) (⟨a, ha⟩ : Fin T).castSucc else 0
  let t_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepEffTime T b_star (gridVec T p_bits c) ⟨a, ha⟩ else 0
  let U_seq : Fin (j_star.val + 1) →
      Matrix (TwoBankSpace B_blk M P_comp d_reg) (TwoBankSpace B_blk M P_comp d_reg) ℂ := fun a =>
    unitaryEvol (twoBankPulseH B_blk (P := P_comp) (N := N_cnt) Rbar (decide (0 < a.val)) (β_seq a.val))
      (t_seq a.val)
  let Λ_ro := compBankReadoutPOVM (d_X := Fin B_blk → d_reg) M P_comp N_cnt
  ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
      (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))

private lemma structuralH3_paperLog_le_self {x : ℝ} (hx : 2 ≤ x) : paperLog x ≤ x := by
  rw [paperLog_eq_logb hx]
  have hx_le : x ≤ (2 : ℝ) ^ x := by
    set k : ℕ := Nat.floor x
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
    have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnat : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h1 : x ≤ (2 : ℝ) ^ k := by
      have hnatR : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hnatR; linarith only [hx_lt, hnatR]
    calc x ≤ (2 : ℝ) ^ k := h1
      _ = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
  calc Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ x) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith only [hx]) hx_le
    _ = x := Real.logb_rpow (by norm_num) (by norm_num)

private lemma structuralH3_clog2_le_self (k : ℕ) : Nat.clog 2 k ≤ k :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.le_of_lt Nat.lt_two_pow_self)

private lemma structuralH3_abs_avgBox_le :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ),
      BoxInt n f → BoxInt n (fun u => |f u|) →
      |avgBox n f| ≤ avgBox n (fun u => |f u|)
  | 0, _, _, _ => le_rfl
  | n + 1, f, hf, hf_abs => by
      simp only [avgBox]
      rw [abs_le]
      constructor
      · have hneg : -(avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|)) =
            avgBox n (fun u => ∫ x in (0 : ℝ)..1, -|f (Fin.snoc u x)|) := by
          rw [show -(avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|)) =
              (-1 : ℝ) * avgBox n (fun u => ∫ x in (0 : ℝ)..1, |f (Fin.snoc u x)|) by ring,
            ← avgBox_const_mul]
          refine avgBox_congr_Ioc fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
        rw [hneg]
        have hbox_neg : BoxInt n (fun u => ∫ x in (0 : ℝ)..1, -|f (Fin.snoc u x)|) := by
          have := boxInt_const_mul (-1 : ℝ) hf_abs.2
          refine boxInt_congr_Ioc this fun u _ => ?_
          rw [← intervalIntegral.integral_const_mul]; congr 1; funext x; ring
        refine avgBox_mono_Ioc hbox_neg hf.2 fun u hu => ?_
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.integral_mono_ae ((hf_abs.1 u hu).neg.1) (hf.1 u hu).1 ?_
        filter_upwards with x; exact neg_abs_le (f (Fin.snoc u x))
      · refine avgBox_mono_Ioc hf.2 hf_abs.2 fun u hu => ?_
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.integral_mono_ae (hf.1 u hu).1 (hf_abs.1 u hu).1 ?_
        filter_upwards with x; exact le_abs_self (f (Fin.snoc u x))

private lemma structuralH3_tvDist_le_one {α : Type} [Fintype α] (p q : ProbDistribution α) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have h1 : ∀ a : α, |(p a : ℝ) - (q a : ℝ)| ≤ (p a : ℝ) + (q a : ℝ) := fun a => by
    rw [abs_le]; constructor <;> linarith [prob_nonneg p a, prob_nonneg q a]
  calc (1 / 2 : ℝ) * ∑ a : α, |(p a : ℝ) - (q a : ℝ)|
      ≤ (1 / 2 : ℝ) * ∑ a : α, ((p a : ℝ) + (q a : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (by norm_num)
    _ = (1 / 2 : ℝ) * ((∑ a : α, (p a : ℝ)) + ∑ a : α, (q a : ℝ)) := by rw [Finset.sum_add_distrib]
    _ = 1 := by rw [p.normalized, q.normalized]; ring

/-- Domain reshaping equivalence `(Fin (B * h) → d) ≃ (Fin B → Fin h → d)`. -/
def structuralDomEquiv (B h : ℕ) (d : Type) : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) where
  toFun x a b := x (finProdFinEquiv (a, b))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply]

/-- Bundled exact parameter bounds for `sharpRetainedStageCosted` when `0 < ξ_stage < 1`,
    including sharp linear-in-`(M + L_ξ)` compression cutoff `P_comp` and Word-RAM width `w_ram`. -/
structure StructuralRetainedParamBounds (M X : ℕ) (T h_avg B_blk : ℕ) (b_star : ℝ)
    (N_cnt P_comp : ℕ) (α_max : ℝ) (r_sim m_sim p_bits w_ram : ℕ) (ξ_stage L_X L_ξ : ℝ) : Prop where
  hLX8 : 8 ≤ L_X
  hLX_le_Lξ : L_X ≤ L_ξ
  hLX_le_X : L_X ≤ (X : ℝ)
  hb_eq : b_star = 32768
  hT13 : 13 ≤ T
  hT_le : (T : ℝ) ≤ 5 * L_X
  hh1 : 1 ≤ h_avg
  hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X
  hB1 : 1 ≤ B_blk
  hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X
  hN1 : 1 ≤ N_cnt
  hN_le : (N_cnt : ℝ) ≤ (2 : ℝ) ^ 49 * L_X
  hα_le : α_max ≤ (2 : ℝ) ^ 48 * (M : ℝ) * L_X
  hr_le : (r_sim : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X
  hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ
  hp_le : (p_bits : ℝ) ≤ 200 * L_ξ
  hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X
  hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X
  hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X
  hP_pos : 0 < P_comp
  hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ)
  hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6
  hP_le : (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ)
  hw17 : 17 ≤ w_ram
  hN_lt_pow : N_cnt < 2 ^ w_ram
  hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram
  hw_le : (w_ram : ℝ) ≤ 2200 * L_X * L_ξ

private lemma structuralH3_compCutoff_bounds {M X T : ℕ} {ξ_stage L_X L_ξ : ℝ}
    (hM : 1 ≤ M) (hX256 : 256 ≤ X) (hT13 : 13 ≤ T) (hT_le : (T : ℝ) ≤ 5 * L_X)
    (hLX8 : 8 ≤ L_X) (hLX_le_X : L_X ≤ (X : ℝ)) (hLX_le_Lξ : L_X ≤ L_ξ)
    (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (hLξ_def : L_ξ = paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) :
    let P_comp := sharpCompCutoff M T ξ_stage
    0 < P_comp ∧
    (64 * 4096 : ℝ) * (32768 : ℝ) ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) ∧
    (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 ∧
    (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ) := by
  intro P_comp
  set P_half : ℕ := sharpCompCutoffHalf M T ξ_stage
  have hP_eq : P_comp = 2 * P_half := rfl
  have hPh16 : 16 ≤ P_half := by dsimp only [P_half, sharpCompCutoffHalf]; omega
  have hP_pos : 0 < P_comp := by omega
  have hP_ge : (64 * 4096 : ℝ) * (32768 : ℝ) ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) := by
    have hnat : 64 * 4096 * 32768 ^ 2 * M ≤ P_comp := by
      dsimp only [P_comp, sharpCompCutoff, sharpCompCutoffHalf]; omega
    have hcast : ((64 * 4096 * 32768 ^ 2 * M : ℕ) : ℝ) ≤ (P_comp : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  -- Error bound: `√P_comp ≤ 2^P_half` and `24 * T * (1 + 2*32768*√(4096 M)) / ξ_stage ≤ 2^P_half`
  have hP_err : (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 := by
    have h2Ph_pos : (0 : ℝ) < (2 : ℝ) ^ P_half := by positivity
    have hsqrtP_le : Real.sqrt (P_comp : ℝ) ≤ (2 : ℝ) ^ P_half := by
      have hnat : 2 * P_half ≤ 2 ^ P_half * 2 ^ P_half := by
        have h1 : P_half ≤ 2 ^ P_half := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : 2 ≤ 2 ^ P_half := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ P_half := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Nat.mul_le_mul h2 h1
      have hR : (P_comp : ℝ) ≤ ((2 : ℝ) ^ P_half) ^ 2 := by
        rw [hP_eq, sq]; exact_mod_cast hnat
      calc Real.sqrt (P_comp : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ P_half) ^ 2) := Real.sqrt_le_sqrt hR
        _ = (2 : ℝ) ^ P_half := Real.sqrt_sq h2Ph_pos.le
    have hsqrtP_ge1 : (1 : ℝ) ≤ Real.sqrt (P_comp : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hP_pos)
    have hfac_sqrt : 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ)) ≤
        Real.sqrt (P_comp : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) := by
      have hrew : 4096 * (P_comp : ℝ) * (M : ℝ) = (P_comp : ℝ) * (4096 * (M : ℝ)) := by ring
      rw [hrew, Real.sqrt_mul (Nat.cast_nonneg P_comp)]
      linarith only [hsqrtP_ge1]
    set A : ℝ := 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) / ξ_stage
    have hA_le : A ≤ (2 : ℝ) ^ P_half := by
      have hceil : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
      have hmax : (Nat.ceil A : ℝ) ≤ ((max 2 (Nat.ceil A) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 2 (Nat.ceil A)
      have hclog : (max 2 (Nat.ceil A) : ℕ) ≤ 2 ^ P_half := by
        have h1 := Nat.le_pow_clog one_lt_two (max 2 (Nat.ceil A))
        have h2 : Nat.clog 2 (max 2 (Nat.ceil A)) ≤ P_half := by
          dsimp only [P_half, sharpCompCutoffHalf, A]; omega
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
      have hclogR : ((max 2 (Nat.ceil A) : ℕ) : ℝ) ≤ (2 : ℝ) ^ P_half := by exact_mod_cast hclog
      exact (hceil.trans hmax).trans hclogR
    have h2neg : (2 : ℝ) ^ (-(P_comp : ℤ)) = ((2 : ℝ) ^ P_half)⁻¹ * ((2 : ℝ) ^ P_half)⁻¹ := by
      rw [_root_.zpow_neg, zpow_natCast, hP_eq, two_mul, pow_add, mul_inv]
    have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
    have hnum_nn : 0 ≤ 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)) := by positivity
    have hstep1 : Real.sqrt (P_comp : ℝ) * ((2 : ℝ) ^ P_half)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h2Ph_pos]; exact hsqrtP_le
    have hstep2 : (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) * ((2 : ℝ) ^ P_half)⁻¹ ≤
        ξ_stage / 24 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2Ph_pos]
      have hA' : 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) ≤ (2 : ℝ) ^ P_half * ξ_stage := by
        rwa [div_le_iff₀ hξ0] at hA_le
      linarith only [hA']
    calc (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
          (2 : ℝ) ^ (-(P_comp : ℤ))
        ≤ (T : ℝ) * (Real.sqrt (P_comp : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)))) *
            (((2 : ℝ) ^ P_half)⁻¹ * ((2 : ℝ) ^ P_half)⁻¹) := by
          rw [h2neg]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_sqrt hT_nn) (by positivity)
      _ = (Real.sqrt (P_comp : ℝ) * ((2 : ℝ) ^ P_half)⁻¹) *
            ((T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) * ((2 : ℝ) ^ P_half)⁻¹) := by ring
      _ ≤ 1 * (ξ_stage / 24) := mul_le_mul hstep1 hstep2 (by positivity) zero_le_one
      _ ≤ ξ_stage / 6 := by linarith only [hξ0]
  -- Linear upper bound: `P_comp ≤ 2^49 * (M + L_ξ)` (ZERO `M * log`!)
  have hP_le : (P_comp : ℝ) ≤ (2 : ℝ) ^ 49 * ((M : ℝ) + L_ξ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hX256_R : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
    set Q : ℝ := (M : ℝ) * (X : ℝ) / ξ_stage
    have hX_le_Q : (X : ℝ) ≤ Q := by
      dsimp only [Q]; rw [le_div_iff₀ hξ0]; nlinarith only [hM1, hX256_R, hξ0, hξ1]
    have hQ256 : 256 ≤ Q := by linarith only [hX256_R, hX_le_Q]
    have hLξ_eq : L_ξ = Real.logb 2 Q := by
      rw [hLξ_def, max_eq_right (by linarith only [hQ256])]; exact paperLog_eq_logb (by linarith only [hQ256])
    have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
    set A : ℝ := 24 * (T : ℝ) * (1 + 2 * 32768 * Real.sqrt (4096 * (M : ℝ))) / ξ_stage
    have hsqrtM : Real.sqrt (4096 * (M : ℝ)) ≤ 64 * (M : ℝ) := by
      have hsq : 4096 * (M : ℝ) ≤ (64 * (M : ℝ)) ^ 2 := by nlinarith only [hM1]
      calc Real.sqrt (4096 * (M : ℝ)) ≤ Real.sqrt ((64 * (M : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 64 * (M : ℝ) := Real.sqrt_sq (by linarith only [hM1])
    have hA_le_Q : A ≤ (2 : ℝ) ^ 30 * Q := by
      have hT_X : (T : ℝ) ≤ 5 * (X : ℝ) := by linarith only [hT_le, hLX_le_X]
      have hfac : 1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ)) ≤ (2 : ℝ) ^ 23 * (M : ℝ) := by
        linarith only [hM1, hsqrtM]
      have hnum : 24 * (T : ℝ) * (1 + 2 * (32768 : ℝ) * Real.sqrt (4096 * (M : ℝ))) ≤
          24 * (5 * (X : ℝ)) * ((2 : ℝ) ^ 23 * (M : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT_X (by norm_num)) hfac (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum hξ0.le
      have hrew : 24 * (5 * (X : ℝ)) * ((2 : ℝ) ^ 23 * (M : ℝ)) / ξ_stage =
          (120 * (2 : ℝ) ^ 23) * Q := by dsimp only [Q]; ring
      have hc : (120 * (2 : ℝ) ^ 23 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
      have hQ_nn : 0 ≤ Q := by linarith only [hQ256]
      calc A ≤ (120 * (2 : ℝ) ^ 23) * Q := by dsimp only [A]; linarith only [hdiv, hrew]
        _ ≤ (2 : ℝ) ^ 30 * Q := mul_le_mul_of_nonneg_right hc hQ_nn
    have hmax_le : ((max 2 (Nat.ceil A) : ℕ) : ℝ) ≤ (2 : ℝ) ^ 31 * Q := by
      rw [Nat.cast_max, Nat.cast_ofNat]
      refine max_le (by linarith only [hQ256]) ?_
      have hAnn : 0 ≤ A := by dsimp only [A]; positivity
      have hc := Nat.ceil_lt_add_one hAnn
      linarith only [hc, hA_le_Q, hQ256]
    have hclog_le : (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ) ≤ 10 * L_ξ := by
      have hpos : (0 : ℝ) < ((max 2 (Nat.ceil A) : ℕ) : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (le_max_left 2 _)
      have h2Q : 2 ≤ (2 : ℝ) ^ 31 * Q := by linarith only [hQ256]
      calc (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ)
          ≤ 2 * paperLog ((max 2 (Nat.ceil A) : ℕ) : ℝ) := clog_two_le_two_mul_paperLog _
        _ ≤ 2 * paperLog ((2 : ℝ) ^ 31 * Q) :=
            mul_le_mul_of_nonneg_left (paperLog_mono hpos hmax_le) (by norm_num)
        _ = 2 * Real.logb 2 ((2 : ℝ) ^ 31 * Q) := by rw [paperLog_eq_logb h2Q]
        _ = 2 * (31 + L_ξ) := by
            rw [Real.logb_mul (by norm_num) (by linarith only [hQ256]),
              Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
        _ ≤ 10 * L_ξ := by linarith only [hLξ8]
    have hP_cast : (P_comp : ℝ) =
        2 * ((32 * 4096 * (32768 : ℝ) ^ 2) * (M : ℝ) + (Nat.clog 2 (max 2 (Nat.ceil A)) : ℝ) + 16) := by
      dsimp only [P_comp, sharpCompCutoff, sharpCompCutoffHalf, A]; push_cast; ring
    rw [hP_cast]
    have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith only [hclog_le, hLξ8, hM_nn]
  exact ⟨hP_pos, hP_ge, hP_err, hP_le⟩

/-- Exact parameter bounds for `sharpRetainedStageCosted` when `0 < ξ_stage < 1`. -/
lemma structural_retained_stage_param_bounds {M X : ℕ} {ξ_stage : ℝ}
    (hM : 1 ≤ M) (hX256 : 256 ≤ X) (hξ0 : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T : ℕ := keepSteps (X : ℝ)
    let h_avg : ℕ := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk : ℕ := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star : ℝ := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt : ℕ := keepCounterCutoff T b_star
    let P_comp : ℕ := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    StructuralRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim p_bits w_ram
      ξ_stage L_X L_ξ := by
  intro η T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim K_p p_extra p_bits w_ram L_X L_ξ
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hX256_R : (256 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX256
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLX_eq : L_X = Real.logb 2 (X : ℝ) := paperLog_eq_logb hX2
  have hLX8 : 8 ≤ L_X := by
    rw [hLX_eq]
    have h256 : Real.logb 2 (256 : ℝ) = 8 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two]; norm_num
    rw [← h256]; exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hX256_R
  set Q : ℝ := (M : ℝ) * (X : ℝ) / ξ_stage
  have hX_le_Q : (X : ℝ) ≤ Q := by
    dsimp only [Q]; rw [le_div_iff₀ hξ0]; nlinarith only [hM1, hX256_R, hξ0, hξ1]
  have hQ256 : 256 ≤ Q := by linarith only [hX256_R, hX_le_Q]
  have hQ2_le : Q ≤ Q ^ 2 := by nlinarith only [hQ256]
  have hQ3_le : Q ≤ Q ^ 3 := by nlinarith only [hQ2_le, hQ256]
  have hmax_eq : max (2 : ℝ) Q = Q := max_eq_right (by linarith only [hQ256])
  have hLX_le_Lξ : L_X ≤ L_ξ := by
    dsimp only [L_X, L_ξ]; rw [hmax_eq]
    exact paperLog_mono (by linarith only [hX256_R]) hX_le_Q
  have hLξ_eq : L_ξ = Real.logb 2 Q := by
    dsimp only [L_ξ]; rw [hmax_eq]; exact paperLog_eq_logb (by linarith only [hQ256])
  have hLξ8 : 8 ≤ L_ξ := by linarith only [hLX8, hLX_le_Lξ]
  have hLX_le_X : L_X ≤ (X : ℝ) := structuralH3_paperLog_le_self hX2
  have hsqrt4096 : Real.sqrt 4096 = 64 := by
    rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hη_eq : η = 1 / 128 := by dsimp only [η]; norm_num
  have hb_eq : b_star = 32768 := by
    dsimp only [b_star]; rw [hsqrt4096, hη_eq]
    rw [min_eq_left (by nlinarith only [hM1, hX256_R])]; norm_num
  have hT_bds := keepSteps_bounds hX2
  have hT13 : 13 ≤ T := hT_bds.1
  have hT_le : (T : ℝ) ≤ 5 * L_X := by rw [hLX_eq] at hLX8 ⊢; linarith only [hT_bds.2.1, hLX8]
  have hh1 : 1 ≤ h_avg := Nat.ceil_pos.mpr (by dsimp only [η]; positivity)
  have hh_le : (h_avg : ℝ) ≤ (2 : ℝ) ^ 14 * L_X := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 20 * (T : ℝ) / η by dsimp only [η]; positivity)
    dsimp only [h_avg]; rw [hη_eq] at hc ⊢; linarith only [hc, hT_le, hLX8]
  have hB1 : 1 ≤ B_blk := Nat.ceil_pos.mpr (by positivity)
  have hB_le : (B_blk : ℝ) ≤ (2 : ℝ) ^ 19 * L_X := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 + 65536 * (T : ℝ) by positivity)
    dsimp only [B_blk]; linarith only [hc, hT_le, hLX8]
  have hN_eq : N_cnt = 2 ^ 48 + 16 * T := by
    dsimp only [N_cnt, keepCounterCutoff]; rw [hb_eq]
    have hc : Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2) = 2 ^ 48 := by
      have : (64 * 4096 * (32768 : ℝ) ^ 2 : ℝ) = ((2 ^ 48 : ℕ) : ℝ) := by norm_num
      rw [this, Nat.ceil_natCast]
    rw [hc]
  have hN1 : 1 ≤ N_cnt := by rw [hN_eq]; omega
  have hN_le : (N_cnt : ℝ) ≤ (2 : ℝ) ^ 49 * L_X := by
    rw [hN_eq]; push_cast; linarith only [hT_le, hLX8]
  have hsqrt_N : Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) ≤ (2 : ℝ) ^ 29 * L_X := by
    have hsq : (4096 : ℝ) * (N_cnt : ℝ) ≤ ((2 : ℝ) ^ 29 * L_X) ^ 2 := by
      have h1 : (4096 : ℝ) * (N_cnt : ℝ) = (2 : ℝ) ^ 60 + 65536 * (T : ℝ) := by
        rw [hN_eq]; push_cast; ring
      rw [h1]
      have hL2 : 64 ≤ L_X ^ 2 := by nlinarith only [hLX8]
      have hT_sq : 65536 * (T : ℝ) ≤ (2 : ℝ) ^ 20 * L_X ^ 2 := by nlinarith only [hT_le, hLX8]
      have hsq_id : ((2 : ℝ) ^ 29 * L_X) ^ 2 = (2 : ℝ) ^ 58 * L_X ^ 2 := by ring
      linarith only [hL2, hT_sq, hsq_id]
    calc Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ))
        ≤ Real.sqrt (((2 : ℝ) ^ 29 * L_X) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (2 : ℝ) ^ 29 * L_X := Real.sqrt_sq (by linarith only [hLX8])
  have hα_le : α_max ≤ (2 : ℝ) ^ 48 * (M : ℝ) * L_X := by
    dsimp only [α_max]; rw [hb_eq]
    have h1 : 4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) ≤ (2 : ℝ) ^ 46 * L_X := by
      calc 4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ))
          ≤ 4 * 32768 * ((2 : ℝ) ^ 29 * L_X) := mul_le_mul_of_nonneg_left hsqrt_N (by norm_num)
        _ = (2 : ℝ) ^ 46 * L_X := by norm_num; ring
    have h2 : (32768 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 30 * L_X := by linarith only [hLX8]
    have h3 : 2 * (M : ℝ) * (4 * (32768 : ℝ) * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + 32768 ^ 2) ≤
        2 * (M : ℝ) * (((2 : ℝ) ^ 46 + (2 : ℝ) ^ 30) * L_X) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by linarith only [hM1])
    have h4 : (2 : ℝ) ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    have hML_pos : 0 ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    linarith only [h3, h4, hML_pos]
  have hr_le : (r_sim : ℝ) ≤ (2 : ℝ) ^ 50 * (M : ℝ) * L_X := by
    dsimp only [r_sim]
    have hα_nn : 0 ≤ 2 * α_max := by dsimp only [α_max]; rw [hb_eq]; positivity
    have hc : (Nat.ceil (2 * α_max) : ℝ) < 2 * α_max + 1 := Nat.ceil_lt_add_one hα_nn
    have hML1 : (1 : ℝ) ≤ (M : ℝ) * L_X := by nlinarith only [hM1, hLX8]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hML1]) (by linarith only [hc, hα_le, hML1])
  have hLX_le_Q : L_X ≤ Q := hLX_le_X.trans hX_le_Q
  have hML_le_Q : (M : ℝ) * L_X / ξ_stage ≤ Q := by
    dsimp only [Q]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLX_le_X (by linarith only [hM1])) hξ0.le
  have hm_le : (m_sim : ℝ) ≤ (2 : ℝ) ^ 7 * L_ξ := by
    dsimp only [m_sim]
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    have hrpos : (0 : ℝ) < (r_sim : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))
    have harg_pos : 0 < 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) := by positivity
    have harg_le : 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) ≤ (2 : ℝ) ^ 57 * Q ^ 2 := by
      have hrew : 4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))) = 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage := by
        field_simp [hξ0.ne', hTpos.ne']; ring
      rw [hrew]
      have hprod : 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage ≤
          24 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) / ξ_stage := by
        refine div_le_div_of_nonneg_right ?_ hξ0.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hr_le (Nat.cast_nonneg _)
          (by linarith only [hLX8])
      have hprod2 : 24 * (5 * L_X) * ((2 : ℝ) ^ 50 * (M : ℝ) * L_X) / ξ_stage =
          (120 * (2 : ℝ) ^ 50) * (L_X * ((M : ℝ) * L_X / ξ_stage)) := by ring
      have hmulQ : L_X * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 2 := by
        rw [sq]; exact mul_le_mul hLX_le_Q hML_le_Q
          (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le)
          (by linarith only [hQ256])
      calc 24 * (T : ℝ) * (r_sim : ℝ) / ξ_stage
          ≤ (120 * (2 : ℝ) ^ 50) * (L_X * ((M : ℝ) * L_X / ξ_stage)) := by linarith only [hprod, hprod2]
        _ ≤ (2 : ℝ) ^ 57 * Q ^ 2 := mul_le_mul (by norm_num) hmulQ
            (mul_nonneg (by linarith only [hLX8])
              (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le))
            (by norm_num)
    have hlog_le : Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ)))) ≤ 57 + 2 * L_ξ := by
      calc Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))
          ≤ Real.logb 2 ((2 : ℝ) ^ 57 * Q ^ 2) := Real.logb_le_logb_of_le one_lt_two harg_pos harg_le
        _ = Real.logb 2 ((2 : ℝ) ^ 57) + Real.logb 2 (Q ^ 2) :=
            Real.logb_mul (by norm_num) (pow_ne_zero 2 (by linarith only [hQ256]))
        _ = 57 + 2 * L_ξ := by
            rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
    have h2log_le : 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ)))) ≤ 114 + 4 * L_ξ := by
      linarith only [hlog_le]
    have hceil_le : (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))) : ℝ) ≤
        (2 : ℝ) ^ 7 * L_ξ := by
      by_cases hnn : 0 ≤ 2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))
      · have hc := Nat.ceil_lt_add_one hnn; linarith only [hc, h2log_le, hLξ8]
      · push Not at hnn
        rw [Nat.ceil_eq_zero.mpr hnn.le, Nat.cast_zero]; linarith only [hLξ8]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hLξ8]) hceil_le
  have hp_le : (p_bits : ℝ) ≤ 200 * L_ξ := by
    have hinv_le_Q : L_X / ξ_stage ≤ Q :=
      (div_le_div_of_nonneg_right (by nlinarith only [hM1, hLX8]) hξ0.le).trans hML_le_Q
    have hKp_nn : 0 ≤ K_p := by dsimp only [K_p]; rw [hb_eq]; positivity
    have hL2Q : L_X ^ 2 ≤ Q ^ 2 := by nlinarith only [hLX_le_Q, hLX8]
    have hT2 : (T : ℝ) ^ 2 ≤ 25 * L_X ^ 2 := by nlinarith only [hT_le, Nat.cast_nonneg (α := ℝ) T, hLX8]
    have hKp_le : K_p ≤ (2 : ℝ) ^ 75 * Q ^ 3 := by
      dsimp only [K_p]; rw [hb_eq]
      have h1 : (T : ℝ) ≤ 5 * Q ^ 3 := by linarith only [hT_le, hLX_le_Q, hQ3_le]
      have h2 : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ (2 : ℝ) ^ 57 * Q ^ 3 := by
        have h1N : ((1 + N_cnt : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by push_cast; linarith only [hN_le, hLX8]
        have hprod : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤
            3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage := by
          refine div_le_div_of_nonneg_right ?_ hξ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) h1N (Nat.cast_nonneg _) (by positivity)
        have hrew : 3 * (25 * L_X ^ 2) * ((2 : ℝ) ^ 50 * L_X) / ξ_stage =
            (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by ring
        have hQ3 : L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 3 := by
          calc L_X ^ 2 * (L_X / ξ_stage) ≤ Q ^ 2 * Q :=
                mul_le_mul hL2Q hinv_le_Q (div_nonneg (by linarith only [hLX8]) hξ0.le) (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage
            ≤ (75 * (2 : ℝ) ^ 50) * (L_X ^ 2 * (L_X / ξ_stage)) := by linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 57 * Q ^ 3 := mul_le_mul (by norm_num) hQ3
              (mul_nonneg (sq_nonneg L_X) (div_nonneg (by linarith only [hLX8]) hξ0.le)) (by norm_num)
      have h3 : 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage ≤ (2 : ℝ) ^ 74 * Q ^ 3 := by
        have hprod : 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage ≤
            42 * (25 * L_X ^ 2) * 32768 * ((2 : ℝ) ^ 48 * (M : ℝ) * L_X) / ξ_stage := by
          refine div_le_div_of_nonneg_right ?_ hξ0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (by norm_num)) (by norm_num))
            hα_le (by dsimp only [α_max]; rw [hb_eq]; positivity) (by positivity)
        have hrew : 42 * (25 * L_X ^ 2) * 32768 * ((2 : ℝ) ^ 48 * (M : ℝ) * L_X) / ξ_stage =
            (1050 * 32768 * (2 : ℝ) ^ 48) * (L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage)) := by ring
        have hQ3 : L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 3 := by
          calc L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage) ≤ Q ^ 2 * Q :=
                mul_le_mul hL2Q hML_le_Q
                  (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le) (sq_nonneg Q)
            _ = Q ^ 3 := by ring
        calc 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage
            ≤ (1050 * 32768 * (2 : ℝ) ^ 48) * (L_X ^ 2 * ((M : ℝ) * L_X / ξ_stage)) := by
              linarith only [hprod, hrew]
          _ ≤ (2 : ℝ) ^ 74 * Q ^ 3 := mul_le_mul (by norm_num) hQ3
              (mul_nonneg (sq_nonneg L_X)
                (div_nonneg (mul_nonneg (by linarith only [hM1]) (by linarith only [hLX8])) hξ0.le)) (by norm_num)
      have hQ3_nn : 0 ≤ Q ^ 3 := by linarith only [hQ256, hQ3_le]
      linarith only [h1, h2, h3, hQ3_nn]
    have hceil_pos : (0 : ℝ) < (Nat.ceil K_p : ℝ) := by
      have : 1 ≤ Nat.ceil K_p := Nat.ceil_pos.mpr (by dsimp only [K_p]; rw [hb_eq]; positivity)
      exact_mod_cast this
    have hceil_le : (Nat.ceil K_p : ℝ) ≤ (2 : ℝ) ^ 76 * Q ^ 3 := by
      have hc := Nat.ceil_lt_add_one hKp_nn
      have hQ3_ge : 256 ≤ Q ^ 3 := by linarith only [hQ256, hQ3_le]
      linarith only [hc, hKp_le, hQ3_ge]
    have hclog_le : (Nat.clog 2 (Nat.ceil K_p) : ℝ) ≤ 2 * (76 + 3 * L_ξ) := by
      have h2Q3 : 2 ≤ (2 : ℝ) ^ 76 * Q ^ 3 := by linarith only [hQ256, hQ3_le]
      calc (Nat.clog 2 (Nat.ceil K_p) : ℝ)
          ≤ 2 * paperLog (Nat.ceil K_p : ℝ) := clog_two_le_two_mul_paperLog _
        _ ≤ 2 * paperLog ((2 : ℝ) ^ 76 * Q ^ 3) :=
            mul_le_mul_of_nonneg_left (paperLog_mono hceil_pos hceil_le) (by norm_num)
        _ = 2 * Real.logb 2 ((2 : ℝ) ^ 76 * Q ^ 3) := by rw [paperLog_eq_logb h2Q3]
        _ = 2 * (76 + 3 * L_ξ) := by
            rw [Real.logb_mul (by norm_num) (pow_ne_zero 3 (by linarith only [hQ256])),
              Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, hLξ_eq]; ring
    have hp_ex : (p_extra : ℝ) ≤ 26 * L_ξ := by
      dsimp only [p_extra]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hLξ8]) (by linarith only [hclog_le, hLξ8])
    dsimp only [p_bits]; push_cast; linarith only [hT_le, hLX_le_Lξ, hp_ex]
  have hlogL : Real.logb 2 L_X ≤ L_X := by
    have := structuralH3_paperLog_le_self (by linarith only [hLX8] : (2 : ℝ) ≤ L_X)
    rwa [paperLog_eq_logb (by linarith only [hLX8])] at this
  have hclog_N : (Nat.clog 2 (N_cnt + 1) : ℝ) ≤ 102 * L_X := by
    have hpos : (0 : ℝ) < ((N_cnt + 1 : ℕ) : ℝ) := by positivity
    have hle : ((N_cnt + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 50 * L_X := by push_cast; linarith only [hN_le, hLX8]
    have hpl : paperLog ((2 : ℝ) ^ 50 * L_X) = 50 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 (N_cnt + 1) : ℝ)
        ≤ 2 * paperLog ((N_cnt + 1 : ℕ) : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 50 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hle) (by norm_num)
      _ = 2 * (50 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 102 * L_X := by linarith only [hlogL, hLX8]
  have hclog_B : (Nat.clog 2 B_blk : ℝ) ≤ 40 * L_X := by
    have hpos : (0 : ℝ) < (B_blk : ℝ) := by exact_mod_cast (show 0 < B_blk by omega)
    have hpl : paperLog ((2 : ℝ) ^ 19 * L_X) = 19 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 B_blk : ℝ)
        ≤ 2 * paperLog (B_blk : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 19 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hB_le) (by norm_num)
      _ = 2 * (19 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 40 * L_X := by linarith only [hlogL, hLX8]
  have hclog_h : (Nat.clog 2 h_avg : ℝ) ≤ 30 * L_X := by
    have hpos : (0 : ℝ) < (h_avg : ℝ) := by exact_mod_cast (show 0 < h_avg by omega)
    have hpl : paperLog ((2 : ℝ) ^ 14 * L_X) = 14 + Real.logb 2 L_X := by
      rw [paperLog_eq_logb (by linarith only [hLX8]), Real.logb_mul (by norm_num) (by linarith only [hLX8]),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    calc (Nat.clog 2 h_avg : ℝ)
        ≤ 2 * paperLog (h_avg : ℝ) := clog_two_le_two_mul_paperLog _
      _ ≤ 2 * paperLog ((2 : ℝ) ^ 14 * L_X) := mul_le_mul_of_nonneg_left (paperLog_mono hpos hh_le) (by norm_num)
      _ = 2 * (14 + Real.logb 2 L_X) := by rw [hpl]
      _ ≤ 30 * L_X := by linarith only [hlogL, hLX8]
  obtain ⟨hP_pos, hP_ge_32, hP_err_32, hP_le⟩ :=
    structuralH3_compCutoff_bounds hM hX256 hT13 hT_le hLX8 hLX_le_X hLX_le_Lξ hξ0 hξ1 rfl
  have hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ) := by rwa [hb_eq]
  have hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6 := by rwa [hb_eq]
  have hw17 : 17 ≤ w_ram := le_max_left 17 _
  have hN_lt_pow : N_cnt < 2 ^ w_ram := by
    have h1 : N_cnt < N_cnt + 1 := Nat.lt_succ_self N_cnt
    have h2 : N_cnt + 1 ≤ 2 ^ Nat.clog 2 (N_cnt + 1) := Nat.le_pow_clog one_lt_two (N_cnt + 1)
    have h3 : Nat.clog 2 (N_cnt + 1) ≤ w_ram :=
      (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right 17 _))
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.pow_le_pow_right (by norm_num) h3)
  have hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram :=
    (le_max_right _ _).trans (le_max_right 17 _)
  have hw_le : (w_ram : ℝ) ≤ 2200 * L_X * L_ξ := by
    dsimp only [w_ram, sharpRamWordBits]
    rw [Nat.cast_max, Nat.cast_max]
    have h17 : ((17 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by push_cast; nlinarith only [hLX8, hLξ8]
    have hcN : ((Nat.clog 2 (N_cnt + 1) + 1 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by
      push_cast; nlinarith only [hclog_N, hLX8, hLξ8]
    have hbet : ((12 * T + 2 * T * (p_bits + 1) + 1 : ℕ) : ℝ) ≤ 2200 * L_X * L_ξ := by
      push_cast
      have hTp : (T : ℝ) * (p_bits : ℝ) ≤ 1000 * L_X * L_ξ := by
        calc (T : ℝ) * (p_bits : ℝ) ≤ (5 * L_X) * (200 * L_ξ) :=
              mul_le_mul hT_le hp_le (Nat.cast_nonneg _) (by linarith only [hLX8])
          _ = 1000 * L_X * L_ξ := by ring
      nlinarith only [hT_le, hTp, hLX8, hLξ8]
    exact max_le h17 (max_le hcN hbet)
  exact ⟨hLX8, hLX_le_Lξ, hLX_le_X, hb_eq, hT13, hT_le, hh1, hh_le, hB1, hB_le,
    hN1, hN_le, hα_le, hr_le, hm_le, hp_le, hclog_N, hclog_B, hclog_h,
    hP_pos, hP_ge, hP_err, hP_le, hw17, hN_lt_pow, hbeta_le_w, hw_le⟩

private lemma structuralH3_keepSeedStageProto_law_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (h B T N : ℕ) (R : Fin M → HermitianMat d ℂ) (b_star : ℝ)
    (σ : PeelingSigns M) (ω : MState d) (u : Fin T → ℝ) :
    let Rbar : Fin M → HermitianMat (Fin h → d) ℂ := fun i => avgRegisterOp h (R i)
    let ρ_init : MState (KeepSpace B M T N (Fin h → d)) :=
      (productMState (productMState ω h) B) ⊗ᴹ MState.pure (keepCounterKet0 T M N)
    let ρ_final : MState (KeepSpace B M T N (Fin h → d)) :=
      mstateConj (keepPrefixUnitary B Rbar (N := N) b_star u T le_rfl)
        (keepPrefixUnitary_unitary B Rbar (N := N) b_star u T le_rfl) ρ_init
    AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω =
      match keepCrossing T b_star u with
      | some j_star =>
          probMap (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j_star.succ) m 0))
            ((keepCountPOVM (B := B) (d_reg := Fin h → d) j_star).measure ρ_final)
      | none => ProbDistribution.constant (nextPeelingSigns σ (fun _ => 0)) := by
  intro Rbar ρ_init ρ_final
  ext σ'
  have hpt : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedProto h B T N R b_star u)
          (AdaptiveBatchProtocol.iidSupply ω))
        (fun tr => if nextPeelingSigns σ (AdaptiveBatchProtocol.transcriptOut tr) = σ' then (1 : ℝ) else 0) := by
    have h1 : (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h B T N R b_star σ u) ω σ' : ℝ) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw (keepSeedStageProto h B T N R b_star σ u)
            (AdaptiveBatchProtocol.iidSupply ω))
          (fun tr => if AdaptiveBatchProtocol.transcriptOut tr = σ' then (1 : ℝ) else 0) := by
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw probMap probExpect
      change ∑ tr ∈ Finset.univ.filter (fun tr => AdaptiveBatchProtocol.transcriptOut tr = σ'),
        (AdaptiveBatchProtocol.transcriptLaw _ _ tr : ℝ) = _
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun _ _ => by split_ifs with h <;> simp [h]
    rw [h1]
    exact probExpect_transcriptLaw_protoMapOut (nextPeelingSigns σ)
      (keepSeedProto h B T N R b_star u) (AdaptiveBatchProtocol.iidSupply ω)
      (fun s => if s = σ' then (1 : ℝ) else 0)
  rw [hpt, keepSeedProto_exp_eq (f := fun v => if nextPeelingSigns σ v = σ' then (1 : ℝ) else 0)]
  dsimp only [Rbar, ρ_init, ρ_final]
  cases keepCrossing T b_star u with
  | none =>
      by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ' <;> simp [hEq, ProbDistribution.constant]
  | some j_star =>
      rw [probMap_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp

/-- Helper: `avgBox T badSum ≤ ξ_stage / 3` for the crossing & threshold bands. -/
private lemma structuralH3_stage_badSum_avg_le {T N_cnt : ℕ} {b_star Δ_β ξ_stage : ℝ}
    (hb_eq : b_star = 32768) (hΔ_nn : 0 ≤ Δ_β) (hΔ_le1 : Δ_β ≤ 1)
    (hΔ_bd : (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) ≤ ξ_stage / 3) :
    avgBox T (fun u =>
      ∑ j : Fin T,
        ((if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
         ∑ m : Fin N_cnt,
           (if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0))) ≤
      ξ_stage / 3 := by
  have hbox_band : ∀ (j : Fin T) (τ : ℝ),
      BoxInt T (fun u => if |keepBetaRaw T u j.succ - τ| ≤ Δ_β then (1 : ℝ) else 0) := fun j τ => by
    have hm_beta : Measurable (fun u : Fin T → ℝ => keepBetaRaw T u j.succ) := by
      unfold keepBetaRaw
      exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
        measurable_const.mul ((measurable_pi_apply _).pow_const 2))
    exact boxInt_of_measurable_bounded
      (Measurable.ite (measurableSet_le ((hm_beta.sub measurable_const).norm) measurable_const)
        measurable_const measurable_const)
      zero_le_one fun u _ => by split_ifs <;> simp
  rw [avgBox_finset_sum Finset.univ _ fun j _ =>
    boxInt_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _)]
  have hper_j : ∀ j : Fin T,
      avgBox T (fun u =>
        (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
        ∑ m : Fin N_cnt,
          if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) ≤
      ((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64) := by
    intro j
    rw [avgBox_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _),
      avgBox_finset_sum Finset.univ _ fun m _ => hbox_band j _]
    have hb_term : avgBox T (fun u => if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) ≤
        Δ_β / 64 := by
      have h1 := avgBox_keepBetaRaw_band_le j (τ := b_star) (by linarith) hΔ_nn (by linarith)
      exact h1.trans (by rw [hb_eq]; linarith)
    have hm_term : ∀ m : Fin N_cnt,
        avgBox T (fun u => if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) ≤
        Δ_β / 64 := by
      intro m
      have hsqrt1 : 1 ≤ Real.sqrt ((m.val + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m.val)
      have hτ256 : 256 ≤ 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ) := by linarith
      have h1 := avgBox_keepBetaRaw_band_le j (τ := 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ))
        (by linarith) hΔ_nn (by linarith)
      have h2 : 4 * Δ_β / (256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)) ≤ Δ_β / 64 := by
        rw [div_le_div_iff₀ (by linarith only [hτ256]) (by norm_num)]; nlinarith only [hΔ_nn, hτ256]
      exact h1.trans h2
    calc _ ≤ Δ_β / 64 + ∑ _m : Fin N_cnt, (Δ_β / 64) :=
          add_le_add hb_term (Finset.sum_le_sum fun m _ => hm_term m)
      _ = ((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]; ring
  calc ∑ j : Fin T, _ ≤ ∑ _j : Fin T, (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) :=
        Finset.sum_le_sum fun j _ => hper_j j
    _ = (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * (Δ_β / 64)) := by simp
    _ ≤ ξ_stage / 3 := hΔ_bd

/-- Helper: per-cell clean 2-bank simulation + multi-pulse compression + exact Word-RAM TV bound (`≤ ξ_stage / 3`). -/
private lemma structuralH3_stage_cell_sim_tv_le {M T N_cnt P_comp B_blk p_bits w_ram : ℕ}
    {d_reg : Type}
    [Fintype d_reg] [DecidableEq d_reg] [NeZero M] [NeZero B_blk]
    (_hM_pos : 0 < M) (hT1 : 1 ≤ T) (_hN_pos : 0 < N_cnt) (hB_pos : 0 < B_blk) (hP_pos : 0 < P_comp)
    (Rbar : Fin M → HermitianMat d_reg ℂ) (hRbar_bounds : ∀ i, 0 ≤ Rbar i ∧ Rbar i ≤ 1)
    {b_star ξ_stage : ℝ} (hb1 : 1 ≤ b_star)
    (hP_ge : (64 * 4096 : ℝ) * b_star ^ 2 * (M : ℝ) ≤ (P_comp : ℝ))
    (hP_err : (T : ℝ) * (1 + 2 * b_star * Real.sqrt (4096 * (P_comp : ℝ) * (M : ℝ))) *
      (2 : ℝ) ^ (-(P_comp : ℤ)) ≤ ξ_stage / 6)
    (hw17 : 17 ≤ w_ram) (hN_lt_pow : N_cnt < 2 ^ w_ram)
    (hbeta_le_w : 12 * T + 2 * T * (p_bits + 1) + 1 ≤ w_ram)
    (σ : PeelingSigns M) (ρ_data : MState (Fin B_blk → d_reg))
    (c : Fin (2 ^ (T * p_bits))) (j_star : Fin T)
    (hcr : keepCrossing T b_star (gridVec T p_bits c) = some j_star)
    (counts : ProbDistribution (Fin M → Fin (N_cnt + 1)))
    (hclean_tv : tvDist counts (structuralIdealCountLaw P_comp N_cnt Rbar b_star ρ_data p_bits c j_star) ≤ ξ_stage / 6) :
    let β_num_w : BitWord w_ram :=
      natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
    let β_den_w : BitWord w_ram := natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
    tvDist
      (probMap
        (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w (fun i => natToWord w_ram (m i).val)).val)
        counts)
      (probMap (fun m => nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0))
        ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
          (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))))) ≤ ξ_stage / 3 := by
  intro β_num_w β_den_w
  have hram_eq :
      (fun m : Fin M → Fin (N_cnt + 1) =>
        (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w (fun i => natToWord w_ram (m i).val)).val) =
      (fun m : Fin M → Fin (N_cnt + 1) =>
        nextPeelingSigns σ (keepEstVal (keepBetaRaw T (gridVec T p_bits c) j_star.succ) m 0)) := by
    funext m
    have hdiv := keepBetaRaw_gridVec_eq_div T p_bits c (j_star.val + 1) j_star.isLt
    have hnum_lt : keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt < 2 ^ w_ram :=
      lt_of_lt_of_le (keepBetaNum_lt_pow T p_bits _ (j_star.val + 1) j_star.isLt)
        (Nat.pow_le_pow_right (by norm_num) hbeta_le_w)
    have hden_lt : keepBetaDen T p_bits (j_star.val + 1) < 2 ^ w_ram :=
      lt_of_lt_of_le (keepBetaDen_lt_pow T p_bits (j_star.val + 1) j_star.isLt)
        (Nat.pow_le_pow_right (by norm_num) hbeta_le_w)
    rw [ramKeepPeelingUpdate_eq_nextPeelingSigns σ
      (keepBetaNum_pos T p_bits _ (j_star.val + 1) j_star.isLt)
      (keepBetaDen_pos T p_bits (j_star.val + 1))
      hw17 hnum_lt hden_lt hN_lt_pow m, ← hdiv]; rfl
  rw [hram_eq]
  refine (tvDist_probMap_le _ _ _).trans ?_
  let β_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepBetaRaw T (gridVec T p_bits c) (⟨a, ha⟩ : Fin T).castSucc else 0
  let t_seq : ℕ → ℝ := fun a =>
    if ha : a < T then keepEffTime T b_star (gridVec T p_bits c) ⟨a, ha⟩ else 0
  let U_seq : Fin (j_star.val + 1) →
      Matrix (TwoBankSpace B_blk M P_comp d_reg) (TwoBankSpace B_blk M P_comp d_reg) ℂ := fun a =>
    unitaryEvol (twoBankPulseH B_blk (P := P_comp) (N := N_cnt) Rbar (decide (0 < a.val)) (β_seq a.val))
      (t_seq a.val)
  let Λ_ro := compBankReadoutPOVM (d_X := Fin B_blk → d_reg) M P_comp N_cnt
  have htri_2b := tvDist_triangle
    counts
    ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
      (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
    ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
      (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
        (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
        (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))))
  have hcomp_tv :
      tvDist
        ((idealTwoBankSeqPOVM (zeroBankKet M P_comp) (j_star.val + 1) U_seq (fun _ => unitaryEvol_unitary _ _) Λ_ro).measure
          (ρ_data ⊗ᴹ MState.pure (zeroBankKet M P_comp)))
        ((keepCountPOVM (B := B_blk) (d_reg := d_reg) j_star).measure
          (mstateConj (keepPrefixUnitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (keepPrefixUnitary_unitary B_blk Rbar (N := N_cnt) b_star (gridVec T p_bits c) T le_rfl)
            (ρ_data ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt)))) ≤ ξ_stage / 6 := by
    rw [idealTwoBankSeqPOVM_measure,
      idealTwoBankSeqState_measure_eq_twoBankRun_punit B_blk Rbar β_seq t_seq ρ_data (j_star.val + 1),
      ← uncompressedTLayer_punit_measure_eq_keepPrefix B_blk Rbar b_star (gridVec T p_bits c) hcr ρ_data]
    have hsched : ∀ a < j_star.val + 1,
        0 ≤ β_seq a ∧ β_seq a ≤ b_star ∧ 0 ≤ t_seq a ∧ t_seq a ≤ 1 := by
      intro a ha
      have haT : a < T := lt_of_lt_of_le ha j_star.isLt
      have hβa : β_seq a = keepBetaRaw T (gridVec T p_bits c) (⟨a, haT⟩ : Fin T).castSucc :=
        dite_eq_left haT
      have hta : t_seq a = keepEffTime T b_star (gridVec T p_bits c) ⟨a, haT⟩ :=
        dite_eq_left haT
      have hact_jstar : keepActive T b_star (gridVec T p_bits c) j_star :=
        (keepCrossing_eq_some_iff.mp hcr).1
      have hact_a : keepActive T b_star (gridVec T p_bits c) ⟨a, haT⟩ := fun l hl =>
        hact_jstar l (lt_of_lt_of_le hl (by dsimp only; omega))
      rw [hβa, hta]
      refine ⟨(keepBetaRaw_pos (fun j => gridMid_pos p_bits _) _).le,
        (keepActive_lt_bstar hT1 hb1 hact_a).le, ?_, ?_⟩
      · unfold keepEffTime; rw [ite_eq_left hact_a]; exact sq_nonneg _
      · unfold keepEffTime; rw [ite_eq_left hact_a]
        have hgv0 : 0 < gridVec T p_bits c ⟨a, haT⟩ := gridMid_pos p_bits _
        have hgv1 : gridVec T p_bits c ⟨a, haT⟩ < 1 := gridMid_lt_one p_bits _
        nlinarith only [hgv0, hgv1]
    have h2b := twoBank_vs_uncompressed_tvDist_le B_blk (T := T) (N := N_cnt) (P := P_comp) (ref := PUnit)
      hB_pos hP_pos Rbar hRbar_bounds (by linarith only [hb1]) hP_ge
      β_seq t_seq (ρ_data ⊗ᴹ MState.pure (Ket.basis PUnit.unit))
      (j_star.val + 1) (Nat.succ_pos _) j_star.isLt hsched
    have hj_eq : (⟨(j_star.val + 1) - 1, by omega⟩ : Fin T) = j_star := Fin.ext (by dsimp only; omega)
    rw [hj_eq] at h2b
    exact h2b.trans hP_err
  exact htri_2b.trans ((add_le_add hclean_tv hcomp_tv).trans_eq (by ring))

private def structuralStageCellLaw {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (ω : MState d) (c : Fin (2 ^ (T * p_bits))) : ProbDistribution (PeelingSigns M) :=
  let u_hat : Fin T → ℝ := gridVec T p_bits c
  match keepCrossing T b_star u_hat with
  | none => ProbDistribution.constant (nextPeelingSigns σ (fun _ => 0))
  | some j_star =>
        let β_num_w : BitWord w_ram :=
          natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt)
        let β_den_w : BitWord w_ram :=
          natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1))
        probMap (fun m => (ramKeepPeelingUpdate M w_ram σ β_num_w β_den_w
          (fun i => natToWord w_ram (m i).val)).val) ((Λ c j_star).measure (ω ⊗ᴹ^ (B_blk * h_avg)))

private lemma structural_stage_core_law_eq {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ) (ω : MState d) (σ' : PeelingSigns M) :
    ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).protocolLaw ω σ' : ℝ) =
      avgBox T (fun u => (structuralStageCellLaw T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ ω ((gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)) σ' : ℝ)) := by
  let Q_cell := structuralStageCellLaw T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ ω
  have h1 : ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).protocolLaw ω σ' : ℝ) =
      probEvent ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).transcriptLaw (AdaptiveBatchProtocol.iidSupply ω))
        (fun τ => CostedBatchProtocol.transcriptOut τ = σ') := by
    unfold CostedBatchProtocol.protocolLaw AdaptiveBatchProtocol.protocolLaw
      AdaptiveBatchProtocol.outputLaw probMap probEvent
    rfl
  rw [h1]
  unfold structuralRetainedStageCore; dsimp only
  rw [measure_probEvent_out (E := fun s => s = σ'), classicalZeroCopyPOVM_measure]
  unfold probExpect
  have hstep2_eq : ∀ c : Fin (2 ^ (T * p_bits)),
      probEvent
        ((match keepCrossing T b_star (gridVec T p_bits c) with
          | none => CostedBatchProtocol.halt (nextPeelingSigns σ (fun _ => 0)) 0 0
          | some j_star =>
              CostedBatchProtocol.singleStep (k := B_blk * h_avg) le_rfl (Λ c j_star)
                step2Gates 0 0 postBitOps step2Qubits
                (fun m => (ramKeepPeelingUpdate M w_ram σ
                  (natToWord w_ram (keepBetaNum T p_bits (gridTupleEquiv T p_bits c) (j_star.val + 1) j_star.isLt))
                  (natToWord w_ram (keepBetaDen T p_bits (j_star.val + 1)))
                  (fun i => natToWord w_ram (m i).val)).val)).transcriptLaw
          (AdaptiveBatchProtocol.iidSupply ω))
        (fun t => CostedBatchProtocol.transcriptOut t = σ') =
      (Q_cell c σ' : ℝ) := by
    intro c
    dsimp only [Q_cell, structuralStageCellLaw]
    cases hcr : keepCrossing T b_star (gridVec T p_bits c) with
    | none =>
        dsimp only [probEvent]
        change ∑ τ ∈ Finset.univ.filter (fun _ : PUnit => nextPeelingSigns σ (fun _ => 0) = σ'),
          (ProbDistribution.constant PUnit.unit τ : ℝ) = _
        by_cases hEq : nextPeelingSigns σ (fun _ => 0) = σ' <;> simp [hEq, ProbDistribution.constant]
    | some j_star =>
        dsimp only
        rw [singleStep_probEvent_out (E := fun s => s = σ')]
        rw [probMap_apply]; rfl
  refine (Finset.sum_congr rfl fun c _ => congrArg _ (hstep2_eq c)).trans ?_
  have hsum_eq :
      ∑ c : Fin (2 ^ (T * p_bits)),
        (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) * (Q_cell c σ' : ℝ) =
      (1 / (2 : ℝ) ^ (T * p_bits)) * ∑ c : Fin (2 ^ (T * p_bits)), (Q_cell c σ' : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hunif : (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) = 1 / (2 : ℝ) ^ (T * p_bits) := by
      change 1 / ((2 ^ (T * p_bits) : ℕ) : ℝ) = _; push_cast; rfl
    rw [hunif]
  change ∑ c : Fin (2 ^ (T * p_bits)),
      (unifFinDist (2 ^ (T * p_bits)) (Nat.two_pow_pos _) c : ℝ) * (Q_cell c σ' : ℝ) = _
  rw [hsum_eq, avgBox_gridSnapVec_fin_eq T p_bits (fun a => (Q_cell ((gridTupleEquiv T p_bits).symm a) σ' : ℝ))]
  congr 1; refine Finset.sum_congr rfl fun c _ => by rw [Equiv.symm_apply_apply]

private lemma structuralH3_stage_seed_disc_tv_le {M T N_cnt h_avg B_blk p_bits p_extra : ℕ}
    {A d_reg : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d_reg] [DecidableEq d_reg] [NeZero M] [NeZero B_blk]
    (hM_pos : 0 < M) (hT1 : 1 ≤ T) (hN_pos : 0 < N_cnt) (hB_pos : 0 < B_blk)
    (R : Fin M → HermitianMat d_reg ℂ)
    (U_S : Fin M → Matrix (A × (Fin h_avg → d_reg)) (A × (Fin h_avg → d_reg)) ℂ)
    (hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (A × (Fin h_avg → d_reg)) ℂ)
    (hUS_zb : ∀ i, zeroBlock (U_S i) = (avgRegisterOp h_avg (R i)).mat)
    {b_star ξ_stage : ℝ} (hb2 : 2 ≤ b_star) (hξ : 0 < ξ_stage)
    (hp_bits : p_bits = 8 * T + p_extra)
    (h42 : 42 * (T : ℝ) ^ 2 * b_star *
        (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) /
        ξ_stage ≤ (2 : ℝ) ^ p_extra)
    (σ : PeelingSigns M) (ω : MState d_reg)
    (u : Fin T → ℝ) (hu : ∀ j, u j ∈ Set.Ioc (0 : ℝ) 1)
    (hgood : (∀ j : Fin T, (T : ℝ) / (2 : ℝ) ^ p_extra < |keepBetaRaw T u j.succ - b_star|) ∧
      (∀ (j : Fin T) (m : Fin N_cnt),
        (T : ℝ) / (2 : ℝ) ^ p_extra < |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)) :
    let c_u : Fin (2 ^ (T * p_bits)) := (gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)
    let u_hat : Fin T → ℝ := gridVec T p_bits c_u
    tvDist
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u_hat) ω)
      (AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u) ω) ≤
      ξ_stage / 6 := by
  intro c_u u_hat
  let δ_u : ℝ := 1 / (2 : ℝ) ^ (p_bits + 1)
  let Δ_β : ℝ := (T : ℝ) / (2 : ℝ) ^ p_extra
  have hu_hat_eq : ∀ j : Fin T, u_hat j = gridMid p_bits (gridCellIdx p_bits (u j)) := fun j => by
    dsimp only [u_hat, gridVec, c_u]; rw [Equiv.apply_symm_apply]; rfl
  have hΔ_eq : 2 * (T : ℝ) * (256 : ℝ) ^ T * δ_u = Δ_β := by
    dsimp only [δ_u, Δ_β]; rw [hp_bits]
    have h256 : (256 : ℝ) ^ T = (2 : ℝ) ^ (8 * T) := by rw [pow_mul]; norm_num
    have hpow : (2 : ℝ) ^ (8 * T + p_extra + 1) = 2 * (2 : ℝ) ^ (8 * T) * (2 : ℝ) ^ p_extra := by
      rw [pow_succ, pow_add]; ring
    rw [h256, hpow]; field_simp
  have hδ_le_Δ : δ_u ≤ Δ_β := by
    rw [← hΔ_eq]
    have h1 : (1 : ℝ) ≤ 2 * (T : ℝ) * (256 : ℝ) ^ T := by
      have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      have h256_1 : (1 : ℝ) ≤ (256 : ℝ) ^ T := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith [show 0 ≤ δ_u by dsimp only [δ_u]; positivity]
  have huv_u : ∀ j : Fin T, |u_hat j - u j| ≤ δ_u := fun j => by
    rw [hu_hat_eq j]; exact abs_sub_gridMid_gridCellIdx_le p_bits (hu j).1.le (hu j).2
  have huv_β : ∀ idx : Fin (T + 1), |keepBetaRaw T u_hat idx - keepBetaRaw T u idx| ≤ Δ_β := fun idx => by
    rw [← hΔ_eq]
    exact keepBetaRaw_lipschitz_Icc u_hat u
      (fun j => ⟨(gridMid_pos p_bits _).le, (gridMid_lt_one p_bits _).le⟩)
      (fun j => ⟨(hu j).1.le, (hu j).2⟩) (by dsimp only [δ_u]; positivity) huv_u idx
  have hlt_bstar : ∀ j : Fin T, keepBetaRaw T u_hat j.succ < b_star ↔ keepBetaRaw T u j.succ < b_star := by
    intro j
    have hav : Δ_β < |keepBetaRaw T u j.succ - b_star| := hgood.1 j
    have hdiff := huv_β j.succ; rw [abs_sub_comm] at hdiff
    have hlo_hi := abs_le.mp hdiff
    by_cases hlt : keepBetaRaw T u j.succ < b_star
    · have habs : |keepBetaRaw T u j.succ - b_star| = b_star - keepBetaRaw T u j.succ := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hav; exact ⟨fun _ => hlt, fun _ => by linarith⟩
    · push Not at hlt
      have habs : |keepBetaRaw T u j.succ - b_star| = keepBetaRaw T u j.succ - b_star :=
        abs_of_nonneg (by linarith)
      rw [habs] at hav; exact ⟨fun h => by linarith, fun h => absurd h (not_lt.mpr hlt)⟩
  have hact_eq : ∀ j : Fin T, keepActive T b_star u_hat j ↔ keepActive T b_star u j := fun j =>
    forall_congr' fun a => imp_congr_right fun _ => hlt_bstar a
  have hcross_eq : keepCrossing T b_star u_hat = keepCrossing T b_star u := by
    cases hc : keepCrossing T b_star u with
    | none =>
        rw [keepCrossing_eq_none_iff] at hc ⊢; exact fun j => (hlt_bstar j).mpr (hc j)
    | some j_star =>
        rw [keepCrossing_eq_some_iff] at hc ⊢
        refine ⟨(hact_eq j_star).mpr hc.1, ?_⟩
        by_contra hlt; push Not at hlt; linarith [(hlt_bstar j_star).mp hlt, hc.2]
  rw [structuralH3_keepSeedStageProto_law_eq, structuralH3_keepSeedStageProto_law_eq, hcross_eq]
  cases hcr : keepCrossing T b_star u with
  | none => unfold tvDist; simp; linarith only [hξ]
  | some j_star =>
      dsimp only
      have hmap_eq :
          (fun m : Fin M → Fin (N_cnt + 1) =>
            nextPeelingSigns σ (keepEstVal (keepBetaRaw T u_hat j_star.succ) m 0)) =
          (fun m : Fin M → Fin (N_cnt + 1) =>
            nextPeelingSigns σ (keepEstVal (keepBetaRaw T u j_star.succ) m 0)) := by
        funext m
        exact (nextPeelingSigns_keepEstVal_congr σ
          (keepBetaRaw_pos (fun j => (hu j).1) j_star.succ)
          (keepBetaRaw_pos (fun j => gridMid_pos p_bits _) j_star.succ)
          (by rw [abs_sub_comm]; exact huv_β j_star.succ)
          (hgood.2 j_star) m).symm
      rw [hmap_eq]
      refine (tvDist_probMap_le _ _ _).trans ?_
      have hpovm := povm_tvDist_le_opNorm_up_to_phase
        (keepCountPOVM (B := B_blk) (d_reg := Fin h_avg → d_reg) j_star)
        (keepPrefixUnitary_unitary B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) b_star u_hat T le_rfl)
        (keepPrefixUnitary_unitary B_blk (fun i => avgRegisterOp h_avg (R i)) (N := N_cnt) b_star u T le_rfl) 0
        ((productMState (productMState ω h_avg) B_blk) ⊗ᴹ MState.pure (keepCounterKet0 T M N_cnt))
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpovm
      refine hpovm.trans ?_
      have hduh := keepPrefixUnitary_sub_norm_le hM_pos hT1 hN_pos hB_pos
        (fun i => avgRegisterOp h_avg (R i)) U_S hUS_u hUS_zb
        hb2 u u_hat (fun j => (hu j).1) (fun j => (hu j).2)
        (fun j => gridMid_pos p_bits _) (fun j => (gridMid_lt_one p_bits _).le)
        hact_eq (by dsimp only [δ_u]; positivity) hδ_le_Δ huv_u huv_β
      refine hduh.trans ?_
      dsimp only [Δ_β]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ p_extra := by positivity
      have hmul : 7 * (T : ℝ) * b_star *
          (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) *
          ((T : ℝ) / (2 : ℝ) ^ p_extra) =
          (7 * (T : ℝ) ^ 2 * b_star *
            (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2)) /
          (2 : ℝ) ^ p_extra := by ring
      rw [hmul, div_le_iff₀ h2pos]
      have h6 : 42 * (T : ℝ) ^ 2 * b_star *
          (2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2) ≤
          (2 : ℝ) ^ p_extra * ξ_stage := by
        rwa [div_le_iff₀ hξ] at h42
      linarith only [h6]

theorem structuralRetainedStageCore_tvLe {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
                        ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (hξ_lt1 : ξ_stage < 1)    (step2Gates step2BitOps postBitOps step2Qubits : ℕ) :
    let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
    let T := keepSteps (X : ℝ)
    let h_avg := Nat.ceil (20 * (T : ℝ) / η)
    let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
    let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
    let N_cnt := keepCounterCutoff T b_star
    let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let P_comp := sharpCompCutoff M T ξ_stage
    let α_max : ℝ := 2 * (M : ℝ) * (4 * b_star * Real.sqrt ((4096 : ℝ) * (N_cnt : ℝ)) + b_star ^ 2) + 2
    let r_sim : ℕ := max 1 (Nat.ceil (2 * α_max))
    let _m_sim : ℕ := max 1 (Nat.ceil (2 * Real.logb 2 (4 * (r_sim : ℝ) / (ξ_stage / (6 * (T : ℝ))))))
    let K_p : ℝ := (T : ℝ) + 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage +
      42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage
    let p_extra : ℕ := max 1 (Nat.clog 2 (Nat.ceil K_p))
    let p_bits : ℕ := 8 * T + p_extra
    let w_ram : ℕ := sharpRamWordBits T p_bits N_cnt

    ∀ (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → Fin K → QubitVec n))
      (ω : MState (Fin K → QubitVec n)),
      (∀ c j, keepCrossing T b_star (gridVec T p_bits c) = some j →
        tvDist ((Λ c j).measure (ω ⊗ᴹ^ (B_blk * h_avg)))
          (structuralIdealCountLaw P_comp N_cnt (fun i => avgRegisterOp h_avg (R i)) b_star
            (productMState (productMState ω h_avg) B_blk) p_bits c j) ≤ ξ_stage / 6) →
      tvDist ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).protocolLaw ω)
        (avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
          (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) ω) ≤ ξ_stage := by
    intro η T h_avg B_blk b_star N_cnt R P_comp α_max r_sim m_sim K_p p_extra p_bits w_ram Λ ω hcount
    let L_X : ℝ := paperLog (X : ℝ)
    let L_ξ : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))
    have hbds : StructuralRetainedParamBounds M X T h_avg B_blk b_star N_cnt P_comp α_max r_sim m_sim
        p_bits w_ram ξ_stage L_X L_ξ :=
      structural_retained_stage_param_bounds hM hX256 hξ hξ_lt1
    have hM_pos : 0 < M := by omega
    have hT1 : 1 ≤ T := by have := hbds.hT13; omega
    have hh_pos : 0 < h_avg := by have := hbds.hh1; omega
    have hB_pos : 0 < B_blk := by have := hbds.hB1; omega
    have hN_pos : 0 < N_cnt := by have := hbds.hN1; omega
    have hb_eq : b_star = 32768 := hbds.hb_eq
    have : NeZero M := ⟨by omega⟩
    have : NeZero h_avg := ⟨by omega⟩
    have : NeZero B_blk := ⟨by omega⟩
    let acc := stageAccTable z p_mid Δ k σ
    let Rbar : Fin M → HermitianMat (Fin h_avg → Fin K → QubitVec n) ℂ := fun i => avgRegisterOp h_avg (R i)
    have hR_bounds : ∀ i : Fin M, 0 ≤ R i ∧ R i ≤ 1 := fun i => by
      have hE := compiledEffect_bounds V hV acc (stageAccTable_le_one z p_mid Δ k σ) i
      have hR0 : 0 ≤ R i := by
        dsimp only [R]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
        exact (HermitianMat.zero_le_iff.mp hE.1).smul (by norm_num)
      have hR1 : R i ≤ 1 := by
        dsimp only [R]
        have hhalf : (1 / 2 : ℝ) • compiledEffect (b := 0) V hV acc i ≤ (1 / 2 : ℝ) • (1 : HermitianMat _ ℂ) := by
          rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
            ← smul_sub]
          exact (HermitianMat.le_iff.mp hE.2).smul (by norm_num)
        refine hhalf.trans ?_
        rw [HermitianMat.le_iff, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
        have heq : (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) -
              (1 / 2 : ℝ) • (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) =
            (1 / 2 : ℝ) • (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) := by
          ext a b; simp [Matrix.one_apply, Complex.real_smul]; split_ifs <;> norm_num
        rw [heq]; exact Matrix.PosSemidef.one.smul (by norm_num)
      exact ⟨hR0, hR1⟩
    have hRbar_bounds : ∀ i : Fin M, 0 ≤ Rbar i ∧ Rbar i ≤ 1 := fun i => by
      have havg := batchAvgA_bounds hh_pos R hR_bounds i
      exact ⟨havg.1, havg.2.1⟩
    let hBE_reg := avgRegisterEffectBlockEnc hh_pos V hV acc (stageAccTable_le_one z p_mid Δ k σ)
    let U_S := Classical.choose hBE_reg
    have hUS_spec : ∀ i, IsBlockEncoding (U_S i) (Rbar i).mat 1 0 := fun i => by
      have h1 := (Classical.choose_spec (Classical.choose_spec hBE_reg)).1 i
      have heq : Rbar i = (1 / 2 : ℝ) • avgRegisterOp h_avg (compiledEffect (b := 0) V hV acc i) :=
        avgRegisterOp_smul (1 / 2 : ℝ) _
      rwa [heq]
    have hUS_u : ∀ i, U_S i ∈ Matrix.unitaryGroup (AvgRegEffectAnc h_avg W_anc (Fin D) × (Fin h_avg → Fin K → QubitVec n)) ℂ :=
      fun i => (hUS_spec i).1
    have hUS_zb : ∀ i, zeroBlock (U_S i) = (Rbar i).mat := fun i => by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp (hUS_spec i).2)
      simpa using h0.symm
    have hb1 : 1 ≤ b_star := by linarith only [hb_eq]
    -- Per-cell Step-2 compiled 2-bank + Word-RAM distribution `Q_comp_cell c`
    let Q_comp_cell : Fin (2 ^ (T * p_bits)) → ProbDistribution (PeelingSigns M) :=
      structuralStageCellLaw T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ ω
    let Q_comp : (Fin T → Fin (2 ^ p_bits)) → ProbDistribution (PeelingSigns M) :=
      fun a => Q_comp_cell ((gridTupleEquiv T p_bits).symm a)
    let Q_ideal : (Fin T → ℝ) → ProbDistribution (PeelingSigns M) :=
      fun u => AdaptiveBatchProtocol.protocolLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ u) ω
    -- (A) Exact `avgBox T` representation of compiled protocol law
    have hcomp_law : ∀ σ' : PeelingSigns M,
        ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).protocolLaw ω σ' : ℝ) =
        avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) :=
      fun σ' => structural_stage_core_law_eq T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ
        step2Gates step2BitOps postBitOps step2Qubits ω σ'
    -- (B) `tvDist ≤ avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u))`
    have hbox_comp : ∀ σ', BoxInt T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) := fun σ' =>
      boxInt_of_measurable_bounded
        ((measurable_of_countable (fun a => (Q_comp a σ' : ℝ))).comp (measurable_gridSnapVec T p_bits))
        zero_le_one fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
    have hbox_ideal : ∀ σ', BoxInt T (fun u => (Q_ideal u σ' : ℝ)) := fun σ' =>
      boxInt_of_measurable_bounded (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ ω σ')
        zero_le_one fun u _ => by rw [Real.norm_eq_abs, abs_of_nonneg (prob_nonneg _ _)]; exact prob_le_one _ _
    have hbox_diff : ∀ σ', BoxInt T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)) := fun σ' =>
      boxInt_add (hbox_comp σ') (boxInt_congr_Ioc (boxInt_const_mul (-1 : ℝ) (hbox_ideal σ')) fun u _ => by ring)
    have hbox_abs : ∀ σ', BoxInt T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := fun σ' =>
      boxInt_of_measurable_bounded
        ((((measurable_of_countable (fun a => (Q_comp a σ' : ℝ))).comp (measurable_gridSnapVec T p_bits)).sub
          (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ ω σ')).norm)
        zero_le_one fun u _ => by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          constructor <;> linarith [prob_nonneg (Q_comp (gridSnapVec T p_bits u)) σ',
            prob_le_one (Q_comp (gridSnapVec T p_bits u)) σ', prob_nonneg (Q_ideal u) σ', prob_le_one (Q_ideal u) σ']
    have htv_avg :
        tvDist ((structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).protocolLaw ω)
          (avgOutputLaw (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)
            (keepSeedStageProto_meas h_avg B_blk T N_cnt R b_star σ) ω) ≤
        avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := by
      unfold tvDist
      simp_rw [hcomp_law, avgOutputLaw_apply]
      have hterm : ∀ σ' : PeelingSigns M,
          |avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) -
            avgBox T (fun u => (Q_ideal u σ' : ℝ))| ≤
          avgBox T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := by
        intro σ'
        have hsub : avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ)) -
            avgBox T (fun u => (Q_ideal u σ' : ℝ)) =
            avgBox T (fun u => (Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)) := by
          rw [sub_eq_add_neg, show -(avgBox T (fun u => (Q_ideal u σ' : ℝ))) =
              avgBox T (fun u => (-1 : ℝ) * (Q_ideal u σ' : ℝ)) by rw [avgBox_const_mul]; ring,
            ← avgBox_add (hbox_comp σ') (boxInt_const_mul (-1 : ℝ) (hbox_ideal σ'))]
          exact avgBox_congr_Ioc fun u _ => by ring
        rw [hsub]; exact structuralH3_abs_avgBox_le T _ (hbox_diff σ') (hbox_abs σ')
      calc (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M, _
          ≤ (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              avgBox T (fun u => |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ' _ => hterm σ') (by norm_num)
        _ = avgBox T (fun u => (1 / 2 : ℝ) * ∑ σ' : PeelingSigns M,
              |(Q_comp (gridSnapVec T p_bits u) σ' : ℝ) - (Q_ideal u σ' : ℝ)|) := by
            rw [← avgBox_finset_sum Finset.univ _ (fun σ' _ => hbox_abs σ'), ← avgBox_const_mul]
    -- (C) Pointwise bound `tvDist (Q_comp (snap u)) (Q_ideal u) ≤ ξ_stage / 2 + badSum u` on `(0, 1]^T`
    let Δ_β : ℝ := (T : ℝ) / (2 : ℝ) ^ p_extra
    have h2p_ge : K_p ≤ (2 : ℝ) ^ p_extra := by
      have h1 : (Nat.ceil K_p : ℝ) ≤ ((2 ^ p_extra : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_pow_clog one_lt_two (Nat.ceil K_p)).trans
          (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      simpa using (Nat.le_ceil K_p).trans h1
    have hΔ_nn : 0 ≤ Δ_β := by dsimp only [Δ_β]; positivity
    have hΔ_le1 : Δ_β ≤ 1 := by
      dsimp only [Δ_β]; rw [div_le_one (by positivity)]
      have hT_le_Kp : (T : ℝ) ≤ K_p := by
        dsimp only [K_p]; rw [hb_eq]; linarith [show 0 ≤ 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage by positivity,
          show 0 ≤ 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage by positivity]
      exact hT_le_Kp.trans h2p_ge
    let badSum : (Fin T → ℝ) → ℝ := fun u =>
      ∑ j : Fin T,
        ((if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
         ∑ m : Fin N_cnt,
           (if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0))
    have hbad_nn : ∀ u, 0 ≤ badSum u := fun u =>
      Finset.sum_nonneg fun j _ => add_nonneg (by split_ifs <;> norm_num)
        (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)
    have h42_bound : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ (2 : ℝ) ^ p_extra := by
      have hle : 42 * (T : ℝ) ^ 2 * b_star * α_max / ξ_stage ≤ K_p := by
        dsimp only [K_p]; linarith [show 0 ≤ (T : ℝ) by positivity,
          show 0 ≤ 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage by positivity]
      exact hle.trans h2p_ge
    have hpt_bound : ∀ u : Fin T → ℝ, (∀ j, u j ∈ Set.Ioc (0 : ℝ) 1) →
        tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u) ≤ ξ_stage / 2 + badSum u := by
      intro u hu
      let c_u : Fin (2 ^ (T * p_bits)) := (gridTupleEquiv T p_bits).symm (gridSnapVec T p_bits u)
      let u_hat : Fin T → ℝ := gridVec T p_bits c_u
      have hQcomp_eq : Q_comp (gridSnapVec T p_bits u) = Q_comp_cell c_u := rfl
      by_cases hgood : (∀ j : Fin T, Δ_β < |keepBetaRaw T u j.succ - b_star|) ∧
          (∀ (j : Fin T) (m : Fin N_cnt), Δ_β < |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)|)
      · have htri := tvDist_triangle (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) (Q_ideal u)
        -- Term 1: clean-simulated 2-bank + certified Word-RAM vs ideal `T`-layer at `u_hat` (`≤ ξ/6 + ξ/6 = ξ/3`)
        have hsim_comp_tv : tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u_hat) ≤ ξ_stage / 3 := by
          rw [hQcomp_eq]; dsimp only [Q_comp_cell, structuralStageCellLaw, Q_ideal]
          rw [structuralH3_keepSeedStageProto_law_eq]
          dsimp only [u_hat]
          cases hcr : keepCrossing T b_star (gridVec T p_bits c_u) with
          | none => unfold tvDist; simp; linarith only [hξ]
          | some j_star =>
              exact structuralH3_stage_cell_sim_tv_le hM_pos hT1 hN_pos hB_pos hbds.hP_pos
                Rbar hRbar_bounds hb1
                hbds.hP_ge hbds.hP_err hbds.hw17 hbds.hN_lt_pow hbds.hbeta_le_w
                σ (productMState (productMState ω h_avg) B_blk) c_u j_star hcr _ (hcount c_u j_star hcr)
        -- Term 2: seed-discretization error `tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6`
        have hdisc_tv : tvDist (Q_ideal u_hat) (Q_ideal u) ≤ ξ_stage / 6 :=
          structuralH3_stage_seed_disc_tv_le hM_pos hT1 hN_pos hB_pos R U_S hUS_u hUS_zb
            (by linarith only [hb_eq] : 2 ≤ b_star) hξ rfl h42_bound σ ω u hu hgood
        linarith only [htri, hsim_comp_tv, hdisc_tv, hbad_nn u]
      · -- Bad cell: `1 ≤ badSum u`, while `tvDist ≤ 1`
        have hbad1 : 1 ≤ badSum u := by
          dsimp only [badSum]; push Not at hgood
          by_cases h1 : ∃ j : Fin T, |keepBetaRaw T u j.succ - b_star| ≤ Δ_β
          · obtain ⟨j₀, hj₀⟩ := h1
            have hterm_ge : (1 : ℝ) ≤
                ((if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                  ∑ m : Fin N_cnt,
                    if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) := by
              rw [ite_eq_left hj₀]
              linarith [Finset.sum_nonneg (s := Finset.univ)
                (f := fun m : Fin N_cnt => if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
                (fun m _ => by split_ifs <;> norm_num)]
            exact hterm_ge.trans (Finset.single_le_sum
              (f := fun j : Fin T =>
                (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
              (fun j _ => add_nonneg (by split_ifs <;> norm_num)
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)) (Finset.mem_univ j₀))
          · push Not at h1
            obtain ⟨j₀, m₀, hm₀⟩ := hgood h1
            have hm_ge : (1 : ℝ) ≤
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0 := by
              have h1m : (1 : ℝ) = if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m₀.val + 1 : ℕ) : ℝ)| ≤ Δ_β then 1 else 0 :=
                (ite_eq_left hm₀).symm
              exact (le_of_eq h1m).trans (Finset.single_le_sum
                (f := fun m : Fin N_cnt =>
                  if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
                (fun m _ => by split_ifs <;> norm_num) (Finset.mem_univ m₀))
            have hj_ge : (1 : ℝ) ≤
                ((if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                  ∑ m : Fin N_cnt,
                    if |keepBetaRaw T u j₀.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0) := by
              linarith [show (0 : ℝ) ≤ if |keepBetaRaw T u j₀.succ - b_star| ≤ Δ_β then 1 else 0 by split_ifs <;> norm_num]
            exact hj_ge.trans (Finset.single_le_sum
              (f := fun j : Fin T =>
                (if |keepBetaRaw T u j.succ - b_star| ≤ Δ_β then (1 : ℝ) else 0) +
                ∑ m : Fin N_cnt,
                  if |keepBetaRaw T u j.succ - 256 * Real.sqrt ((m.val + 1 : ℕ) : ℝ)| ≤ Δ_β then (1 : ℝ) else 0)
              (fun j _ => add_nonneg (by split_ifs <;> norm_num)
                (Finset.sum_nonneg fun m _ => by split_ifs <;> norm_num)) (Finset.mem_univ j₀))
        linarith only [hbad1, hξ, structuralH3_tvDist_le_one (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)]
    -- (D) Integrate the pointwise bound over `avgBox T`: `ξ/2 + ξ/3 = (5/6) ξ ≤ ξ`!
    have hbox_tv : BoxInt T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := by
      unfold tvDist
      exact boxInt_const_mul (1 / 2 : ℝ) (boxInt_finset_sum Finset.univ _ (fun σ' _ => hbox_abs σ'))
    have hbox_band : ∀ (j : Fin T) (τ : ℝ),
        BoxInt T (fun u => if |keepBetaRaw T u j.succ - τ| ≤ Δ_β then (1 : ℝ) else 0) := fun j τ => by
      have hm_beta : Measurable (fun u : Fin T → ℝ => keepBetaRaw T u j.succ) := by
        unfold keepBetaRaw
        exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
          measurable_const.mul ((measurable_pi_apply _).pow_const 2))
      exact boxInt_of_measurable_bounded
        (Measurable.ite (measurableSet_le ((hm_beta.sub measurable_const).norm) measurable_const)
          measurable_const measurable_const)
        zero_le_one fun u _ => by split_ifs <;> simp
    have hbox_bad : BoxInt T badSum :=
      boxInt_finset_sum Finset.univ _ fun j _ =>
        boxInt_add (hbox_band j b_star) (boxInt_finset_sum Finset.univ _ fun m _ => hbox_band j _)
    have havg_bad : avgBox T badSum ≤ ξ_stage / 3 := by
      refine structuralH3_stage_badSum_avg_le hb_eq hΔ_nn hΔ_le1 ?_
      dsimp only [Δ_β]
      have h3 : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ (2 : ℝ) ^ p_extra := by
        have hle : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) / ξ_stage ≤ K_p := by
          dsimp only [K_p]; rw [hb_eq]; linarith [show 0 ≤ (T : ℝ) by positivity,
            show 0 ≤ 42 * (T : ℝ) ^ 2 * 32768 * α_max / ξ_stage by positivity]
        exact hle.trans h2p_ge
      have h3' : 3 * (T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ) ≤ (2 : ℝ) ^ p_extra * ξ_stage := by
        rwa [div_le_iff₀ hξ] at h3
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ p_extra := by positivity
      have hrew : (T : ℝ) * (((1 + N_cnt : ℕ) : ℝ) * ((T : ℝ) / (2 : ℝ) ^ p_extra / 64)) =
          ((T : ℝ) ^ 2 * ((1 + N_cnt : ℕ) : ℝ)) / (64 * (2 : ℝ) ^ p_extra) := by ring
      rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h3', mul_nonneg h2pos.le hξ.le]
    calc tvDist _ _
        ≤ avgBox T (fun u => tvDist (Q_comp (gridSnapVec T p_bits u)) (Q_ideal u)) := htv_avg
      _ ≤ avgBox T (fun u => ξ_stage / 2 + badSum u) :=
          avgBox_mono_Ioc hbox_tv (boxInt_add (boxInt_const T _) hbox_bad) hpt_bound
      _ = ξ_stage / 2 + avgBox T badSum := by rw [avgBox_add (boxInt_const T _) hbox_bad, avgBox_const]
      _ ≤ ξ_stage := by linarith only [havg_bad, hξ]


lemma structuralRetainedStageCore_copies_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ)
    (τ : (structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ B_blk * h_avg := by
  unfold structuralRetainedStageCore at τ ⊢

  refine (measure_transcriptCopies_le (C := B_blk * h_avg)
    _ _ _ _ _ _ _  (fun c τ₂ => ?_) τ).trans (by omega)
  dsimp only at τ₂ ⊢
  generalize keepCrossing T _ _ = opt at τ₂
  cases opt with
  | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
  | some j_star => exact le_of_eq (singleStep_transcriptCopies _ _ _ _ _ _ _ _ τ₂)

lemma structuralRetainedStageCore_work_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ)
    (τ : (structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤ T * p_bits + step2Gates + step2BitOps + postBitOps := by
  unfold structuralRetainedStageCore at τ ⊢

  refine (measure_transcriptWork_le (C := step2Gates + 0 + (0 + postBitOps))
    _ _ _ _ _ _ _  (fun c τ₂ => ?_) τ).trans (by omega)
  dsimp only at τ₂ ⊢
  generalize keepCrossing T _ _ = opt at τ₂
  cases opt with
  | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
  | some j_star => exact le_of_eq (singleStep_transcriptWork _ _ _ _ _ _ _ _ τ₂)

lemma structuralRetainedStageCore_peak_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ)
    (τ : (structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ step2Qubits := by
  unfold structuralRetainedStageCore at τ ⊢

  refine (measure_transcriptPeakQubits_le (Q := step2Qubits)
    _ _ _ _ _ _ _ (Nat.zero_le _) (fun c τ₂ => ?_) τ).trans (by omega)
  dsimp only at τ₂ ⊢
  generalize keepCrossing T _ _ = opt at τ₂
  cases opt with
  | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
  | some j_star => exact le_of_eq (singleStep_transcriptPeakQubits _ _ _ _ _ _ _ _ τ₂)

lemma structuralRetainedStageCore_oracles_zero {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (T p_bits N_cnt w_ram B_blk h_avg : ℕ) (b_star : ℝ) (σ : PeelingSigns M)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T → POVM (Fin M → Fin (N_cnt + 1)) (Fin (B_blk * h_avg) → d))
    (step2Gates step2BitOps postBitOps step2Qubits : ℕ)
    (τ : (structuralRetainedStageCore T p_bits N_cnt w_ram B_blk h_avg b_star σ Λ step2Gates step2BitOps postBitOps step2Qubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  unfold structuralRetainedStageCore at τ ⊢
  apply Nat.eq_zero_of_le_zero
  refine (measure_transcriptOracleCalls_le (C := 0)
    _ _ _ _ _ _ _  (fun c τ₂ => ?_) τ).trans (by omega)
  dsimp only at τ₂ ⊢
  generalize keepCrossing T _ _ = opt at τ₂
  cases opt with
  | none => rcases τ₂ with ⟨⟩; exact Nat.zero_le _
  | some j_star => exact le_of_eq (singleStep_transcriptOracleCalls _ _ _ _ _ _ _ _ τ₂)

end
end WUP.GeneralTomography
