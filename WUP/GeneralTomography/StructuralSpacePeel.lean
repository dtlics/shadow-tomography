import WUP.GeneralTomography.StructuralSpaceH8Bind
import WUP.GeneralTomography.CompiledMain

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
set_option maxHeartbeats 1200000
lemma spaceTreeX_ge (M l : ℕ) : 2 ^ 12 * M ^ 3 ≤ peelingX M l := by
  have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num : 1 < 2) M
  have hM3 : M ^ 3 ≤ 2 ^ (3 * Nat.clog 2 M) := by
    calc M ^ 3 ≤ (2 ^ Nat.clog 2 M) ^ 3 := Nat.pow_le_pow_left hM_le 3
      _ = 2 ^ (Nat.clog 2 M * 3) := (Nat.pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * Nat.clog 2 M) := by rw [Nat.mul_comm]
  calc 2 ^ 12 * M ^ 3 ≤ 2 ^ 12 * 2 ^ (3 * Nat.clog 2 M) := Nat.mul_le_mul_left _ hM3
    _ = 2 ^ (12 + 3 * Nat.clog 2 M) := (Nat.pow_add 2 12 (3 * Nat.clog 2 M)).symm
    _ ≤ 2 ^ (12 + 3 * Nat.clog 2 M + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = peelingX M l := rfl
/-- Matching ideal space-optimal CountSketch stage Markov kernel on `QubitVec n`. -/
def spaceTreeIdealK {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  (probeSpaceBlockStageProto hn hM hK hkq hX V hV z p_mid Δ k σ
    hashedFeedbackRateSpec_of_feedbackInfo).protocolLaw (ρ ⊗ᴹ^ K)
private lemma spaceTreeIdealK_contract {n M L k_q X K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hw0 : 0 < w) (hw2 : w ≤ 2) (hkq : 1 ≤ k_q)
    (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hK_bd : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ)
    (hcp_all : ∀ (ρ' : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ' ⊗ᴹ^ K) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ') ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (spaceTreeIdealK hn hM hK hkq hX V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ k_q : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold spaceTreeIdealK
  exact (mistake_contraction_step_probe_space hn hM hK hw0 hw2 hkq hX hK_bd O hO V hV z hcp_all
    p_mid k σ hashedFeedbackRateSpec_of_feedbackInfo).2 ρ

private lemma spaceTreeIdealPathLaw_fail_le {n M k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M k_q j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M k_q j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (ρ : MState (QubitVec n)) :
    probEvent
      (pathLaw (peelingLevels ε) (fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M k_q (peelingLevels ε - 1 - j.val)) (fun k σ =>
          spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
            (spaceTreeX_ge M (peelingLevels ε - 1 - j.val))
            (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
      (spaceTreeX_ge M (peelingLevels ε - 1 - j.val))
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact spaceTreeIdealK_contract (L := peelingStages M k_q l) hn hM (Nat.one_le_pow _ _ (by norm_num))
    hw.2.1 hw.2.2 hkq (spaceTreeX_ge M l) hK_bd' O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ ρ

private lemma cm_sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl
    have hlJ : l < J := Finset.mem_range.mp hl
    exact ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

private lemma space_single_run_copies_sum_le {M k_q : ℕ} {ε C_hash : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (hCh : 1 ≤ C_hash) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let g_of : ℕ → ℕ := fun l => Nat.clog 2 ((peelingX M l) ^ 2)
    let stageBatches : ℕ → ℝ := fun l =>
      (4096 * (1 + k_q) : ℝ) + C_hash * (q : ℝ) ^ 2 * ((g_of l : ℝ) + 1) ^ 3
    ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
        stageBatches (J - 1 - j.val) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * C_hash * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
  intro J q g_of stageBatches
  have hlogq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hlogq]
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_eq : ∀ l, g_of l = 2 * peelingAExp M l := fun l => by
    dsimp only [g_of, peelingX]
    rw [← pow_mul, mul_comm (peelingAExp M l) 2, Nat.clog_pow _ _ (by norm_num : 1 < 2)]
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have hsb_le : ∀ l, stageBatches l ≤ 27 * 8193 * C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
    intro l
    have ha12 : (12 : ℝ) ≤ (peelingAExp M l : ℝ) := by
      have : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
      exact_mod_cast this
    have hg3 : ((g_of l : ℝ) + 1) ^ 3 ≤ 27 * (peelingAExp M l : ℝ) ^ 3 := by
      rw [hg_eq l]; push_cast
      have h3a : 2 * (peelingAExp M l : ℝ) + 1 ≤ 3 * (peelingAExp M l : ℝ) := by linarith only [ha12]
      calc (2 * (peelingAExp M l : ℝ) + 1) ^ 3
          ≤ (3 * (peelingAExp M l : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h3a 3
        _ = 27 * (peelingAExp M l : ℝ) ^ 3 := by ring
    have hkq_le_q : (k_q : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := k_q))
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_self_pow (by omega) 2
    have hpil_le : (4096 * (1 + k_q) : ℝ) ≤ 8192 * C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by
      have h1 : (1 + (k_q : ℝ)) ≤ (q : ℝ) ^ 2 := by nlinarith only [hkq_le_q, hq2]
      have h2 : (1 : ℝ) ≤ C_hash * (peelingAExp M l : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le hCh (one_le_pow₀ (by linarith only [ha12]))
      have h3 : 4096 * (1 + (k_q : ℝ)) ≤ 4096 * (q : ℝ) ^ 2 := by linarith only [h1]
      have h4 : 4096 * (q : ℝ) ^ 2 ≤ (4096 * (q : ℝ) ^ 2) * (C_hash * (peelingAExp M l : ℝ) ^ 3) :=
        le_mul_of_one_le_right (by positivity) h2
      have h5 : (4096 * (q : ℝ) ^ 2) * (C_hash * (peelingAExp M l : ℝ) ^ 3) =
          4096 * C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by ring
      have hnn : 0 ≤ C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by positivity
      linarith only [h3, h4, h5, hnn]
    dsimp only [stageBatches]
    have h2 := mul_le_mul_of_nonneg_left hg3 (show (0 : ℝ) ≤ C_hash * (q : ℝ) ^ 2 by positivity)
    have hnn : 0 ≤ C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3 := by positivity
    linarith only [hpil_le, h2, hnn]
  have hterm : ∀ j : Fin J,
      (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageBatches (J - 1 - j.val) *
        (peelingK M k_q j.val (J - 1 - j.val) : ℝ) ≤
      ((2 * 27 * 8193 * 18504 : ℝ) * C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
        ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) := by
    intro j
    set l := J - 1 - j.val
    have hL := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
    have hK := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hsb := hsb_le l
    have hsb_nn : 0 ≤ stageBatches l := by dsimp only [stageBatches]; positivity
    calc (peelingStages M k_q l : ℝ) * stageBatches l * (peelingK M k_q j.val l : ℝ)
        ≤ (2 * (peelingAExp M l : ℝ) / (k_q : ℝ)) *
          (27 * 8193 * C_hash * (q : ℝ) ^ 2 * (peelingAExp M l : ℝ) ^ 3) *
          (18504 * (peelingAExp M l : ℝ) ^ 2 * (9 / 16 : ℝ) ^ l / (ε ^ 2 * (k_q : ℝ))) :=
          mul_le_mul (mul_le_mul hL hsb hsb_nn (by positivity)) hK (by positivity) (by positivity)
      _ = ((2 * 27 * 8193 * 18504 : ℝ) * C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
          ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
          rw [ha_eq]; field_simp [hε0.ne', hkq_pos.ne']
  have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
  calc ∑ j : Fin J, _
      ≤ ((2 * 27 * 8193 * 18504 : ℝ) * C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
          ∑ l ∈ Finset.range J, ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) := by
        rw [← cm_sum_fin_rev_eq_range J, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hterm j
    _ ≤ ((2 * 27 * 8193 * 18504 : ℝ) * C_hash * (q : ℝ) ^ 2 / (ε ^ 2 * (k_q : ℝ) ^ 2)) *
          (20 * (40 : ℝ) ^ 6 * (18 * paperLog (M : ℝ)) ^ 6) :=
        mul_le_mul_of_nonneg_left (hsum6.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ha0_ub 6) (by positivity))) (by positivity)
    _ = (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * C_hash * (q : ℝ) ^ 2 *
          (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (k_q : ℝ) ^ 2) := by ring

def spaceRunStageCopies (M k_q j l : ℕ) : ℝ :=
  ((4096 * (1 + k_q) : ℝ) +
    hashedCHash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 ((peelingX M l) ^ 2) : ℝ) + 1) ^ 3) *
      (peelingK M k_q j l : ℝ)

theorem spaceRun_of_stages {n M S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (_hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (W_of : Fin (peelingLevels ε) → Type)
    [∀ j, Fintype (W_of j)] [∀ j, DecidableEq (W_of j)] [∀ j, Zero (W_of j)]
    (D_of : Fin (peelingLevels ε) → ℕ) [∀ j, NeZero (D_of j)]
    (V_of : (j : Fin (peelingLevels ε)) → Fin M →
      Matrix ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n))
        ((W_of j × Fin (D_of j)) × (Fin (peelingK M k_q j.val (peelingLevels ε - 1 - j.val)) → QubitVec n)) ℂ)
    (hV_of : ∀ j i, V_of j i ∈ Matrix.unitaryGroup _ ℂ)
    (z_of : (j : Fin (peelingLevels ε)) → Fin (D_of j) → ℝ)
    (hcp_of : ∀ (j : Fin (peelingLevels ε)) (ρ : MState (QubitVec n)) (i : Fin M),
      let l := peelingLevels ε - 1 - j.val
      ∃ π : ProbDistribution (Fin (D_of j) × (Fin (peelingK M k_q j.val l) → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val l) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j.val l : ℝ)) <
            |z_of j p.1 - copyAvgEig (peelingK M k_q j.val l) (O i) p.2|) ≤
          1 / (peelingX M l : ℝ))
    (G Q W : ℝ) (hq : 0 ≤ Q)
    (hsum : (∑ j : Fin (peelingLevels ε), (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) * G) ≤ W)
    (hstage : ∀ (B : ℕ) (j : Fin (peelingLevels ε))
      (_ : peelingK M k_q j.val (peelingLevels ε - 1 - j.val) ≤ B)
      (hist : Fin j.val → PeelingSigns M)
      (k : Fin (peelingStages M k_q (peelingLevels ε - 1 - j.val))) (σ : PeelingSigns M),
      let l := peelingLevels ε - 1 - j.val
      ∃ T : ResetFreshTree n B (PeelingSigns M),
        T.BoundsR (spaceRunStageCopies M k_q j.val l) G Q G ∧
        ∀ ρ, tvDist (T.law ρ) (spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
          (spaceTreeX_ge M l) (V_of j) (hV_of j) (z_of j)
          (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ ρ) ≤ stageTVBudget M k_q ε j) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    ∃ (B_s : ℕ) (T : ResetFreshTree n B_s (Fin J → PeelingSigns M)),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      T.BoundsR ((2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
        (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) W Q W ∧
      ∀ ρ : MState (QubitVec n), probEvent (T.law ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
  intro J q
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  let B_s : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, peelingK M k_q j.val (J - 1 - j.val) ≤ B_s := fun j => by
    exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let stageProto := fun j hist k σ => (hstage B_s j (hB_ge j) hist k σ).choose
  let lvlProto := fun (j : Fin J) hist => ResetFreshTree.iterStage (fun _ => true)
    (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let T := ResetFreshTree.iterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
      (spaceTreeX_ge M (J - 1 - j.val))
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  have hbatch := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le le_rfl).1
  refine ⟨B_s,T,?_,?_,?_⟩
  · exact nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) fun j => hbatch j
  · have hbound := ResetFreshTree.BoundsR.iterLevels J lvlProto
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          ((4096 * (1 + k_q) : ℝ) +
            hashedCHash * (q : ℝ) ^ 2 * ((Nat.clog 2 ((peelingX M (J - 1 - j.val)) ^ 2) : ℝ) + 1) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * G)
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * G) hq
        (fun j hist => by
          have h := ResetFreshTree.BoundsR.iterStage (fun _ => true) _ (stageProto j hist)
            (fun _ => spaceRunStageCopies M k_q j.val (J - 1 - j.val)) (fun _ => G) (fun _ => G)
            hq (fun k σ => (hstage B_s j (hB_ge j) hist k σ).choose_spec.1)
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            spaceRunStageCopies, mul_assoc, q] using h)
    exact hbound.mono (space_single_run_copies_sum_le hM hε0 hkq hkq_le hashedCHash_ge1) hsum le_rfl hsum
  · intro ρ
    apply (compiled_fail_le_of_tv _ (idealLaw ρ) _
      (spaceTreeIdealPathLaw_fail_le hn hM hε0 hkq hkq_le O hO W_of D_of V_of hV_of z_of hcp_of ρ) ?_).2
    have htv := ResetFreshTree.tvLe_iterLevels J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j)
      (fun j hist ρ' => by
        have hlvl := ResetFreshTree.tvLe_iterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M k_q ε j)
          (fun k σ ρ'' => (hstage B_s j (hB_ge j) hist k σ).choose_spec.2 ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact htv.trans (sum_stageTVBudget_le hM hkq hkq_le)

end WUP.GeneralTomography

