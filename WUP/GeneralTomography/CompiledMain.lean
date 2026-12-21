import WUP.GeneralTomography
import WUP.GeneralTomography.CompiledProtoCore
import WUP.GeneralTomography.CompiledRetained
import WUP.GeneralTomography.CompiledFresh
import WUP.GeneralTomography.CompiledSpace

/-!
# Compiled General Shadow Tomography — Full End-to-End Theorems (`WUP.GeneralTomography.CompiledMain`)

Assembles the three compiled finite-precision `CostedBatchProtocol` branches
(`CompiledRetained`, `CompiledFresh`, `CompiledSpace`) into:
- **Theorem H.8 (`thm_probe_space_compiled_full`):** genuine finite-precision `CostedBatchProtocol`
  with ZERO undischarged TV hypotheses, proving batch size, actual `transcriptCopies`,
  actual `transcriptPeakQubits ≤ O(S + n (log M)^2 / (ε^2 log q))`, actual `transcriptWork ≤ poly(...)`,
  and unconditional `∀ ρ`, failure `≤ δ`.
- **Main Theorem 2 (`thm_main_general_compiled_full`):** all three branches (unseeded retained batch,
  fresh unfiltered, fresh space-optimal CountSketch) with genuine `CostedBatchProtocol` objects,
  per-run TV `≤ 1 / (20 M^2)` discharged, per-run work `Õ(M^2 S / ε + M n / ε^2)` for retained/fresh,
  live qubits `O(S + n (log M)^2 / ε^2)` for space-optimal, and unconditional `∀ ρ`, failure `≤ δ`.
- **Exact Acyclic Oracle Witness (`thm_general_tomo_compiled_full_witness`):** matches
  `WUP.ADAPTGradients.GeneralTomoCompiledFullOracle` character-for-character without importing
  `WUP.ADAPTGradients.*`.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

/-! ## Section 1: Real-Valued Costed Combinators, Median Amplification & `n = 0` Base Case -/

section CostedCombinatorHelpers

/-- Every `CostedBatchProtocol` has at least one valid transcript (since every step has `0 < m`). -/
lemma costed_transcript_nonempty {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ P : CostedBatchProtocol d Out B, Nonempty P.Transcript
  | .halt _ _ _ => ⟨PUnit.unit⟩
  | .step _ _ _ hm _ _ _ _ _ next => by
      obtain ⟨t⟩ := costed_transcript_nonempty (next ⟨0, hm⟩)
      exact ⟨⟨⟨0, hm⟩, t⟩⟩

lemma costedLiftBlock_work_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℝ}
    (hC : ∀ τ : P.Transcript, (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ C)
    (τ : (costedLiftBlock K hB P).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ C := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedLiftBlock_work_le K hB P (C := ⌊C⌋₊) (fun t => Nat.le_floor (hC t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hC_nn)

lemma costedLiftBlock_gates_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk) {C : ℝ}
    (hC : ∀ τ : P.Transcript, (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ C)
    (τ : (costedLiftBlock K hB P).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ C := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedLiftBlock_gates_le K hB P (C := ⌊C⌋₊) (fun t => Nat.le_floor (hC t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hC_nn)

lemma costedLiftBlock_peakQubits_real_le {d Out : Type} [Fintype d] [DecidableEq d]
    (K : ℕ) {B_blk B_tot : ℕ} (hB : B_blk * K ≤ B_tot)
    (P : CostedBatchProtocol (Fin K → d) Out B_blk) {Q : ℝ}
    (hQ : ∀ τ : P.Transcript, (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q)
    (τ : (costedLiftBlock K hB P).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q := by
  have hQ_nn : 0 ≤ Q := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P
    exact le_trans (Nat.cast_nonneg _) (hQ t₀)
  have hnat := costedLiftBlock_peakQubits_le K hB P (Q := ⌊Q⌋₊) (fun t => Nat.le_floor (hQ t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hQ_nn)

lemma costedIterStage_work_real_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℝ)
    (hC : ∀ k s τ, (CostedBatchProtocol.transcriptWork (P := stage k s) τ : ℝ) ≤ C k)
    (τ : (costedIterStage init L stage).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ k : Fin L, C k := by
  have hnat := costedIterStage_work_le init L stage (fun k => ⌊C k⌋₊)
    (fun k s t => Nat.le_floor (hC k s t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => Nat.floor_le ?_
  obtain ⟨t₀⟩ := costed_transcript_nonempty (stage k init)
  exact le_trans (Nat.cast_nonneg _) (hC k init t₀)

lemma costedIterStage_gates_real_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) (C : Fin L → ℝ)
    (hC : ∀ k s τ, (CostedBatchProtocol.transcriptGates (P := stage k s) τ : ℝ) ≤ C k)
    (τ : (costedIterStage init L stage).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ ∑ k : Fin L, C k := by
  have hnat := costedIterStage_gates_le init L stage (fun k => ⌊C k⌋₊)
    (fun k s t => Nat.le_floor (hC k s t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => Nat.floor_le ?_
  obtain ⟨t₀⟩ := costed_transcript_nonempty (stage k init)
  exact le_trans (Nat.cast_nonneg _) (hC k init t₀)

lemma costedIterStage_peakQubits_real_le {d S : Type} [Fintype d] [DecidableEq d] {B : ℕ} (init : S)
    (L : ℕ) (stage : Fin L → S → CostedBatchProtocol d S B) {Q : ℝ} (hQ_nn : 0 ≤ Q)
    (hQ : ∀ k s τ, (CostedBatchProtocol.transcriptPeakQubits (P := stage k s) τ : ℝ) ≤ Q)
    (τ : (costedIterStage init L stage).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q := by
  have hnat := costedIterStage_peakQubits_le init L stage ⌊Q⌋₊
    (fun k s t => Nat.le_floor (hQ k s t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hQ_nn)

lemma costedIterLevels_work_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    (C : Fin J → ℝ) (hC_nn : ∀ j, 0 ≤ C j)
    (hC : ∀ j hist τ, (CostedBatchProtocol.transcriptWork (P := lvl j hist) τ : ℝ) ≤ C j)
    (τ : (costedIterLevels J lvl).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, C j := by
  have hnat := costedIterLevels_work_le J lvl (fun j => ⌊C j⌋₊)
    (fun j hist t => Nat.le_floor (hC j hist t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun j _ => Nat.floor_le (hC_nn j)

lemma costedIterLevels_gates_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    (C : Fin J → ℝ) (hC_nn : ∀ j, 0 ≤ C j)
    (hC : ∀ j hist τ, (CostedBatchProtocol.transcriptGates (P := lvl j hist) τ : ℝ) ≤ C j)
    (τ : (costedIterLevels J lvl).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ ∑ j : Fin J, C j := by
  have hnat := costedIterLevels_gates_le J lvl (fun j => ⌊C j⌋₊)
    (fun j hist t => Nat.le_floor (hC j hist t)) τ
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun j _ => Nat.floor_le (hC_nn j)

lemma costedIterLevels_peakQubits_real_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (J : ℕ) (lvl : (j : Fin J) → (Fin j.val → Out) → CostedBatchProtocol d Out B)
    {Q : ℝ} (hQ_nn : 0 ≤ Q)
    (hQ : ∀ j hist τ, (CostedBatchProtocol.transcriptPeakQubits (P := lvl j hist) τ : ℝ) ≤ Q)
    (τ : (costedIterLevels J lvl).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q := by
  have hnat := costedIterLevels_peakQubits_le J lvl ⌊Q⌋₊
    (fun j hist t => Nat.le_floor (hQ j hist t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hQ_nn)

lemma costedMedianAmp_work_real_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℝ} (hC : ∀ τ : P_one.Transcript, (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C + (postBitOps : ℝ) := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P_one
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedMedianAmp_work_le k_med P_one postBitOps (C := ⌊C⌋₊)
    (fun t => Nat.le_floor (hC t)) τ
  have hcast : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      ((2 * k_med + 1 : ℕ) : ℝ) * (⌊C⌋₊ : ℝ) + (postBitOps : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Nat.floor_le hC_nn) (Nat.cast_nonneg _)) le_rfl)

lemma costedMedianAmp_gates_real_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {C : ℝ} (hC : ∀ τ : P_one.Transcript, (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ C)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    (CostedBatchProtocol.transcriptGates τ : ℝ) ≤ ((2 * k_med + 1 : ℕ) : ℝ) * C := by
  have hC_nn : 0 ≤ C := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P_one
    exact le_trans (Nat.cast_nonneg _) (hC t₀)
  have hnat := costedMedianAmp_gates_le k_med P_one postBitOps (C := ⌊C⌋₊)
    (fun t => Nat.le_floor (hC t)) τ
  have hcast : (CostedBatchProtocol.transcriptGates τ : ℝ) ≤
      ((2 * k_med + 1 : ℕ) : ℝ) * (⌊C⌋₊ : ℝ) := by
    exact_mod_cast hnat
  exact hcast.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hC_nn) (Nat.cast_nonneg _))

lemma costedMedianAmp_peakQubits_real_le {d : Type} [Fintype d] [DecidableEq d] {M J B : ℕ}
    (k_med : ℕ) (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    {Q : ℝ} (hQ : ∀ τ : P_one.Transcript, (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q)
    (τ : (costedMedianAmp k_med P_one postBitOps).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤ Q := by
  have hQ_nn : 0 ≤ Q := by
    obtain ⟨t₀⟩ := costed_transcript_nonempty P_one
    exact le_trans (Nat.cast_nonneg _) (hQ t₀)
  have hnat := costedMedianAmp_peakQubits_le k_med P_one postBitOps (Q := ⌊Q⌋₊)
    (fun t => Nat.le_floor (hQ t)) τ
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hQ_nn)

/-- Explicit classical post-processing bit-ops for computing `M` coordinatewise medians over
    `b_runs` trajectories of length `J` (midpoint reconstruction + comparison sort). -/
def medianPostBitOps (M J b_runs : ℕ) : ℕ :=
  M * b_runs * (Nat.clog 2 (b_runs + 1) + 1) * (J + 1)

lemma medianPostBitOps_le (M J b_runs : ℕ) :
    (medianPostBitOps M J b_runs : ℝ) ≤
      (M : ℝ) * (b_runs : ℝ) * ((b_runs : ℝ) + 2) * ((J : ℝ) + 1) := by
  have hclog : Nat.clog 2 (b_runs + 1) ≤ b_runs + 1 :=
    (Nat.clog_le_iff_le_pow (by norm_num)).mpr (Nat.lt_two_pow_self.le)
  have hnat : medianPostBitOps M J b_runs ≤ M * b_runs * (b_runs + 2) * (J + 1) := by
    unfold medianPostBitOps
    have h1 : Nat.clog 2 (b_runs + 1) + 1 ≤ b_runs + 2 := by omega
    exact Nat.mul_le_mul_right (J + 1) (Nat.mul_le_mul_left (M * b_runs) h1)
  have hcast : (medianPostBitOps M J b_runs : ℝ) ≤ ((M * b_runs * (b_runs + 2) * (J + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hcast

/-- Discharged median amplification failure bound for any `CostedBatchProtocol` whose single-run
    output law is within TV `≤ 1 / (10 M^2)` of an ideal law failing with probability `≤ 1 / (10 M^2)`. -/
lemma costedMedianAmp_fail_le_of_tv {d : Type} [Fintype d] [DecidableEq d]
    {M J B : ℕ} {ε ε' δ : ℝ} (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε'le : ε' ≤ ε)
    (P_one : CostedBatchProtocol d (Fin J → PeelingSigns M) B) (postBitOps : ℕ)
    (ρ : MState d) (b : Fin M → ℝ) (idealLaw : ProbDistribution (Fin J → PeelingSigns M))
    (hideal : probEvent idealLaw (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - b i|) ≤
      1 / (10 * (M : ℝ) ^ 2))
    (htv : tvDist (P_one.protocolLaw ρ) idealLaw ≤ 1 / (10 * (M : ℝ) ^ 2)) :
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    probEvent ((costedMedianAmp k_med P_one postBitOps).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - b i|) ≤ δ := by
  intro k_med
  rw [costedMedianAmp_probEvent_transcriptLaw k_med P_one postBitOps ρ
    (fun v => ∃ i : Fin M, ε < |v i - b i|)]
  have hdiff := (abs_le.mp (abs_event_diff_le_tvDist (P_one.protocolLaw ρ) idealLaw
    (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - b i|))).2
  have hcomp_fail : probEvent (P_one.protocolLaw ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - b i|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h15 : 1 / (10 * (M : ℝ) ^ 2) + 1 / (10 * (M : ℝ) ^ 2) = 1 / (5 * (M : ℝ) ^ 2) := by ring
    linarith
  have hmed := (median_amp_runs_of_inv_sq hM hδ0 hδ1 (P_one.protocolLaw ρ) (peelingMidAt J) b hcomp_fail).1
  exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans hmed

lemma probEvent_compl_of_fail_le {α : Type} [Fintype α] (μ : ProbDistribution α) {M : ℕ}
    (v : α → Fin M → ℝ) (b : Fin M → ℝ) {ε δ : ℝ}
    (hfail : probEvent μ (fun x => ∃ i : Fin M, ε < |v x i - b i|) ≤ δ) :
    1 - δ ≤ probEvent μ (fun x => ∀ i : Fin M, |v x i - b i| ≤ ε) := by
  have hsum : probEvent μ (fun x => ∀ i : Fin M, |v x i - b i| ≤ ε) +
      probEvent μ (fun x => ∃ i : Fin M, ε < |v x i - b i|) = 1 := by
    rw [probEvent_eq_expect, probEvent_eq_expect, ← probExpect_add]
    have h1 : ∀ x : α, (if ∀ i : Fin M, |v x i - b i| ≤ ε then (1 : ℝ) else 0) +
        (if ∃ i : Fin M, ε < |v x i - b i| then (1 : ℝ) else 0) = 1 := fun x => by
      by_cases h : ∀ i : Fin M, |v x i - b i| ≤ ε
      · have hne : ¬ ∃ i : Fin M, ε < |v x i - b i| := fun ⟨i, hi⟩ => not_lt.mpr (h i) hi
        simp [h, hne]
      · have hex : ∃ i : Fin M, ε < |v x i - b i| := by push Not at h; exact h
        simp [h, hex]
    simp_rw [h1]; exact probExpect_const μ 1
  linarith

private lemma cm_eps_half_bounds {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    0 < ε' ∧ ε' ≤ 1 ∧ ε' ≤ ε ∧ ε / 2 ≤ ε' ∧
    2 ≤ (M : ℝ) / ε' ∧
    1 / ε' ≤ 2 / ε ∧
    1 / ε' ^ 2 ≤ 4 / ε ^ 2 ∧
    paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
  intro ε'
  have h0 : 0 < ε' := lt_min hε0 (by norm_num)
  have h1 : ε' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hle : ε' ≤ ε := min_le_left _ _
  have hhalf : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : 2 ≤ (M : ℝ) / ε' := by
    rw [le_div_iff₀ h0]; linarith [min_le_right ε (1 / 2)]
  have hinv1 : 1 / ε' ≤ 2 / ε := by
    rw [div_le_div_iff₀ h0 hε0]; linarith
  have hinv2 : 1 / ε' ^ 2 ≤ 4 / ε ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ε') hinv1 2
    have hL : (1 / ε') ^ 2 = 1 / ε' ^ 2 := by ring
    have hR : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
    linarith
  have hPL : paperLog ((M : ℝ) / ε') ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hMeps : (M : ℝ) / ε' ≤ 2 * ((M : ℝ) / ε) := by
      rw [show 2 * ((M : ℝ) / ε) = (M : ℝ) * (2 / ε) by ring, div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have hlog : Real.logb 2 ((M : ℝ) / ε') ≤ Real.logb 2 ((M : ℝ) / ε) + 1 := by
      calc Real.logb 2 ((M : ℝ) / ε')
          ≤ Real.logb 2 (2 * ((M : ℝ) / ε)) := Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps
        _ = Real.logb 2 2 + Real.logb 2 ((M : ℝ) / ε) := Real.logb_mul (by norm_num) (by positivity)
        _ = Real.logb 2 ((M : ℝ) / ε) + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    unfold paperLog at hPL1 ⊢
    exact max_le (by linarith) (by linarith [le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  exact ⟨h0, h1, hle, hhalf, h2, hinv1, hinv2, hPL⟩

private lemma cm_median_amp_b_runs_le {M : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((2 * Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) ≤
      11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ) := by
  have hdummy : probEvent (ProbDistribution.constant (0 : Fin 1))
      (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) ≤ 1 / (5 * (M : ℝ) ^ 2) := by
    have h0 : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent; refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩; norm_num at hi
    rw [h0]; positivity
  exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
    (fun _ _ => 0) (fun _ => 0) hdummy).2

private lemma cm_zeroBlock_eq_of_isBlockEncoding {a n : ℕ}
    {U : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ}
    {A : Matrix (QubitVec n) (QubitVec n) ℂ}
    (h : IsBlockEncoding U A 1 0) : zeroBlock U = A := by
  open scoped Matrix.Norms.L2Operator in
  have h2 : ‖A - zeroBlock U‖ ≤ 0 := by
    simpa only [Complex.ofReal_one, one_smul] using h.2
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm

/-- Exact `n = 0` corner-case `CostedBatchProtocol` (0 copies, 0 gates, 0 oracles, `M` bit-ops,
    0 live qubits, exact output `((O i).mat Fin.elim0 Fin.elim0).re`). -/
lemma costed_oracle_witness_zero_case (M : ℕ) (O : Fin M → HermitianMat (QubitVec 0) ℂ)
    {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) :
    ∃ prot : CostedBatchProtocol (QubitVec 0) (Fin M → ℝ) 0,
      (∀ τ : prot.Transcript, CostedBatchProtocol.transcriptCopies τ = 0) ∧
      (∀ τ : prot.Transcript, CostedBatchProtocol.transcriptWork τ = M) ∧
      (∀ τ : prot.Transcript, CostedBatchProtocol.transcriptPeakQubits τ = 0) ∧
      ∀ ρ : MState (QubitVec 0),
        1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) := by
  let out₀ : Fin M → ℝ := fun i => ((O i).mat Fin.elim0 Fin.elim0).re
  refine ⟨.halt out₀ M 0, fun ⟨⟩ => rfl, fun ⟨⟩ => by change 0 + 0 + M = M; omega,
    fun ⟨⟩ => rfl, fun ρ => ?_⟩
  have hρ1 : ρ.m Fin.elim0 Fin.elim0 = 1 := by
    have htr : ρ.m.trace = 1 := by
      have hre := ρ.tr
      have him : ρ.m.trace.im = 0 := by
        have hH := congrArg Matrix.trace ρ.M.H
        rw [Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_eq_iff_im] at hH
        exact hH
      exact Complex.ext hre him
    have htr_eq : ρ.m.trace = ρ.m Fin.elim0 Fin.elim0 := by
      rw [Matrix.trace, Finset.sum_eq_single Fin.elim0]
      · rfl
      · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
      · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
    rw [← htr_eq]; exact htr
  have hexp : ∀ i : Fin M, ρ.exp_val (O i) = out₀ i := fun i => by
    change (ρ.m * (O i).mat).trace.re = ((O i).mat Fin.elim0 Fin.elim0).re
    have hmul : (ρ.m * (O i).mat).trace = ρ.m Fin.elim0 Fin.elim0 * (O i).mat Fin.elim0 Fin.elim0 := by
      rw [Matrix.trace, Finset.sum_eq_single Fin.elim0]
      · rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single Fin.elim0]
        · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
        · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
      · intro x _ hx; exact absurd (funext fun i => i.elim0) hx
      · intro h; exact absurd (Finset.mem_univ Fin.elim0) h
    rw [hmul, hρ1, one_mul]
  have hok : probEvent ((CostedBatchProtocol.halt out₀ M 0 :
        CostedBatchProtocol (QubitVec 0) (Fin M → ℝ) 0).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) = 1 := by
    rw [probEvent_eq_expect]; unfold probExpect
    have hall : ∀ i : Fin M, |out₀ i - ρ.exp_val (O i)| ≤ ε := fun i => by
      rw [hexp i, sub_self, abs_zero]; exact hε0.le
    change ∑ t : PUnit, (ProbDistribution.constant PUnit.unit t : ℝ) *
      (if ∀ i : Fin M, |out₀ i - ρ.exp_val (O i)| ≤ ε then (1 : ℝ) else 0) = 1
    rw [Fintype.sum_unique]
    simp [ProbDistribution.constant, hall]
  rw [hok]; linarith

end CostedCombinatorHelpers

/-! ## Section 2: Stage TV Budget, Logarithmic Precision & Work/Qubit Summation Algebra -/

section StageBudgetAndAlgebra

/-- Per-stage TV budget at peeling level `j : Fin (peelingLevels ε)` summing to `≤ 1 / (20 M^2)`
    across all `J` levels and all `L_j` stages per level. -/
def stageTVBudget (M k_q : ℕ) (ε : ℝ) (j : Fin (peelingLevels ε)) : ℝ :=
  1 / (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ) *
    (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ))

lemma stageTVBudget_pos {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) :
    0 < stageTVBudget M k_q ε j := by
  have hJpos : 0 < peelingLevels ε := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hLpos : 1 ≤ peelingStages M k_q (peelingLevels ε - 1 - j.val) :=
    (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le _)).1
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJposR : (0 : ℝ) < (peelingLevels ε : ℝ) := Nat.cast_pos.mpr hJpos
  have hLposR : (0 : ℝ) < (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  unfold stageTVBudget
  positivity

lemma sum_stageTVBudget_le {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    ∑ j : Fin (peelingLevels ε),
      (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j ≤
      1 / (20 * (M : ℝ) ^ 2) := by
  by_cases hJ0 : peelingLevels ε = 0
  · rw [Finset.sum_eq_zero (fun j _ => by have := j.isLt; omega)]
    positivity
  · have hJpos : (0 : ℝ) < (peelingLevels ε : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJ0)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm : ∀ j : Fin (peelingLevels ε),
        (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j =
          1 / (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ)) := fun j => by
      have hLpos : (0 : ℝ) < (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) :=
        Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one
          (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le _)).1)
      unfold stageTVBudget
      field_simp [hMpos.ne', hJpos.ne', hLpos.ne']
    calc ∑ j : Fin (peelingLevels ε),
            (peelingStages M k_q (peelingLevels ε - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j
        = ∑ _j : Fin (peelingLevels ε), (1 / (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ))) :=
            Finset.sum_congr rfl fun j _ => hterm j
      _ = (peelingLevels ε : ℝ) * (1 / (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ))) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (20 * (M : ℝ) ^ 2) := by field_simp [hMpos.ne', hJpos.ne']
      _ ≤ 1 / (20 * (M : ℝ) ^ 2) := le_rfl

lemma peelingLevels_le_four_paperLog {M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε) :
    (peelingLevels ε : ℝ) ≤ 4 * paperLog ((M : ℝ) / ε) := by
  have hlog_ge1 : 1 ≤ Real.logb 2 ((M : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hMeps2
  have hPL_eq : paperLog ((M : ℝ) / ε) = Real.logb 2 ((M : ℝ) / ε) := max_eq_right hlog_ge1
  have h1 := peelingLevels_le_log hε0 hε1
  have hlog1 : Real.logb 2 (1 / ε) ≤ Real.logb 2 ((M : ℝ) / ε) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (div_le_div_of_nonneg_right (by exact_mod_cast hM) hε0.le)
  rw [hPL_eq]; linarith

lemma peelingAExp_le_18_paperLog_Meps {M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε)) :
    (peelingAExp M (peelingLevels ε - 1 - j.val) : ℝ) ≤ 18 * paperLog ((M : ℝ) / ε) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : 1 ≤ Real.logb 2 ((M : ℝ) / ε) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) hMeps2
  have hPL_eq : paperLog ((M : ℝ) / ε) = Real.logb 2 ((M : ℝ) / ε) := max_eq_right hlog_ge1
  have hlogM : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((M : ℝ) / ε) :=
    Real.logb_le_logb_of_le one_lt_two hMpos ((le_div_iff₀ hε0).mpr (by nlinarith))
  have hlog_split : Real.logb 2 ((M : ℝ) / ε) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / ε) := by
    rw [show (M : ℝ) / ε = (M : ℝ) * (1 / ε) by ring, Real.logb_mul hMpos.ne' (by positivity)]
  have hclogM : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 (M : ℝ) + 1 := by
    by_cases hM1' : M ≤ 1
    · have : M = 1 := by omega
      subst this; simp
    · have hpos_c : 1 ≤ Nat.clog 2 M := by
        by_contra h0
        have hz : Nat.clog 2 M = 0 := by omega
        have := Nat.le_pow_clog (by norm_num : 1 < 2) M
        rw [hz, pow_zero] at this; omega
      have hlt : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
        exact_mod_cast (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega : Nat.clog 2 M - 1 < Nat.clog 2 M)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hlt.le
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      have hcast : (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by
        have hsub : Nat.clog 2 M = Nat.clog 2 M - 1 + 1 := by omega
        calc (Nat.clog 2 M : ℝ) = ((Nat.clog 2 M - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
          _ = ((Nat.clog 2 M - 1 : ℕ) : ℝ) + 1 := by push_cast; rfl
      linarith
  have hl_le : ((peelingLevels ε - 1 - j.val : ℕ) : ℝ) ≤ (peelingLevels ε : ℝ) - 1 := by
    have hJ1 : 1 ≤ peelingLevels ε := by have := j.isLt; omega
    have hsub : peelingLevels ε - 1 - j.val ≤ peelingLevels ε - 1 := Nat.sub_le _ _
    have h1 : ((peelingLevels ε - 1 - j.val : ℕ) : ℝ) ≤ ((peelingLevels ε - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsub
    rw [Nat.cast_sub hJ1, Nat.cast_one] at h1; exact h1
  have hJl := peelingLevels_le_log hε0 hε1
  unfold peelingAExp; rw [hPL_eq]; push_cast; linarith

/-- Uniform logarithmic precision bound for the finite-precision stage TV budget `stageTVBudget`. -/
lemma stageLogArg_le_paperLog_Meps {M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let q : ℕ := 2 ^ k_q
    let ξ := stageTVBudget M k_q ε j
    paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) ≤
      50 * paperLog ((M : ℝ) / ε) := by
  intro l q ξ
  set R : ℝ := (M : ℝ) / ε
  have hR2 : 2 ≤ R := hMeps2
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  have hM_le_R : (M : ℝ) ≤ R := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hq_le_R : (q : ℝ) ≤ R := by
    have h1 : (q : ℝ) ≤ max (2 : ℝ) (M : ℝ) := by
      have : ((2 ^ k_q : ℕ) : ℝ) ≤ ((max 2 M : ℕ) : ℝ) := by exact_mod_cast hkq_le
      simpa only [q, Nat.cast_max, Nat.cast_ofNat] using this
    exact h1.trans (max_le hR2 hM_le_R)
  have hX_le : (peelingX M l : ℝ) ≤ R ^ (29 : ℕ) :=
    (peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2
  have hPLR_le : paperLog R ≤ 2 * R := by
    unfold paperLog
    exact max_le (by linarith) (logb_two_le_two_mul hR1)
  have hJ_le : (peelingLevels ε : ℝ) ≤ R ^ (4 : ℕ) := by
    have h1 := peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2
    have h2 : (peelingLevels ε : ℝ) ≤ 8 * R := by linarith
    have h8 : (8 : ℝ) ≤ R ^ (3 : ℕ) := (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hR2 3)
    calc (peelingLevels ε : ℝ) ≤ 8 * R := h2
      _ ≤ R ^ (3 : ℕ) * R := mul_le_mul_of_nonneg_right h8 hRpos.le
      _ = R ^ (4 : ℕ) := by ring
  have hL_le : (peelingStages M k_q l : ℝ) ≤ R ^ (8 : ℕ) := by
    have h1 := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
    have hk1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
    have h2 : (peelingStages M k_q l : ℝ) ≤ 2 * (peelingAExp M l : ℝ) :=
      h1.trans (div_le_self (by positivity) hk1)
    have h3 := peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j
    have h4 : (peelingStages M k_q l : ℝ) ≤ 72 * R := by linarith
    have h72 : (72 : ℝ) ≤ R ^ (7 : ℕ) := (by norm_num : (72 : ℝ) ≤ 2 ^ (7 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hR2 7)
    calc (peelingStages M k_q l : ℝ) ≤ 72 * R := h4
      _ ≤ R ^ (7 : ℕ) * R := mul_le_mul_of_nonneg_right h72 hRpos.le
      _ = R ^ (8 : ℕ) := by ring
  have h20 : (20 : ℝ) ≤ R ^ (5 : ℕ) := (by norm_num : (20 : ℝ) ≤ 2 ^ (5 : ℕ)).trans
    (pow_le_pow_left₀ (by norm_num) hR2 5)
  have harg_le : max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ) ≤ R ^ (50 : ℕ) := by
    refine max_le (hR2.trans (le_self_pow₀ hR1 (by omega))) ?_
    have hdiv : (M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ =
        (M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) *
        (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ) * (peelingStages M k_q l : ℝ)) := by
      dsimp only [ξ, stageTVBudget]; rw [div_eq_mul_inv, one_div, inv_inv]
    rw [hdiv]
    calc (M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) *
          (20 * (M : ℝ) ^ 2 * (peelingLevels ε : ℝ) * (peelingStages M k_q l : ℝ))
        ≤ R * R ^ (29 : ℕ) * R * (R ^ (5 : ℕ) * R ^ (2 : ℕ) * R ^ (4 : ℕ) * R ^ (8 : ℕ)) := by
          gcongr
      _ = R ^ (50 : ℕ) := by ring
  have hlog50 : Real.logb 2 (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) ≤
      50 * paperLog R := by
    calc Real.logb 2 (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ))
        ≤ Real.logb 2 (R ^ (50 : ℕ)) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
      _ = 50 * Real.logb 2 R := by rw [Real.logb_pow]; norm_num
      _ ≤ 50 * paperLog R := mul_le_mul_of_nonneg_left (logb_two_le_paperLog R) (by norm_num)
  have hPL1 : 1 ≤ paperLog R := paperLog_ge_one R
  exact max_le (by linarith) hlog50

lemma stageLogArg_noQ_le_paperLog_Meps {M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let ξ := stageTVBudget M 1 ε j
    paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / ξ)) ≤
      50 * paperLog ((M : ℝ) / ε) := by
  intro l ξ
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hξ_pos := stageTVBudget_pos hM le_rfl h1_le_max j
  have hle : max 2 ((M : ℝ) * (peelingX M l : ℝ) / ξ) ≤
      max 2 ((M : ℝ) * (peelingX M l : ℝ) * ((2 ^ 1 : ℕ) : ℝ) / ξ) := by
    refine max_le_max_left 2 ?_
    have h1 : (M : ℝ) * (peelingX M l : ℝ) ≤ (M : ℝ) * (peelingX M l : ℝ) * ((2 ^ 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) * (peelingX M l : ℝ) := by positivity
      norm_num; linarith
    exact div_le_div_of_nonneg_right h1 hξ_pos.le
  have hmon : paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / ξ)) ≤
      paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * ((2 ^ 1 : ℕ) : ℝ) / ξ)) := by
    unfold paperLog
    exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) hle)
  exact hmon.trans (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 le_rfl h1_le_max j)

lemma paperLog_Meps_le_L_gate {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) :
    paperLog ((M : ℝ) / ε) ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) := by
  have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n + 1 by omega)) (by exact_mod_cast hS)
  have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
    calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
      _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
  have hdiv : (M : ℝ) / ε ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) :=
    (div_le_div_of_nonneg_right h1 hε0.le).trans (le_max_right _ _)
  unfold paperLog
  exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) hdiv)

lemma paperLog_M_le_L_gate {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    paperLog (M : ℝ) ≤ paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) := by
  have hMle : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  have h1 : paperLog (M : ℝ) ≤ paperLog ((M : ℝ) / ε) := by
    unfold paperLog
    exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) hMle)
  exact h1.trans (paperLog_Meps_le_L_gate hM hS hε0)

/-- Space-optimal extra precision qubits `64 * (paperLog (max 2 (M * X_l * q / ξ_j)) + 1)` are
    absorbed into `(2^40) * paperLog C_star * (S + n (paperLog M)^2 / (ε^2 log q))`. -/
lemma space_extra_precision_qubits_le {n M S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) (C_star : ℝ)
    (j : Fin (peelingLevels ε)) :
    let l := peelingLevels ε - 1 - j.val
    let q : ℕ := 2 ^ k_q
    let ξ := stageTVBudget M k_q ε j
    64 * (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) + 1) ≤
      (2 : ℝ) ^ (40 : ℕ) * paperLog C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
  intro l q ξ
  have hlogq_eq : Real.logb 2 (q : ℝ) = (k_q : ℝ) := by
    dsimp only [q]; push_cast; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hkq_pos : (0 : ℝ) < (k_q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkq_le_PLM : (k_q : ℝ) ≤ paperLog (M : ℝ) := by
    by_cases hM2 : M ≤ 2
    · have h2 : 2 ^ k_q ≤ 2 := by omega
      have hk1 : k_q ≤ 1 := by
        by_contra hgt; push Not at hgt
        have : 2 ^ 2 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hgt
        omega
      have : (k_q : ℝ) ≤ 1 := by exact_mod_cast hk1
      exact this.trans (paperLog_ge_one _)
    · have hmax : max 2 M = M := by omega
      rw [hmax] at hkq_le
      have hcast : ((2 ^ k_q : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkq_le
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
      exact hlog.trans (logb_two_le_paperLog _)
  have hPLM1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ 3 * paperLog (M : ℝ) / ε ^ 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1eps_ge1 : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    have hsplit : Real.logb 2 ((M : ℝ) / ε) = Real.logb 2 (M : ℝ) + Real.logb 2 (1 / ε) := by
      rw [show (M : ℝ) / ε = (M : ℝ) * (1 / ε) by ring, Real.logb_mul hMpos.ne' (by positivity)]
    have hlog1eps : Real.logb 2 (1 / ε) ≤ 2 * (1 / ε) := logb_two_le_two_mul h1eps_ge1
    have h1eps_sq : 1 / ε ≤ 1 / ε ^ 2 := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hε0) this
    have hPLM_div : paperLog (M : ℝ) ≤ paperLog (M : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have : ε ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2eps_div : 2 * (1 / ε) ≤ 2 * paperLog (M : ℝ) / ε ^ 2 := by
      calc 2 * (1 / ε) ≤ 2 * (1 / ε ^ 2) := by linarith
        _ = 2 * 1 / ε ^ 2 := by ring
        _ ≤ 2 * paperLog (M : ℝ) / ε ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
    have hlogM_le := logb_two_le_paperLog (M : ℝ)
    change max 1 (Real.logb 2 ((M : ℝ) / ε)) ≤ 3 * paperLog (M : ℝ) / ε ^ 2
    refine max_le ?_ ?_
    · have h1div : (1 : ℝ) ≤ paperLog (M : ℝ) / ε ^ 2 := by linarith
      have h3 : 3 * (paperLog (M : ℝ) / ε ^ 2) = 3 * paperLog (M : ℝ) / ε ^ 2 := by ring
      linarith
    · rw [hsplit]
      have h3 : paperLog (M : ℝ) / ε ^ 2 + 2 * paperLog (M : ℝ) / ε ^ 2 = 3 * paperLog (M : ℝ) / ε ^ 2 := by ring
      linarith
  have hstep1 := stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j
  have hPLMeps1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
  have h64_le : 64 * (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) + 1) ≤
      (64 * 51 * 3 : ℝ) * (paperLog (M : ℝ) / ε ^ 2) := by
    have h1 : paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) + 1 ≤
        51 * paperLog ((M : ℝ) / ε) := by linarith
    have h2 : 51 * paperLog ((M : ℝ) / ε) ≤ 51 * (3 * paperLog (M : ℝ) / ε ^ 2) :=
      mul_le_mul_of_nonneg_left hPLMeps_le (by norm_num)
    have h3 : 64 * (51 * (3 * paperLog (M : ℝ) / ε ^ 2)) = (64 * 51 * 3 : ℝ) * (paperLog (M : ℝ) / ε ^ 2) := by ring
    linarith
  have hrat_le : paperLog (M : ℝ) / ε ^ 2 ≤
      (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
    rw [hlogq_eq]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : paperLog (M : ℝ) * (k_q : ℝ) ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 := by
      calc paperLog (M : ℝ) * (k_q : ℝ)
          ≤ paperLog (M : ℝ) * paperLog (M : ℝ) := mul_le_mul_of_nonneg_left hkq_le_PLM (by linarith)
        _ = 1 * (paperLog (M : ℝ)) ^ 2 := by ring
        _ ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hn1 (by positivity)
    rw [div_le_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
    have hrew : paperLog (M : ℝ) * (ε ^ 2 * (k_q : ℝ)) = (paperLog (M : ℝ) * (k_q : ℝ)) * ε ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg ε)
  have hPLCs1 : 1 ≤ paperLog C_star := paperLog_ge_one _
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hnum : (64 * 51 * 3 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) * paperLog C_star := by
    have h40 : (64 * 51 * 3 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
    nlinarith
  have hterm_nn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
    rw [hlogq_eq]; positivity
  calc 64 * (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / ξ)) + 1)
      ≤ (64 * 51 * 3 : ℝ) * (paperLog (M : ℝ) / ε ^ 2) := by linarith
    _ ≤ (64 * 51 * 3 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hrat_le (by norm_num)
    _ ≤ ((2 : ℝ) ^ (40 : ℕ) * paperLog C_star) *
        ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
        mul_le_mul_of_nonneg_right hnum hterm_nn
    _ ≤ (2 : ℝ) ^ (40 : ℕ) * paperLog C_star *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Helper: bound `projectivePhaseResources.cliffordTGates` uniformly using `60 * L_gate`. -/
lemma peeling_res_gates_le_Csk {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) (sk : SolovayKitaevSpec)
    (j : Fin (peelingLevels ε))
    (hgate :
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let l := peelingLevels ε - 1 - j.val
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
      max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
  intro l L_gate
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  set B := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hMeps_le_B : (M : ℝ) / ε ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n + 1 by omega)) (by exact_mod_cast hS)
    have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  have harg_le : max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
      (peelingX M l : ℝ) / ε) ≤ B ^ (59 : ℕ) := by
    refine max_le (hB2.trans (le_self_pow₀ (by linarith) (by omega))) ?_
    have h1 : (M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
        (peelingX M l : ℝ) / ε =
        ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M k_q j.val l : ℝ) *
        (peelingX M l : ℝ) := by ring
    rw [h1]
    have hmain : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤ B := le_max_right _ _
    have hK59 : (peelingK M k_q j.val l : ℝ) ≤ B ^ (29 : ℕ) :=
      hpoly.1.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29)
    have hX59 : (peelingX M l : ℝ) ≤ B ^ (29 : ℕ) :=
      hpoly.2.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29)
    calc ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * (peelingK M k_q j.val l : ℝ) * (peelingX M l : ℝ)
        ≤ B * B ^ (29 : ℕ) * B ^ (29 : ℕ) :=
          mul_le_mul (mul_le_mul hmain hK59 (by positivity) (by positivity)) hX59 (by positivity) (by positivity)
      _ = B ^ (59 : ℕ) := by ring
  have hlog60 : paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
      (peelingX M l : ℝ) / ε)) ≤ 60 * L_gate := by
    have hlog59 : Real.logb 2 (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
        (peelingX M l : ℝ) / ε)) ≤ 59 * L_gate := by
      calc Real.logb 2 _ ≤ Real.logb 2 (B ^ (59 : ℕ)) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
        _ = 59 * Real.logb 2 B := by rw [Real.logb_pow]; norm_num
        _ ≤ 59 * L_gate := mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num)
    unfold paperLog; exact max_le (by linarith) (by linarith)
  have hsk_pos := sk.constC_pos
  have hsk_le : sk.constC ≤ max 1 sk.constC := le_max_right _ _
  have hpow60 : (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
      (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3) ≤
      (60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3) := by
    calc _ ≤ (60 * L_gate) ^ (sk.polyDeg + 3) :=
          pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlog60 _
      _ = (60 : ℝ) ^ (sk.polyDeg + 3) * L_gate ^ (sk.polyDeg + 3) := mul_pow _ _ _
      _ = (60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3) := by rw [pow_add]
  have h8400 : (4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg =
      (8400 : ℝ) ^ sk.polyDeg := by rw [← mul_pow, ← mul_pow]; norm_num
  have hnum : (22000000 * (60 : ℝ) ^ 3 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
  refine hgate.trans ?_
  calc sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
        ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog _) ^ (sk.polyDeg + 3)
      ≤ max 1 sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
        ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
        ((60 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ 3 * L_gate ^ (sk.polyDeg + 3)) := by
        have h1 : 0 ≤ ((peelingK M k_q j.val l : ℝ) * (n : ℝ) +
            Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by positivity
        have h2 : 0 ≤ (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3) :=
          pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _
        gcongr
    _ = max 1 sk.constC * ((4 : ℝ) ^ sk.polyDeg * (35 : ℝ) ^ sk.polyDeg * (60 : ℝ) ^ sk.polyDeg) *
        (22000000 * (60 : ℝ) ^ 3) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
        ring
    _ ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3) *
        ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
        rw [h8400]
        have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
        gcongr

private lemma cm_sum_fin_rev_eq_range (J : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin J, f (J - 1 - j.val) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun j _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl
    have hlJ : l < J := Finset.mem_range.mp hl
    exact ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

/-- Single-run work summation bound for the compiled **Retained** branch (`k_q = 1`):
    `∑_j L_j * C_ret * M * (paperLog X_l)^3 * (paperLog (max 2 (M * X_l / ξ_j)))^2 *
       (res_j.cliffordTGates + 1 + (n * K_j + 1) * (paperLog X_l)^2 + M + 1)`
    is bounded by `Õ(M^2 S / ε + M n / ε^2)`. -/
lemma retained_single_run_work_sum_le {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (sk : SolovayKitaevSpec) (C_work : ℝ) (hC_work : 1 ≤ C_work)
    (hgate_all : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M 1 j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M 1 l : ℝ) *
        (C_work * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1))) ≤
      C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 13) := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
  set C_sk : ℝ := max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3)
  have hCsk_ge1 : 1 ≤ C_sk := by
    dsimp only [C_sk]
    have h1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (8400 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have h4 : (1 : ℝ) ≤ L_gate ^ (sk.polyDeg + 3) := one_le_pow₀ hL_ge1
    have ha : 1 ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg := one_le_mul_of_one_le_of_one_le h1 h2
    have hb : 1 ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha h3
    exact one_le_mul_of_one_le_of_one_le hb h4
  -- Per-level bound split into geometric-summed part + `J`-uniform part
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M 1 l : ℝ) *
        (C_work * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1)) ≤
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6) := by
    intro j l K_j X_l ξ_j res
    have hres_le := peeling_res_gates_le_Csk hM hS hε0 hε1 hMeps2 le_rfl h1_le_max sk j (hgate_all j)
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_noQ_le_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hlogξ2 : (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) :=
      (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
    have hL1 : (peelingStages M 1 l : ℝ) = a₀ + (l : ℝ) := by
      unfold peelingStages; simp [ha_eq]
    have ha_ge1 : 1 ≤ a₀ + (l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have ha_le_18 : a₀ + (l : ℝ) ≤ 18 * L_gate := by
      rw [← ha_eq]; exact (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
      simpa [K_j, l, J, ha_eq] using h1
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have h1 : Real.sqrt (K_j : ℝ) ≤ Real.sqrt (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
        Real.sqrt_le_sqrt hK_ub
      have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
        rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
      have hsq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
          18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916]; ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
      have hrt : Real.sqrt 18504 ≤ 18504 := by
        calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 18504 := Real.sqrt_sq (by norm_num)
      have hrew : (18504 : ℝ) * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) =
          18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
      exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) hrew)
    -- Bound the inner bracket `res.cliffordTGates + 1 + (n * K_j + 1) * (a₀ + l)^2 + M + 1`
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have h1eps : 1 ≤ 1 / ε := (one_le_div hε0).mpr hε1
    have hM_le_MS : (M : ℝ) ≤ (M : ℝ) * (S : ℝ) / ε := by
      have h1 : (1 : ℝ) ≤ (S : ℝ) / ε := by
        rw [le_div_iff₀ hε0]; linarith
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * ((S : ℝ) / ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (M : ℝ) * (S : ℝ) / ε := by ring
    have ha2_ge1 : (1 : ℝ) ≤ (a₀ + (l : ℝ)) ^ 2 := one_le_pow₀ ha_ge1
    have hbracket :
        (res.cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
        C_sk * (2 * (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
          Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
          3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) := by
      have hterm1 : (K_j : ℝ) * (n : ℝ) ≤ (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 :=
        le_mul_of_one_le_right (by positivity) ha2_ge1
      have hterm2 : ((n : ℝ) * (K_j : ℝ)) * (a₀ + (l : ℝ)) ^ 2 ≤
          C_sk * ((K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2) := by
        have : ((n : ℝ) * (K_j : ℝ)) * (a₀ + (l : ℝ)) ^ 2 = (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 := by ring
        rw [this]; exact le_mul_of_one_le_left (by positivity) hCsk_ge1
      have hterm3 : 1 + (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤
          C_sk * (3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) := by
        have h1 : 1 + (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1 ≤ 3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2 := by
          have hMS1 : 1 ≤ (M : ℝ) * (S : ℝ) / ε := hM1.trans hM_le_MS
          have h2a : (2 : ℝ) + (M : ℝ) ≤ 2 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2 := by
            have h2MS : (2 : ℝ) + (M : ℝ) ≤ 3 * ((M : ℝ) * (S : ℝ) / ε) := by linarith only [hM1, hM_le_MS]
            have ha12 : (12 : ℝ) ≤ a₀ + (l : ℝ) := by rw [← ha_eq]; unfold peelingAExp; push_cast; linarith
            have ha2_ge2 : (2 : ℝ) ≤ (a₀ + (l : ℝ)) ^ 2 := by nlinarith only [ha12]
            nlinarith only [h2MS, ha2_ge2, hMS1]
          nlinarith only [h2a, hMS1, ha2_ge1]
        exact h1.trans (le_mul_of_one_le_left (by positivity) hCsk_ge1)
      have hres_le' : (res.cliffordTGates : ℝ) ≤
          C_sk * ((K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) :=
        hres_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      linarith
    rw [hL1, hPLX]
    have hprod_bound :
        (a₀ + (l : ℝ)) * (C_work * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (a₀ + (l : ℝ)) ^ 2 + (M : ℝ) + 1)) ≤
        C_work * C_sk * 2500 * L_gate ^ 2 *
          ((M : ℝ) * (a₀ + (l : ℝ)) ^ 4 *
            (2 * (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 +
              Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
              3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2)) := by
      have h1 := mul_le_mul hlogξ2 hbracket (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a₀ + (l : ℝ)) * (C_work * (M : ℝ) * (a₀ + (l : ℝ)) ^ 3) by positivity)
      linarith
    refine hprod_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Substitute `K_j`, `sqrt K_j`, and `(a₀ + l)^6 ≤ (18 L_gate)^6`
    have hpart1 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2) ≤
        37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * 2 * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (2 * (K_j : ℝ) * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2)
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * 2 * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 * (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * 2 * (n : ℝ) * (a₀ + (l : ℝ)) ^ 2 *
            (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) := hmul
        _ = 37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by ring
    have hpart2 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (M : ℝ) * (S : ℝ) *
            (18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) := hmul
        _ = 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5) := by ring
    have hpart3 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2) ≤
        3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by
      have hpow6 : (a₀ + (l : ℝ)) ^ 6 ≤ (18 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) ha_le_18 6
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 4 * (3 * ((M : ℝ) * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 2)
          = 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 6 := by ring
        _ ≤ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (18 * L_gate) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = 3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by ring
    linarith
  -- Sum over `j : Fin J` using `geom_poly_sum_bound` (for `d = 8`, `d = 5`) and `J ≤ 4 L_gate`
  have hsum8 := (geom_poly_sum_bound (d := 8) (by omega) ha0_ge1 J).2.2.2
  have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8 ≤
      20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by
    rw [cm_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8)]
    calc ∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8
        ≤ 20 * (40 : ℝ) ^ 8 * a₀ ^ 8 := hsum8
      _ ≤ 20 * (40 : ℝ) ^ 8 * (18 * L_gate) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 8) (by positivity)
      _ = 20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5 ≤
      20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 := by
    rw [cm_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
    have hL58 : L_gate ^ 5 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc ∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5
        ≤ 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 := hsum5
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 * L_gate) ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 5) (by positivity)
      _ = 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 5 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8 :=
          mul_le_mul_of_nonneg_left hL58 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 6 ≤ 4 * L_gate ^ 8 := by
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc (J : ℝ) * L_gate ^ 6 ≤ (4 * L_gate) * L_gate ^ 6 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 7 := by ring
      _ ≤ 4 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by norm_num)
  have hsum_le :
      (∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (C_work * (M : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3 *
            (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε j))) ^ 2 *
            (((projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
                (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + 1 +
              ((n : ℝ) * (peelingK M 1 j.val (J - 1 - j.val) : ℝ) + 1) *
                (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 2 + (M : ℝ) + 1))) ≤
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) := by
    calc ∑ j : Fin J, _
        ≤ ∑ j : Fin J, (C_work * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = C_work * C_sk * 2500 * L_gate ^ 2 *
            (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) *
                (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5) +
             3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((J : ℝ) * L_gate ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hS3 (show 0 ≤ 3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          linarith
  refine hsum_le.trans ?_
  have hcoef1 : (2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hcoef2 : (2500 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 3 * 18 ^ 6 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
  have hLpow : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8 = L_gate ^ (sk.polyDeg + 13) := by
    rw [← pow_add, ← pow_add]
  have hinner :
      2500 * (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
        3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8 := by
    have hrew :
        2500 * (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
          18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
          3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) =
        ((2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
         (2500 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 3 * 18 ^ 6 * 4)) *
           ((M : ℝ) ^ 2 * (S : ℝ) / ε)) * L_gate ^ 8 := by ring
    rw [hrew]
    have hnn1 : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 := by positivity
    have hnn2 : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by positivity
    have hsum_coef :
        (2500 * (37008 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
        (2500 * (18504 * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5) + 3 * 18 ^ 6 * 4)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε) ≤
        (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hcoef1 hnn1
      have h2 := mul_le_mul_of_nonneg_right hcoef2 hnn2
      linarith
    exact mul_le_mul_of_nonneg_right hsum_coef (by positivity)
  have hfact :
      C_work * C_sk * 2500 * L_gate ^ 2 *
        (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) =
      (C_work * C_sk * L_gate ^ 2) *
        (2500 * (37008 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 5 * (18 : ℝ) ^ 5 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8))) := by ring
  rw [hfact]
  calc (C_work * C_sk * L_gate ^ 2) * _
      ≤ (C_work * C_sk * L_gate ^ 2) *
          ((2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg *
          ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8) := by dsimp only [C_sk]; ring
    _ = C_work * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := by rw [h2pow, hLpow]

/-- Single-run work summation bound for the compiled **Fresh** branch (`q = 2 ^ k_q`):
    `Õ(q^3 * (M^2 S / ε + M n / ε^2))`. -/
lemma fresh_single_run_work_sum_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (sk : SolovayKitaevSpec) (C_work C_fresh : ℝ) (hC_work : 1 ≤ C_work) (hC_fresh : 1 ≤ C_fresh)
    (hgate_all : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∑ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + (M : ℝ) + 1))) ≤
      C_work * C_fresh * (q : ℝ) ^ 3 * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
        L_gate ^ (sk.polyDeg + 13) := by
  intro J q L_gate
  have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLM_le : paperLog (M : ℝ) ≤ L_gate := paperLog_M_le_L_gate hM hS hε0 hε1
  have hPLMeps_le : paperLog ((M : ℝ) / ε) ≤ L_gate := paperLog_Meps_le_L_gate hM hS hε0
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
  set C_sk : ℝ := max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) * L_gate ^ (sk.polyDeg + 3)
  have hCsk_ge1 : 1 ≤ C_sk := by
    dsimp only [C_sk]
    have h1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (8400 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (43 : ℕ) := by norm_num
    have h4 : (1 : ℝ) ≤ L_gate ^ (sk.polyDeg + 3) := one_le_pow₀ hL_ge1
    have ha : 1 ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg := one_le_mul_of_one_le_of_one_le h1 h2
    have hb : 1 ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha h3
    exact one_le_mul_of_one_le_of_one_le hb h4
  have hkq1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
  have hterm : ∀ j : Fin J,
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          ((res.cliffordTGates : ℝ) + 1 + (M : ℝ) + 1)) ≤
      C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
        (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6) := by
    intro j l X_l ξ_j res
    set K_j := peelingK M k_q j.val l
    have hres_le := peeling_res_gates_le_Csk hM hS hε0 hε1 hMeps2 hkq hkq_le sk j (hgate_all j)
    have hlogξ : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ 50 * L_gate :=
      (stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j).trans (by linarith)
    have hlogξ2 : (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 ≤ 2500 * L_gate ^ 2 := by
      calc _ ≤ (50 * L_gate) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hlogξ 2
        _ = 2500 * L_gate ^ 2 := by ring
    have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
    have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) :=
      (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
    have hL_le : (peelingStages M k_q l : ℝ) ≤ 2 * (a₀ + (l : ℝ)) := by
      have h1 := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
      rw [ha_eq] at h1
      exact h1.trans (div_le_self (by positivity) hkq1)
    have ha_le_18 : a₀ + (l : ℝ) ≤ 18 * L_gate := by
      rw [← ha_eq]; exact (peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j).trans (by linarith)
    have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
      have h1 := (peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)).2.2
      rw [ha_eq] at h1
      refine h1.trans ?_
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hε0)
      exact le_mul_of_one_le_right (sq_nonneg ε) hkq1
    have hsqrtK_ub : Real.sqrt (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
      have h1 : Real.sqrt (K_j : ℝ) ≤ Real.sqrt (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) :=
        Real.sqrt_le_sqrt hK_ub
      have h916 : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
        rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
      have hsq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
          18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916]; ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
      have hrt : Real.sqrt 18504 ≤ 18504 := by
        calc Real.sqrt 18504 ≤ Real.sqrt (18504 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 18504 := Real.sqrt_sq (by norm_num)
      have hrew : (18504 : ℝ) * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) =
          18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
      exact h1.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right hrt (by positivity)) hrew)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hM_le_MS : (M : ℝ) ≤ (M : ℝ) * (S : ℝ) / ε := by
      have h1 : (1 : ℝ) ≤ (S : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * ((S : ℝ) / ε) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (M : ℝ) * (S : ℝ) / ε := by ring
    have hbracket :
        (res.cliffordTGates : ℝ) + 1 + (M : ℝ) + 1 ≤
        C_sk * ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
          3 * ((M : ℝ) * (S : ℝ) / ε)) := by
      have hM2 : (1 : ℝ) + (M : ℝ) + 1 ≤ 3 * ((M : ℝ) * (S : ℝ) / ε) := by linarith
      have h3 := hM2.trans (le_mul_of_one_le_left (by positivity) hCsk_ge1)
      linarith
    rw [hPLX]
    have hprod_bound :
        (peelingStages M k_q l : ℝ) *
          (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 *
            (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
            ((res.cliffordTGates : ℝ) + 1 + (M : ℝ) + 1)) ≤
        C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
          ((M : ℝ) * (a₀ + (l : ℝ)) ^ 6 *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) +
              3 * ((M : ℝ) * (S : ℝ) / ε))) := by
      have h1 := mul_le_mul hlogξ2 hbracket (by positivity) (by positivity)
      have h2 := mul_le_mul hL_le
        (mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (a₀ + (l : ℝ)) ^ 5 by positivity))
        (by positivity) (by positivity)
      linarith
    refine hprod_bound.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hpart1 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * ((K_j : ℝ) * (n : ℝ)) ≤
        18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by
      have hmul := mul_le_mul_of_nonneg_left hK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (n : ℝ) by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * ((K_j : ℝ) * (n : ℝ))
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (n : ℝ) * (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (n : ℝ) *
            (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) := hmul
        _ = 18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8) := by ring
    have hpart2 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrtK_ub (show 0 ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (M : ℝ) * (S : ℝ) by positivity)
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))
          = (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (M : ℝ) * (S : ℝ) * Real.sqrt (K_j : ℝ) := by ring
        _ ≤ (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (M : ℝ) * (S : ℝ) *
            (18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) := hmul
        _ = 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7) := by ring
    have hpart3 : (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (3 * ((M : ℝ) * (S : ℝ) / ε)) ≤
        3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by
      have hpow6 : (a₀ + (l : ℝ)) ^ 6 ≤ (18 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) ha_le_18 6
      calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 6 * (3 * ((M : ℝ) * (S : ℝ) / ε))
          = 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (a₀ + (l : ℝ)) ^ 6 := by ring
        _ ≤ 3 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (18 * L_gate) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow6 (by positivity)
        _ = 3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6 := by ring
    linarith
  have hsum8 := (geom_poly_sum_bound (d := 8) (by omega) ha0_ge1 J).2.2.2
  have hsum7 := (geom_poly_sum_bound (d := 7) (by omega) ha0_ge1 J).2.1
  have hJ_le : (J : ℝ) ≤ 4 * L_gate := (peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2).trans (by linarith)
  have hS1 : ∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8 ≤
      20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by
    rw [cm_sum_fin_rev_eq_range J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8)]
    calc ∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 8
        ≤ 20 * (40 : ℝ) ^ 8 * a₀ ^ 8 := hsum8
      _ ≤ 20 * (40 : ℝ) ^ 8 * (18 * L_gate) ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 8) (by positivity)
      _ = 20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8 := by ring
  have hS2 : ∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7 ≤
      20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8 := by
    rw [cm_sum_fin_rev_eq_range J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7)]
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc ∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 7
        ≤ 20 * (40 : ℝ) ^ 7 * a₀ ^ 7 := hsum7
      _ ≤ 20 * (40 : ℝ) ^ 7 * (18 * L_gate) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha0_ub 7) (by positivity)
      _ = 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 7 := by ring
      _ ≤ 20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8 :=
          mul_le_mul_of_nonneg_left hL78 (by positivity)
  have hS3 : (J : ℝ) * L_gate ^ 6 ≤ 4 * L_gate ^ 8 := by
    have hL78 : L_gate ^ 7 ≤ L_gate ^ 8 := pow_le_pow_right₀ hL_ge1 (by omega)
    calc (J : ℝ) * L_gate ^ 6 ≤ (4 * L_gate) * L_gate ^ 6 := mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 4 * L_gate ^ 7 := by ring
      _ ≤ 4 * L_gate ^ 8 := mul_le_mul_of_nonneg_left hL78 (by norm_num)
  have hsum_le :
      (∑ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (C_work * C_fresh * (q : ℝ) ^ 3 * (M : ℝ) * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 5 *
            (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ 2 *
            (((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
                (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + 1 + (M : ℝ) + 1))) ≤
      C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
        (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) := by
    calc ∑ j : Fin J, _
        ≤ ∑ j : Fin J, (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
            (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7) +
             3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * L_gate ^ 6)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
            (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) *
                (∑ j : Fin J, (9 / 16 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 8) +
             18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                (∑ j : Fin J, (3 / 4 : ℝ) ^ (J - 1 - j.val) * (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 7) +
             3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((J : ℝ) * L_gate ^ 6)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) by positivity)
          have h2 := mul_le_mul_of_nonneg_left hS2 (show 0 ≤ 18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          have h3 := mul_le_mul_of_nonneg_left hS3 (show 0 ≤ 3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) by positivity)
          linarith
  refine hsum_le.trans ?_
  have hcoef1 : (5000 * (18504 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8)) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have hcoef2 : (5000 * (18504 * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) + 3 * 18 ^ 6 * 4) : ℝ) ≤ (2 : ℝ) ^ (117 : ℕ) := by norm_num
  have h2pow : (2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ) = (2 : ℝ) ^ (160 : ℕ) := by rw [← pow_add]
  have hLpow : L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8 = L_gate ^ (sk.polyDeg + 13) := by
    rw [← pow_add, ← pow_add]
  have hinner :
      5000 * (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
        18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
        3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) ≤
      (2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8 := by
    have hrew :
        5000 * (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
          18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
          3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) =
        ((5000 * (18504 * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8))) * ((M : ℝ) * (n : ℝ) / ε ^ 2) +
         (5000 * (18504 * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7) + 3 * 18 ^ 6 * 4)) *
           ((M : ℝ) ^ 2 * (S : ℝ) / ε)) * L_gate ^ 8 := by ring
    rw [hrew]
    have h1 := mul_le_mul_of_nonneg_right hcoef1 (show 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef2 (show 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hfact :
      C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * 5000 * L_gate ^ 2 *
        (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8)) =
      (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * L_gate ^ 2) *
        (5000 * (18504 * ((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 8 * (18 : ℝ) ^ 8 * L_gate ^ 8) +
         18504 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 7 * (18 : ℝ) ^ 7 * L_gate ^ 8) +
         3 * 18 ^ 6 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (4 * L_gate ^ 8))) := by ring
  rw [hfact]
  calc (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * L_gate ^ 2) * _
      ≤ (C_work * C_fresh * (q : ℝ) ^ 3 * C_sk * L_gate ^ 2) *
          ((2 : ℝ) ^ (117 : ℕ) * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ 8) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = C_work * C_fresh * (q : ℝ) ^ 3 * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg *
          ((2 : ℝ) ^ (43 : ℕ) * (2 : ℝ) ^ (117 : ℕ)) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          (L_gate ^ (sk.polyDeg + 3) * L_gate ^ 2 * L_gate ^ 8) := by dsimp only [C_sk]; ring
    _ = C_work * C_fresh * (q : ℝ) ^ 3 * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (sk.polyDeg + 13) := by rw [h2pow, hLpow]

/-- Per-level polynomial work bound for `space_full_work_sum_le` (extracted for fast elaboration). -/
private lemma space_work_level_term_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (sk : SolovayKitaevSpec) (C_work C_hash : ℝ) (D_work : ℕ)
    (hC_work : 1 ≤ C_work) (hC_hash : 1 ≤ C_hash)
    (j : Fin (peelingLevels ε))
    (hgate :
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    let l := J - 1 - j.val
    let K_j := peelingK M k_q j.val l
    let X_l := peelingX M l
    let ξ_j := stageTVBudget M k_q ε j
    let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
    (peelingStages M k_q l : ℝ) *
      (C_work * C_hash *
        (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work *
        ((res.cliffordTGates : ℝ) + 1 + 1)) ≤
    C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (60 : ℕ) *
      P ^ (70 * D_work + sk.polyDeg + 36) := by
  intro J q P l K_j X_l ξ_j res
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMeps_le_P : (M : ℝ) / ε ≤ P := by
    dsimp only [P]
    have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n : ℝ) + 1) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  have hP2 : 2 ≤ P := hMeps2.trans hMeps_le_P
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hn1_le_P : (n : ℝ) + 1 ≤ P := by
    dsimp only [P]
    have hMS : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
    have h1 : ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
      calc ((n : ℝ) + 1) * ε ≤ ((n : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
        _ ≤ ((n : ℝ) + 1) * ((M : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hMS (by positivity)
        _ = ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by ring
    exact (le_div_iff₀ hε0).mpr h1
  have hM_le_P : (M : ℝ) ≤ P := ((le_div_iff₀ hε0).mpr (by nlinarith only [hε1, hM1])).trans hMeps_le_P
  have hS_le_P : (S : ℝ) ≤ P := by
    dsimp only [P]
    have hnM : (1 : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hM1
    have h1 : (S : ℝ) * ε ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
      calc (S : ℝ) * ε ≤ (S : ℝ) * 1 := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg _)
        _ = 1 * (S : ℝ) := by ring
        _ ≤ (((n : ℝ) + 1) * (M : ℝ)) * (S : ℝ) := mul_le_mul_of_nonneg_right hnM (Nat.cast_nonneg _)
    exact (le_div_iff₀ hε0).mpr h1
  have hq_le_P : (q : ℝ) ≤ P := by
    have h1 : (q : ℝ) ≤ max (2 : ℝ) (M : ℝ) := by
      have : ((2 ^ k_q : ℕ) : ℝ) ≤ ((max 2 M : ℕ) : ℝ) := by exact_mod_cast hkq_le
      simpa only [q, Nat.cast_max, Nat.cast_ofNat] using this
    exact h1.trans (max_le hP2 hM_le_P)
  have hPLP : paperLog ((M : ℝ) / ε) ≤ 2 * P := by
    have h1 : paperLog ((M : ℝ) / ε) ≤ paperLog P := by
      unfold paperLog; exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps_le_P)
    exact h1.trans (max_le (by linarith) (logb_two_le_two_mul hP1))
  have hLgate_le : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ≤ 2 * P := by
    have hrew : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε = P := by dsimp only [P]; push_cast; ring
    rw [hrew, max_eq_right hP2]
    exact max_le (by linarith) (logb_two_le_two_mul hP1)
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_P : (K_j : ℝ) ≤ P ^ (29 : ℕ) := hpoly.1.trans (pow_le_pow_left₀ (by positivity) hMeps_le_P 29)
  have hX_P : (X_l : ℝ) ≤ P ^ (29 : ℕ) := hpoly.2.trans (pow_le_pow_left₀ (by positivity) hMeps_le_P 29)
  have hK1_P : (K_j : ℝ) + 1 ≤ P ^ (30 : ℕ) := by
    have h1 : (1 : ℝ) ≤ P ^ (29 : ℕ) := one_le_pow₀ hP1
    have h2 : 2 * P ^ (29 : ℕ) ≤ P * P ^ (29 : ℕ) := mul_le_mul_of_nonneg_right hP2 (pow_nonneg hPpos.le _)
    calc (K_j : ℝ) + 1 ≤ P ^ (29 : ℕ) + P ^ (29 : ℕ) := by linarith only [hK_P, h1]
      _ = 2 * P ^ (29 : ℕ) := by ring
      _ ≤ P * P ^ (29 : ℕ) := h2
      _ = P ^ (30 : ℕ) := by ring
  have hlogξ_P : paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ P ^ (8 : ℕ) := by
    have h1 := stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j
    have h100 : (100 : ℝ) ≤ P ^ (7 : ℕ) :=
      (by norm_num : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hP2 7)
    calc paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))
        ≤ 50 * paperLog ((M : ℝ) / ε) := h1
      _ ≤ 50 * (2 * P) := mul_le_mul_of_nonneg_left hPLP (by norm_num)
      _ = 100 * P := by ring
      _ ≤ P ^ (7 : ℕ) * P := mul_le_mul_of_nonneg_right h100 hPpos.le
      _ = P ^ (8 : ℕ) := by ring
  have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) :=
    (paperLog_ge_one _).trans' zero_le_one
  have hbase_P : ((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
      paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) ≤ P ^ (70 : ℕ) := by
    have hp1 : ((n : ℝ) + 1) * (M : ℝ) ≤ P * P := mul_le_mul hn1_le_P hM_le_P (Nat.cast_nonneg _) hPpos.le
    have hp2 : ((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) ≤ P * P * P ^ (29 : ℕ) :=
      mul_le_mul hp1 hX_P (Nat.cast_nonneg _) (mul_nonneg hPpos.le hPpos.le)
    have hp3 : ((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) ≤ P * P * P ^ (29 : ℕ) * P :=
      mul_le_mul hp2 hq_le_P (Nat.cast_nonneg _) (by positivity)
    have hp4 : ((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) ≤
        P * P * P ^ (29 : ℕ) * P * P ^ (30 : ℕ) :=
      mul_le_mul hp3 hK1_P (by positivity) (by positivity)
    have hp5 := mul_le_mul hp4 hlogξ_P hPL_nn (by positivity)
    exact hp5.trans (by ring_nf; exact le_rfl)
  have hDpow : (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
      paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work ≤ P ^ (70 * D_work) := by
    have hb_nn : 0 ≤ ((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
        paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j)) := by positivity
    calc _ ≤ (P ^ (70 : ℕ)) ^ D_work := pow_le_pow_left₀ hb_nn hbase_P D_work
      _ = P ^ (70 * D_work) := by rw [← pow_mul]
  have hL_P : (peelingStages M k_q l : ℝ) ≤ 72 * P := by
    have h1 := (peelingStages_bounds hkq (kq_le_peelingAExp hkq_le l)).2.2.1
    have hk1 : (1 : ℝ) ≤ (k_q : ℝ) := by exact_mod_cast hkq
    have h2 := h1.trans (div_le_self (by positivity) hk1)
    have h3 := peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j
    linarith only [h2, h3, hPLP]
  have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
  have hres_P : (res.cliffordTGates : ℝ) + 1 + 1 ≤
      max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (50 : ℕ) * P ^ (sk.polyDeg + 35) := by
    have hres := peeling_res_gates_le_Csk hM hS hε0 hε1 hMeps2 hkq hkq_le sk j hgate
    have hKnMS : (K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) ≤ 2 * P ^ (31 : ℕ) := by
      have hnP : (n : ℝ) ≤ P := by linarith only [hn1_le_P]
      have hrtK : Real.sqrt (K_j : ℝ) ≤ P ^ (29 : ℕ) := by
        have hK1' : (1 : ℝ) ≤ (K_j : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
        calc Real.sqrt (K_j : ℝ) ≤ Real.sqrt ((K_j : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hK1'])
          _ = (K_j : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
          _ ≤ P ^ (29 : ℕ) := hK_P
      have h1 : (K_j : ℝ) * (n : ℝ) ≤ P ^ (31 : ℕ) :=
        (mul_le_mul hK_P hnP (Nat.cast_nonneg _) (pow_nonneg hPpos.le _)).trans
          (by rw [← pow_succ]; exact pow_le_pow_right₀ hP1 (by omega))
      have h2 : Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) ≤ P ^ (31 : ℕ) := by
        have hm1 := mul_le_mul hrtK hM_le_P (Nat.cast_nonneg _) (pow_nonneg hPpos.le _)
        have hm2 := mul_le_mul hm1 hS_le_P (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hPpos.le _) hPpos.le)
        exact hm2.trans (by ring_nf; exact le_rfl)
      linarith only [h1, h2]
    have hLpow : (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (sk.polyDeg + 3) ≤
        (2 : ℝ) ^ sk.polyDeg * (8 : ℝ) * P ^ (sk.polyDeg + 3) := by
      calc _ ≤ (2 * P) ^ (sk.polyDeg + 3) :=
            pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hLgate_le _
        _ = (2 : ℝ) ^ (sk.polyDeg + 3) * P ^ (sk.polyDeg + 3) := mul_pow _ _ _
        _ = (2 : ℝ) ^ sk.polyDeg * (8 : ℝ) * P ^ (sk.polyDeg + 3) := by rw [pow_add]; norm_num
    have h16800 : (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (16800 : ℝ) ^ sk.polyDeg := by
      rw [← mul_pow]; norm_num
    have hP34 : P ^ (sk.polyDeg + 3) * P ^ (31 : ℕ) ≤ P ^ (sk.polyDeg + 35) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hP1 (by omega)
    have h1_le_big : (2 : ℝ) ≤ max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ) * P ^ (sk.polyDeg + 35) := by
      have ha : (1 : ℝ) ≤ max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
        one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ (by norm_num))
      have hb : (2 : ℝ) ≤ max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ) :=
        (by norm_num : (2 : ℝ) = 1 * 2).le.trans
          (mul_le_mul ha (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (49 : ℕ)) (by norm_num) (by linarith only [ha]))
      exact (by linarith only [hb] : (2 : ℝ) ≤ (max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ)) * 1).trans
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hP1) (by linarith only [hb]))
    have hres_half : (res.cliffordTGates : ℝ) ≤
        max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ) * P ^ (sk.polyDeg + 35) := by
      have h43 : (2 : ℝ) ^ (43 : ℕ) * 8 * 2 ≤ (2 : ℝ) ^ (49 : ℕ) := by norm_num
      have hKnMS_nn : 0 ≤ (K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ) := by positivity
      have hstep1 := mul_le_mul hLpow hKnMS hKnMS_nn (by positivity)
      have hc_nn : 0 ≤ max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) :=
        mul_nonneg (mul_nonneg hpos1 (pow_nonneg (by norm_num) _)) (by norm_num)
      have hstep2 := mul_le_mul_of_nonneg_left hstep1 hc_nn
      have hstep3 := mul_le_mul h43 hP34 (mul_nonneg (pow_nonneg hPpos.le _) (pow_nonneg hPpos.le _)) (by norm_num)
      have hstep4 := mul_le_mul_of_nonneg_left hstep3
        (mul_nonneg hpos1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16800) sk.polyDeg))
      have hrewL : max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) *
            (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (sk.polyDeg + 3) *
            ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ)) =
          max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) *
            ((paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (sk.polyDeg + 3) *
              ((K_j : ℝ) * (n : ℝ) + Real.sqrt (K_j : ℝ) * (M : ℝ) * (S : ℝ))) := by ring
      have hrewR : max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (43 : ℕ) *
            (((2 : ℝ) ^ sk.polyDeg * 8 * P ^ (sk.polyDeg + 3)) * (2 * P ^ (31 : ℕ))) =
          (max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
            (((2 : ℝ) ^ (43 : ℕ) * 8 * 2) * (P ^ (sk.polyDeg + 3) * P ^ (31 : ℕ))) := by
        rw [← h16800]; ring
      have hrewF : (max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) * ((2 : ℝ) ^ (49 : ℕ) * P ^ (sk.polyDeg + 35)) =
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ) * P ^ (sk.polyDeg + 35) := by ring
      refine hres.trans ?_; rw [hrewL]; refine hstep2.trans ?_; rw [hrewR]; exact hstep4.trans_eq hrewF
    have h50 : (2 : ℝ) ^ (50 : ℕ) = 2 * (2 : ℝ) ^ (49 : ℕ) := by norm_num
    have h2eq : max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (50 : ℕ) * P ^ (sk.polyDeg + 35) =
        2 * (max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (49 : ℕ) * P ^ (sk.polyDeg + 35)) := by
      rw [h50]; ring
    linarith only [hres_half, h1_le_big, h2eq]
  have hPpow : P * P ^ (70 * D_work) * P ^ (sk.polyDeg + 35) = P ^ (70 * D_work + sk.polyDeg + 36) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h72 : (72 : ℝ) * (2 : ℝ) ^ (50 : ℕ) ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
  have hres_nn : 0 ≤ (res.cliffordTGates : ℝ) + 1 + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) res.cliffordTGates]
  have hprod1 := mul_le_mul hDpow hres_P hres_nn (pow_nonneg hPpos.le _)
  have hCC_nn : 0 ≤ C_work * C_hash := mul_nonneg (by linarith only [hC_work]) (by linarith only [hC_hash])
  have hprod2 := mul_le_mul_of_nonneg_left hprod1 hCC_nn
  have hinner_nn : 0 ≤ C_work * C_hash *
      ((((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
        paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work *
      ((res.cliffordTGates : ℝ) + 1 + 1)) := by positivity
  have hprod3 := mul_le_mul hL_P hprod2 hinner_nn (mul_nonneg (by norm_num) hPpos.le)
  have hrewL : (peelingStages M k_q l : ℝ) *
      (C_work * C_hash *
        (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work *
        ((res.cliffordTGates : ℝ) + 1 + 1)) =
      (peelingStages M k_q l : ℝ) *
      (C_work * C_hash *
        ((((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work *
        ((res.cliffordTGates : ℝ) + 1 + 1))) := by ring
  have hrew1 : (72 * P) * (C_work * C_hash * (P ^ (70 * D_work) *
        (max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (50 : ℕ) * P ^ (sk.polyDeg + 35)))) =
      C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg *
        (72 * (2 : ℝ) ^ (50 : ℕ)) * (P * P ^ (70 * D_work) * P ^ (sk.polyDeg + 35)) := by ring
  rw [hrewL]; refine hprod3.trans ?_; rw [hrew1, hPpow]
  have hpref_nn : 0 ≤ C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
    mul_nonneg (mul_nonneg hCC_nn hpos1) (pow_nonneg (by norm_num) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h72 hpref_nn) (pow_nonneg hPpos.le _)

/-- Polynomial total work bound for the compiled **Space-Optimal** branch (Theorem H.8), including
    both `b_runs` compiled single-pass runs and `medianPostBitOps M J b_runs`. -/
lemma space_full_work_sum_le {n M a S k_q : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (sk : SolovayKitaevSpec) (C_work C_hash : ℝ) (D_work : ℕ)
    (hC_work : 1 ≤ C_work) (hC_hash : 1 ≤ C_hash)
    (hgate_all : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3)) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    (b_runs : ℝ) * (∑ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M k_q j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (C_work * C_hash *
          (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
            paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ D_work *
          ((res.cliffordTGates : ℝ) + 1 + 1))) +
      (medianPostBitOps M J b_runs : ℝ) ≤
      C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
        (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by
  intro J q k_med b_runs P
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hMeps_le_P : (M : ℝ) / ε ≤ P := by
    dsimp only [P]
    have hns : (1 : ℝ) ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n : ℝ) + 1) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  have hP2 : 2 ≤ P := hMeps2.trans hMeps_le_P
  have hP1 : 1 ≤ P := by linarith
  have hM_le_P : (M : ℝ) ≤ P := ((le_div_iff₀ hε0).mpr (by nlinarith only [hε1, hM1])).trans hMeps_le_P
  have hPLP : paperLog ((M : ℝ) / ε) ≤ 2 * P := by
    have h1 : paperLog ((M : ℝ) / ε) ≤ paperLog P := by
      unfold paperLog; exact max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by positivity) hMeps_le_P)
    exact h1.trans (max_le (by linarith) (logb_two_le_two_mul hP1))
  have hJ_le : (J : ℝ) ≤ 8 * P := by
    have := peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2
    linarith only [this, hPLP]
  have hb_le : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by
    have h1 := cm_median_amp_b_runs_le hM hδ0 hδ1
    exact h1.trans (div_le_self (by have := paperLog_ge_one ((M : ℝ) / δ); positivity) (paperLog_ge_one _))
  have hPLMd1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hterm := fun j : Fin J =>
    space_work_level_term_le hM hS hε0 hε1 hMeps2 hkq hkq_le sk C_work C_hash D_work hC_work hC_hash j (hgate_all j)
  -- Sum over `j : Fin J`, multiply by `b_runs`, and add `medianPostBitOps`
  have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
  have h1_le_pref : 1 ≤ C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg := by
    have h1 : (1 : ℝ) ≤ max 1 sk.constC := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (16800 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
    have ha := one_le_mul_of_one_le_of_one_le hC_work hC_hash
    have hb := one_le_mul_of_one_le_of_one_le ha h1
    exact one_le_mul_of_one_le_of_one_le hb h2
  have hmain :
      (b_runs : ℝ) * (∑ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (C_work * C_hash *
            (((n : ℝ) + 1) * (M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) *
              ((peelingK M k_q j.val (J - 1 - j.val) : ℝ) + 1) *
              paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ D_work *
            (((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
                (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + 1 + 1))) ≤
      C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (74 : ℕ) *
        (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by
    have hsum_nn : 0 ≤ ∑ j : Fin J,
        (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (C_work * C_hash *
            (((n : ℝ) + 1) * (M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) *
              ((peelingK M k_q j.val (J - 1 - j.val) : ℝ) + 1) *
              paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ D_work *
            (((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
                (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + 1 + 1)) :=
      Finset.sum_nonneg fun j _ => by
        have hPL_nn : 0 ≤ paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j)) :=
          (paperLog_ge_one _).trans' zero_le_one
        positivity
    have hsum :
        (∑ j : Fin J,
          (peelingStages M k_q (J - 1 - j.val) : ℝ) *
            (C_work * C_hash *
              (((n : ℝ) + 1) * (M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) *
                ((peelingK M k_q j.val (J - 1 - j.val) : ℝ) + 1) *
                paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ D_work *
              (((projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
                  (peelingAExp M (J - 1 - j.val)) a S 0 sk).cliffordTGates : ℝ) + 1 + 1))) ≤
        (8 * P) * (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (60 : ℕ) *
          P ^ (70 * D_work + sk.polyDeg + 36)) := by
      calc ∑ j : Fin J, _
          ≤ ∑ _j : Fin J, (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (60 : ℕ) *
              P ^ (70 * D_work + sk.polyDeg + 36)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (J : ℝ) * _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (8 * P) * _ := mul_le_mul_of_nonneg_right hJ_le (by positivity)
    have hP38 : P * P ^ (70 * D_work + sk.polyDeg + 36) ≤ P ^ (70 * D_work + sk.polyDeg + 38) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hP1 (by omega)
    have hMd2 : paperLog ((M : ℝ) / δ) ≤ (paperLog ((M : ℝ) / δ)) ^ 2 := by nlinarith
    have h88 : (11 * 8 : ℝ) * (2 : ℝ) ^ (60 : ℕ) ≤ (2 : ℝ) ^ (74 : ℕ) := by norm_num
    calc (b_runs : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ)) *
            ((8 * P) * (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (60 : ℕ) *
              P ^ (70 * D_work + sk.polyDeg + 36))) := mul_le_mul hb_le hsum hsum_nn (by positivity)
      _ = C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg *
            ((11 * 8 : ℝ) * (2 : ℝ) ^ (60 : ℕ)) * paperLog ((M : ℝ) / δ) *
            (P * P ^ (70 * D_work + sk.polyDeg + 36)) := by ring
      _ ≤ C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (74 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by gcongr
  have hpost : (medianPostBitOps M J b_runs : ℝ) ≤
      C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (74 : ℕ) *
        (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by
    have h1 := medianPostBitOps_le M J b_runs
    have hbr2 : (b_runs : ℝ) + 2 ≤ 13 * paperLog ((M : ℝ) / δ) := by linarith
    have hJ1 : (J : ℝ) + 1 ≤ 9 * P := by linarith
    have hP2_le : P * P ≤ P ^ (70 * D_work + sk.polyDeg + 38) := by
      rw [← sq]; exact pow_le_pow_right₀ hP1 (by omega)
    have hnum : (11 * 13 * 9 : ℝ) ≤ (2 : ℝ) ^ (74 : ℕ) := by norm_num
    refine h1.trans ?_
    calc (M : ℝ) * (b_runs : ℝ) * ((b_runs : ℝ) + 2) * ((J : ℝ) + 1)
        ≤ P * (11 * paperLog ((M : ℝ) / δ)) * (13 * paperLog ((M : ℝ) / δ)) * (9 * P) := by gcongr
      _ = 1 * (11 * 13 * 9 : ℝ) * (paperLog ((M : ℝ) / δ)) ^ 2 * (P * P) := by ring
      _ ≤ (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg) *
            (2 : ℝ) ^ (74 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by
          gcongr
      _ = C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (74 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) := by ring
  have h75 : (2 : ℝ) ^ (75 : ℕ) = 2 * (2 : ℝ) ^ (74 : ℕ) := by norm_num
  linarith [show C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
      (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38) =
    2 * (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (74 : ℕ) *
      (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * D_work + sk.polyDeg + 38)) by rw [h75]; ring]

/-- Live-qubit upper bound for the compiled **Retained** branch (`k_q = 1`). -/
lemma retained_stage_qubits_le {n M a S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (_hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (sk : SolovayKitaevSpec) (C_q : ℝ) (hC_q : 1 ≤ C_q)
    (j : Fin (peelingLevels ε))
    (haux :
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let l := peelingLevels ε - 1 - j.val
    let K_j := peelingK M 1 j.val l
    let X_l := peelingX M l
    let ξ_j := stageTVBudget M 1 ε j
    let res := projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk
    C_q * (((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) * (paperLog (X_l : ℝ)) ^ 2 +
        (res.auxQubits : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ≤
      C_q * (2 : ℝ) ^ (54 : ℕ) *
        ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
  intro l K_j X_l ξ_j res
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
  have ha0_bd := peelingAExp_paperLog_bounds hM 0
  have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
  have ha0_ub : a₀ ≤ 18 * paperLog (M : ℝ) := ha0_bd.2.1
  have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
  have hPLX : paperLog (X_l : ℝ) = a₀ + (l : ℝ) :=
    (peelingAExp_paperLog_bounds hM l).2.2.2.trans ha_eq
  have hK_ub : (K_j : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
    have h1 := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
    simpa [K_j, l, ha_eq] using h1
  have hgp := (geom_poly_sum_bound (d := 4) (by omega) ha0_ge1 (peelingLevels ε)).2.2.1 l
  have ht1 : ((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤
      (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
    rw [Nat.cast_mul, hPLX]
    calc (n : ℝ) * (K_j : ℝ) * (a₀ + (l : ℝ)) ^ 2
        ≤ (n : ℝ) * (18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2) * (a₀ + (l : ℝ)) ^ 2 := by
          gcongr
      _ = 18504 * (n : ℝ) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 4) / ε ^ 2 := by ring
      _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * a₀ ^ 4) / ε ^ 2 := by gcongr
      _ ≤ 18504 * (n : ℝ) * ((40 : ℝ) ^ 4 * (18 * paperLog (M : ℝ)) ^ 4) / ε ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) ha0_ub 4
          gcongr
      _ = (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by ring
  have ha_le18 : a₀ + (l : ℝ) ≤ 18 * paperLog ((M : ℝ) / ε) := by
    rw [← ha_eq]; exact peelingAExp_le_18_paperLog_Meps hM hε0 hε1 hMeps2 j
  have ht2 : (M : ℝ) * (paperLog (X_l : ℝ)) ^ 2 ≤ 324 * ((M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2) := by
    rw [hPLX]
    calc (M : ℝ) * (a₀ + (l : ℝ)) ^ 2 ≤ (M : ℝ) * (18 * paperLog ((M : ℝ) / ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha_le18 2) (by positivity)
      _ = 324 * ((M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2) := by ring
  have ht3 := stageLogArg_noQ_le_paperLog_Meps hM hε0 hε1 hMeps2 j
  have hPL1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hPL_le_M : paperLog ((M : ℝ) / ε) ≤ (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 := by
    have h1 : paperLog ((M : ℝ) / ε) ≤ (paperLog ((M : ℝ) / ε)) ^ 2 := by nlinarith only [hPL1]
    exact h1.trans (le_mul_of_one_le_left (by positivity) hM1)
  dsimp only [res, K_j, X_l, ξ_j, l] at haux ht1 ht2 ht3 ⊢
  rw [mul_assoc C_q]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hC_q])
  have hnum1 : (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have hnum2 : (324 + 75 * 450 + 50 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have hnum3 : (75 : ℝ) ≤ (2 : ℝ) ^ (54 : ℕ) := by norm_num
  have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have hMnn : 0 ≤ (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 := by positivity
  have hnnn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 := by positivity
  calc ((n * K_j : ℕ) : ℝ) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) * (paperLog (X_l : ℝ)) ^ 2 +
        (res.auxQubits : ℝ) + paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))
      ≤ (18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) +
        324 * ((M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2) +
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) +
        50 * paperLog ((M : ℝ) / ε) := by linarith
    _ ≤ (2 : ℝ) ^ (54 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) +
        (324 + 75 * 450 + 50 : ℝ) * ((M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2) +
        75 * (S : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hnum1 hnnn
          linarith
    _ ≤ (2 : ℝ) ^ (54 : ℕ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) +
        (2 : ℝ) ^ (54 : ℕ) * ((M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2) +
        (2 : ℝ) ^ (54 : ℕ) * (S : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right hnum2 hMnn
          have h3 := mul_le_mul_of_nonneg_right hnum3 hS0
          linarith
    _ = (2 : ℝ) ^ (54 : ℕ) *
        ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
        ring

/-- Reusable `Z = n + M + S + ε⁻¹ + paperLog (1 / δ)` conversion helpers for Section 5. -/
lemma cm_oracle_Z_bounds (n M S : ℕ) {ε δ : ℝ}
    (hM : 2 ≤ M) (hε0 : 0 < ε) (_hε1 : ε < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) :
    let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    (2 : ℝ) ≤ Z ∧
    paperLog ((M : ℝ) / δ) ≤ 2 * Z ∧
    ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) / ε ≤ 2 * Z ^ 4 ∧
    (M : ℝ) ^ 2 * ((max 1 S : ℕ) : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ 2 * Z ^ 4 ∧
    paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * ((max 1 S : ℕ) : ℝ) / ε)) ≤ 4 * Z ^ 4 := by
  intro Z
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hPLd1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
  have hεinv_nn : 0 ≤ ε⁻¹ := by positivity
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
  have hZ2 : 2 ≤ Z := by dsimp only [Z]; linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hMZ : (M : ℝ) ≤ Z := by dsimp only [Z]; linarith
  have hnZ : (n : ℝ) ≤ Z := by dsimp only [Z]; linarith
  have hn1Z : (n : ℝ) + 1 ≤ 2 * Z := by dsimp only [Z]; linarith
  have hSZ : ((max 1 S : ℕ) : ℝ) ≤ Z := by
    push_cast; exact max_le (by linarith) (by dsimp only [Z]; linarith)
  have hεZ : ε⁻¹ ≤ Z := by dsimp only [Z]; linarith
  have hPL_le : paperLog ((M : ℝ) / δ) ≤ 2 * Z := by
    have hMd : (M : ℝ) / δ = (M : ℝ) * (1 / δ) := by ring
    have hlogM : Real.logb 2 (M : ℝ) ≤ (M : ℝ) := by
      have h1 : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
      have h2 := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h2
    have hsplit : Real.logb 2 ((M : ℝ) / δ) ≤ (M : ℝ) + paperLog (1 / δ) := by
      rw [hMd, Real.logb_mul (by linarith) (by positivity)]
      linarith [logb_two_le_paperLog (1 / δ)]
    change max 1 (Real.logb 2 ((M : ℝ) / δ)) ≤ 2 * Z
    exact max_le (by linarith) (by dsimp only [Z]; linarith)
  have hprod : ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) / ε ≤ 2 * Z ^ 4 := by
    rw [div_eq_mul_inv]
    calc ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) * ε⁻¹
        ≤ (2 * Z) * Z * Z * Z := by gcongr
      _ = 2 * Z ^ 4 := by ring
  have hsum : (M : ℝ) ^ 2 * ((max 1 S : ℕ) : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ 2 * Z ^ 4 := by
    have h1 : (M : ℝ) ^ 2 * ((max 1 S : ℕ) : ℝ) / ε ≤ Z ^ 4 := by
      rw [div_eq_mul_inv]; calc _ ≤ Z ^ 2 * Z * Z := by gcongr
        _ = Z ^ 4 := by ring
    have h2 : (M : ℝ) * (n : ℝ) / ε ^ 2 ≤ Z ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]; calc _ ≤ Z * Z * Z ^ 2 := by gcongr
        _ = Z ^ 4 := by ring
    linarith
  have hLgate : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * ((max 1 S : ℕ) : ℝ) / ε)) ≤ 4 * Z ^ 4 := by
    have harg : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * ((max 1 S : ℕ) : ℝ) / ε) ≤ 2 * Z ^ 4 := by
      refine max_le (by have : 1 ≤ Z ^ 4 := one_le_pow₀ hZ1; linarith) ?_
      have hrew : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * ((max 1 S : ℕ) : ℝ) / ε =
          ((n : ℝ) + 1) * (M : ℝ) * ((max 1 S : ℕ) : ℝ) / ε := by push_cast; ring
      rw [hrew]; exact hprod
    have h1 : 1 ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * ((max 1 S : ℕ) : ℝ) / ε) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hlog := (logb_two_le_two_mul h1).trans (mul_le_mul_of_nonneg_left harg (by norm_num))
    unfold paperLog
    exact max_le (by have : 1 ≤ Z ^ 4 := one_le_pow₀ hZ1; linarith) (by linarith)
  exact ⟨hZ2, hPL_le, hprod, hsum, hLgate⟩

/-- Scale `L_gate(ε') ≤ 2 * L_gate(ε)` and `M^2 S / ε' + M n / ε'^2 ≤ 4 * (M^2 S / ε + M n / ε^2)`
    for `ε' = min ε (1 / 2)`. -/
lemma cm_eps_half_L_gate_and_work {n M S : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε' : ℝ := min ε (1 / 2)
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let L_gate' : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))
    L_gate' ≤ 2 * L_gate ∧
    (M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2 ≤
      4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
  intro ε' L_gate L_gate'
  obtain ⟨hε'0, _, _, _, _, hinv1, hinv2, _⟩ := cm_eps_half_bounds hM hε0 hε1
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hLg_le : L_gate' ≤ 2 * L_gate := by
    set A := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
    have hA2 : 2 ≤ A := le_max_left _ _
    have harg_le : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε') ≤ 2 * A := by
      refine max_le (by linarith) ?_
      have h1 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε' =
          ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ)) * (1 / ε') := by ring
      have h2 : 2 * ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) =
          ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ)) * (2 / ε) := by ring
      have h3 : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε' ≤
          2 * ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
        rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
      exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    have hlog : Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε')) ≤ Real.logb 2 A + 1 := by
      calc Real.logb 2 _ ≤ Real.logb 2 (2 * A) := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
        _ = Real.logb 2 2 + Real.logb 2 A := Real.logb_mul (by norm_num) (by linarith)
        _ = Real.logb 2 A + 1 := by rw [Real.logb_self_eq_one one_lt_two]; ring
    change max 1 (Real.logb 2 _) ≤ 2 * L_gate
    exact max_le (by linarith) (by linarith [logb_two_le_paperLog A])
  have hwork_le : (M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2 ≤
      4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
    have ht1 : (M : ℝ) ^ 2 * (S : ℝ) / ε' ≤ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) := by
      have h1 : (M : ℝ) ^ 2 * (S : ℝ) / ε' = ((M : ℝ) ^ 2 * (S : ℝ)) * (1 / ε') := by ring
      have h2 : 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε) = ((M : ℝ) ^ 2 * (S : ℝ)) * (2 / ε) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    have ht2 : (M : ℝ) * (n : ℝ) / ε' ^ 2 ≤ 4 * ((M : ℝ) * (n : ℝ) / ε ^ 2) := by
      have h1 : (M : ℝ) * (n : ℝ) / ε' ^ 2 = ((M : ℝ) * (n : ℝ)) * (1 / ε' ^ 2) := by ring
      have h2 : 4 * ((M : ℝ) * (n : ℝ) / ε ^ 2) = ((M : ℝ) * (n : ℝ)) * (4 / ε ^ 2) := by ring
      rw [h1, h2]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    have hnn1 : 0 ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by positivity
    linarith
  exact ⟨hLg_le, hwork_le⟩

/-- Amplified work bound combining `b_runs` single-run `Õ(M^2 S / ε + M n / ε^2)` passes with
    `medianPostBitOps M J b_runs` at `ε' = min ε (1 / 2)`. -/
lemma cm_amp_work_of_single_run {n M S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (sk : SolovayKitaevSpec) (C_pre : ℝ) (hC_pre : 1 ≤ C_pre) (E_two : ℕ) (hE : 160 ≤ E_two) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
    let b_runs : ℕ := 2 * k_med + 1
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let L_gate' : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))
    let W_one : ℝ := C_pre * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ E_two *
      ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) * L_gate' ^ (sk.polyDeg + 13)
    W_one ≤ C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 15) *
      ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) ∧
    (b_runs : ℝ) * W_one + (medianPostBitOps M J b_runs : ℝ) ≤
      C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 20) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
  intro ε' J k_med b_runs L_gate L_gate' W_one
  obtain ⟨hε'0, hε'1, _, _, hMeps'2, _, _, _⟩ := cm_eps_half_bounds hM hε0 hε1
  obtain ⟨hLg_le, hwork_le⟩ := cm_eps_half_L_gate_and_work (n := n) hM hS hε0 hε1
  have hL1 : 1 ≤ L_gate := paperLog_ge_one _
  have hPLMd1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
  have h16800 : (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ sk.polyDeg = (16800 : ℝ) ^ sk.polyDeg := by
    rw [← mul_pow]; norm_num
  have hLpow : L_gate' ^ (sk.polyDeg + 13) ≤ (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (13 : ℕ) * L_gate ^ (sk.polyDeg + 13) := by
    calc L_gate' ^ (sk.polyDeg + 13) ≤ (2 * L_gate) ^ (sk.polyDeg + 13) :=
          pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hLg_le _
      _ = (2 : ℝ) ^ (sk.polyDeg + 13) * L_gate ^ (sk.polyDeg + 13) := mul_pow _ _ _
      _ = (2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (13 : ℕ) * L_gate ^ (sk.polyDeg + 13) := by rw [pow_add]
  have hW1 : W_one ≤ C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 15) *
      ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
    have h2eq : (2 : ℝ) ^ E_two * 4 * (2 : ℝ) ^ (13 : ℕ) = (2 : ℝ) ^ (E_two + 15) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, ← pow_add]
    have hmul := mul_le_mul hwork_le hLpow (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
    have hpref_nn : 0 ≤ C_pre * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ E_two :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hpos1) (pow_nonneg (by norm_num) _)) (by positivity)
    have hstep := mul_le_mul_of_nonneg_left hmul hpref_nn
    have hrewL : W_one = (C_pre * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ E_two) *
        (((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) * L_gate' ^ (sk.polyDeg + 13)) := by
      dsimp only [W_one]; ring
    have hrewR : (C_pre * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ E_two) *
        (4 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          ((2 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (13 : ℕ) * L_gate ^ (sk.polyDeg + 13))) =
        C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 15) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
      rw [← h16800, ← h2eq]; ring
    rw [hrewL]; exact hstep.trans_eq hrewR
  refine ⟨hW1, ?_⟩
  have hb_le : (b_runs : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) :=
    (cm_median_amp_b_runs_le hM hδ0 hδ1).trans
      (div_le_self (by positivity) (paperLog_ge_one _))
  have hMd2 : paperLog ((M : ℝ) / δ) ≤ (paperLog ((M : ℝ) / δ)) ^ 2 := by nlinarith only [hPLMd1]
  have hW_nn : 0 ≤ W_one := by
    dsimp only [W_one]
    have hL'nn : 0 ≤ L_gate' := (paperLog_ge_one _).trans' zero_le_one
    positivity
  have hpart1 : (b_runs : ℝ) * W_one ≤
      C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
    have h1 := mul_le_mul (hb_le.trans (mul_le_mul_of_nonneg_left hMd2 (by norm_num))) hW1 hW_nn (by positivity)
    have h11 : (11 : ℝ) * (2 : ℝ) ^ (E_two + 15) ≤ (2 : ℝ) ^ (E_two + 19) := by
      have h16 : (11 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (E_two + 15) := by positivity
      calc (11 : ℝ) * (2 : ℝ) ^ (E_two + 15) ≤ (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (E_two + 15) :=
            mul_le_mul_of_nonneg_right h16 hnn
        _ = (2 : ℝ) ^ (E_two + 19) := by rw [← pow_add]; congr 1; omega
    have hrew : (11 * (paperLog ((M : ℝ) / δ)) ^ 2) *
        (C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 15) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) =
        C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (11 * (2 : ℝ) ^ (E_two + 15)) *
          (paperLog ((M : ℝ) / δ)) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by ring
    refine h1.trans ?_; rw [hrew]
    have htail_nn : 0 ≤ (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by positivity
    have hhead_nn : 0 ≤ C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
      mul_nonneg (mul_nonneg (by linarith) hpos1) (pow_nonneg (by norm_num) _)
    calc (C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (11 * (2 : ℝ) ^ (E_two + 15))) *
            (paperLog ((M : ℝ) / δ)) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
            L_gate ^ (sk.polyDeg + 13)
        = C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (11 * (2 : ℝ) ^ (E_two + 15)) *
            ((paperLog ((M : ℝ) / δ)) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              L_gate ^ (sk.polyDeg + 13)) := by ring
      _ ≤ C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19) *
            ((paperLog ((M : ℝ) / δ)) ^ 2 * ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
              L_gate ^ (sk.polyDeg + 13)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h11 hhead_nn) htail_nn
      _ = _ := by ring
  have hpart2 : (medianPostBitOps M J b_runs : ℝ) ≤
      C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by
    have h1 := medianPostBitOps_le M J b_runs
    have hbr2 : (b_runs : ℝ) + 2 ≤ 13 * paperLog ((M : ℝ) / δ) := by linarith only [hb_le, hPLMd1]
    have hJ1 : (J : ℝ) + 1 ≤ 9 * L_gate := by
      have hJ4 := peelingLevels_le_four_paperLog hM hε'0 hε'1 hMeps'2
      have hPL' := paperLog_Meps_le_L_gate (n := n) hM hS hε'0
      linarith only [hJ4, hPL', hLg_le, hL1]
    have hM_le_W : (M : ℝ) ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hMS : (M : ℝ) ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have h1' : (M : ℝ) * ε ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg _)
        have h2' : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
        have h3' : (M : ℝ) ≤ (M : ℝ) * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (Nat.cast_nonneg _) h2'
        linarith only [h1', h3', show (M : ℝ) * ((M : ℝ) * (S : ℝ)) = (M : ℝ) ^ 2 * (S : ℝ) by ring]
      linarith only [hMS, show (0 : ℝ) ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 by positivity]
    have hL_pow : L_gate ≤ L_gate ^ (sk.polyDeg + 13) := le_self_pow₀ hL1 (by omega)
    have hpref1 : 1 ≤ C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC_pre (le_max_left _ _))
        (one_le_pow₀ (by norm_num))
    have h2big : (11 * 13 * 9 : ℝ) ≤ (2 : ℝ) ^ (E_two + 19) :=
      (by norm_num : (11 * 13 * 9 : ℝ) ≤ (2 : ℝ) ^ (179 : ℕ)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hm1 := mul_le_mul hM_le_W hb_le (Nat.cast_nonneg _) (by positivity)
    have hm2 := mul_le_mul hm1 hbr2 (by positivity) (by positivity)
    have hm3 := mul_le_mul hm2 (hJ1.trans (mul_le_mul_of_nonneg_left hL_pow (by norm_num))) (by positivity) (by positivity)
    refine (h1.trans hm3).trans ?_
    have hrew : ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          (11 * paperLog ((M : ℝ) / δ)) * (13 * paperLog ((M : ℝ) / δ)) * (9 * L_gate ^ (sk.polyDeg + 13)) =
        (1 * (11 * 13 * 9 : ℝ)) *
          ((paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) := by ring
    have hrew2 : (C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19)) *
          ((paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) =
        C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19) *
          (paperLog ((M : ℝ) / δ)) ^ 2 *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) := by ring
    rw [hrew, ← hrew2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpref1 h2big (by norm_num) (by linarith)) (by positivity)
  have hpow2 : (2 : ℝ) ^ (E_two + 20) = 2 * (2 : ℝ) ^ (E_two + 19) := by
    rw [show E_two + 20 = (E_two + 19) + 1 by omega, pow_succ']
  have h2eq : C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 20) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) =
      2 * (C_pre * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (E_two + 19) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) := by
    rw [hpow2]; ring
  linarith only [hpart1, hpart2, h2eq]

/-- Single-run copy sum bound for the Space-Optimal CountSketch peeling branch
    (pilot order statistics + hashed feedback batches across all levels and stages). -/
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

end StageBudgetAndAlgebra

/-! ## Section 3: Full Compiled Single-Pass Peeling Protocols (All Three Branches) -/

section CompiledRetainedBranch

/-- Opaque top-level compiled retained-batch peeling stage on `QubitVec n` (keeps `isDefEq` instant). -/
private def retainedCompiledStage {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
  costedLiftBlock K hB
    (compiledRetainedStageCosted hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits)

/-- Matching ideal retained-batch stage Markov kernel on `QubitVec n`. -/
private def retainedIdealStageK {n M K D : ℕ} {W_anc : Type}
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

private lemma retainedCompiledStage_copies_le {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (retainedCompiledStage hM X hX256 hXM hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      (1 + 20 * (keepStepsSpec (X : ℝ) : ℝ) / (1 / 128 : ℝ)) *
        (2 + 65536 * (keepStepsSpec (X : ℝ) : ℝ)) * (K : ℝ) :=
  costedLiftBlock_copies_real_le K hB _
    (compiledRetainedStageCosted_copies_real_le hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma retainedCompiledStage_work_le {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ)
    (τ : (retainedCompiledStage hM X hX256 hXM hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      retainedStageWorkConst * (M : ℝ) * (paperLog (X : ℝ)) ^ 3 *
        (paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) ^ 2 *
        ((perCallGates : ℝ) + 1 + ((n : ℝ) * (K : ℝ) + 1) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) + 1) := by
  have hw := costedLiftBlock_work_real_le K hB _
    (compiledRetainedStageCosted_work_le hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits) τ
  exact hw.trans_eq (by push_cast; ring)

private lemma retainedCompiledStage_peakQubits_le {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (retainedCompiledStage hM X hX256 hXM hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      retainedStageQubitConst *
        (((n * K : ℕ) : ℝ) * (paperLog (X : ℝ)) ^ 2 + (M : ℝ) * (paperLog (X : ℝ)) ^ 2 +
          (auxQubits : ℝ) + paperLog (max 2 ((M : ℝ) * (X : ℝ) / ξ_stage))) :=
  costedLiftBlock_peakQubits_real_le K hB _
    (compiledRetainedStageCosted_peakQubits_le hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma retainedCompiledStage_tvLe {n M K D B_r : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hB : (Nat.ceil (1 + 65536 * (keepSteps (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * K ≤ B_r)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ρ : MState (QubitVec n)) :
    tvDist ((retainedCompiledStage hM X hX256 hXM hB V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).protocolLaw ρ)
      (retainedIdealStageK X V hV z p_mid Δ k σ ρ) ≤ ξ_stage :=
  costedLiftBlock_tvLe K hB _ _
    (compiledRetainedStageCosted_tvLe hM X hX256 hXM V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) ρ

private lemma retainedIdealStageK_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (X : ℕ) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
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
    probExpect (retainedIdealStageK X V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ 1 : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold retainedIdealStageK
  rw [pow_one]
  exact mistake_contraction_step_retained hM hw0 hw2 (q := 2) le_rfl hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i)

private lemma retainedIdealPathLaw_fail_le {n M : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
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
          retainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => retainedIdealStageK (peelingX M (peelingLevels ε - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
  have hK_bd' : 256 * Real.logb 2 ((2 : ℕ) : ℝ) ≤
      (peelingK M 1 j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M 1 l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta, pow_one] using hK_bd.2.1
  exact retainedIdealStageK_contract (L := peelingStages M 1 l) hM hw.2.1 hw.2.2
    (peelingX M l) hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j ρ) (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) rfl k.val σ

/-- Helper parameterized by abstract level samplers `(W_of, D_of, V_of, hV_of, z_of, hcp_of)` so
    `isDefEq` never unfolds `Classical.choice (compiled_peeling_level_sampler ...)`. -/
private lemma compiled_retained_single_run_of_samplers {n M a S : ℕ} {ε : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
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
    (hgate_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M 1 j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M 1 j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3))
    (haux_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M 1 j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let res_of : Fin J → ProjectivePhaseResources := fun j =>
    projectivePhaseResources n M (peelingKExp M 1 j.val (J - 1 - j.val))
      (peelingAExp M (J - 1 - j.val)) a S 0 sk
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist k σ =>
    retainedCompiledStage hM (peelingX M (J - 1 - j.val))
      (peelingX_ge_bounds M (J - 1 - j.val)).2.1 (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (hB_ge j) (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M 1 ε j) (stageTVBudget_pos hM le_rfl h1_le_max j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageProto j hist)
  let P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    retainedIdealStageK (peelingX M (J - 1 - j.val)) (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hr_b, hr_c, _⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  refine ⟨B_r, P_r_one, idealLaw, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size bound
    refine nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
    set l := J - 1 - j.val
    have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
    have hh : (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
        1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
      rw [h128]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
    have hB' : (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
        2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ))]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
      (Nat.cast_nonneg (peelingK M 1 j.val l))
    have hrew : (((Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val l : ℕ) : ℝ) =
        (Nat.ceil (20 * (keepSteps (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
        (Nat.ceil (1 + 65536 * (keepSteps (peelingX M l : ℝ) : ℝ)) : ℝ) *
        (peelingK M 1 j.val l : ℝ) := by push_cast; ring
    rw [hrew]
    exact hmul.trans (hr_b j)
  · -- (2) Actual `transcriptCopies` bound
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ τ_st => retainedCompiledStage_copies_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hr_c
  · -- (3) Actual `transcriptWork` bound `Õ(M^2 S / ε + M n / ε^2)`
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK M 1 j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M 1 ε j
      (peelingStages M 1 l : ℝ) *
        (retainedStageWorkConst * (M : ℝ) * (paperLog (X_l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) / ξ_j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 + ((n : ℝ) * (K_j : ℝ) + 1) * (paperLog (X_l : ℝ)) ^ 2 + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have h1 := retainedStageWorkConst_ge_one
      have h2 := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have h3 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) / stageTVBudget M 1 ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M 1 l) (stageProto j hist)
        (fun _ => retainedStageWorkConst * (M : ℝ) * (paperLog (peelingX M l : ℝ)) ^ 3 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) / stageTVBudget M 1 ε j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 +
            ((n : ℝ) * (peelingK M 1 j.val l : ℝ) + 1) * (paperLog (peelingX M l : ℝ)) ^ 2 + (M : ℝ) + 1))
        (fun k σ τ_st => retainedCompiledStage_work_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (retained_single_run_work_sum_le hM hS hε0 hε1 hMeps2 sk
      retainedStageWorkConst retainedStageWorkConst_ge_one hgate_of)
  · -- (4) Actual `transcriptPeakQubits` bound
    intro τ
    have hQ_nn : 0 ≤ retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
        ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
      have h1 := retainedStageQubitConst_ge_one
      have h2 := (paperLog_ge_one ((M : ℝ) / ε)).trans' zero_le_one
      have h3 := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      positivity
    refine costedIterLevels_peakQubits_real_le J lvlProto hQ_nn (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
      (stageProto j hist) hQ_nn (fun k σ τ_st => ?_) τ_lvl
    have hq := retainedCompiledStage_peakQubits_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st
    exact hq.trans (retained_stage_qubits_le hM hS hε0 hε1 hMeps2 sk
      retainedStageQubitConst retainedStageQubitConst_ge_one j (haux_of j))
  · -- (5) Uniform TV `≤ 1 / (20 M^2)` and ideal failure `≤ 1 / (10 M^2)` for ALL `ρ`
    intro ρ
    refine ⟨?_, retainedIdealPathLaw_fail_le hM hε0 O hO W_of D_of V_of hV_of z_of hcp_of ρ⟩
    have htv := costedIterLevels_tvLe J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M 1 (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) * stageTVBudget M 1 ε j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M 1 (J - 1 - j.val))
          (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M 1 ε j)
          (fun k σ ρ'' => retainedCompiledStage_tvLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact htv.trans (sum_stageTVBudget_le hM le_rfl h1_le_max)

/-- Full compiled **Retained-Batch** single-pass peeling (`q = 2`) returning ONE unseeded,
    state-independent `CostedBatchProtocol` BEFORE `∀ ρ`, with all batch, `transcriptCopies`,
    `transcriptWork ≤ Õ(M^2 S / ε + M n / ε^2)`, `transcriptPeakQubits`, uniform TV `≤ 1 / (20 M^2)`,
    and ideal failure `≤ 1 / (10 M^2)` discharged! -/
theorem compiled_retained_single_run_full {n M a S : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  let S_r : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk 1 j.val (peelingLevels ε - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk j)
  exact compiled_retained_single_run_of_samplers hn hM hS hε0 hε1 hMeps2 O hO sk
    (fun j => (S_r j).W_anc) (fun j => (S_r j).D_out) (fun j => (S_r j).V) (fun j => (S_r j).hV)
    (fun j => (S_r j).z) (fun j => (S_r j).hcouple) (fun j => (S_r j).hgate) (fun j => (S_r j).haux)

end CompiledRetainedBranch

section CompiledFreshBranch

/-- Opaque top-level compiled fresh-inputs peeling stage on `QubitVec n` (keeps `isDefEq` instant). -/
private def freshCompiledStage {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f :=
  costedLiftBlock K hB
    (compiledFreshStageCosted hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits)

/-- Matching ideal fresh-inputs stage Markov kernel on `QubitVec n`. -/
private def freshIdealStageK {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := freshL2EngineSpec_of_feedbackInfo.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2)
    (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
        rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  (protoMapOut (nextPeelingSigns σ) eng.proto).protocolLaw (ρ ⊗ᴹ^ K)

private lemma freshCompiledStage_copies_le {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (freshCompiledStage hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 * (K : ℝ) :=
  costedLiftBlock_copies_real_le K hB _
    (compiledFreshStageCosted_copies_real_le hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma freshCompiledStage_work_le {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ)
    (τ : (freshCompiledStage hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
        (paperLog (X : ℝ)) ^ 5 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))) ^ 2 *
        ((perCallGates : ℝ) + 1 + (M : ℝ) + 1) := by
  have hw := costedLiftBlock_work_real_le K hB _
    (compiledFreshStageCosted_work_le hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits) τ
  exact hw.trans_eq (by push_cast; ring)

private lemma freshCompiledStage_peakQubits_le {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (freshCompiledStage hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      ((n * K : ℕ) : ℝ) + (M : ℝ) + (auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage)) + 1) :=
  costedLiftBlock_peakQubits_real_le K hB _
    (compiledFreshStageCosted_peakQubits_le hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma freshCompiledStage_tvLe {n M K D B_f : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * K ≤ B_f)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ρ : MState (QubitVec n)) :
    tvDist ((freshCompiledStage hM q X hq2 hXM hX2 hB V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).protocolLaw ρ)
      (freshIdealStageK hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ρ) ≤ ξ_stage :=
  costedLiftBlock_tvLe K hB _ _
    (compiledFreshStageCosted_tvLe hM q X hq2 hXM hX2 V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) ρ

private lemma freshIdealStageK_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (q X : ℕ) (hq2 : 2 ≤ q) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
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
    probExpect (freshIdealStageK hM q X hq2 hXM (by omega) V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold freshIdealStageK AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  dsimp only
  rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
    (h := fun s => stagePotential p_read z p_mid (w / (4 * ((L : ℝ) + 1))) (k + 1) (signsToReal s))]
  exact (mistake_contraction_step_fresh hM hw0 hw2 hq2 hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i) _).2

private lemma freshIdealPathLaw_fail_le {n M k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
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
    have hq2 : 2 ≤ 2 ^ k_q := Nat.le_self_pow (by omega) 2
    probEvent
      (pathLaw (peelingLevels ε) (fun j hist => markovChainLaw (fun _ => true)
        (peelingStages M k_q (peelingLevels ε - 1 - j.val)) (fun k σ =>
          freshIdealStageK hM (2 ^ k_q) (peelingX M (peelingLevels ε - 1 - j.val)) hq2
            (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.2
            (by have := (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.1; omega)
            (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  have hq2 : 2 ≤ 2 ^ k_q := Nat.le_self_pow (by omega) 2
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => freshIdealStageK hM (2 ^ k_q) (peelingX M (peelingLevels ε - 1 - j.val)) hq2
      (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.1; omega)
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact freshIdealStageK_contract (L := peelingStages M k_q l) hM hw.2.1 hw.2.2
    (2 ^ k_q) (peelingX M l) hq2 hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j ρ) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ

/-- Helper parameterized by abstract level samplers `(W_of, D_of, V_of, hV_of, z_of, hcp_of)` so
    `isDefEq` never unfolds `Classical.choice (compiled_peeling_level_sampler ...)`. -/
private lemma compiled_fresh_single_run_of_samplers {n M a S k_q : ℕ} {ε : ℝ}
    (_hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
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
    (hgate_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).cliffordTGates : ℝ) ≤
        sk.constC * (4 : ℝ) ^ sk.polyDeg * 22000000 * (35 : ℝ) ^ sk.polyDeg *
          ((peelingK M k_q j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
          (paperLog (max 2 ((M : ℝ) * (peelingK M k_q j.val l : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) *
            (peelingX M l : ℝ) / ε))) ^ (sk.polyDeg + 3))
    (haux_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (35 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q L_gate
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  let B_f : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_f := fun j => by
    rw [one_mul]
    exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let res_of : Fin J → ProjectivePhaseResources := fun j =>
    projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
      (peelingAExp M (J - 1 - j.val)) a S 0 sk
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist k σ =>
    freshCompiledStage hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (hB_ge j) (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    freshIdealStageK hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le
    freshL2EngineSpec_of_feedbackInfo.hC_fresh
  refine ⟨B_f, P_f_one, idealLaw, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size bound
    refine nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) fun j => hf_b j
  · -- (2) Actual `transcriptCopies` bound
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (q : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (freshL2EngineSpec_of_feedbackInfo.C_fresh * ((64 * (q : ℝ)) ^ 2) *
            (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
        (fun _ => freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 *
          (paperLog (peelingX M l : ℝ)) ^ 3 * (peelingK M k_q j.val l : ℝ))
        (fun k σ τ_st => freshCompiledStage_copies_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans hf_c
  · -- (3) Actual `transcriptWork` bound `Õ(q^3 * (M^2 S / ε + M n / ε^2))`
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (X_l : ℝ)) ^ 5 * (paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 + (M : ℝ) + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have h1 := freshStageWorkConst_ge_one
      have h2 := freshL2EngineSpec_of_feedbackInfo.hC_fresh
      have h3 := (paperLog_ge_one (peelingX M (J - 1 - j.val) : ℝ)).trans' zero_le_one
      have h4 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
    have hsum : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤ ∑ j : Fin J, levelWork j := by
      refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
        (fun _ => freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 * (M : ℝ) *
          (paperLog (peelingX M l : ℝ)) ^ 5 *
          (paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ 2 *
          (((res_of j).cliffordTGates : ℝ) + 1 + (M : ℝ) + 1))
        (fun k σ τ_st => freshCompiledStage_work_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact hsum.trans (fresh_single_run_work_sum_le hM hS hε0 hε1 hMeps2 hkq hkq_le sk
      freshStageWorkConst freshL2EngineSpec_of_feedbackInfo.C_fresh
      freshStageWorkConst_ge_one freshL2EngineSpec_of_feedbackInfo.hC_fresh hgate_of)
  · -- (4) Actual `transcriptPeakQubits` bound
    intro τ
    have hQ_nn : 0 ≤ (2 : ℝ) ^ (35 : ℕ) *
        ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
          (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      have h1 := (paperLog_ge_one ((M : ℝ) / ε)).trans' zero_le_one
      have h2 := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      positivity
    refine costedIterLevels_peakQubits_real_le J lvlProto hQ_nn (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
      (stageProto j hist) hQ_nn (fun k σ τ_st => ?_) τ_lvl
    have hq_st := freshCompiledStage_peakQubits_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st
    have hK_le := hf_b j
    have hnK : ((n * peelingK M k_q j.val (J - 1 - j.val) : ℕ) : ℝ) ≤
        (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      rw [Nat.cast_mul]
      calc (n : ℝ) * (peelingK M k_q j.val (J - 1 - j.val) : ℝ)
          ≤ (n : ℝ) * ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) :=
            mul_le_mul_of_nonneg_left hK_le (Nat.cast_nonneg n)
        _ = _ := by ring
    have haux_j := haux_of j
    have hlogξ := stageLogArg_le_paperLog_Meps hM hε0 hε1 hMeps2 hkq hkq_le j
    have hPL_ge1 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hterm_nn : 0 ≤ (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) := by
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
    have h64 : 64 * (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j)) + 1) ≤
        3264 * paperLog ((M : ℝ) / ε) := by
      linarith only [hlogξ, hPL_ge1]
    have hcomb : ((n * peelingK M k_q j.val (J - 1 - j.val) : ℕ) : ℝ) + (M : ℝ) + ((res_of j).auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j)) + 1) ≤
        (2 : ℝ) ^ (35 : ℕ) *
          ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
            (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      have hc1 : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
      have hc2 : (75 * 450 + 3264 : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) := by norm_num
      have h1 := mul_le_mul_of_nonneg_right hc1 hterm_nn
      have h2 := mul_le_mul_of_nonneg_right hc2 (by linarith only [hPL_ge1] : 0 ≤ paperLog ((M : ℝ) / ε))
      have h3 : (75 : ℝ) * (S : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (S : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) hS_nn
      have h4 : (M : ℝ) ≤ (2 : ℝ) ^ (35 : ℕ) * (M : ℝ) :=
        le_mul_of_one_le_left hM_nn (by norm_num)
      linarith only [hnK, haux_j, h64, h1, h2, h3, h4]
    exact hq_st.trans hcomb
  · -- (5) Uniform TV `≤ 1 / (20 M^2)` and ideal failure `≤ 1 / (10 M^2)` for ALL `ρ`
    intro ρ
    refine ⟨?_, freshIdealPathLaw_fail_le hM hε0 hkq hkq_le O hO W_of D_of V_of hV_of z_of hcp_of ρ⟩
    have htv := costedIterLevels_tvLe J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M k_q ε j)
          (fun k σ ρ'' => freshCompiledStage_tvLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact htv.trans (sum_stageTVBudget_le hM hkq hkq_le)

/-- Full compiled **Fresh Unfiltered** single-pass peeling (parametric in `k_q`, `q = 2^k_q`)
    returning ONE state-independent `CostedBatchProtocol` BEFORE `∀ ρ`, with all batch,
    `transcriptCopies`, `transcriptWork ≤ Õ(q^3 * (M^2 S / ε + M n / ε^2))`, `transcriptPeakQubits`,
    uniform TV `≤ 1 / (20 M^2)`, and ideal failure `≤ 1 / (10 M^2)` discharged! -/
theorem compiled_fresh_single_run_full {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (q : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 3 *
            max 1 sk.constC * (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (35 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) +
              (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  let S_f : (j : Fin (peelingLevels ε)) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (peelingLevels ε - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  exact compiled_fresh_single_run_of_samplers hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO sk
    (fun j => (S_f j).W_anc) (fun j => (S_f j).D_out) (fun j => (S_f j).V) (fun j => (S_f j).hV)
    (fun j => (S_f j).z) (fun j => (S_f j).hcouple) (fun j => (S_f j).hgate) (fun j => (S_f j).haux)

end CompiledFreshBranch

section CompiledSpaceBranch

private lemma peelingX_ge_4096_mul_cube (M l : ℕ) : 2 ^ 12 * M ^ 3 ≤ peelingX M l := by
  have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num : 1 < 2) M
  have hM3 : M ^ 3 ≤ 2 ^ (3 * Nat.clog 2 M) := by
    calc M ^ 3 ≤ (2 ^ Nat.clog 2 M) ^ 3 := Nat.pow_le_pow_left hM_le 3
      _ = 2 ^ (Nat.clog 2 M * 3) := (Nat.pow_mul 2 _ 3).symm
      _ = 2 ^ (3 * Nat.clog 2 M) := by rw [Nat.mul_comm]
  calc 2 ^ 12 * M ^ 3 ≤ 2 ^ 12 * 2 ^ (3 * Nat.clog 2 M) := Nat.mul_le_mul_left _ hM3
    _ = 2 ^ (12 + 3 * Nat.clog 2 M) := (Nat.pow_add 2 12 (3 * Nat.clog 2 M)).symm
    _ ≤ 2 ^ (12 + 3 * Nat.clog 2 M + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = peelingX M l := rfl

/-- Opaque top-level compiled space-optimal CountSketch peeling stage on `QubitVec n`. -/
private def spaceCompiledStage {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_s :=
  costedLiftBlock K hB
    (compiledProbeSpaceStageCosted hn hM hK hkq hX V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits)

/-- Matching ideal space-optimal CountSketch stage Markov kernel on `QubitVec n`. -/
private def spaceIdealStageK {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ρ : MState (QubitVec n)) : ProbDistribution (PeelingSigns M) :=
  (probeSpaceBlockStageProto hn hM hK hkq hX V hV z p_mid Δ k σ
    hashedFeedbackRateSpec_of_feedbackInfo).protocolLaw (ρ ⊗ᴹ^ K)

private lemma spaceCompiledStage_copies_le {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (spaceCompiledStage hn hM hK hkq hX hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
      ((4096 * (1 + k_q) : ℝ) +
        hashedCHash * ((2 ^ k_q : ℕ) : ℝ) ^ 2 * ((Nat.clog 2 (X ^ 2) : ℝ) + 1) ^ 3) * (K : ℝ) :=
  costedLiftBlock_copies_real_le K hB _
    (compiledProbeSpaceStageCosted_copies_real_le hn hM hK hkq hX V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma spaceCompiledStage_work_le {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates auxQubits : ℕ)
    (τ : (spaceCompiledStage hn hM hK hkq hX hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits).Transcript) :
    (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      spaceStageWorkConst * hashedCHash *
        (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * ((K : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage))) ^ spaceStageWorkDeg *
        ((perCallGates : ℝ) + 1 + 1) := by
  have hw := costedLiftBlock_work_real_le K hB _
    (compiledProbeSpaceStageCosted_work_le hn hM hK hkq hX V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates 1 auxQubits) τ
  exact hw.trans_eq (by rw [hashedFeedbackRateSpec_of_feedbackInfo_C_hash, Nat.cast_one])

private lemma spaceCompiledStage_peakQubits_le {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (spaceCompiledStage hn hM hK hkq hX hB V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits).Transcript) :
    let g_X : ℕ := Nat.clog 2 (X ^ 2)
    let k_bins_ub : ℕ := 2 ^ Nat.clog 2 (n * K + Nat.ceil (Real.logb 2
      (hashedCStar * ((2 ^ k_q : ℕ) : ℝ) * ((g_X : ℝ) + 1))))
    (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
      ((n * K : ℕ) : ℝ) + 8 * (k_bins_ub : ℝ) + (auxQubits : ℝ) +
        64 * (paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) + 1) :=
  costedLiftBlock_peakQubits_real_le K hB _
    (compiledProbeSpaceStageCosted_peakQubits_le hn hM hK hkq hX V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) τ

private lemma spaceCompiledStage_tvLe {n M k_q X K D B_s : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hK : 1 ≤ K) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hB : 1 * K ≤ B_s)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ρ : MState (QubitVec n)) :
    tvDist ((spaceCompiledStage hn hM hK hkq hX hB V hV z p_mid Δ k σ ξ_stage hξ
        perCallGates perCallOracles auxQubits).protocolLaw ρ)
      (spaceIdealStageK hn hM hK hkq hX V hV z p_mid Δ k σ ρ) ≤ ξ_stage :=
  costedLiftBlock_tvLe K hB _ _
    (compiledProbeSpaceStageCosted_tvLe hn hM hK hkq hX V hV z p_mid Δ k σ ξ_stage hξ
      perCallGates perCallOracles auxQubits) ρ

private lemma spaceIdealStageK_contract {n M L k_q X K D : ℕ} {w : ℝ} {W_anc : Type}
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
    probExpect (spaceIdealStageK hn hM hK hkq hX V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / ((2 ^ k_q : ℕ) : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold spaceIdealStageK
  exact (mistake_contraction_step_probe_space hn hM hK hw0 hw2 hkq hX hK_bd O hO V hV z hcp_all
    p_mid k σ hashedFeedbackRateSpec_of_feedbackInfo).2 ρ

private lemma spaceIdealPathLaw_fail_le {n M k_q : ℕ} {ε : ℝ}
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
          spaceIdealStageK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
            (peelingX_ge_4096_mul_cube M (peelingLevels ε - 1 - j.val))
            (V_of j) (hV_of j) (z_of j)
            (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ)))
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (D_of j)) := fun j i =>
    (samplerPOVM (V_of j i) (hV_of j i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (D_of j)) p_read z_of
    (fun j => hcp_of j ρ)
    (fun j hist k σ => spaceIdealStageK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
      (peelingX_ge_4096_mul_cube M (peelingLevels ε - 1 - j.val))
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact spaceIdealStageK_contract (L := peelingStages M k_q l) hn hM (Nat.one_le_pow _ _ (by norm_num))
    hw.2.1 hw.2.2 hkq (peelingX_ge_4096_mul_cube M l) hK_bd' O hO (V_of j) (hV_of j) (z_of j)
    (hcp_of j) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ ρ

/-- Helper parameterized by abstract level samplers `(W_of, D_of, V_of, hV_of, z_of, hcp_of)` so
    `isDefEq` never unfolds `Classical.choice (compiled_peeling_level_sampler ...)`. -/
private lemma compiled_space_single_run_of_samplers {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (sk : SolovayKitaevSpec)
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
    (haux_of : ∀ j : Fin (peelingLevels ε),
      let l := peelingLevels ε - 1 - j.val
      ((projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk).auxQubits : ℝ) ≤
        75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    ∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          ∑ j : Fin J,
            let l := J - 1 - j.val
            let K_j := peelingK M k_q j.val l
            let X_l := peelingX M l
            let ξ_j := stageTVBudget M k_q ε j
            let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
            (peelingStages M k_q l : ℝ) *
              (spaceStageWorkConst * hashedCHash *
                (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
                  paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ spaceStageWorkDeg *
                ((res.cliffordTGates : ℝ) + 1 + 1))) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
    rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact_mod_cast (by omega : 0 < k_q)
  let B_s : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hB_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_s := fun j => by
    rw [one_mul]
    exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let res_of : Fin J → ProjectivePhaseResources := fun j =>
    projectivePhaseResources n M (peelingKExp M k_q j.val (J - 1 - j.val))
      (peelingAExp M (J - 1 - j.val)) a S 0 sk
  let stageProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_s := fun j hist k σ =>
    spaceCompiledStage hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
      (peelingX_ge_4096_mul_cube M (J - 1 - j.val)) (hB_ge j)
      (V_of j) (hV_of j) (z_of j) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
      (stageTVBudget M k_q ε j) (stageTVBudget_pos hM hkq hkq_le j)
      (res_of j).cliffordTGates 1 (res_of j).auxQubits
  let lvlProto : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      CostedBatchProtocol (QubitVec n) (PeelingSigns M) B_s := fun j hist =>
    costedIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageProto j hist)
  let P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s :=
    costedIterLevels J lvlProto
  let idealStageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      MState (QubitVec n) → ProbDistribution (PeelingSigns M) := fun j hist k σ ρ =>
    spaceIdealStageK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
      (peelingX_ge_4096_mul_cube M (J - 1 - j.val))
      (V_of j) (hV_of j) (z_of j)
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ
  let idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M) := fun ρ =>
    pathLaw J (fun j hist => markovChainLaw (fun _ => true)
      (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ))
  have hbatch := (peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le le_rfl).1
  obtain ⟨_, _, _, _, hlive_ideal, _⟩ :=
    thm_probe_space_ideal_of_engine hn hM hS hε0 hε1 hMeps2 zero_lt_one le_rfl hkq hkq_le O hO
      hashedFeedbackRateSpec_of_feedbackInfo
  refine ⟨B_s, P_s_one, idealLaw, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size bound
    exact nat_sup_cast_le _ (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity) fun j => hbatch j
  · -- (2) Actual `transcriptCopies` bound
    intro τ
    have hsum : (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
        ∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          ((4096 * (1 + k_q) : ℝ) +
            hashedCHash * (q : ℝ) ^ 2 * ((Nat.clog 2 ((peelingX M (J - 1 - j.val)) ^ 2) : ℝ) + 1) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ) := by
      refine costedIterLevels_copies_real_le J lvlProto
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          ((4096 * (1 + k_q) : ℝ) +
            hashedCHash * (q : ℝ) ^ 2 * ((Nat.clog 2 ((peelingX M (J - 1 - j.val)) ^ 2) : ℝ) + 1) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j hist τ_lvl => ?_) τ
      set l := J - 1 - j.val
      have hst := costedIterStage_copies_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
        (fun _ => ((4096 * (1 + k_q) : ℝ) +
            hashedCHash * (q : ℝ) ^ 2 * ((Nat.clog 2 ((peelingX M l) ^ 2) : ℝ) + 1) ^ 3) *
          (peelingK M k_q j.val l : ℝ))
        (fun k σ τ_st => spaceCompiledStage_copies_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
      exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    exact hsum.trans (space_single_run_copies_sum_le hM hε0 hkq hkq_le hashedCHash_ge1)
  · -- (3) Actual `transcriptWork` sum bound
    intro τ
    let levelWork : Fin J → ℝ := fun j =>
      let l := J - 1 - j.val
      let K_j := peelingK M k_q j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      (peelingStages M k_q l : ℝ) *
        (spaceStageWorkConst * hashedCHash *
          (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
            paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ spaceStageWorkDeg *
          (((res_of j).cliffordTGates : ℝ) + 1 + 1))
    have hlevel_nn : ∀ j : Fin J, 0 ≤ levelWork j := fun j => by
      dsimp only [levelWork]
      have h1 := spaceStageWorkConst_ge_one
      have h2 := hashedCHash_ge1
      have h3 := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
    refine costedIterLevels_work_real_le J lvlProto levelWork hlevel_nn (fun j hist τ_lvl => ?_) τ
    set l := J - 1 - j.val
    have hst := costedIterStage_work_real_le (fun _ => true) (peelingStages M k_q l) (stageProto j hist)
      (fun _ => spaceStageWorkConst * hashedCHash *
        (((n : ℝ) + 1) * (M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) * ((peelingK M k_q j.val l : ℝ) + 1) *
          paperLog (max 2 ((M : ℝ) * (peelingX M l : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))) ^ spaceStageWorkDeg *
        (((res_of j).cliffordTGates : ℝ) + 1 + 1))
      (fun k σ τ_st => spaceCompiledStage_work_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st) τ_lvl
    exact hst.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  · -- (4) Actual `transcriptPeakQubits` bound `O(S + n (log M)^2 / (ε^2 log q))`
    intro τ
    have hQ_nn : 0 ≤ (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar *
        ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      have h1 := (paperLog_ge_one hashedCStar).trans' zero_le_one
      have h2 := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      positivity
    refine costedIterLevels_peakQubits_real_le J lvlProto hQ_nn (fun j hist τ_lvl => ?_) τ
    refine costedIterStage_peakQubits_real_le (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
      (stageProto j hist) hQ_nn (fun k σ τ_st => ?_) τ_lvl
    have hq_st := spaceCompiledStage_peakQubits_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ_st
    have hbase := hlive_ideal j
    rw [hashedFeedbackRateSpec_of_feedbackInfo_C_star] at hbase
    have haux_j := haux_of j
    have hextra := space_extra_precision_qubits_le (S := S) hn hM hε0 hε1 hMeps2 hkq hkq_le hashedCStar j
    have h41 : (2 : ℝ) ^ (40 : ℕ) + (2 : ℝ) ^ (40 : ℕ) = (2 : ℝ) ^ (41 : ℕ) := by norm_num
    have hcomb : (2 : ℝ) ^ (40 : ℕ) * paperLog hashedCStar *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) +
        (2 : ℝ) ^ (40 : ℕ) * paperLog hashedCStar *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) =
        (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar *
          ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))) := by
      rw [← h41]; ring
    dsimp only [res_of, peelingK, J, q] at hq_st hbase haux_j hextra hcomb ⊢
    linarith only [hq_st, hbase, haux_j, hextra, hcomb]
  · -- (5) Uniform TV `≤ 1 / (20 M^2)` and ideal failure `≤ 1 / (10 M^2)` for ALL `ρ`
    intro ρ
    refine ⟨?_, spaceIdealPathLaw_fail_le hn hM hε0 hkq hkq_le O hO W_of D_of V_of hV_of z_of hcp_of ρ⟩
    have htv := costedIterLevels_tvLe J lvlProto
      (fun j hist ρ' => markovChainLaw (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (fun k σ => idealStageK j hist k σ ρ'))
      (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageTVBudget M k_q ε j)
      (fun j hist ρ' => by
        have hlvl := costedIterStage_tvLe (fun _ => true) (peelingStages M k_q (J - 1 - j.val))
          (stageProto j hist) (fun k σ ρ'' => idealStageK j hist k σ ρ'')
          (fun _ => stageTVBudget M k_q ε j)
          (fun k σ ρ'' => spaceCompiledStage_tvLe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ'') ρ'
        exact hlvl.trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])) ρ
    exact htv.trans (sum_stageTVBudget_le hM hkq hkq_le)

/-- Full compiled **Space-Optimal CountSketch** single-pass peeling (parametric in `k_q`, `q = 2^k_q`)
    returning ONE state-independent `CostedBatchProtocol` BEFORE `∀ ρ`, with all batch,
    `transcriptCopies`, `transcriptWork ≤ poly(...)`, `transcriptPeakQubits ≤ O(S + n log^2 M / (ε^2 log q))`,
    uniform TV `≤ 1 / (20 M^2)`, and ideal failure `≤ 1 / (10 M^2)` discharged! -/
theorem compiled_space_single_run_full {n M a S k_q : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    ∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s)
      (idealLaw : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M)),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          spaceStageWorkConst * hashedCHash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
            (paperLog (M : ℝ)) ^ 2 * P ^ (70 * spaceStageWorkDeg + sk.polyDeg + 38)) ∧
      (∀ τ : P_s_one.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw ρ) ≤ 1 / (20 * (M : ℝ) ^ 2) ∧
        probEvent (idealLaw ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
  intro J q P
  let S_s : (j : Fin J) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  obtain ⟨B_s, P_s_one, idealLaw, hBs, hC, hWsum, hQ, htv_fail⟩ :=
    compiled_space_single_run_of_samplers hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO sk
      (fun j => (S_s j).W_anc) (fun j => (S_s j).D_out) (fun j => (S_s j).V) (fun j => (S_s j).hV)
      (fun j => (S_s j).z) (fun j => (S_s j).hcouple) (fun j => (S_s j).haux)
  refine ⟨B_s, P_s_one, idealLaw, hBs, hC, fun τ => ?_, hQ, htv_fail⟩
  have hfull := space_full_work_sum_le hM hS hε0 hε1 hMeps2 zero_lt_one le_rfl hkq hkq_le sk
    spaceStageWorkConst hashedCHash spaceStageWorkDeg spaceStageWorkConst_ge_one hashedCHash_ge1
    (fun j => (S_s j).hgate)
  have hb1 : (1 : ℝ) ≤ ((2 * Nat.ceil (4 * Real.logb 2 (1 / (1 : ℝ)) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 2 * Nat.ceil (4 * Real.logb 2 (1 / (1 : ℝ)) / paperLog (M : ℝ)) + 1 by omega)
  have hsum_nn : 0 ≤ ∑ j : Fin J,
      let l := J - 1 - j.val
      let K_j := peelingK M k_q j.val l
      let X_l := peelingX M l
      let ξ_j := stageTVBudget M k_q ε j
      let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
      (peelingStages M k_q l : ℝ) *
        (spaceStageWorkConst * hashedCHash *
          (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
            paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ spaceStageWorkDeg *
          ((res.cliffordTGates : ℝ) + 1 + 1)) :=
    Finset.sum_nonneg fun j _ => by
      have := spaceStageWorkConst_ge_one
      have := hashedCHash_ge1
      have := (paperLog_ge_one (max 2 ((M : ℝ) * (peelingX M (J - 1 - j.val) : ℝ) * (q : ℝ) / stageTVBudget M k_q ε j))).trans' zero_le_one
      positivity
  have hstep : (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
      ((2 * Nat.ceil (4 * Real.logb 2 (1 / (1 : ℝ)) / paperLog (M : ℝ)) + 1 : ℕ) : ℝ) *
        (∑ j : Fin J,
          let l := J - 1 - j.val
          let K_j := peelingK M k_q j.val l
          let X_l := peelingX M l
          let ξ_j := stageTVBudget M k_q ε j
          let res := projectivePhaseResources n M (peelingKExp M k_q j.val l) (peelingAExp M l) a S 0 sk
          (peelingStages M k_q l : ℝ) *
            (spaceStageWorkConst * hashedCHash *
              (((n : ℝ) + 1) * (M : ℝ) * (X_l : ℝ) * (q : ℝ) * ((K_j : ℝ) + 1) *
                paperLog (max 2 ((M : ℝ) * (X_l : ℝ) * (q : ℝ) / ξ_j))) ^ spaceStageWorkDeg *
              ((res.cliffordTGates : ℝ) + 1 + 1))) +
        (medianPostBitOps M J (2 * Nat.ceil (4 * Real.logb 2 (1 / (1 : ℝ)) / paperLog (M : ℝ)) + 1) : ℝ) := by
    have h1 := (hWsum τ).trans (le_mul_of_one_le_left hsum_nn hb1)
    linarith [Nat.cast_nonneg (α := ℝ) (medianPostBitOps M J (2 * Nat.ceil (4 * Real.logb 2 (1 / (1 : ℝ)) / paperLog (M : ℝ)) + 1))]
  simpa only [div_one] using hstep.trans hfull

end CompiledSpaceBranch

/-! ## Section 4: Full Amplified Branches & End-to-End Theorems (`thm_probe_space_compiled_full`, `thm_main_general_compiled_full`) -/

section CompiledMainTheorems

/-- Amplified **Retained-Batch** compiled branch (Main Theorem 2, Branch 1):
    unseeded `CostedBatchProtocol` `P_r_one` (discharged TV `≤ 1 / (20 M^2)` and
    work `Õ(M^2 S / ε + M n / ε^2)`) and median-amplified `P_r` (unconditional `∀ ρ`, fail `≤ δ`). -/
theorem compiled_retained_amplified_full {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' J L_gate
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := cm_eps_half_bounds hM hε0 hε1
  obtain ⟨B_r, P_r_one, idealLaw_r, hB_r, hC_one, hW_one, hQ_one, htv_fail⟩ :=
    compiled_retained_single_run_full hn hM haS hS hε'0 hε'1 hMeps'2 O hO U_O hU_O hU_zb sk
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r :=
    costedMedianAmp k_med P_r_one (medianPostBitOps M J b_runs)
  obtain ⟨hW_one_eps, hW_amp_eps⟩ := cm_amp_work_of_single_run (n := n) hM hS hε0 hε1 hδ0 hδ1 sk
    retainedStageWorkConst retainedStageWorkConst_ge_one 160 le_rfl
  refine ⟨B_r, P_r_one, idealLaw_r, P_r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size at `ε`
    refine hB_r.trans ?_
    have hL : (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 =
        ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 =
        ((10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
  · -- (2) Single-run work at `ε`
    exact fun τ => (hW_one τ).trans hW_one_eps
  · -- (3) Uniform TV `≤ 1 / (20 M^2)`
    exact fun ρ => (htv_fail ρ).1
  · -- (4) Amplified `transcriptCopies` at `ε`
    intro τ
    have hc := costedMedianAmp_copies_real_le k_med P_r_one (medianPostBitOps M J b_runs) hC_one τ
    have hb := cm_median_amp_b_runs_le hM hδ0 hδ1
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    have hC_eps : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 ≤
        (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 := by
      have hL : (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2 =
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (1 / ε' ^ 2) := by ring
      have hR : (4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2 =
          ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5) * (4 / ε ^ 2) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    refine hc.trans ?_
    calc (b_runs : ℝ) * ((10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε' ^ 2)
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) :=
          mul_le_mul hb hC_eps (by positivity) (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity)
      _ = (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by
          field_simp [hPLM_pos.ne', hε0.ne']; ring
  · -- (5) Amplified `transcriptWork` at `ε`
    intro τ
    exact (costedMedianAmp_work_real_le k_med P_r_one (medianPostBitOps M J b_runs) hW_one τ).trans hW_amp_eps
  · -- (6) Amplified `transcriptPeakQubits` at `ε`
    intro τ
    have hq := costedMedianAmp_peakQubits_real_le k_med P_r_one (medianPostBitOps M J b_runs) hQ_one τ
    refine hq.trans ?_
    have h1 : (paperLog ((M : ℝ) / ε')) ^ 2 ≤ 4 * (paperLog ((M : ℝ) / ε)) ^ 2 := by
      calc _ ≤ (2 * paperLog ((M : ℝ) / ε)) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hPL' 2
        _ = 4 * (paperLog ((M : ℝ) / ε)) ^ 2 := by ring
    have h2 : (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 ≤ 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
      have hL : (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 = ((n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (1 / ε' ^ 2) := by ring
      have hR : 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) = ((n : ℝ) * (paperLog (M : ℝ)) ^ 4) * (4 / ε ^ 2) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
    have hinner : (S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε')) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2) := by
      linarith only [hS0, hM1, h2]
    have hQ1 := retainedStageQubitConst_ge_one
    have h56 : retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) * 4 = retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]; ring
    calc retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
          ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε')) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε' ^ 2)
        ≤ retainedStageQubitConst * (2 : ℝ) ^ (54 : ℕ) *
          (4 * ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by rw [← h56]; ring
  · -- (7) Unconditional accuracy `≤ δ` for ALL `ρ`
    intro ρ
    have htv10 : tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
      (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_r_one (medianPostBitOps M J b_runs)
      ρ (fun i => ρ.exp_val (O i)) (idealLaw_r ρ) (htv_fail ρ).2 htv10

/-- Amplified **Fresh Unfiltered** compiled branch (Main Theorem 2, Branch 2, `k_q = 1`):
    state-independent `CostedBatchProtocol` `P_f_one` (discharged TV `≤ 1 / (20 M^2)` and
    work `Õ(M^2 S / ε + M n / ε^2)`) and median-amplified `P_f` (unconditional `∀ ρ`, fail `≤ δ`). -/
theorem compiled_fresh_amplified_full {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    ∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw_f : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
            (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (178 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
            (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (183 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_f.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro ε' J L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, hPL'⟩ := cm_eps_half_bounds hM hε0 hε1
  obtain ⟨B_f, P_f_one, idealLaw_f, hB_f, hC_one, hW_one, hQ_one, htv_fail⟩ :=
    compiled_fresh_single_run_full hn hM haS hS hε'0 hε'1 hMeps'2 le_rfl h1_le_max O hO U_O hU_O hU_zb sk
  have hlog2 : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) = 1 := by
    rw [pow_one]; norm_num
  have h2pow3 : ((2 ^ 1 : ℕ) : ℝ) ^ 3 = (2 : ℝ) ^ (3 : ℕ) := by norm_num
  have hW_one' : ∀ τ : P_f_one.Transcript,
      (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
        (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) * max 1 sk.constC *
          (8400 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (163 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε' + (M : ℝ) * (n : ℝ) / ε' ^ 2) *
          (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε'))) ^ (sk.polyDeg + 13) := fun τ =>
    (hW_one τ).trans_eq (by rw [h2pow3, show (163 : ℕ) = 160 + 3 by rfl, pow_add]; ring)
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f :=
    costedMedianAmp k_med P_f_one (medianPostBitOps M J b_runs)
  have hCpre1 : 1 ≤ freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh :=
    one_le_mul_of_one_le_of_one_le freshStageWorkConst_ge_one freshL2EngineSpec_of_feedbackInfo.hC_fresh
  obtain ⟨hW_one_eps, hW_amp_eps⟩ := cm_amp_work_of_single_run (n := n) hM hS hε0 hε1 hδ0 hδ1 sk
    (freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh) hCpre1 163 (by omega)
  refine ⟨B_f, P_f_one, idealLaw_f, P_f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Batch size at `ε`
    rw [hlog2, mul_one] at hB_f
    refine hB_f.trans ?_
    have hL : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
  · -- (2) Single-run work at `ε`
    exact fun τ => (hW_one' τ).trans hW_one_eps
  · -- (3) Uniform TV `≤ 1 / (20 M^2)`
    exact fun ρ => (htv_fail ρ).1
  · -- (4) Amplified `transcriptCopies` at `ε`
    intro τ
    have hc := costedMedianAmp_copies_real_le k_med P_f_one (medianPostBitOps M J b_runs) hC_one τ
    have hb := cm_median_amp_b_runs_le hM hδ0 hδ1
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    have hCf_nn : 0 ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
      le_trans zero_le_one freshL2EngineSpec_of_feedbackInfo.hC_fresh
    have hC_eps : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          ((2 ^ 1 : ℕ) : ℝ) ^ 2 * (paperLog (M : ℝ)) ^ 6 / (ε' ^ 2 * (Real.logb 2 ((2 ^ 1 : ℕ) : ℝ)) ^ 2) ≤
        (4 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
          (paperLog (M : ℝ)) ^ 6 / ε ^ 2 := by
      rw [hlog2, one_pow, mul_one]
      have h22 : ((2 ^ 1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
      rw [h22]
      have hL : (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * 4 *
            (paperLog (M : ℝ)) ^ 6 / ε' ^ 2 =
          ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 6) * (1 / ε' ^ 2) := by ring
      have hR : (4 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε ^ 2 =
          ((4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 6) * (4 / ε ^ 2) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
    refine hc.trans ?_
    calc (b_runs : ℝ) * _
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((4 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 6 / ε ^ 2) :=
          mul_le_mul hb hC_eps (by rw [hlog2]; positivity)
            (by have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity)
      _ = (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 := by
          field_simp [hPLM_pos.ne', hε0.ne']; ring
  · -- (5) Amplified `transcriptWork` at `ε`
    intro τ
    exact (costedMedianAmp_work_real_le k_med P_f_one (medianPostBitOps M J b_runs) hW_one' τ).trans hW_amp_eps
  · -- (6) Amplified `transcriptPeakQubits` at `ε`
    intro τ
    have hq := costedMedianAmp_peakQubits_real_le k_med P_f_one (medianPostBitOps M J b_runs) hQ_one τ
    rw [hlog2, mul_one] at hq
    refine hq.trans ?_
    have h2 : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤ 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hL : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hR : 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hPL0 : 0 ≤ paperLog ((M : ℝ) / ε) := (paperLog_ge_one _).trans' zero_le_one
    have hinner : (S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      linarith only [hS0, hM0, hPL0, hPL', h2]
    have h37 : (2 : ℝ) ^ (35 : ℕ) * 4 = (2 : ℝ) ^ (37 : ℕ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add]
    calc (2 : ℝ) ^ (35 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε') + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2)
        ≤ (2 : ℝ) ^ (35 : ℕ) * (4 * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by rw [← h37]; ring
  · -- (7) Unconditional accuracy `≤ δ` for ALL `ρ`
    intro ρ
    have htv10 : tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
      (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 hε'le P_f_one (medianPostBitOps M J b_runs)
      ρ (fun i => ρ.exp_val (O i)) (idealLaw_f ρ) (htv_fail ρ).2 htv10

/-- **Theorem H.8 (Full Compiled Probe-Space Theorem, `thm:probe-space`, `app_space.tex:1–82`):**
    Parametric in `k_q ≥ 1` (`q = 2^k_q ≤ max 2 M`), constructs ONE genuine state-independent
    finite-precision `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s` (ZERO undischarged TV
    hypotheses!), proving:
    1. Batch size `B_s ≤ O(ε^{-2} log^2 M / log q)`,
    2. Discharged single-run Born-rule TV `tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 M^2)`,
    3. Actual `transcriptCopies ≤ O(C_hash * q^2 ε^{-2} log^5 M log(M / δ) / log^2 q)`,
    4. Actual `transcriptPeakQubits ≤ O(S + n ε^{-2} log^2 M / log q)`,
    5. Actual `transcriptWork ≤ poly(n, M, S, 1/ε, log(1/δ))`,
    6. Unconditional full-list accuracy `≤ ε` with failure probability `≤ δ` FOR ALL `ρ`. -/
theorem thm_probe_space_compiled_full {n M a S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    ∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          spaceStageWorkConst * hashedCHash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ (70 * spaceStageWorkDeg + sk.polyDeg + 38)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro J q P
  let S_s : (j : Fin J) →
      CompiledLevelSampler (a := a) (S := S) (ε := ε) O sk k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      O hO U_O hU_O hU_zb sk j)
  obtain ⟨B_s, P_s_one, idealLaw_s, hBs, hC_one, hW_one, hQ_one, htv_fail⟩ :=
    compiled_space_single_run_of_samplers hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO sk
      (fun j => (S_s j).W_anc) (fun j => (S_s j).D_out) (fun j => (S_s j).V) (fun j => (S_s j).hV)
      (fun j => (S_s j).z) (fun j => (S_s j).hcouple) (fun j => (S_s j).haux)
  let k_med : ℕ := Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))
  let b_runs : ℕ := 2 * k_med + 1
  let P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s :=
    costedMedianAmp k_med P_s_one (medianPostBitOps M J b_runs)
  refine ⟨B_s, P_s_one, idealLaw_s, P_s, hBs, fun ρ => (htv_fail ρ).1, ?_, ?_, ?_, ?_⟩
  · -- (3) Amplified `transcriptCopies`
    intro τ
    have hc := costedMedianAmp_copies_real_le k_med P_s_one (medianPostBitOps M J b_runs) hC_one τ
    have hb := cm_median_amp_b_runs_le hM hδ0 hδ1
    have hPLM_pos : 0 < paperLog (M : ℝ) := lt_of_lt_of_le zero_lt_one (paperLog_ge_one _)
    have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
      have hq_eq : (q : ℝ) = (2 : ℝ) ^ k_q := by dsimp only [q]; push_cast; rfl
      rw [hq_eq, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      exact_mod_cast (by omega : 0 < k_q)
    refine hc.trans ?_
    calc (b_runs : ℝ) * ((2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2))
        ≤ (11 * paperLog ((M : ℝ) / δ) / paperLog (M : ℝ)) *
          ((2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hb (by have := hashedCHash_ge1; positivity)
      _ = (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2) := by
          field_simp [hPLM_pos.ne', hε0.ne', hlogq_pos.ne']
  · -- (4) Amplified `transcriptPeakQubits`
    exact fun τ => costedMedianAmp_peakQubits_real_le k_med P_s_one (medianPostBitOps M J b_runs) hQ_one τ
  · -- (5) Amplified `transcriptWork`
    intro τ
    have hw := costedMedianAmp_work_real_le k_med P_s_one (medianPostBitOps M J b_runs) hW_one τ
    have hfull := space_full_work_sum_le hM hS hε0 hε1 hMeps2 hδ0 hδ1 hkq hkq_le sk
      spaceStageWorkConst hashedCHash spaceStageWorkDeg spaceStageWorkConst_ge_one hashedCHash_ge1
      (fun j => (S_s j).hgate)
    exact hw.trans hfull
  · -- (6) Unconditional accuracy `≤ δ` for ALL `ρ`
    intro ρ
    have htv10 : tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (10 * (M : ℝ) ^ 2) :=
      (htv_fail ρ).1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
    exact costedMedianAmp_fail_le_of_tv hM hδ0 hδ1 le_rfl P_s_one (medianPostBitOps M J b_runs)
      ρ (fun i => ρ.exp_val (O i)) (idealLaw_s ρ) (htv_fail ρ).2 htv10

/-- **Main Theorem 2 (`thm:main-general`, Full Compiled End-to-End Formalization):**
    Assembles ALL THREE finite-precision `CostedBatchProtocol` branches (ZERO undischarged TV
    hypotheses, ZERO seeds, explicit per-transcript executed work/gates/oracles/bit-ops/qubits):
    - **Branch 1 (Retained batch, unseeded):** single-run `P_r_one` (`tvDist ≤ 1 / (20 M^2)`,
      `transcriptWork ≤ Õ(M^2 S / ε + M n / ε^2)`) & amplified `P_r` (`B_r = O(ε^{-2} log^4 M)`,
      `transcriptCopies = O(ε^{-2} log^4 M log(M / δ))`, `transcriptWork ≤ Õ(log^2(M/δ) (M^2 S / ε + M n / ε^2))`,
      `transcriptPeakQubits ≤ O(S + M log^2(M / ε) + n ε^{-2} log^4 M)`, `∀ ρ` fail `≤ δ`).
    - **Branch 2 (Fresh unfiltered):** single-run `P_f_one` (`tvDist ≤ 1 / (20 M^2)`,
      `transcriptWork ≤ Õ(M^2 S / ε + M n / ε^2)`) & amplified `P_f` (`B_f = O(ε^{-2} log^2 M)`,
      `transcriptCopies = O(ε^{-2} log^5 M log(M / δ))`, `transcriptWork ≤ Õ(log^2(M/δ) (M^2 S / ε + M n / ε^2))`,
      `transcriptPeakQubits ≤ O(S + M + log(M / ε) + n ε^{-2} log^2 M)`, `∀ ρ` fail `≤ δ`).
    - **Branch 3 (Fresh space-optimal CountSketch):** single-run `P_s_one` (`tvDist ≤ 1 / (20 M^2)`)
      & amplified `P_s` (`B_s = O(ε^{-2} log^2 M)`, `transcriptCopies = O(ε^{-2} log^5 M log(M / δ))`,
      `transcriptPeakQubits ≤ O(S + n ε^{-2} log^2 M)`, `transcriptWork ≤ poly(n, M, S, 1/ε, log(1/δ))`,
      `∀ ρ` fail `≤ δ`). -/
theorem thm_main_general_compiled_full {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- Branch 1: Retained batch (unseeded `CostedBatchProtocol`)
    (∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ τ : P_r_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (175 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 2: Fresh unfiltered (`CostedBatchProtocol`, `k_q = 1`)
    (∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f)
      (idealLaw_f : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ τ : P_f_one.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
            (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (178 : ℕ) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          freshStageWorkConst * freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
            (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (183 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_f.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 3: Fresh space-optimal CountSketch (`CostedBatchProtocol`, `k_q = 1`)
    (∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (43 : ℕ) * paperLog hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          spaceStageWorkConst * hashedCHash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 2 *
            (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε') ^ (70 * spaceStageWorkDeg + sk.polyDeg + 38)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) := by
  intro ε' J L_gate
  refine ⟨compiled_retained_amplified_full hn hM haS hS hε0 hε1 hδ0 hδ1 O hO U_O hU_O hU_zb sk,
    compiled_fresh_amplified_full hn hM haS hS hε0 hε1 hδ0 hδ1 O hO U_O hU_O hU_zb sk, ?_⟩
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  obtain ⟨hε'0, hε'1, hε'le, _, hMeps'2, _, hinv2, _⟩ := cm_eps_half_bounds hM hε0 hε1
  obtain ⟨B_s, P_s_one, idealLaw_s, P_s, hBs, htv, hCs, hQs, hWs, hfail_s⟩ :=
    thm_probe_space_compiled_full hn hM haS hS hε'0 hε'1 hMeps'2 hδ0 hδ1 le_rfl h1_le_max
      O hO U_O hU_O hU_zb sk
  have hlog2 : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) = 1 := by rw [pow_one]; norm_num
  have h2sq : ((2 ^ 1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
  refine ⟨B_s, P_s_one, idealLaw_s, P_s, ?_, htv, ?_, ?_, hWs, ?_⟩
  · -- Branch 3 batch size at `ε`
    rw [hlog2, mul_one] at hBs
    refine hBs.trans ?_
    have hL : (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
        ((18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
  · -- Branch 3 `transcriptCopies` at `ε`
    intro τ
    have hc := hCs τ
    rw [hlog2, one_pow, mul_one, h2sq] at hc
    refine hc.trans ?_
    have hL : (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash * 4 *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε' ^ 2 =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (1 / ε' ^ 2) := by ring
    have hR : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 =
        ((4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
          (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) * (4 / ε ^ 2) := by ring
    rw [hL, hR]
    have hCh := hashedCHash_ge1
    have hPLM := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
    have hPLMd := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one
    exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  · -- Branch 3 `transcriptPeakQubits` at `ε`
    intro τ
    have hq := hQs τ
    rw [hlog2, mul_one] at hq
    refine hq.trans ?_
    have hterm : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤ 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by
      have hL : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (1 / ε' ^ 2) := by ring
      have hR : 4 * ((n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) = ((n : ℝ) * (paperLog (M : ℝ)) ^ 2) * (4 / ε ^ 2) := by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left hinv2 (by have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity)
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have hinner : (S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2 ≤
        4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by linarith only [hS0, hterm]
    have hPLCs : 0 ≤ paperLog hashedCStar := (paperLog_ge_one _).trans' zero_le_one
    have h43 : (2 : ℝ) ^ (41 : ℕ) * 4 = (2 : ℝ) ^ (43 : ℕ) := by norm_num
    calc (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε' ^ 2)
        ≤ (2 : ℝ) ^ (41 : ℕ) * paperLog hashedCStar * (4 * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = ((2 : ℝ) ^ (41 : ℕ) * 4) * paperLog hashedCStar * ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2) := by ac_rfl
      _ = _ := by rw [h43]
  · -- Branch 3 unconditional accuracy at `ε`
    intro ρ
    exact (probEvent_mono _ fun τ ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hε'le hi⟩).trans (hfail_s ρ)

end CompiledMainTheorems

/-! ## Section 5: Acyclic `GeneralTomoCompiledFullOracle` Witness Helpers -/

section CompiledOracleWitnessHelpers

private lemma cm_retained_oracle_work_le (n M S : ℕ) {ε δ : ℝ}
    (hM : 2 ≤ M) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (sk : SolovayKitaevSpec) (C_time : ℝ) (deg : ℕ)
    (hC_time : retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ) ≤ C_time)
    (hdeg : 4 * sk.polyDeg + 58 ≤ deg) :
    let S' : ℕ := max 1 S
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S' : ℝ) / ε))
    let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
        (paperLog ((M : ℝ) / δ)) ^ 2 *
        ((M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13) ≤
      C_time * Z ^ deg := by
  intro S' L_gate Z
  obtain ⟨hZ2, hPLMd, _, hWsum, hLg⟩ := cm_oracle_Z_bounds n M S hM hε0 hε1 hδ0 hδ1
  have hZ1 : 1 ≤ Z := by linarith
  have hMd2 : (paperLog ((M : ℝ) / δ)) ^ 2 ≤ 4 * Z ^ 2 := by
    calc _ ≤ (2 * Z) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hPLMd 2
      _ = 4 * Z ^ 2 := by ring
  have hLgPow : L_gate ^ (sk.polyDeg + 13) ≤ (4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (26 : ℕ) * Z ^ (4 * sk.polyDeg + 52) := by
    calc L_gate ^ (sk.polyDeg + 13)
        ≤ (4 * Z ^ 4) ^ (sk.polyDeg + 13) :=
          pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hLg _
      _ = (4 : ℝ) ^ (sk.polyDeg + 13) * (Z ^ 4) ^ (sk.polyDeg + 13) := mul_pow _ _ _
      _ = (4 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ (13 : ℕ) * Z ^ (4 * (sk.polyDeg + 13)) := by
          rw [pow_add, ← pow_mul]
      _ = (4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (26 : ℕ) * Z ^ (4 * sk.polyDeg + 52) := by
          have h413 : (4 : ℝ) ^ (13 : ℕ) = (2 : ℝ) ^ (26 : ℕ) := by norm_num
          rw [h413, show 4 * (sk.polyDeg + 13) = 4 * sk.polyDeg + 52 by omega]
  have h67200 : (16800 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ sk.polyDeg = (67200 : ℝ) ^ sk.polyDeg := by
    rw [← mul_pow]; norm_num
  have h2pow : (2 : ℝ) ^ (180 : ℕ) * 4 * 2 * (2 : ℝ) ^ (26 : ℕ) ≤ (2 : ℝ) ^ (210 : ℕ) := by norm_num
  have hZpow : Z ^ 2 * Z ^ 4 * Z ^ (4 * sk.polyDeg + 52) ≤ Z ^ deg := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hZ1 (by omega)
  have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
  have hR1 : 0 ≤ retainedStageWorkConst := le_trans zero_le_one retainedStageWorkConst_ge_one
  have htail : (paperLog ((M : ℝ) / δ)) ^ 2 * ((M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
      L_gate ^ (sk.polyDeg + 13) ≤
      (4 * 2 * (2 : ℝ) ^ (26 : ℕ)) * (4 : ℝ) ^ sk.polyDeg * Z ^ deg := by
    have hm1 := mul_le_mul hMd2 hWsum (by positivity) (by positivity)
    have hm2 := mul_le_mul hm1 hLgPow (pow_nonneg ((paperLog_ge_one _).trans' zero_le_one) _) (by positivity)
    refine hm2.trans ?_
    have hrew : (4 * Z ^ 2) * (2 * Z ^ 4) * ((4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (26 : ℕ) * Z ^ (4 * sk.polyDeg + 52)) =
        ((4 * 2 * (2 : ℝ) ^ (26 : ℕ)) * (4 : ℝ) ^ sk.polyDeg) * (Z ^ 2 * Z ^ 4 * Z ^ (4 * sk.polyDeg + 52)) := by ac_rfl
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hZpow (by positivity)
  have hpref_nn : 0 ≤ retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hR1 hpos1) (pow_nonneg (by norm_num) _)) (by positivity)
  calc retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 2 *
          ((M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 13)
      = (retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ)) *
          ((paperLog ((M : ℝ) / δ)) ^ 2 * ((M : ℝ) ^ 2 * (S' : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
            L_gate ^ (sk.polyDeg + 13)) := by ac_rfl
    _ ≤ (retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (180 : ℕ)) *
          ((4 * 2 * (2 : ℝ) ^ (26 : ℕ)) * (4 : ℝ) ^ sk.polyDeg * Z ^ deg) :=
        mul_le_mul_of_nonneg_left htail hpref_nn
    _ = (retainedStageWorkConst * max 1 sk.constC * ((16800 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (180 : ℕ) * 4 * 2 * (2 : ℝ) ^ (26 : ℕ))) * Z ^ deg := by ac_rfl
    _ ≤ (retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ)) * Z ^ deg := by
        rw [h67200]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2pow (mul_nonneg (mul_nonneg hR1 hpos1) (pow_nonneg (by norm_num) _)))
          (by positivity)
    _ ≤ C_time * Z ^ deg := mul_le_mul_of_nonneg_right hC_time (by positivity)

private lemma cm_space_oracle_work_le (n M S : ℕ) {ε δ : ℝ}
    (hM : 2 ≤ M) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (sk : SolovayKitaevSpec) (C_work C_hash C_time : ℝ) (D_work deg : ℕ)
    (hCw : 1 ≤ C_work) (hCh : 1 ≤ C_hash)
    (hC_time : C_work * C_hash * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * D_work + 153) ≤ C_time)
    (hdeg : 280 * D_work + 4 * sk.polyDeg + 154 ≤ deg) :
    let ε' : ℝ := min ε (1 / 2)
    let S' : ℕ := max 1 S
    let P' : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε'
    let Z : ℝ := (n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
    C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
        (paperLog ((M : ℝ) / δ)) ^ 2 * P' ^ (70 * D_work + sk.polyDeg + 38) ≤
      C_time * Z ^ deg := by
  intro ε' S' P' Z
  obtain ⟨hZ2, hPLMd, hP_le, _, _⟩ := cm_oracle_Z_bounds n M S hM hε0 hε1 hδ0 hδ1
  obtain ⟨_, _, _, _, _, hinv1, _, _⟩ := cm_eps_half_bounds (by omega : 1 ≤ M) hε0 hε1.le
  have hZ1 : 1 ≤ Z := by linarith
  have hP'_le : P' ≤ 4 * Z ^ 4 := by
    have hP'_2 : P' ≤ 2 * (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε) := by
      have hL : P' = (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ)) * (1 / ε') := by dsimp only [P']; ring
      have hR : 2 * (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ) / ε) = (((n : ℝ) + 1) * (M : ℝ) * (S' : ℝ)) * (2 / ε) := by ring
      rw [hL, hR]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
    linarith only [hP'_2, hP_le]
  have hMd2 : (paperLog ((M : ℝ) / δ)) ^ 2 ≤ 4 * Z ^ 2 := by
    calc _ ≤ (2 * Z) ^ 2 := pow_le_pow_left₀ ((paperLog_ge_one _).trans' zero_le_one) hPLMd 2
      _ = 4 * Z ^ 2 := by ring
  have hP'pow : P' ^ (70 * D_work + sk.polyDeg + 38) ≤
      (4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * D_work + 76) * Z ^ (280 * D_work + 4 * sk.polyDeg + 152) := by
    have hP'nn : 0 ≤ P' := by
      have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
      dsimp only [P']; positivity
    calc P' ^ (70 * D_work + sk.polyDeg + 38)
        ≤ (4 * Z ^ 4) ^ (70 * D_work + sk.polyDeg + 38) := pow_le_pow_left₀ hP'nn hP'_le _
      _ = (4 : ℝ) ^ (70 * D_work + sk.polyDeg + 38) * (Z ^ 4) ^ (70 * D_work + sk.polyDeg + 38) := mul_pow _ _ _
      _ = (4 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ (70 * D_work + 38) * Z ^ (4 * (70 * D_work + sk.polyDeg + 38)) := by
          rw [show 70 * D_work + sk.polyDeg + 38 = sk.polyDeg + (70 * D_work + 38) by omega, pow_add, ← pow_mul]
      _ = (4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * D_work + 76) * Z ^ (280 * D_work + 4 * sk.polyDeg + 152) := by
          have h4pow : (4 : ℝ) ^ (70 * D_work + 38) = (2 : ℝ) ^ (140 * D_work + 76) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]; congr 1; omega
          rw [h4pow]; congr 2; omega
  have h67200 : (16800 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ sk.polyDeg = (67200 : ℝ) ^ sk.polyDeg := by
    rw [← mul_pow]; norm_num
  have h2pow : (2 : ℝ) ^ (75 : ℕ) * 4 * (2 : ℝ) ^ (140 * D_work + 76) = (2 : ℝ) ^ (140 * D_work + 153) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have hZpow : Z ^ 2 * Z ^ (280 * D_work + 4 * sk.polyDeg + 152) ≤ Z ^ deg := by
    rw [← pow_add]; exact pow_le_pow_right₀ hZ1 (by omega)
  have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
  have hpref_nn : 0 ≤ C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpos1) (pow_nonneg (by norm_num) _)) (by positivity)
  have hP'nn : 0 ≤ P' := by
    have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
    dsimp only [P']; positivity
  have htail := mul_le_mul hMd2 hP'pow (pow_nonneg hP'nn _) (by positivity)
  calc C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 2 * P' ^ (70 * D_work + sk.polyDeg + 38)
      = (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ)) *
          ((paperLog ((M : ℝ) / δ)) ^ 2 * P' ^ (70 * D_work + sk.polyDeg + 38)) := by ac_rfl
    _ ≤ (C_work * C_hash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ)) *
          ((4 * Z ^ 2) * ((4 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * D_work + 76) *
            Z ^ (280 * D_work + 4 * sk.polyDeg + 152))) :=
        mul_le_mul_of_nonneg_left htail hpref_nn
    _ = (C_work * C_hash * max 1 sk.constC * ((16800 : ℝ) ^ sk.polyDeg * (4 : ℝ) ^ sk.polyDeg) *
          ((2 : ℝ) ^ (75 : ℕ) * 4 * (2 : ℝ) ^ (140 * D_work + 76))) *
          (Z ^ 2 * Z ^ (280 * D_work + 4 * sk.polyDeg + 152)) := by ac_rfl
    _ ≤ (C_work * C_hash * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * D_work + 153)) * Z ^ deg := by
        rw [h67200, h2pow]
        exact mul_le_mul_of_nonneg_left hZpow (by positivity)
    _ ≤ C_time * Z ^ deg := mul_le_mul_of_nonneg_right hC_time (by positivity)

private lemma cm_retained_oracle_witness_of_bounds (sk : SolovayKitaevSpec)
    (C_const C_time : ℝ) (deg : ℕ)
    (hC_const : generalTomoOracleConst ≤ C_const)
    (hC_time : retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ) ≤ C_time)
    (hdeg : 4 * sk.polyDeg + 58 ≤ deg) :
    ∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (B : ℝ) ≤ C_const * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            C_const * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            C_time * ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ deg) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε) := by
  intro n M a S hM hS O hO U hBE ε δ hε0 hε1 hδ0 hδ1
  have hC_pos : 0 < C_const := lt_of_lt_of_le generalTomoOracleConst_pos hC_const
  have hC_ge_r : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) ≤ C_const :=
    (le_max_left _ _).trans hC_const
  have hC_ge_b : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤ C_const :=
    (by norm_num : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) ≤
      (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ)).trans hC_ge_r
  have hC_time1 : 1 ≤ C_time := by
    have h1 : (1 : ℝ) ≤ retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le retainedStageWorkConst_ge_one (le_max_left _ _))
          (one_le_pow₀ (by norm_num)))
        (by norm_num)
    exact h1.trans hC_time
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨prot, hcopies, hwork, _, hacc⟩ := costed_oracle_witness_zero_case M O hε0 hδ0
    refine ⟨0, prot, ?_, ?_, ?_, hacc⟩
    · rw [Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
    · intro τ; rw [hcopies τ, Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity
    · intro τ; rw [hwork τ]
      set Z : ℝ := ((0 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
      have hZ2 : 2 ≤ Z := (cm_oracle_Z_bounds 0 M S hM hε0 hε1 hδ0 hδ1).1
      have hMZ : (M : ℝ) ≤ Z := by
        have := (paperLog_ge_one (1 / δ)).trans' zero_le_one
        dsimp only [Z]; simp only [Nat.cast_zero, zero_add]
        linarith [Nat.cast_nonneg (α := ℝ) S, show (0 : ℝ) ≤ ε⁻¹ by positivity]
      have hZdeg : Z ≤ Z ^ deg := le_self_pow₀ (by linarith) (by omega)
      exact (hMZ.trans hZdeg).trans (le_mul_of_one_le_left (by positivity) hC_time1)
  · let S' : ℕ := max 1 S
    have haS' : a ≤ S' := le_trans hS (le_max_right 1 S)
    have hS'1 : 1 ≤ S' := le_max_left 1 S
    obtain ⟨B_r, _, _, P_r, hB_r, _, _, hC_r, hW_r, _, hfail_r⟩ :=
      compiled_retained_amplified_full hn (by omega : 1 ≤ M) haS' hS'1 hε0 hε1.le hδ0 (by linarith)
        O hO U (fun i => (hBE i).1) (fun i => cm_zeroBlock_eq_of_isBlockEncoding (hBE i)) sk
    refine ⟨B_r, P_r, ?_, ?_, ?_, ?_⟩
    · refine hB_r.trans ?_
      have hrew : (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 =
          (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4) := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      rw [hrew]
      have htail : 0 ≤ ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 := by
        have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
      exact (mul_le_mul_of_nonneg_right hC_ge_b htail).trans_eq (by ring)
    · intro τ
      refine (hC_r τ).trans ?_
      have hrew : (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2 =
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      rw [hrew]
      have htail : 0 ≤ ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) := by
        have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
        have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity
      exact (mul_le_mul_of_nonneg_right hC_ge_r htail).trans_eq (by ring)
    · intro τ
      exact (hW_r τ).trans (cm_retained_oracle_work_le n M S hM hε0 hε1 hδ0 hδ1 sk C_time deg hC_time hdeg)
    · intro ρ
      exact probEvent_compl_of_fail_le _ _ _ (hfail_r ρ)

end CompiledOracleWitnessHelpers

section CompiledOracleWitness

/-- Universal sample/batch/live-qubit constant for `thm_general_tomo_compiled_full_witness`. -/
def generalTomoFullConst : ℝ := generalTomoOracleConst

lemma generalTomoFullConst_pos : 0 < generalTomoFullConst := generalTomoOracleConst_pos

/-- Universal polynomial work degree for `thm_general_tomo_compiled_full_witness`. -/
def generalTomoFullPolyDeg (sk : SolovayKitaevSpec) : ℕ :=
  280 * spaceStageWorkDeg + 4 * sk.polyDeg + 160

/-- Universal polynomial work constant for `thm_general_tomo_compiled_full_witness`. -/
def generalTomoFullTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) *
    max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (140 * spaceStageWorkDeg + 220)

lemma generalTomoFullTimeConst_pos (sk : SolovayKitaevSpec) : 0 < generalTomoFullTimeConst sk := by
  unfold generalTomoFullTimeConst
  have h1 : 0 < max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one retainedStageWorkConst_ge_one) (le_max_left _ _)
  have h2 : (0 : ℝ) < max 1 sk.constC := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- **Exact Acyclic Witness for `WUP.ADAPTGradients.GeneralTomoCompiledFullOracle sk`:**
    Provides BOTH `.1` (`estimateRetainedCompiledFull`, unseeded `CostedBatchProtocol`) and
    `.2` (`estimateFreshCompiledFull`, space-optimal CountSketch `CostedBatchProtocol`),
    covering all `n ≥ 0`, `M ≥ 2`, `a ≤ S`, `0 < ε < 1`, `0 < δ < 1 / 2` with ZERO undischarged
    TV hypotheses and ZERO import of `WUP.ADAPTGradients.*`! -/
theorem thm_general_tomo_compiled_full_witness (sk : SolovayKitaevSpec) :
    -- (1) Compiled Retained-Batch Branch (`estimateRetainedCompiledFull`)
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (B : ℝ) ≤ generalTomoFullConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            generalTomoFullConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            generalTomoFullTimeConst sk *
              ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoFullPolyDeg sk) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) ∧
    -- (2) Compiled Space-Optimal Fresh Branch (`estimateFreshCompiledFull`)
    (∀ (n M a S : ℕ) (_hM : 2 ≤ M) (_hS : a ≤ S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ)
      (_hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
      (U : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
      (_hBE : ∀ i, IsBlockEncoding (U i) (O i).mat 1 0)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (B : ℝ) ≤ generalTomoFullConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptCopies τ : ℝ) ≤
            generalTomoFullConst * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptPeakQubits τ : ℝ) ≤
            generalTomoFullConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) ∧
        (∀ τ : prot.Transcript,
          (prot.transcriptWork τ : ℝ) ≤
            generalTomoFullTimeConst sk *
              ((n : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ generalTomoFullPolyDeg sk) ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |prot.transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) := by
  have hRetTime : retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ) ≤
      generalTomoFullTimeConst sk := by
    unfold generalTomoFullTimeConst
    have h1 : retainedStageWorkConst ≤ max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) :=
      le_max_left _ _
    have h2 : (2 : ℝ) ^ (210 : ℕ) ≤ (2 : ℝ) ^ (140 * spaceStageWorkDeg + 220) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
    have hposR : 0 ≤ retainedStageWorkConst := le_trans zero_le_one retainedStageWorkConst_ge_one
    have hmid : retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg ≤
        max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpos1) (pow_nonneg (by norm_num) _)
    exact mul_le_mul hmid h2 (by positivity) (by positivity)
  have hSpaceTime : spaceStageWorkConst * hashedCHash * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg *
      (2 : ℝ) ^ (140 * spaceStageWorkDeg + 153) ≤ generalTomoFullTimeConst sk := by
    unfold generalTomoFullTimeConst
    have h1 : spaceStageWorkConst * hashedCHash ≤ max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) :=
      le_max_right _ _
    have h2 : (2 : ℝ) ^ (140 * spaceStageWorkDeg + 153) ≤ (2 : ℝ) ^ (140 * spaceStageWorkDeg + 220) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpos1 : 0 ≤ max 1 sk.constC := le_trans zero_le_one (le_max_left _ _)
    have hposS : 0 ≤ spaceStageWorkConst * hashedCHash :=
      mul_nonneg (le_trans zero_le_one spaceStageWorkConst_ge_one) (le_trans zero_le_one hashedCHash_ge1)
    have hmid : spaceStageWorkConst * hashedCHash * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg ≤
        max retainedStageWorkConst (spaceStageWorkConst * hashedCHash) * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpos1) (pow_nonneg (by norm_num) _)
    exact mul_le_mul hmid h2 (by positivity) (by positivity)
  have hTimeGe1 : 1 ≤ generalTomoFullTimeConst sk := by
    have h1 : (1 : ℝ) ≤ retainedStageWorkConst * max 1 sk.constC * (67200 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (210 : ℕ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le retainedStageWorkConst_ge_one (le_max_left _ _))
          (one_le_pow₀ (by norm_num)))
        (by norm_num)
    exact h1.trans hRetTime
  refine ⟨cm_retained_oracle_witness_of_bounds sk generalTomoFullConst (generalTomoFullTimeConst sk)
    (generalTomoFullPolyDeg sk) le_rfl hRetTime (by unfold generalTomoFullPolyDeg; omega), ?_⟩
  intro n M a S hM hS O hO U hBE ε δ hε0 hε1 hδ0 hδ1
  have hC_pos : 0 < generalTomoFullConst := generalTomoFullConst_pos
  have hC_ge_copies : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash ≤
      generalTomoFullConst :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_ge_batch : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤ generalTomoFullConst := by
    have hnum : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) ≤
        (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) := by norm_num
    exact (hnum.trans (le_mul_of_one_le_right (by norm_num) hashedCHash_ge1)).trans hC_ge_copies
  have hC_ge_qubits : (2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar ≤ generalTomoFullConst :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨prot, hcopies, hwork, hqubits, hacc⟩ := costed_oracle_witness_zero_case M O hε0 hδ0
    refine ⟨0, prot, ?_, ?_, ?_, ?_, hacc⟩
    · rw [Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
    · intro τ; rw [hcopies τ, Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
      have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity
    · intro τ; rw [hqubits τ, Nat.cast_zero]
      have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
    · intro τ; rw [hwork τ]
      set Z : ℝ := ((0 : ℕ) : ℝ) + (M : ℝ) + (S : ℝ) + ε⁻¹ + paperLog (1 / δ)
      have hZ2 : 2 ≤ Z := (cm_oracle_Z_bounds 0 M S hM hε0 hε1 hδ0 hδ1).1
      have hMZ : (M : ℝ) ≤ Z := by
        have := (paperLog_ge_one (1 / δ)).trans' zero_le_one
        dsimp only [Z]; simp only [Nat.cast_zero, zero_add]
        linarith [Nat.cast_nonneg (α := ℝ) S, show (0 : ℝ) ≤ ε⁻¹ by positivity]
      have hZdeg : Z ≤ Z ^ generalTomoFullPolyDeg sk :=
        le_self_pow₀ (by linarith) (by unfold generalTomoFullPolyDeg; omega)
      exact (hMZ.trans hZdeg).trans (le_mul_of_one_le_left (by positivity) hTimeGe1)
  · let S' : ℕ := max 1 S
    have haS' : a ≤ S' := le_trans hS (le_max_right 1 S)
    have hS'1 : 1 ≤ S' := le_max_left 1 S
    obtain ⟨_, _, ⟨B_s, _, _, P_s, hBs, _, hCs, hQs, hWs, hfail_s⟩⟩ :=
      thm_main_general_compiled_full hn (by omega : 1 ≤ M) haS' hS'1 hε0 hε1.le hδ0 (by linarith)
        O hO U (fun i => (hBE i).1) (fun i => cm_zeroBlock_eq_of_isBlockEncoding (hBE i)) sk
    refine ⟨B_s, P_s, ?_, ?_, ?_, ?_, ?_⟩
    · -- Batch size
      refine hBs.trans ?_
      have hrew : (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 =
          (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      rw [hrew]
      have htail : 0 ≤ ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
        have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one; positivity
      exact (mul_le_mul_of_nonneg_right hC_ge_batch htail).trans_eq (by ring)
    · -- Copies
      intro τ
      refine (hCs τ).trans ?_
      have hrew : (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 =
          ((4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash) *
            (ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ)) := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      rw [hrew]
      have htail : 0 ≤ ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) := by
        have := (paperLog_ge_one (M : ℝ)).trans' zero_le_one
        have := (paperLog_ge_one ((M : ℝ) / δ)).trans' zero_le_one; positivity
      exact (mul_le_mul_of_nonneg_right hC_ge_copies htail).trans_eq (by ring)
    · -- Peak live qubits
      intro τ
      refine (hQs τ).trans ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
      have hPLM1 : 1 ≤ paperLog (M : ℝ) := paperLog_ge_one _
      have h1_le_term : 1 ≤ (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hεinv1)) (one_le_pow₀ hPLM1)
      have hS'_le : (S' : ℝ) ≤ (S : ℝ) + 1 := by
        dsimp only [S']; push_cast; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) S]) (by linarith)
      have hdiv_eq : (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 = (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
      have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
      have hinner : (S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ≤
          2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by
        rw [hdiv_eq]; linarith only [hS'_le, h1_le_term, hS0]
      have hPLCs : 0 ≤ paperLog hashedCStar := (paperLog_ge_one _).trans' zero_le_one
      have h44 : (2 : ℝ) ^ (43 : ℕ) * 2 = (2 : ℝ) ^ (44 : ℕ) := by norm_num
      have htail : 0 ≤ (S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2 := by positivity
      calc (2 : ℝ) ^ (43 : ℕ) * paperLog hashedCStar * ((S' : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)
          ≤ (2 : ℝ) ^ (43 : ℕ) * paperLog hashedCStar *
              (2 * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = ((2 : ℝ) ^ (43 : ℕ) * 2 * paperLog hashedCStar) *
              ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by ac_rfl
        _ = ((2 : ℝ) ^ (44 : ℕ) * paperLog hashedCStar) *
              ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) := by rw [h44]
        _ ≤ generalTomoFullConst * ((S : ℝ) + (n : ℝ) * ε⁻¹ ^ 2 * (paperLog (M : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hC_ge_qubits htail
    · -- Work
      intro τ
      exact (hWs τ).trans (cm_space_oracle_work_le n M S hM hε0 hε1 hδ0 hδ1 sk
        spaceStageWorkConst hashedCHash (generalTomoFullTimeConst sk) spaceStageWorkDeg
        (generalTomoFullPolyDeg sk) spaceStageWorkConst_ge_one hashedCHash_ge1 hSpaceTime
        (by unfold generalTomoFullPolyDeg; omega))
    · -- Unconditional accuracy `≥ 1 - δ` for ALL `ρ`
      intro ρ
      exact probEvent_compl_of_fail_le _ _ _ (hfail_s ρ)

end CompiledOracleWitness

end WUP.GeneralTomography
end
