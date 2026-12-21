import WUP.Foundations.CompiledProtocol
import WUP.PauliTomography

/-!
# Pauli Shadow Tomography — Full Executed Compiled Runtime (`WUP.PauliTomography.CompiledRuntime`)

Section 5B.6 (`app_pauli_gates.tex:1–78`):
upgrades Main Theorem 1 — Compiled (`WUP.PauliTomography.CompiledMain`) from external `workOps`
accounting to a genuine `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2` executing EVERY quantum
and classical step of `compiledPauliRunProto` and its median-of-`b` wrapper:
- `compiledTrajPulseGateCount` & `compiledTrajPulseGateCount_le`: exact trajectory sum of
  actual compiled Clifford+T word lengths `(compiledSlotWord ...).length` across all `L` slots.
- `compiledPauliRunCosted` & `compiledPauliMainCosted`: exact `CostedBatchProtocol` mirrors
  whose `.toProtocol` erasure equals `compiledPauliRunProto` and its median-of-`b` wrapper
  (`compiledPauliMainCosted_toProtocol`), charging ACTUAL executed Clifford+T word lengths,
  Solovay-Kitaev synthesis bit-ops, `p_bits`-rounded coin/quadrature/CountSketch/voting/median
  classical bit-ops, `0` oracle calls, and ACTUAL live register widths (`4 k + n ≤ 2 n` or `n + n = 2 n`).
- `thm_main_pauli_compiled_full_runtime`: unconditional full executed runtime Main Theorem 1
  under `SolovayKitaevSpec` only, proving simultaneous worst-case copy, peak live-qubit (`≤ 2 n`),
  zero-oracle (`= 0`), polynomial total work (`≤ timeConst * (n + M + ε⁻¹ + log(1/δ))^polyDeg`),
  and uniform Born-rule accuracy (`≥ 1 - δ` on every `ρ : MState (QubitVec n)`).
- `PauliTomoCompiledFullSpec` & `pauliTomoCompiledFullWitness`: concrete upgraded witness
  exposing `compiledPauliMainCosted` directly for downstream callers (`WUP.ADAPTGradients`).
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: Combinator Erasure, Leaf Costed Steps & Prefix Extension Helpers -/

section RuntimeHelpers

private lemma rt_batchBind_eq_protoBind {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B),
      batchBind P f = protoBind P f
  | .halt _, _ => rfl
  | .step k hk m hm Λ next, f => by
      change AdaptiveBatchProtocol.step k hk m hm Λ (fun y => batchBind (next y) f) =
        AdaptiveBatchProtocol.step k hk m hm Λ (fun y => protoBind (next y) f)
      congr 1; funext y; exact rt_batchBind_eq_protoBind (next y) f

private lemma rt_batchMap_eq_protoMap {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B) :
    batchMap g P = protoMap g P :=
  rt_batchBind_eq_protoBind P (fun a => .halt (g a))

private lemma rt_batchSeq_eq_protoSeq {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → AdaptiveBatchProtocol d α B),
      batchSeq N Ps = protoSeq N Ps
  | 0, _ => rfl
  | N + 1, Ps => by
      dsimp only [batchSeq, protoSeq]
      rw [rt_batchBind_eq_protoBind, rt_batchSeq_eq_protoSeq N (fun i => Ps i.castSucc)]
      congr 1; funext pref; exact rt_batchMap_eq_protoMap _ _

private lemma rt_batchRepeat_eq_protoRepeat {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : AdaptiveBatchProtocol d α B) :
    batchRepeat N P = protoRepeat N P :=
  rt_batchSeq_eq_protoSeq N (fun _ => P)

private lemma rt_batchDepSeq_eq_protoDepSeq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g : Fin G, AdaptiveBatchProtocol d (α g) B),
      batchDepSeq G Ps = protoDepSeq G Ps
  | 0, _, _ => rfl
  | G + 1, _, Ps => by
      dsimp only [batchDepSeq, protoDepSeq]
      rw [rt_batchBind_eq_protoBind, rt_batchDepSeq_eq_protoDepSeq G (fun g => Ps g.castSucc)]
      congr 1; funext pref; exact rt_batchMap_eq_protoMap _ _

private lemma rt_toProtocol_costedBind {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B) :
    (CostedBatchProtocol.costedBind P f).toProtocol =
      protoBind P.toProtocol (fun a => (f a).toProtocol) := by
  rw [CostedBatchProtocol.toProtocol_costedBind, rt_batchBind_eq_protoBind]

private lemma rt_toProtocol_costedMap {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedMap g extraBitOps liveQubits P).toProtocol =
      protoMap g P.toProtocol := by
  rw [CostedBatchProtocol.toProtocol_costedMap, rt_batchMap_eq_protoMap]

private lemma rt_toProtocol_costedSeq {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedSeq N Ps).toProtocol =
      protoSeq N (fun i => (Ps i).toProtocol) := by
  rw [CostedBatchProtocol.toProtocol_costedSeq, rt_batchSeq_eq_protoSeq]

private lemma rt_toProtocol_costedRepeat {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedRepeat N P).toProtocol =
      protoRepeat N P.toProtocol := by
  rw [CostedBatchProtocol.toProtocol_costedRepeat, rt_batchRepeat_eq_protoRepeat]

private lemma rt_toProtocol_costedDepSeq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (G : ℕ) {α : Fin G → Type} (Ps : ∀ g : Fin G, CostedBatchProtocol d (α g) B) :
    (CostedBatchProtocol.costedDepSeq G Ps).toProtocol =
      protoDepSeq G (fun g => (Ps g).toProtocol) := by
  rw [CostedBatchProtocol.toProtocol_costedDepSeq, rt_batchDepSeq_eq_protoDepSeq]

/-- Costed adaptive dependent-path combinator matching `WUP.PauliTomography.depPathBatchProto`. -/
private def rtCostedDepPath {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B) :
    (K : ℕ) → CostedBatchProtocol d (DepPrefix α K) B
  | 0 => .halt () 0 0
  | K + 1 =>
      CostedBatchProtocol.costedBind (rtCostedDepPath α stepProto K) fun pref =>
        CostedBatchProtocol.costedMap (fun out => (pref, out)) 0 0 (stepProto K pref)

private lemma rtCostedDepPath_toProtocol {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B) :
    ∀ K : ℕ, (rtCostedDepPath α stepProto K).toProtocol =
      depPathBatchProto α (fun k pref => (stepProto k pref).toProtocol) K
  | 0 => rfl
  | K + 1 => by
      dsimp only [rtCostedDepPath, depPathBatchProto]
      rw [rt_toProtocol_costedBind, rtCostedDepPath_toProtocol α stepProto K]
      congr 1; funext pref; exact rt_toProtocol_costedMap _ 0 0 (stepProto K pref)

private lemma rtCostedDepPath_work_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (W : ℕ → ℕ)
    (hW : ∀ k pref τ, (stepProto k pref).transcriptWork τ ≤ W k) :
    ∀ K τ, (rtCostedDepPath α stepProto K).transcriptWork τ ≤ ∑ k ∈ Finset.range K, W k
  | 0, ⟨⟩ => le_rfl
  | K + 1, τ => by
      dsimp only [rtCostedDepPath] at τ ⊢
      rw [Finset.sum_range_succ]
      exact CostedBatchProtocol.costedBind_transcriptWork_le _ _
        (rtCostedDepPath_work_le α stepProto W hW K)
        (fun pref τ' => (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _ (hW K pref) τ').trans (by omega)) τ

private lemma rtCostedDepPath_peakQubits_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (Q : ℕ)
    (hQ : ∀ k pref τ, (stepProto k pref).transcriptPeakQubits τ ≤ Q) :
    ∀ K τ, (rtCostedDepPath α stepProto K).transcriptPeakQubits τ ≤ Q
  | 0, ⟨⟩ => Nat.zero_le _
  | K + 1, τ => by
      dsimp only [rtCostedDepPath] at τ ⊢
      have h := CostedBatchProtocol.costedBind_transcriptPeakQubits_le _ _
        (rtCostedDepPath_peakQubits_le α stepProto Q hQ K)
        (fun pref τ' => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ K pref) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

private lemma rtCostedDepPath_oracleCalls_eq_zero {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (hO : ∀ k pref τ, (stepProto k pref).transcriptOracleCalls τ = 0) :
    ∀ K τ, (rtCostedDepPath α stepProto K).transcriptOracleCalls τ = 0
  | 0, ⟨⟩ => rfl
  | K + 1, τ => by
      dsimp only [rtCostedDepPath] at τ ⊢
      have h := CostedBatchProtocol.costedBind_transcriptOracleCalls_le (C₁ := 0) (C₂ := 0) _ _
        (fun τ₁ => (rtCostedDepPath_oracleCalls_eq_zero α stepProto hO K τ₁).le)
        (fun pref τ₂ => CostedBatchProtocol.costedMap_transcriptOracleCalls_le (C := 0) _ 0 0 _
          (fun τ' => (hO K pref τ').le) τ₂) τ
      exact Nat.eq_zero_of_le_zero h

/-- Costed zero-copy classical random draw erasing definitionally to `protoConstRand`. -/
private def rtCostedConstRand {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps : ℕ) :
    CostedBatchProtocol d (Fin m) B :=
  .step 0 (Nat.zero_le B) m hm (constPOVM dist) 0 0 bitOps 0 (fun y => .halt y 0 0)

private lemma rtCostedConstRand_toProtocol {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps : ℕ) :
    (rtCostedConstRand (d := d) (B := B) hm dist bitOps).toProtocol = protoConstRand hm dist := rfl

private lemma rtCostedConstRand_work {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps : ℕ)
    (τ : (rtCostedConstRand (d := d) (B := B) hm dist bitOps).Transcript) :
    CostedBatchProtocol.transcriptWork τ = bitOps := by
  rcases τ with ⟨_, ⟨⟩⟩
  change (0 + 0) + (0 + 0) + (bitOps + 0) = bitOps
  omega

private lemma rtCostedConstRand_peakQubits {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps : ℕ)
    (τ : (rtCostedConstRand (d := d) (B := B) hm dist bitOps).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

private lemma rtCostedConstRand_oracleCalls {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps : ℕ)
    (τ : (rtCostedConstRand (d := d) (B := B) hm dist bitOps).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

/-- Costed single-copy measurement erasing definitionally to `singleCopyStep`. -/
private def rtCostedSingleCopyStep {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (gateOps bitOps liveQubits : ℕ) :
    CostedBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 1 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin1Equiv d) Λ))
    gateOps 0 bitOps liveQubits (fun y => .halt (eOut y) 0 liveQubits)

private lemma rtCostedSingleCopyStep_toProtocol {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (gateOps bitOps liveQubits : ℕ) :
    (rtCostedSingleCopyStep Λ gateOps bitOps liveQubits).toProtocol = singleCopyStep Λ := rfl

private lemma rtCostedSingleCopyStep_work {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedSingleCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptWork τ = gateOps + bitOps := by
  rcases τ with ⟨_, ⟨⟩⟩
  change (gateOps + 0) + (0 + 0) + (bitOps + 0) = gateOps + bitOps
  omega

private lemma rtCostedSingleCopyStep_peakQubits {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedSingleCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = liveQubits := by
  rcases τ with ⟨_, ⟨⟩⟩; exact max_self liveQubits

private lemma rtCostedSingleCopyStep_oracleCalls {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out d) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedSingleCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

/-- Costed two-copy measurement erasing definitionally to `twoCopyStep`. -/
private def rtCostedTwoCopyStep {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (gateOps bitOps liveQubits : ℕ) :
    CostedBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 2 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin2Equiv d) Λ))
    gateOps 0 bitOps liveQubits (fun y => .halt (eOut y) 0 liveQubits)

private lemma rtCostedTwoCopyStep_toProtocol {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (gateOps bitOps liveQubits : ℕ) :
    (rtCostedTwoCopyStep Λ gateOps bitOps liveQubits).toProtocol = twoCopyStep Λ := rfl

private lemma rtCostedTwoCopyStep_work {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedTwoCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptWork τ = gateOps + bitOps := by
  rcases τ with ⟨_, ⟨⟩⟩
  change (gateOps + 0) + (0 + 0) + (bitOps + 0) = gateOps + bitOps
  omega

private lemma rtCostedTwoCopyStep_peakQubits {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedTwoCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = liveQubits := by
  rcases τ with ⟨_, ⟨⟩⟩; exact max_self liveQubits

private lemma rtCostedTwoCopyStep_oracleCalls {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [Nonempty Out] (Λ : POVM Out (d × d)) (gateOps bitOps liveQubits : ℕ)
    (τ : (rtCostedTwoCopyStep Λ gateOps bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

/-- Exact Clifford direct single-copy Pauli measurement step (`4 n` Clifford gates, `n` live qubits). -/
private def rtPauliDirectStepCosted {n : ℕ} (P : PauliString n) :
    CostedBatchProtocol (QubitVec n) Qubit 2 :=
  rtCostedSingleCopyStep (pauliPOVM P) (4 * n) (4 * n + 1) n

private lemma rtPauliDirectStepCosted_work {n : ℕ} (P : PauliString n)
    (τ : (rtPauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptWork τ = 4 * n + (4 * n + 1) :=
  rtCostedSingleCopyStep_work (pauliPOVM P) (4 * n) (4 * n + 1) n τ

private lemma rtPauliDirectStepCosted_peakQubits {n : ℕ} (P : PauliString n)
    (τ : (rtPauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = n :=
  rtCostedSingleCopyStep_peakQubits (pauliPOVM P) (4 * n) (4 * n + 1) n τ

private lemma rtPauliDirectStepCosted_oracleCalls {n : ℕ} (P : PauliString n)
    (τ : (rtPauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  rtCostedSingleCopyStep_oracleCalls (pauliPOVM P) (4 * n) (4 * n + 1) n τ

/-- Exact Clifford two-copy Bell measurement step (`4 n` CNOT+H gates, `2 n` live qubits). -/
private def rtBellPilotStepCosted (n : ℕ) :
    CostedBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  rtCostedTwoCopyStep (bellPOVM n) (4 * n) (4 * n + 1) (n + n)

private lemma rtBellPilotStepCosted_work (n : ℕ)
    (τ : (rtBellPilotStepCosted n).Transcript) :
    CostedBatchProtocol.transcriptWork τ = 4 * n + (4 * n + 1) :=
  rtCostedTwoCopyStep_work (bellPOVM n) (4 * n) (4 * n + 1) (n + n) τ

private lemma rtBellPilotStepCosted_peakQubits (n : ℕ)
    (τ : (rtBellPilotStepCosted n).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = n + n :=
  rtCostedTwoCopyStep_peakQubits (bellPOVM n) (4 * n) (4 * n + 1) (n + n) τ

private lemma rtBellPilotStepCosted_oracleCalls (n : ℕ)
    (τ : (rtBellPilotStepCosted n).Transcript) :
    CostedBatchProtocol.transcriptOracleCalls τ = 0 :=
  rtCostedTwoCopyStep_oracleCalls (bellPOVM n) (4 * n) (4 * n + 1) (n + n) τ

private lemma rtCostedRepeat_props {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {N : ℕ} {P : CostedBatchProtocol d α B} (τ : (CostedBatchProtocol.costedRepeat N P).Transcript)
    {W Q : ℕ}
    (hP : ∀ τ' : P.Transcript,
      P.transcriptWork τ' ≤ W ∧ P.transcriptPeakQubits τ' ≤ Q ∧ P.transcriptOracleCalls τ' = 0) :
    CostedBatchProtocol.transcriptWork τ ≤ N * W ∧
    CostedBatchProtocol.transcriptPeakQubits τ ≤ Q ∧
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have hw := CostedBatchProtocol.costedRepeat_transcriptWork_le N P (fun t => (hP t).1) τ
  have hq := CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le N P (fun t => (hP t).2.1) τ
  have ho := CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le N P (fun t => (hP t).2.2.le) τ
  simp only [mul_zero] at ho
  exact ⟨hw, hq, Nat.eq_zero_of_le_zero ho⟩

private lemma rtCosted_props_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂)
    {W Q : ℕ} {Pred : Out → Prop}
    (h₂ : ∀ τ : P₂.Transcript,
      P₂.transcriptWork τ ≤ W ∧
      P₂.transcriptPeakQubits τ ≤ Q ∧
      P₂.transcriptOracleCalls τ = 0 ∧
      Pred (P₂.transcriptOut τ))
    (τ : P₁.Transcript) :
    P₁.transcriptWork τ ≤ W ∧
    P₁.transcriptPeakQubits τ ≤ Q ∧
    P₁.transcriptOracleCalls τ = 0 ∧
    Pred (P₁.transcriptOut τ) := by
  subst h; exact h₂ τ

private lemma rtCostedMap_transcriptOut {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (extraBitOps liveQubits : ℕ) (P : CostedBatchProtocol d α B)
    (τ : (CostedBatchProtocol.costedMap g extraBitOps liveQubits P).Transcript) :
    CostedBatchProtocol.transcriptOut τ =
      g (CostedBatchProtocol.transcriptOut
        (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => .halt (g a) extraBitOps liveQubits) τ).1) :=
  CostedBatchProtocol.costedBind_transcriptOut P (fun a => .halt (g a) extraBitOps liveQubits) τ

private lemma rtCostedBind_transcript_decomp {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    ∃ (τ₁ : P.Transcript) (τ₂ : (f (P.transcriptOut τ₁)).Transcript),
      CostedBatchProtocol.transcriptWork τ = P.transcriptWork τ₁ + (f (P.transcriptOut τ₁)).transcriptWork τ₂ ∧
      CostedBatchProtocol.transcriptPeakQubits τ = max (P.transcriptPeakQubits τ₁) ((f (P.transcriptOut τ₁)).transcriptPeakQubits τ₂) ∧
      CostedBatchProtocol.transcriptOracleCalls τ = P.transcriptOracleCalls τ₁ + (f (P.transcriptOut τ₁)).transcriptOracleCalls τ₂ ∧
      CostedBatchProtocol.transcriptOut τ = (f (P.transcriptOut τ₁)).transcriptOut τ₂ :=
  ⟨(CostedBatchProtocol.costedBindTranscriptEquiv P f τ).1,
   (CostedBatchProtocol.costedBindTranscriptEquiv P f τ).2,
   CostedBatchProtocol.costedBind_transcriptWork P f τ,
   CostedBatchProtocol.costedBind_transcriptPeakQubits P f τ,
   CostedBatchProtocol.costedBind_transcriptOracleCalls P f τ,
   CostedBatchProtocol.costedBind_transcriptOut P f τ⟩

private lemma rtCostedBindMap_transcript_decomp {d α β γ : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (Q : α → CostedBatchProtocol d β B)
    (g : α → β → γ) (extraBitOps liveQubits : ℕ)
    (τ : (CostedBatchProtocol.costedBind P fun a =>
      CostedBatchProtocol.costedMap (g a) extraBitOps liveQubits (Q a)).Transcript) :
    ∃ (τ₁ : P.Transcript) (τ₂ : (Q (P.transcriptOut τ₁)).Transcript),
      CostedBatchProtocol.transcriptWork τ =
        P.transcriptWork τ₁ + (Q (P.transcriptOut τ₁)).transcriptWork τ₂ + extraBitOps ∧
      CostedBatchProtocol.transcriptPeakQubits τ =
        max (P.transcriptPeakQubits τ₁) (max ((Q (P.transcriptOut τ₁)).transcriptPeakQubits τ₂) liveQubits) ∧
      CostedBatchProtocol.transcriptOracleCalls τ =
        P.transcriptOracleCalls τ₁ + (Q (P.transcriptOut τ₁)).transcriptOracleCalls τ₂ ∧
      CostedBatchProtocol.transcriptOut τ =
        g (P.transcriptOut τ₁) ((Q (P.transcriptOut τ₁)).transcriptOut τ₂) := by
  dsimp only [CostedBatchProtocol.costedMap] at τ ⊢
  obtain ⟨τ₁, τ₂m, hw, hq, ho, hout⟩ := rtCostedBind_transcript_decomp P
    (fun a => CostedBatchProtocol.costedBind (Q a) (fun b => .halt (g a b) extraBitOps liveQubits)) τ
  obtain ⟨τ₂, τh, hw2, hq2, ho2, hout2⟩ := rtCostedBind_transcript_decomp (Q (P.transcriptOut τ₁))
    (fun b => .halt (g (P.transcriptOut τ₁) b) extraBitOps liveQubits) τ₂m
  have hwh : CostedBatchProtocol.transcriptWork τh = extraBitOps :=
    CostedBatchProtocol.transcriptWork_halt _ _ _ τh
  have hqh : CostedBatchProtocol.transcriptPeakQubits τh = liveQubits := rfl
  have hoh : CostedBatchProtocol.transcriptOracleCalls τh = 0 := rfl
  refine ⟨τ₁, τ₂, by omega, ?_, by omega, ?_⟩
  · rw [hq, hq2, hqh]
  · rw [hout, hout2]; rfl

private lemma rtCostedBind4_transcript_decomp {d α β γ δ ε : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P0 : CostedBatchProtocol d α B)
    (P1 : α → CostedBatchProtocol d β B)
    (P2 : α → β → CostedBatchProtocol d γ B)
    (P3 : α → β → γ → CostedBatchProtocol d δ B)
    (g : α → β → γ → δ → ε) (extraBitOps liveQubits : ℕ)
    (τ : (CostedBatchProtocol.costedBind P0 fun a =>
      CostedBatchProtocol.costedBind (P1 a) fun b =>
      CostedBatchProtocol.costedBind (P2 a b) fun c =>
      CostedBatchProtocol.costedMap (g a b c) extraBitOps liveQubits (P3 a b c)).Transcript) :
    ∃ (τ₀ : P0.Transcript)
      (τ₁ : (P1 (P0.transcriptOut τ₀)).Transcript)
      (τ₂ : (P2 (P0.transcriptOut τ₀) ((P1 _).transcriptOut τ₁)).Transcript)
      (τ₃ : (P3 (P0.transcriptOut τ₀) ((P1 _).transcriptOut τ₁) ((P2 _ _).transcriptOut τ₂)).Transcript),
      CostedBatchProtocol.transcriptWork τ =
        P0.transcriptWork τ₀ + (P1 _).transcriptWork τ₁ +
        (P2 _ _).transcriptWork τ₂ + (P3 _ _ _).transcriptWork τ₃ + extraBitOps ∧
      CostedBatchProtocol.transcriptPeakQubits τ =
        max (P0.transcriptPeakQubits τ₀) (max ((P1 _).transcriptPeakQubits τ₁)
          (max ((P2 _ _).transcriptPeakQubits τ₂) (max ((P3 _ _ _).transcriptPeakQubits τ₃) liveQubits))) ∧
      CostedBatchProtocol.transcriptOracleCalls τ =
        P0.transcriptOracleCalls τ₀ + (P1 _).transcriptOracleCalls τ₁ +
        (P2 _ _).transcriptOracleCalls τ₂ + (P3 _ _ _).transcriptOracleCalls τ₃ ∧
      CostedBatchProtocol.transcriptOut τ =
        g (P0.transcriptOut τ₀) ((P1 _).transcriptOut τ₁) ((P2 _ _).transcriptOut τ₂) ((P3 _ _ _).transcriptOut τ₃) := by
  obtain ⟨τ₀, r0, hw0, hq0, ho0, hout0⟩ := rtCostedBind_transcript_decomp P0 _ τ
  obtain ⟨τ₁, r1, hw1, hq1, ho1, hout1⟩ := rtCostedBind_transcript_decomp (P1 _) _ r0
  obtain ⟨τ₂, τ₃, hw2, hq2, ho2, hout2⟩ := rtCostedBindMap_transcript_decomp (P2 _ _) (P3 _ _) (g _ _) extraBitOps liveQubits r1
  refine ⟨τ₀, τ₁, τ₂, τ₃, by omega, ?_, by omega, by rw [hout0, hout1, hout2]⟩
  rw [hq0, hq1, hq2]

/-- Extend a partial `DepPrefix α k` to length `K ≥ k` using default entries `dflt`. -/
private def rtExtendDepPrefix {α : ℕ → Type} (dflt : ∀ k, α k) {k : ℕ} (pref : DepPrefix α k) :
    (K : ℕ) → k ≤ K → DepPrefix α K
  | 0, hle => (Nat.eq_zero_of_le_zero hle) ▸ pref
  | K + 1, hle =>
      if h : k = K + 1 then h ▸ pref
      else (rtExtendDepPrefix dflt pref K (by omega), dflt K)

private lemma depGet_rtExtendDepPrefix {α : ℕ → Type} (dflt : ∀ k, α k)
    {k : ℕ} (pref : DepPrefix α k) (j : ℕ) (hj : j < k) :
    ∀ (K : ℕ) (hle : k ≤ K),
      depGet j (lt_of_lt_of_le hj hle) (rtExtendDepPrefix dflt pref K hle) = depGet j hj pref
  | 0, hle => absurd (lt_of_lt_of_le hj hle) (Nat.not_lt_zero j)
  | K + 1, hle => by
      by_cases heq : k = K + 1
      · subst heq
        have h1 : rtExtendDepPrefix dflt pref (K + 1) hle = pref := by
          dsimp only [rtExtendDepPrefix]; exact dite_eq_left rfl
        rw [h1]
      · have h1 : rtExtendDepPrefix dflt pref (K + 1) hle =
            (rtExtendDepPrefix dflt pref K (by omega), dflt K) := by
          dsimp only [rtExtendDepPrefix]; exact dite_eq_right heq
        rw [h1, depGet_succ_ne j _ (by omega)]
        exact depGet_rtExtendDepPrefix dflt pref j hj K (by omega)

end RuntimeHelpers

/-! ## Section 2: Trajectory Pulse Gate Count & Solovay-Kitaev Synthesis Budgets -/

section TrajectoryGateCount

/-- Exact sum of actual executed Clifford+T word lengths `(compiledSlotWord ...).length` across all
    `L` CountSketch slots along trajectory `traj : Fin L → SlotOutcome m k`. -/
noncomputable def compiledTrajPulseGateCount (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (L : ℕ) (traj : Fin L → SlotOutcome m k) : ℕ :=
  ∑ t : Fin L, (compiledSlotWord sk hm Q_F c_F P_pos lam hα (traj t).1 (traj t).2.1).length

/-- Deterministic worst-case Clifford+T pulse gate count bound along EVERY `L`-slot trajectory
    of `compiledMultiSlotPOVM`. -/
lemma compiledTrajPulseGateCount_le (sk : SolovayKitaevSpec) {n m k s_F : ℕ} (hm : 1 ≤ m)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (L : ℕ) (traj : Fin L → SlotOutcome m k) :
    let D : ℝ := (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_slot)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((s_F + m : ℕ) : ℝ) / α_slot)))
    compiledTrajPulseGateCount sk hm Q_F c_F P_pos lam hα L traj ≤
      L * (R * (s_F + m) * (8 * (4 * k + n) + sk.gateCount 1 p)) := by
  intro D R p
  unfold compiledTrajPulseGateCount
  calc ∑ t : Fin L, (compiledSlotWord sk hm Q_F c_F P_pos lam hα (traj t).1 (traj t).2.1).length
      ≤ ∑ _t : Fin L, (R * (s_F + m) * (8 * (4 * k + n) + sk.gateCount 1 p)) :=
        Finset.sum_le_sum fun t _ => (compiledSlotWord_spec sk hm Q_F c_F P_pos lam hα (traj t).1 (traj t).2.1).1
    _ = L * (R * (s_F + m) * (8 * (4 * k + n) + sk.gateCount 1 p)) := by
        simp [Finset.sum_const, smul_eq_mul]

/-- Exact classical Solovay-Kitaev synthesis bit-operations per CountSketch slot. -/
private noncomputable def rtSlotSynthBitOps (sk : SolovayKitaevSpec) (s_F m : ℕ)
    (c_F : Fin s_F → ℝ) (lam α_slot : ℝ) : ℕ :=
  let D : ℝ := (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2
  let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_slot)))
  let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((s_F + m : ℕ) : ℝ) / α_slot)))
  R * (s_F + m) * sk.bitOps 1 p

/-- Exact classical Solovay-Kitaev synthesis bit-operations for one Bell-replay branch pulse. -/
private noncomputable def rtBranchSynthBitOps (sk : SolovayKitaevSpec) (m : ℕ)
    (c_F : Fin m → ℝ) (lam : ℝ) (z : QubitVec m) (scale α_pulse : ℝ) : ℕ :=
  let D : ℝ := ∑ i : Fin m, |scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)|
  let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
  let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (m : ℝ) / α_pulse)))
  R * m * sk.bitOps 1 p

/-- Canonical Trotter-step, SK-precision, and SK-budget envelopes (kept opaque to `omega`/`whnf`). -/
private noncomputable def rtRMax (D_max α : ℝ) : ℕ :=
  max 1 (Nat.ceil (D_max + D_max ^ 2 * α⁻¹))

private noncomputable def rtPsk (m_max : ℕ) (D_max α : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (2 * (rtRMax D_max α : ℝ) * ((2 * m_max : ℕ) : ℝ) / α)))

private noncomputable def rtSkBudget (sk : SolovayKitaevSpec) (p_sk : ℕ) : ℕ :=
  Nat.ceil (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg)

private noncomputable def rtSsk (sk : SolovayKitaevSpec) (m_max : ℕ) (D_max α : ℝ) : ℕ :=
  rtSkBudget sk (rtPsk m_max D_max α)

private lemma rtSkBudget_gateCount_le (sk : SolovayKitaevSpec) {p p_sk : ℕ}
    (hp1 : 1 ≤ p) (hple : p ≤ p_sk) :
    sk.gateCount 1 p ≤ rtSkBudget sk p_sk := by
  have h1 : (sk.gateCount 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg := by
    simpa [pow_one] using sk.gateCount_poly 1 p hp1
  have h2 : (p : ℝ) ^ sk.polyDeg ≤ (p_sk : ℝ) ^ sk.polyDeg :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hple) sk.polyDeg
  have h3 : (sk.gateCount 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by have := sk.constC_pos; positivity))
  exact Nat.cast_le.mp (h3.trans (Nat.le_ceil _))

private lemma rtSkBudget_bitOps_le (sk : SolovayKitaevSpec) {p p_sk : ℕ}
    (hp1 : 1 ≤ p) (hple : p ≤ p_sk) :
    sk.bitOps 1 p ≤ rtSkBudget sk p_sk := by
  have h1 : (sk.bitOps 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg := by
    simpa [pow_one] using sk.bitOps_poly 1 p hp1
  have h2 : (p : ℝ) ^ sk.polyDeg ≤ (p_sk : ℝ) ^ sk.polyDeg :=
    pow_le_pow_left₀ (Nat.cast_nonneg p) (Nat.cast_le.mpr hple) sk.polyDeg
  have h3 : (sk.bitOps 1 p : ℝ) ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg * (p_sk : ℝ) ^ sk.polyDeg :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by have := sk.constC_pos; positivity))
  exact Nat.cast_le.mp (h3.trans (Nat.le_ceil _))

private lemma rt_Rp_le {D D_max α : ℝ} {s_tot m_max : ℕ}
    (hD0 : 0 ≤ D) (hDle : D ≤ D_max) (hα : 0 < α) (hs1 : 1 ≤ s_tot) (hsle : s_tot ≤ 2 * m_max) :
    let R := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s_tot : ℝ) / α)))
    R ≤ rtRMax D_max α ∧ 1 ≤ p ∧ p ≤ rtPsk m_max D_max α := by
  intro R p
  have hDmax0 : 0 ≤ D_max := le_trans hD0 hDle
  have hmax_le : max D (D ^ 2 / α) ≤ D_max + D_max ^ 2 * α⁻¹ := by
    refine max_le (by linarith only [hDle, show 0 ≤ D_max ^ 2 * α⁻¹ by positivity]) ?_
    rw [div_eq_mul_inv]
    have hsq : D ^ 2 ≤ D_max ^ 2 := pow_le_pow_left₀ hD0 hDle 2
    have hmul : D ^ 2 * α⁻¹ ≤ D_max ^ 2 * α⁻¹ := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hα.le)
    linarith only [hmul, hDmax0]
  have hRle : R ≤ rtRMax D_max α := max_le_max_left 1 (Nat.ceil_mono hmax_le)
  have harg_pos : 0 < 2 * (R : ℝ) * (s_tot : ℝ) / α := by
    have hR1 : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hs1r : (0 : ℝ) < (s_tot : ℝ) := Nat.cast_pos.mpr hs1
    positivity
  have harg_le : 2 * (R : ℝ) * (s_tot : ℝ) / α ≤ 2 * (rtRMax D_max α : ℝ) * ((2 * m_max : ℕ) : ℝ) / α := by
    refine div_le_div_of_nonneg_right ?_ hα.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hRle) (by norm_num))
      (Nat.cast_le.mpr hsle) (Nat.cast_nonneg _) (by positivity)
  have hlog_le : Real.logb 2 (2 * (R : ℝ) * (s_tot : ℝ) / α) ≤
      Real.logb 2 (2 * (rtRMax D_max α : ℝ) * ((2 * m_max : ℕ) : ℝ) / α) :=
    Real.logb_le_logb_of_le one_lt_two harg_pos harg_le
  exact ⟨hRle, le_max_left 1 _, max_le_max_left 1 (Nat.ceil_mono hlog_le)⟩

private lemma rtSlot_gate_and_synth_le (sk : SolovayKitaevSpec) {n m k s_F L m_max L_max : ℕ}
    (hm : 1 ≤ m) (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot D_max : ℝ} (hα : 0 < α_slot)
    (hL : L ≤ L_max) (hs : s_F + m ≤ 2 * m_max) (hk : 4 * k + n ≤ 2 * n)
    (hD : (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2 ≤ D_max) :
    (∀ traj : Fin L → SlotOutcome m k,
      compiledTrajPulseGateCount sk hm Q_F c_F P_pos lam hα L traj ≤
        L_max * (rtRMax D_max α_slot * (2 * m_max) * (8 * (2 * n) + rtSsk sk m_max D_max α_slot))) ∧
    rtSlotSynthBitOps sk s_F m c_F lam α_slot ≤
      rtRMax D_max α_slot * (2 * m_max) * rtSsk sk m_max D_max α_slot := by
  have hD0 : 0 ≤ (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  obtain ⟨hRle, hp1, hple⟩ := rt_Rp_le hD0 hD hα (show 1 ≤ s_F + m by omega) hs
  have hgc : sk.gateCount 1 _ ≤ rtSsk sk m_max D_max α_slot := rtSkBudget_gateCount_le sk hp1 hple
  have hbo : sk.bitOps 1 _ ≤ rtSsk sk m_max D_max α_slot := rtSkBudget_bitOps_le sk hp1 hple
  refine ⟨fun traj => (compiledTrajPulseGateCount_le sk hm Q_F c_F P_pos lam hα L traj).trans ?_, ?_⟩
  · exact Nat.mul_le_mul hL (Nat.mul_le_mul (Nat.mul_le_mul hRle hs) (Nat.add_le_add (Nat.mul_le_mul_left 8 hk) hgc))
  · exact Nat.mul_le_mul (Nat.mul_le_mul hRle hs) hbo

private lemma rtBranch_gate_and_synth_le (sk : SolovayKitaevSpec) {n m m_max : ℕ}
    (hm : 1 ≤ m) (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    (z : QubitVec m) {scale α_pulse D_max : ℝ} (hα : 0 < α_pulse)
    (hs0 : 0 ≤ scale) (hs1 : scale ≤ 1) (hmle : m ≤ m_max)
    (hD : (∑ i : Fin m, |c_F i|) + |lam| * (m : ℝ) / 2 ≤ D_max) :
    (compiledBranchWord sk hm P_pos c_F lam z scale hα).length ≤
      rtRMax D_max α_pulse * m_max * (8 * n + rtSsk sk m_max D_max α_pulse) ∧
    rtBranchSynthBitOps sk m c_F lam z scale α_pulse ≤
      rtRMax D_max α_pulse * m_max * rtSsk sk m_max D_max α_pulse := by
  have hDbr : ∑ i : Fin m, |scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)| ≤ D_max := by
    calc ∑ i : Fin m, |scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)|
        ≤ ∑ i : Fin m, (|c_F i| + |lam| / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg hs0]
          have h1 : |c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2| ≤ |c_F i| + |lam| / 2 := by
            have hq : |WUP.WeakMeasurement.qubitSign (z i)| = 1 := by
              unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
            have h2 := abs_add_le (c_F i) (lam * WUP.WeakMeasurement.qubitSign (z i) / 2)
            rw [abs_div, abs_mul, hq, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
            exact h2
          exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)).trans (by simpa using h1)
      _ = (∑ i : Fin m, |c_F i|) + |lam| * (m : ℝ) / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ D_max := hD
  have hD0 : 0 ≤ ∑ i : Fin m, |scale * (c_F i + lam * WUP.WeakMeasurement.qubitSign (z i) / 2)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨hRle, hp1, hple⟩ := rt_Rp_le hD0 hDbr hα hm (show m ≤ 2 * m_max by omega)
  have hgc : sk.gateCount 1 _ ≤ rtSsk sk m_max D_max α_pulse := rtSkBudget_gateCount_le sk hp1 hple
  have hbo : sk.bitOps 1 _ ≤ rtSsk sk m_max D_max α_pulse := rtSkBudget_bitOps_le sk hp1 hple
  obtain ⟨_, _, hlen⟩ := compiledBranchWord_spec sk hm P_pos c_F lam z scale hα
  refine ⟨hlen.trans ?_, ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul hRle hmle) (Nat.add_le_add_left hgc (8 * n))
  · exact Nat.mul_le_mul (Nat.mul_le_mul hRle hmle) hbo

end TrajectoryGateCount

/-! ## Section 3: Costed Primitives (Offset Cells, CountSketch Readout & Bell-Compare Replay) -/

section CostedPrimitives

/-- Uniform per-step work unit dominating every quantum+classical macro-step in Branch 2. -/
private def rtWorkUnit (n m_max s_a L_max M_max R_max S_sk p_bits : ℕ) : ℕ :=
  let W_slot := L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1)
  let W_read := s_a * p_bits + 1 + W_slot
  let W_off := m_max * L_max * (M_max * p_bits + 2)
  let W_bell := s_a * p_bits + 1 + L_max * p_bits + 1 +
    L_max * (m_max + 1 + R_max * m_max * (8 * n + 2 * S_sk)) + p_bits + 8 * n + 2
  W_read + W_bell + 2 * W_off + 6 * m_max * L_max + 3 * s_a * m_max + m_max * n + 4 * m_max + 4

/-- Costed `p_bits`-bit rounded uniform offset-cell sampler mirroring `compiledOffsetCellsProto`. -/
private def rtOffsetCellsCosted {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (M_s : Fin S → ℕ) → (∀ q, 0 < M_s q) → (p_bits : ℕ) →
      CostedBatchProtocol d (∀ q : Fin S, Fin (M_s q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q) 0 0
  | S + 1, M_s, hM, p_bits =>
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      CostedBatchProtocol.costedBind
        (rtOffsetCellsCosted S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits) fun pref =>
        CostedBatchProtocol.costedMap (fun last => Fin.snoc pref last) 1 0
          (rtCostedConstRand (hM (Fin.last S))
            (roundCumProbDist (unifProb (α := Fin (M_s (Fin.last S)))) p_bits)
            (M_s (Fin.last S) * p_bits + 1))

private lemma rtOffsetCellsCosted_toProtocol {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ),
      (rtOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).toProtocol =
        compiledOffsetCellsProto S M_s hM p_bits
  | 0, _, _, _ => rfl
  | S + 1, M_s, hM, p_bits => by
      dsimp only [rtOffsetCellsCosted, compiledOffsetCellsProto]
      rw [rt_toProtocol_costedBind, rtOffsetCellsCosted_toProtocol S _ _ p_bits]
      congr 1

private lemma rtOffsetCellsCosted_props {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (τ : (rtOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).Transcript),
      CostedBatchProtocol.transcriptWork τ ≤ ∑ q : Fin S, (M_s q * p_bits + 2) ∧
      CostedBatchProtocol.transcriptPeakQubits τ = 0 ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0
  | 0, _, _, _, ⟨⟩ => ⟨le_rfl, rfl, rfl⟩
  | S + 1, M_s, hM, p_bits, τ => by
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      dsimp only [rtOffsetCellsCosted] at τ ⊢
      rw [Fin.sum_univ_castSucc]
      obtain ⟨τ₁, τ₂m, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τ
      have ih := rtOffsetCellsCosted_props S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits τ₁
      have hw2 := CostedBatchProtocol.costedMap_transcriptWork_le _ 1 0 _
        (fun t => (rtCostedConstRand_work (d := d) (B := B) (hM (Fin.last S)) _ _ t).le) τ₂m
      have hq2 := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 1 0 _
        (fun t => (rtCostedConstRand_peakQubits (d := d) (B := B) (hM (Fin.last S)) _ _ t).le) τ₂m
      have ho2 := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ 1 0 _
        (fun t => (rtCostedConstRand_oracleCalls (d := d) (B := B) (hM (Fin.last S)) _ _ t).le) τ₂m
      refine ⟨by omega, ?_, by omega⟩
      rw [hq, ih.2.1]; exact Nat.eq_zero_of_le_zero (max_le le_rfl (hq2.trans (max_le le_rfl le_rfl)))

/-- Costed single-copy `L`-slot CountSketch measurement step mirroring `singleCopyStep (compiledMultiSlotPOVM ...)`. -/
private noncomputable def rtMultiSlotStepCosted (sk : SolovayKitaevSpec) {n m k s_F : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (p_bits L : ℕ) : CostedBatchProtocol (QubitVec n) (Fin L → SlotOutcome m k) 2 :=
  let : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  let pulseGates : ℕ := Finset.univ.sup (compiledTrajPulseGateCount (k := k) sk hm Q_F c_F P_pos lam hα L)
  let gateOps : ℕ := pulseGates + L * (8 * (4 * k + n))
  let bitOps : ℕ := L * (rtSlotSynthBitOps sk s_F m c_F lam α_slot + 4 * m * p_bits + 4 * k + n + 1)
  rtCostedSingleCopyStep (compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits L)
    gateOps bitOps (4 * k + n)

private lemma rtMultiSlotStepCosted_toProtocol (sk : SolovayKitaevSpec) {n m k s_F : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot : ℝ} (hα : 0 < α_slot)
    (p_bits L : ℕ) :
    let : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
    (rtMultiSlotStepCosted sk hm hk Q_F c_F P_pos lam hα p_bits L).toProtocol =
      singleCopyStep (compiledMultiSlotPOVM sk hm hk Q_F c_F P_pos lam hα p_bits L) := by
  intro _; rfl

private lemma rtMultiSlotStepCosted_props (sk : SolovayKitaevSpec) {n m k s_F L m_max L_max : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → ℝ)
    (P_pos : Fin m → PauliString n) (lam : ℝ) {α_slot D_max : ℝ} (hα : 0 < α_slot) (p_bits : ℕ)
    (hL : L ≤ L_max) (hmle : m ≤ m_max) (hs : s_F + m ≤ 2 * m_max) (hk2n : 4 * k + n ≤ 2 * n)
    (hD : (∑ r : Fin s_F, |c_F r|) + |lam| * (m : ℝ) / 2 ≤ D_max)
    (τ : (rtMultiSlotStepCosted sk hm hk Q_F c_F P_pos lam hα p_bits L).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      L_max * (rtRMax D_max α_slot * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_slot) +
        4 * m_max * p_bits + 18 * n + 1) ∧
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  dsimp only [rtMultiSlotStepCosted] at τ ⊢
  obtain ⟨hgate_traj, hsynth⟩ := rtSlot_gate_and_synth_le sk hm Q_F c_F P_pos lam hα hL hs hk2n hD
  have hsup : Finset.univ.sup (compiledTrajPulseGateCount (k := k) sk hm Q_F c_F P_pos lam hα L) ≤
      L_max * (rtRMax D_max α_slot * (2 * m_max) * (8 * (2 * n) + rtSsk sk m_max D_max α_slot)) :=
    Finset.sup_le fun traj _ => hgate_traj traj
  have hw := rtCostedSingleCopyStep_work _ _ _ _ τ
  have hq := rtCostedSingleCopyStep_peakQubits _ _ _ _ τ
  have ho := rtCostedSingleCopyStep_oracleCalls _ _ _ _ τ
  refine ⟨?_, by omega, ho⟩
  rw [hw]
  have hL_cliff : L * (8 * (4 * k + n)) ≤ L_max * (16 * n) := Nat.mul_le_mul hL (by omega)
  have hL_bit : L * (rtSlotSynthBitOps sk s_F m c_F lam α_slot + 4 * m * p_bits + 4 * k + n + 1) ≤
      L_max * (rtRMax D_max α_slot * (2 * m_max) * rtSsk sk m_max D_max α_slot + 4 * m_max * p_bits + 2 * n + 1) := by
    refine Nat.mul_le_mul hL ?_
    have h4m : 4 * m * p_bits ≤ 4 * m_max * p_bits := Nat.mul_le_mul_right p_bits (by omega)
    omega
  have hexpand : L_max * (rtRMax D_max α_slot * (2 * m_max) * (8 * (2 * n) + rtSsk sk m_max D_max α_slot)) +
      L_max * (16 * n) +
      L_max * (rtRMax D_max α_slot * (2 * m_max) * rtSsk sk m_max D_max α_slot + 4 * m_max * p_bits + 2 * n + 1) =
      L_max * (rtRMax D_max α_slot * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_slot) +
        4 * m_max * p_bits + 18 * n + 1) := by ring
  omega

/-- Costed CountSketch readout protocol mirroring `CompiledPauliSavedCircuit.compiledReadoutProto`. -/
private noncomputable def rtReadoutCosted (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_slot : ℝ} (hα : 0 < α_slot) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  CostedBatchProtocol.costedBind
    (rtCostedConstRand C.hnMix (roundCumProbDist C.weights p_bits) (C.nMix * p_bits + 1)) fun j =>
    rtMultiSlotStepCosted sk hm C.hk C.P_pos (C.fieldCoeffs j) C.P_pos C.lam hα p_bits C.L

private lemma rtReadoutCosted_toProtocol (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_slot : ℝ} (hα : 0 < α_slot) (p_bits : ℕ) :
    (rtReadoutCosted sk hm C hα p_bits).toProtocol = C.compiledReadoutProto sk hm hα p_bits := by
  dsimp only [rtReadoutCosted, CompiledPauliSavedCircuit.compiledReadoutProto]
  rw [rt_toProtocol_costedBind, rtCostedConstRand_toProtocol]
  congr 1

private lemma rtReadoutCosted_props (sk : SolovayKitaevSpec) {n m m_max s_a L_max : ℕ}
    (hm : 1 ≤ m) (C : CompiledPauliSavedCircuit n m) {α_slot D_max : ℝ} (hα : 0 < α_slot) (p_bits : ℕ)
    (hmle : m ≤ m_max) (hL : C.L ≤ L_max) (hnmix : C.nMix ≤ s_a) (hk2n : 4 * C.k + n ≤ 2 * n)
    (hD : ∀ j : Fin C.nMix, (∑ r : Fin m, |C.fieldCoeffs j r|) + |C.lam| * (m : ℝ) / 2 ≤ D_max)
    (τ : (rtReadoutCosted sk hm C hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      s_a * p_bits + 1 +
        L_max * (rtRMax D_max α_slot * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_slot) +
          4 * m_max * p_bits + 18 * n + 1) ∧
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  dsimp only [rtReadoutCosted] at τ ⊢
  obtain ⟨τ₁, τ₂, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τ
  have hw1 := rtCostedConstRand_work (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have hq1 := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have ho1 := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have h2 := rtMultiSlotStepCosted_props sk hm C.hk C.P_pos (C.fieldCoeffs _) C.P_pos C.lam hα p_bits
    hL hmle (by omega) hk2n (hD _) τ₂
  have hnm : C.nMix * p_bits ≤ s_a * p_bits := Nat.mul_le_mul_right p_bits hnmix
  refine ⟨by omega, ?_, by omega⟩
  rw [hq, hq1]; exact max_le (Nat.zero_le _) h2.2.1

/-- Costed `t`-slot replay + midpoint quadrature + exact Clifford Bell measurement mirroring
    `compiledLeftSlotReplayProto`: leaf executes the actual accumulated Clifford+T word `w_tot`
    (`gateOps := w_tot.length + 4 * n`, `liveQubits := n + n = 2 * n`, `oracleCalls = 0`). -/
private noncomputable def rtLeftSlotReplayCosted (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    (t : ℕ) → List (CliffordTGate n) → CostedBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2
  | 0, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
      CostedBatchProtocol.costedBind
        (rtCostedConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m)))) (m + 1)) fun iz =>
        let z := eZ iz
        CostedBatchProtocol.costedBind
          (rtCostedConstRand hNq (unifProb (α := Fin (2 ^ p_bits))) (p_bits + 1)) fun q =>
          let τ_q : ℝ := ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)
          let w_tot := compiledBranchWord sk hm P_pos c_F lam z τ_q hα ++ w_acc
          rtCostedTwoCopyStep
            (unitaryPullbackPOVM (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
              (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _)) (bellPOVM n))
            (w_tot.length + 4 * n)
            (rtBranchSynthBitOps sk m c_F lam z τ_q α_pulse + 4 * n + 1)
            (n + n)
  | t + 1, w_acc =>
      let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      CostedBatchProtocol.costedBind
        (rtCostedConstRand hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m)))) (m + 1)) fun iz =>
        let z := eZ iz
        let w_step := compiledBranchWord sk hm P_pos c_F lam z 1 hα
        CostedBatchProtocol.addEntryCost (rtBranchSynthBitOps sk m c_F lam z 1 α_pulse) 0
          (rtLeftSlotReplayCosted sk hm P_pos c_F lam hα p_bits t (w_step ++ w_acc))

private lemma rtLeftSlotReplayCosted_toProtocol (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n)),
      (rtLeftSlotReplayCosted sk hm P_pos c_F lam hα p_bits t w_acc).toProtocol =
        compiledLeftSlotReplayProto sk hm P_pos c_F lam hα p_bits t w_acc
  | 0, w_acc => by
      dsimp only [rtLeftSlotReplayCosted, compiledLeftSlotReplayProto]
      rw [rt_toProtocol_costedBind, rtCostedConstRand_toProtocol]
      congr 1
  | t + 1, w_acc => by
      dsimp only [rtLeftSlotReplayCosted, compiledLeftSlotReplayProto]
      rw [rt_toProtocol_costedBind, rtCostedConstRand_toProtocol]
      congr 1; funext iz
      rw [CostedBatchProtocol.toProtocol_addEntryCost]
      exact rtLeftSlotReplayCosted_toProtocol sk hm P_pos c_F lam hα p_bits t _

private lemma rtLeftSlotReplayCosted_props (sk : SolovayKitaevSpec) {n m m_max : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (c_F : Fin m → ℝ) (lam : ℝ)
    {α_pulse D_max : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) (hmle : m ≤ m_max)
    (hD : (∑ i : Fin m, |c_F i|) + |lam| * (m : ℝ) / 2 ≤ D_max) :
    ∀ (t : ℕ) (w_acc : List (CliffordTGate n))
      (τ : (rtLeftSlotReplayCosted sk hm P_pos c_F lam hα p_bits t w_acc).Transcript),
      CostedBatchProtocol.transcriptWork τ ≤
        (t + 1) * (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) +
          w_acc.length + p_bits + 8 * n + 2 ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  intro t
  induction t with
  | zero =>
      intro w_acc τ
      dsimp only [rtLeftSlotReplayCosted] at τ ⊢
      obtain ⟨τ₁, τ₂, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τ
      obtain ⟨τ₂a, τ₂b, hw2, hq2, ho2, _⟩ := rtCostedBind_transcript_decomp _ _ τ₂
      have hw1 := rtCostedConstRand_work (d := QubitVec n) (B := 2) _ _ _ τ₁
      have hq1 := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) _ _ _ τ₁
      have ho1 := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) _ _ _ τ₁
      have hw2a := rtCostedConstRand_work (d := QubitVec n) (B := 2) _ _ _ τ₂a
      have hq2a := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) _ _ _ τ₂a
      have ho2a := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) _ _ _ τ₂a
      have hw2b := rtCostedTwoCopyStep_work _ _ _ _ τ₂b
      have hq2b := rtCostedTwoCopyStep_peakQubits _ _ _ _ τ₂b
      have ho2b := rtCostedTwoCopyStep_oracleCalls _ _ _ _ τ₂b
      let qVal : Fin (2 ^ p_bits) := CostedBatchProtocol.transcriptOut τ₂a
      have hτ0 : 0 ≤ ((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ) := by positivity
      have hτ1 : ((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ) ≤ 1 := by
        have hNq_pos : (0 : ℝ) < ((2 ^ p_bits : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by norm_num) p_bits)
        rw [div_le_one hNq_pos]
        have hqlt : (qVal.val : ℝ) + 1 ≤ ((2 ^ p_bits : ℕ) : ℝ) := by exact_mod_cast qVal.isLt
        linarith only [hqlt]
      obtain ⟨hlen, hsynth⟩ := rtBranch_gate_and_synth_le sk hm P_pos c_F lam
        ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁)) hα hτ0 hτ1 hmle hD
      have hlen_app : (compiledBranchWord sk hm P_pos c_F lam
          ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁))
          (((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)) hα ++ w_acc).length =
          (compiledBranchWord sk hm P_pos c_F lam
            ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁))
            (((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)) hα).length + w_acc.length := List.length_append
      refine ⟨?_, ?_, by omega⟩
      · have hmul_eq : rtRMax D_max α_pulse * m_max * (8 * n + rtSsk sk m_max D_max α_pulse) +
            rtRMax D_max α_pulse * m_max * rtSsk sk m_max D_max α_pulse =
            rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse) := by ring
        rw [hw, hw1, hw2, hw2a, hw2b]
        change (m + 1) + ((p_bits + 1) + (((compiledBranchWord sk hm P_pos c_F lam
            ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁))
            (((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)) hα ++ w_acc).length + 4 * n) +
          (rtBranchSynthBitOps sk m c_F lam
            ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁))
            (((qVal.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)) α_pulse + 4 * n + 1))) ≤ _
        rw [hlen_app]
        omega
      · rw [hq, hq1, hq2, hq2a, hq2b]; omega
  | succ t ih =>
      intro w_acc τ
      dsimp only [rtLeftSlotReplayCosted] at τ ⊢
      obtain ⟨τ₁, τ₂, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τ
      have hw1 := rtCostedConstRand_work (d := QubitVec n) (B := 2) _ _ _ τ₁
      have hq1 := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) _ _ _ τ₁
      have ho1 := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) _ _ _ τ₁
      have hw2 := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τ₂
      have hq2 := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τ₂
      have ho2 := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τ₂
      have hrec := ih _ (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τ₂)
      obtain ⟨hlen, hsynth⟩ := rtBranch_gate_and_synth_le sk hm P_pos c_F lam
        ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁)) hα zero_le_one le_rfl hmle hD
      have hlen_app : (compiledBranchWord sk hm P_pos c_F lam
          ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁)) 1 hα ++ w_acc).length =
          (compiledBranchWord sk hm P_pos c_F lam
            ((Fintype.equivFin (QubitVec m)).symm (CostedBatchProtocol.transcriptOut τ₁)) 1 hα).length + w_acc.length :=
        List.length_append
      refine ⟨?_, ?_, by omega⟩
      · have hrecw := hrec.1
        rw [hlen_app] at hrecw
        have hstep_eq : (t + 1 + 1) * (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) =
            (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + rtSsk sk m_max D_max α_pulse) +
              rtRMax D_max α_pulse * m_max * rtSsk sk m_max D_max α_pulse) +
            (t + 1) * (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) := by ring
        omega
      · rw [hq, hq1, hq2]; exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) hrec.2.1)

/-- Costed two-copy Bell-comparison protocol mirroring `CompiledPauliSavedCircuit.compiledBellCompareProto`. -/
private noncomputable def rtBellCompareCosted (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  CostedBatchProtocol.costedBind
    (rtCostedConstRand C.hnMix (roundCumProbDist C.weights p_bits) (C.nMix * p_bits + 1)) fun j =>
    CostedBatchProtocol.costedBind
      (rtCostedConstRand C.hL (roundCumProbDist (unifProb (α := Fin C.L)) p_bits) (C.L * p_bits + 1)) fun t =>
      rtLeftSlotReplayCosted sk hm C.P_pos (C.fieldCoeffs j) C.lam hα p_bits t.val []

private lemma rtBellCompareCosted_toProtocol (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (C : CompiledPauliSavedCircuit n m) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    (rtBellCompareCosted sk hm C hα p_bits).toProtocol = C.compiledBellCompareProto sk hm hα p_bits := by
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  dsimp only [rtBellCompareCosted, CompiledPauliSavedCircuit.compiledBellCompareProto]
  rw [rt_toProtocol_costedBind, rtCostedConstRand_toProtocol]
  congr 1; funext j
  rw [rt_toProtocol_costedBind, rtCostedConstRand_toProtocol]
  congr 1; funext t
  exact rtLeftSlotReplayCosted_toProtocol sk hm C.P_pos (C.fieldCoeffs j) C.lam hα p_bits t.val []

private lemma rtBellCompareCosted_props (sk : SolovayKitaevSpec) {n m m_max s_a L_max : ℕ}
    (hm : 1 ≤ m) (C : CompiledPauliSavedCircuit n m) {α_pulse D_max : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (hmle : m ≤ m_max) (hL : C.L ≤ L_max) (hnmix : C.nMix ≤ s_a)
    (hD : ∀ j : Fin C.nMix, (∑ r : Fin m, |C.fieldCoeffs j r|) + |C.lam| * (m : ℝ) / 2 ≤ D_max)
    (τ : (rtBellCompareCosted sk hm C hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      s_a * p_bits + 1 + L_max * p_bits + 1 +
        L_max * (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) +
        p_bits + 8 * n + 2 ∧
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
    CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  have : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  dsimp only [rtBellCompareCosted] at τ ⊢
  obtain ⟨τ₁, τ₂, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τ
  obtain ⟨τ₂a, τ₂b, hw2, hq2, ho2, _⟩ := rtCostedBind_transcript_decomp _ _ τ₂
  have hw1 := rtCostedConstRand_work (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have hq1 := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have ho1 := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) C.hnMix _ _ τ₁
  have hw2a := rtCostedConstRand_work (d := QubitVec n) (B := 2) C.hL _ _ τ₂a
  have hq2a := rtCostedConstRand_peakQubits (d := QubitVec n) (B := 2) C.hL _ _ τ₂a
  have ho2a := rtCostedConstRand_oracleCalls (d := QubitVec n) (B := 2) C.hL _ _ τ₂a
  have hrec := rtLeftSlotReplayCosted_props sk hm C.P_pos (C.fieldCoeffs _) C.lam hα p_bits hmle (hD _) _ [] τ₂b
  have hnm : C.nMix * p_bits ≤ s_a * p_bits := Nat.mul_le_mul_right p_bits hnmix
  have hLp : C.L * p_bits ≤ L_max * p_bits := Nat.mul_le_mul_right p_bits hL
  have htL : (CostedBatchProtocol.transcriptOut τ₂a).val + 1 ≤ L_max :=
    le_trans (CostedBatchProtocol.transcriptOut τ₂a).isLt hL
  have htmul : ((CostedBatchProtocol.transcriptOut τ₂a).val + 1) *
        (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) ≤
      L_max * (m_max + 1 + rtRMax D_max α_pulse * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_pulse)) :=
    Nat.mul_le_mul_right _ htL
  refine ⟨?_, ?_, by omega⟩
  · have hrw := hrec.1; simp only [List.length_nil, add_zero] at hrw; omega
  · rw [hq, hq1, hq2, hq2a]; exact max_le (Nat.zero_le _) (max_le (Nat.zero_le _) hrec.2.1)

end CostedPrimitives

/-! ## Section 4: Costed One-Transition, Retry Tree, Round & Voting Loop -/

section CostedTree

/-- Costed single-step training protocol mirroring `compiledOneTransitionStepProto`. -/
private noncomputable def rtOneTransitionStepCosted (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (_hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ) :
    ∀ k' : ℕ, DepPrefix (oneTransitionStepV a u cbun.toIdeal) k' →
      CostedBatchProtocol (QubitVec n) (oneTransitionStepV a u cbun.toIdeal k') 2 :=
  let : Nonempty (Fin (4 * cbun.k)) := ⟨⟨0, by have := cbun.hk; omega⟩⟩
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let L_u := pauliSlotCount m cbun.k u
  let lam_u := 2 * u / Real.sqrt (L_u : ℝ)
  let d0 : Fin m → ℝ := fun i => p_pos i / z_prev i
  let N_fn : ℕ → Fin m → ℕ := fun k' i => if k' = 0 then (cbun.circ (cbun.grp i)).L else L_u
  let M_fn : ℕ → Fin m → ℕ := fun k' i =>
    let u_k := if k' = 0 then cbun.t else u
    max 1 (Nat.ceil (Real.sqrt (N_fn k' i : ℝ) / u_k))
  let S_fn : ℕ → ℕ := fun k' => ∑ i : Fin m, N_fn k' i
  let eShot : ∀ k' : ℕ, (Σ i : Fin m, Fin (N_fn k' i)) ≃ Fin (S_fn k') := fun k' =>
    Fintype.equivFinOfCardEq (by simp [S_fn, Fintype.card_sigma, Fintype.card_fin])
  let M_shot : ∀ k' : ℕ, Fin (S_fn k') → ℕ := fun k' q => M_fn k' ((eShot k').symm q).1
  have hM_shot : ∀ k' q, 0 < M_shot k' q := fun _ _ => le_max_left 1 _
  let ShotV : ℕ → Type := fun k' => ∀ q : Fin (S_fn k'), Bool × Fin (M_shot k' q)
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let readoutStep : ∀ k' : ℕ, k' < s + 1 → oneTransitionStepV a u cbun.toIdeal k' → Fin m → ℝ := fun k' _ out i =>
    let d_ki := if k' = 0 then d0 i else 1
    let u_k := if k' = 0 then cbun.t else u
    (d_ki / (2 * u_k * (B_fn k' : ℝ))) *
      ∑ l : Fin (B_fn k'), (1 / Real.sqrt (N_fn k' i : ℝ)) *
        ∑ q ∈ Finset.univ.filter (fun q : Fin (S_fn k') => ((eShot k').symm q).1 = i),
          (signVal (out l q).1 + cellMidpoint (M_shot k' q) (out l q).2)
  fun k' pref =>
    if hk0 : k' = 0 then
      let oneShot : CostedBatchProtocol (QubitVec n) (ShotV k') 2 :=
        CostedBatchProtocol.costedBind
          (CostedBatchProtocol.costedDepSeq G fun g => rtReadoutCosted sk (cbun.hmGrp g) (cbun.circ g) hαs p_bits)
          fun trajs =>
          CostedBatchProtocol.costedMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin (cbun.circ (cbun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (trajs (cbun.grp it.1) slotIdx) (cbun.posInGrp it.1)), cells q))
            (S_fn k' + 1) 0
            (rtOffsetCellsCosted (S_fn k') (M_shot k') (hM_shot k') p_bits)
      CostedBatchProtocol.costedRepeat (B_fn k') oneShot
    else if hk_lt : k' < s + 1 then
      let y_ext : Fin (1 * rotStep r 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then readoutStep j.val (by omega) (depGet j.val hj pref) i else 0
      let cHat := pathPred (rotp r 1 1) y_ext ⟨k', by simpa [s] using hk_lt⟩
      let oneShot : CostedBatchProtocol (QubitVec n) (ShotV k') 2 :=
        CostedBatchProtocol.costedBind
          (rtMultiSlotStepCosted sk hm cbun.hk cbun.P_pos
            (fun i => 16 * u ^ 2 * cHat i) cbun.P_pos lam_u hαs p_bits L_u) fun traj =>
          CostedBatchProtocol.costedMap (fun cells q =>
            let it := (eShot k').symm q
            let slotIdx : Fin L_u := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [N_fn, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (boolToQubit.symm (slotSignBit (traj slotIdx) it.1), cells q))
            (S_fn k' + 1) 0
            (rtOffsetCellsCosted (S_fn k') (M_shot k') (hM_shot k') p_bits)
      CostedBatchProtocol.addEntryCost (B_fn (k' - 1) * S_fn (k' - 1) + s * m) 0
        (CostedBatchProtocol.costedRepeat (B_fn k') oneShot)
    else
      CostedBatchProtocol.costedRepeat (B_fn k')
        (CostedBatchProtocol.costedMap (fun cells q => (false, cells q)) (S_fn k' + 1) 0
          (rtOffsetCellsCosted (S_fn k') (M_shot k') (hM_shot k') p_bits))

private lemma rtOneTransitionStepCosted_toProtocol (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot : ℝ} (hαs : 0 < α_slot) (p_bits : ℕ) (k' : ℕ)
    (pref : DepPrefix (oneTransitionStepV a u cbun.toIdeal) k') :
    (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hαs p_bits k' pref).toProtocol =
      compiledOneTransitionStepProto sk hm a u hu cbun p_pos z_prev hαs p_bits k' pref := by
  by_cases hk0 : k' = 0
  · dsimp only [rtOneTransitionStepCosted, compiledOneTransitionStepProto]
    rw [dite_eq_left hk0, dite_eq_left hk0]
    exact (rt_toProtocol_costedRepeat _ _).trans (congrArg _ (
      (rt_toProtocol_costedBind _ _).trans (by
        rw [rt_toProtocol_costedDepSeq]
        congr 1
        funext trajs
        exact (rt_toProtocol_costedMap _ _ _ _).trans (congrArg _ (rtOffsetCellsCosted_toProtocol _ _ _ _)))))
  · by_cases hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1
    · dsimp only [rtOneTransitionStepCosted, compiledOneTransitionStepProto]
      rw [dite_eq_right hk0, dite_eq_left hk_lt, dite_eq_right hk0, dite_eq_left hk_lt]
      exact (CostedBatchProtocol.toProtocol_addEntryCost _ _ _).trans
        ((rt_toProtocol_costedRepeat _ _).trans (congrArg _ (
          (rt_toProtocol_costedBind _ _).trans (by
            congr 1
            funext traj
            exact (rt_toProtocol_costedMap _ _ _ _).trans (congrArg _ (rtOffsetCellsCosted_toProtocol _ _ _ _))))))
    · dsimp only [rtOneTransitionStepCosted, compiledOneTransitionStepProto]
      rw [dite_eq_right hk0, dite_eq_right hk_lt, dite_eq_right hk0, dite_eq_right hk_lt,
        rt_toProtocol_costedRepeat]
      congr 1
      rw [rt_toProtocol_costedMap, rtOffsetCellsCosted_toProtocol]

/-- Costed one-transition protocol mirroring `compiledOneTransitionProto`. -/
private noncomputable def rtOneTransitionCosted (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (CompiledTransitionAttemptOut n m) 2 :=
  let s := 1 * rotStep (pauliR a) 1
  let L_u := pauliSlotCount m cbun.k u
  CostedBatchProtocol.costedBind
    (rtCostedDepPath (oneTransitionStepV a u cbun.toIdeal)
      (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hαs p_bits) (s + 1)) fun h =>
    let C_out := compiledOneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    let V_E := pauliV a E
    CostedBatchProtocol.addEntryCost (pauliN a * (m * L_u) + s * s * m + 1) 0
      (CostedBatchProtocol.costedMap (fun bellOuts : Fin V_E → (Fin n → Qubit × Qubit) =>
        let zNew : Fin m → ℝ := fun i =>
          (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign (cbun.P_pos i) (bellOuts r') / 4
        { outCircuit := C_out
          zNew := zNew
          passed := fun i => decide (p_pos i / 2 ≤ |zNew i|) })
        (V_E * m * n + m + 1) 0
        (CostedBatchProtocol.costedRepeat V_E (rtBellCompareCosted sk hm C_out hαp p_bits)))

private lemma rtOneTransitionCosted_toProtocol (sk : SolovayKitaevSpec) {n m G : ℕ} (hm : 1 ≤ m)
    (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (rtOneTransitionCosted sk hm a u hu E ha_pos ha_le ha_pow cbun p_pos z_prev hαs hαp p_bits).toProtocol =
      compiledOneTransitionProto sk hm a u hu E ha_pos ha_le ha_pow cbun p_pos z_prev hαs hαp p_bits := by
  dsimp only [rtOneTransitionCosted, compiledOneTransitionProto]
  rw [rt_toProtocol_costedBind, rtCostedDepPath_toProtocol]
  congr 1
  · congr 1; funext k' pref
    exact rtOneTransitionStepCosted_toProtocol sk hm a u hu cbun p_pos z_prev hαs p_bits k' pref
  · funext h
    rw [CostedBatchProtocol.toProtocol_addEntryCost, rt_toProtocol_costedMap, rt_toProtocol_costedRepeat]
    congr 1; congr 1
    exact rtBellCompareCosted_toProtocol sk hm _ hαp p_bits

private lemma rtOneTransitionStepCosted_props (sk : SolovayKitaevSpec) {n m G m_max L_max M_max : ℕ}
    (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hmle : m ≤ m_max) (hk2n : 4 * cbun.k + n ≤ 2 * n)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_le1 : u ≤ 1)
    (hL_u : pauliSlotCount m cbun.k u ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hgrp : ∀ g : Fin G, cbun.mGrp g ≤ m_max ∧ (cbun.circ g).L ≤ L_max ∧
      (cbun.circ g).nMix ≤ pauliS a ∧ (cbun.circ g).u ≤ 1 ∧
      ∀ j : Fin (cbun.circ g).nMix,
        ∑ r : Fin (cbun.mGrp g), |(cbun.circ g).fieldCoeffs j r| ≤
          64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min)
    (k' : ℕ) (pref : DepPrefix (oneTransitionStepV a u cbun.toIdeal) k')
    (τs : (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hα p_bits k' pref).Transcript) :
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let R_max := rtRMax D_max α_step
    let S_sk := rtSsk sk m_max D_max α_step
    let W_slot := L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1)
    let W_off := m_max * L_max * (M_max * p_bits + 2)
    let W_u := rtWorkUnit n m_max s_a L_max M_max R_max S_sk p_bits
    CostedBatchProtocol.transcriptWork τs ≤
      (if k' = 0 then pauliN a * (G * W_u + W_off + m_max * L_max + 1)
       else pauliB a * (W_slot + W_off + 2 * m_max * L_max + s_a * m_max + 1) +
         (if k' = 1 then pauliN a * (m_max * L_max) else 0)) ∧
    CostedBatchProtocol.transcriptPeakQubits τs ≤ 2 * n ∧
    CostedBatchProtocol.transcriptOracleCalls τs = 0 := by
  intro s_a D_max R_max S_sk W_slot W_off W_u
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hR1 : 1 ≤ pauliR a := hpb.1
  have hB1 : 1 ≤ pauliB a := le_max_left 1 _
  let L_u := pauliSlotCount m cbun.k u
  have hL_u_pos : 1 ≤ L_u := (pauliSlotCount_spec cbun.hk u).1
  have hlam_le2 : ∀ {u' : ℝ} {L' : ℕ}, 0 < u' → u' ≤ 1 → 1 ≤ L' → |2 * u' / Real.sqrt (L' : ℝ)| ≤ 2 := by
    intro u' L' hu0 hu1 hL1
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (L' : ℝ) := by
      have : (1 : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hL1
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith only [hsq1])]
    nlinarith only [hu0, hu1, hsq1]
  have hNfn_le : ∀ j' (i : Fin m), (if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u) ≤ L_max := fun j' i => by
    split_ifs
    · exact (hgrp (cbun.grp i)).2.1
    · exact hL_u
  have hSfn_le : ∀ j', (∑ i : Fin m, if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u) ≤ m_max * L_max := fun j' => by
    calc ∑ i : Fin m, (if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u)
        ≤ ∑ _i : Fin m, L_max := Finset.sum_le_sum fun i _ => hNfn_le j' i
      _ = m * L_max := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ m_max * L_max := Nat.mul_le_mul_right L_max hmle
  have hMfn_le : ∀ j' (i : Fin m),
      max 1 (Nat.ceil (Real.sqrt ((if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u : ℕ) : ℝ) /
        (if j' = 0 then cbun.t else u))) ≤ M_max := fun j' i => by
    refine le_trans (max_le_max_left 1 (Nat.ceil_mono ?_)) hM_max
    have hnum : Real.sqrt ((if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u : ℕ) : ℝ) ≤ Real.sqrt (L_max : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hNfn_le j' i)
    have hden : t_min ≤ (if j' = 0 then cbun.t else u) := by split_ifs; exact ht_bun; exact ht_u
    exact div_le_div₀ (Real.sqrt_nonneg _) hnum ht_min_pos hden
  have hoff_le : ∀ j' (M_s : Fin (∑ i : Fin m, if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u) → ℕ)
      (hM : ∀ q, 0 < M_s q) (hMle : ∀ q, M_s q ≤ M_max)
      (τo : (rtOffsetCellsCosted (d := QubitVec n) (B := 2) _ M_s hM p_bits).Transcript),
      CostedBatchProtocol.transcriptWork τo ≤ W_off ∧
      CostedBatchProtocol.transcriptPeakQubits τo = 0 ∧
      CostedBatchProtocol.transcriptOracleCalls τo = 0 := by
    intro j' M_s hM hMle τo
    have hp := rtOffsetCellsCosted_props _ M_s hM p_bits τo
    refine ⟨hp.1.trans ?_, hp.2.1, hp.2.2⟩
    calc ∑ q, (M_s q * p_bits + 2)
        ≤ ∑ _q, (M_max * p_bits + 2) := Finset.sum_le_sum fun q _ => Nat.add_le_add_right (Nat.mul_le_mul_right p_bits (hMle q)) 2
      _ = (∑ i : Fin m, if j' = 0 then (cbun.circ (cbun.grp i)).L else L_u) * (M_max * p_bits + 2) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ W_off := Nat.mul_le_mul_right _ (hSfn_le j')
  have hW_read_le : s_a * p_bits + 1 + W_slot ≤ W_u := by dsimp only [W_u, rtWorkUnit, W_slot]; omega
  by_cases hk0 : k' = 0
  · subst hk0
    have hD_grp : ∀ g : Fin G, ∀ j : Fin (cbun.circ g).nMix,
        (∑ r : Fin (cbun.mGrp g), |(cbun.circ g).fieldCoeffs j r|) + |(cbun.circ g).lam| * (cbun.mGrp g : ℝ) / 2 ≤ D_max := by
      intro g j
      have hg := hgrp g
      have hlam := hlam_le2 (cbun.circ g).hu hg.2.2.2.1 (cbun.circ g).hL
      have hm_r : (cbun.mGrp g : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hg.1
      have hpart2 : |(cbun.circ g).lam| * (cbun.mGrp g : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
        unfold CompiledPauliSavedCircuit.lam
        have h1 := mul_le_mul hlam hm_r (Nat.cast_nonneg _) (by norm_num)
        linarith only [h1, Nat.cast_nonneg (α := ℝ) m_max]
      dsimp only [D_max]; linarith only [hg.2.2.2.2 j, hpart2]
    revert τs
    dsimp only [rtOneTransitionStepCosted]
    rw [dite_eq_left (rfl : (0 : ℕ) = 0)]
    simp only [↓reduceIte]
    intro τs
    exact rtCostedRepeat_props τs (W := G * W_u + W_off + m_max * L_max + 1) (Q := 2 * n) fun τsh => by
      obtain ⟨τg, τcm, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τsh
      have hgW := CostedBatchProtocol.costedDepSeq_transcriptWork_le G
        (fun g => rtReadoutCosted sk (cbun.hmGrp g) (cbun.circ g) hα p_bits) (fun _ => W_u)
        (fun g τ0 => (rtReadoutCosted_props sk (cbun.hmGrp g) (cbun.circ g) hα p_bits
          (hgrp g).1 (hgrp g).2.1 (hgrp g).2.2.1 (by rw [cbun.hcirc_k g]; exact hk2n) (hD_grp g) τ0).1.trans hW_read_le) τg
      have hgQ := CostedBatchProtocol.costedDepSeq_transcriptPeakQubits_le G
        (fun g => rtReadoutCosted sk (cbun.hmGrp g) (cbun.circ g) hα p_bits) (2 * n)
        (fun g τ0 => (rtReadoutCosted_props sk (cbun.hmGrp g) (cbun.circ g) hα p_bits
          (hgrp g).1 (hgrp g).2.1 (hgrp g).2.2.1 (by rw [cbun.hcirc_k g]; exact hk2n) (hD_grp g) τ0).2.1) τg
      have hgO := CostedBatchProtocol.costedDepSeq_transcriptOracleCalls_le G
        (fun g => rtReadoutCosted sk (cbun.hmGrp g) (cbun.circ g) hα p_bits) (fun _ => 0)
        (fun g τ0 => (rtReadoutCosted_props sk (cbun.hmGrp g) (cbun.circ g) hα p_bits
          (hgrp g).1 (hgrp g).2.1 (hgrp g).2.2.1 (by rw [cbun.hcirc_k g]; exact hk2n) (hD_grp g) τ0).2.2.le) τg
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_zero] at hgW hgO
      have hcw := CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
        (fun t => (hoff_le 0 _ _ (fun q => hMfn_le 0 _) t).1) τcm
      have hcq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
        (fun t => (hoff_le 0 _ _ (fun q => hMfn_le 0 _) t).2.1.le) τcm
      have hco := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _
        (fun t => (hoff_le 0 _ _ (fun q => hMfn_le 0 _) t).2.2.le) τcm
      have hS : (∑ i : Fin m, if (0 : ℕ) = 0 then (cbun.circ (cbun.grp i)).L else pauliSlotCount m cbun.k u) ≤ m_max * L_max := hSfn_le 0
      exact ⟨hw.trans_le ((Nat.add_le_add hgW hcw).trans (by omega)),
        hq.trans_le (max_le hgQ (hcq.trans (max_le (Nat.zero_le _) (Nat.zero_le _)))),
        ho.trans (Nat.eq_zero_of_le_zero ((Nat.add_le_add hgO hco).trans (by omega)))⟩
  · by_cases hk_lt : k' < 1 * rotStep (pauliR a) 1 + 1
    · let dflt : ∀ j, oneTransitionStepV a u cbun.toIdeal j := fun _ _ _ => (false, ⟨0, le_max_left 1 _⟩)
      let h_ext := rtExtendDepPrefix dflt pref (1 * rotStep (pauliR a) 1 + 1) (by omega)
      have hL_bun_ideal : ∀ g : Fin G, (cbun.toIdeal.circ g).L ≤ L_max := fun g => (hgrp g).2.1
      have hfield_ext := pauliFeedbackField_coeff_l1_le a u hu cbun.toIdeal p_pos z_prev hd0
        hR1 ht_min_pos ht_bun ht_u hL_bun_ideal hL_u h_ext ⟨k', hk_lt⟩ (show 0 < k' by omega)
      have hy_eq : ∀ (j : Fin (1 * rotStep (pauliR a) 1 + 1)) (hj : j.val < k'),
          depGet j.val hj pref = depGet j.val (by omega) h_ext := fun j hj =>
        (depGet_rtExtendDepPrefix dflt pref j.val hj (1 * rotStep (pauliR a) 1 + 1) (by omega)).symm
      revert τs
      dsimp only [rtOneTransitionStepCosted]
      rw [dite_eq_right hk0, dite_eq_left hk_lt]
      simp only [hk0, ↓reduceIte]
      intro τs
      have hwa := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τs
      have hqa := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τs
      have hoa := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τs
      -- Match the `y_ext` function on `pref` with `h_ext`
      have hD_step : (∑ i : Fin m, |16 * u ^ 2 * pathPred (rotp (pauliR a) 1 1)
          (fun j i' => if hj : j.val < k' then
            let d_ki := if j.val = 0 then p_pos i' / z_prev i' else 1
            let u_k := if j.val = 0 then cbun.t else u
            let N_ji := if j.val = 0 then (cbun.circ (cbun.grp i')).L else L_u
            let B_j := if j.val = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
            let S_j := ∑ i'' : Fin m, if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u
            let eJ : (Σ i'' : Fin m, Fin (if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u)) ≃ Fin S_j :=
              Fintype.equivFinOfCardEq (by simp [S_j, Fintype.card_sigma, Fintype.card_fin])
            (d_ki / (2 * u_k * (B_j : ℝ))) *
              ∑ l : Fin B_j, (1 / Real.sqrt (N_ji : ℝ)) *
                ∑ q ∈ Finset.univ.filter (fun q : Fin S_j => (eJ.symm q).1 = i'),
                  (signVal ((depGet j.val hj pref) l q).1 +
                    cellMidpoint (max 1 (Nat.ceil (Real.sqrt ((if j.val = 0 then (cbun.circ (cbun.grp (eJ.symm q).1)).L else L_u : ℕ) : ℝ) / u_k))) ((depGet j.val hj pref) l q).2)
            else 0) ⟨k', hk_lt⟩ i|) + |2 * u / Real.sqrt (L_u : ℝ)| * (m : ℝ) / 2 ≤ D_max := by
        have hfn_eq : (fun (j : Fin (1 * rotStep (pauliR a) 1 + 1)) (i' : Fin m) =>
            if hj : j.val < k' then
              let d_ki := if j.val = 0 then p_pos i' / z_prev i' else 1
              let u_k := if j.val = 0 then cbun.t else u
              let N_ji := if j.val = 0 then (cbun.circ (cbun.grp i')).L else L_u
              let B_j := if j.val = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
              let S_j := ∑ i'' : Fin m, if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u
              let eJ : (Σ i'' : Fin m, Fin (if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u)) ≃ Fin S_j :=
                Fintype.equivFinOfCardEq (by simp [S_j, Fintype.card_sigma, Fintype.card_fin])
              (d_ki / (2 * u_k * (B_j : ℝ))) *
                ∑ l : Fin B_j, (1 / Real.sqrt (N_ji : ℝ)) *
                  ∑ q ∈ Finset.univ.filter (fun q : Fin S_j => (eJ.symm q).1 = i'),
                    (signVal ((depGet j.val hj pref) l q).1 +
                      cellMidpoint (max 1 (Nat.ceil (Real.sqrt ((if j.val = 0 then (cbun.circ (cbun.grp (eJ.symm q).1)).L else L_u : ℕ) : ℝ) / u_k))) ((depGet j.val hj pref) l q).2)
            else 0) =
          (fun (j : Fin (1 * rotStep (pauliR a) 1 + 1)) (i' : Fin m) =>
            if hj : j.val < k' then
              let d_ki := if j.val = 0 then p_pos i' / z_prev i' else 1
              let u_k := if j.val = 0 then cbun.t else u
              let N_ji := if j.val = 0 then (cbun.circ (cbun.grp i')).L else L_u
              let B_j := if j.val = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
              let S_j := ∑ i'' : Fin m, if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u
              let eJ : (Σ i'' : Fin m, Fin (if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u)) ≃ Fin S_j :=
                Fintype.equivFinOfCardEq (by simp [S_j, Fintype.card_sigma, Fintype.card_fin])
              (d_ki / (2 * u_k * (B_j : ℝ))) *
                ∑ l : Fin B_j, (1 / Real.sqrt (N_ji : ℝ)) *
                  ∑ q ∈ Finset.univ.filter (fun q : Fin S_j => (eJ.symm q).1 = i'),
                    (signVal ((depGet j.val (by omega) h_ext) l q).1 +
                      cellMidpoint (max 1 (Nat.ceil (Real.sqrt ((if j.val = 0 then (cbun.circ (cbun.grp (eJ.symm q).1)).L else L_u : ℕ) : ℝ) / u_k))) ((depGet j.val (by omega) h_ext) l q).2)
            else 0) := by
          funext j i'; by_cases hj : j.val < k'
          · simp only [hj, ↓reduceDIte, hy_eq j hj]
          · simp only [hj, ↓reduceDIte]
        have hl1 : ∑ i : Fin m, |16 * u ^ 2 * pathPred (rotp (pauliR a) 1 1)
            (fun j i' => if hj : j.val < k' then
              let d_ki := if j.val = 0 then p_pos i' / z_prev i' else 1
              let u_k := if j.val = 0 then cbun.t else u
              let N_ji := if j.val = 0 then (cbun.circ (cbun.grp i')).L else L_u
              let B_j := if j.val = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a
              let S_j := ∑ i'' : Fin m, if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u
              let eJ : (Σ i'' : Fin m, Fin (if j.val = 0 then (cbun.circ (cbun.grp i'')).L else L_u)) ≃ Fin S_j :=
                Fintype.equivFinOfCardEq (by simp [S_j, Fintype.card_sigma, Fintype.card_fin])
              (d_ki / (2 * u_k * (B_j : ℝ))) *
                ∑ l : Fin B_j, (1 / Real.sqrt (N_ji : ℝ)) *
                  ∑ q ∈ Finset.univ.filter (fun q : Fin S_j => (eJ.symm q).1 = i'),
                    (signVal ((depGet j.val hj pref) l q).1 +
                      cellMidpoint (max 1 (Nat.ceil (Real.sqrt ((if j.val = 0 then (cbun.circ (cbun.grp (eJ.symm q).1)).L else L_u : ℕ) : ℝ) / u_k))) ((depGet j.val hj pref) l q).2)
              else 0) ⟨k', hk_lt⟩ i| ≤
            64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
          rw [hfn_eq]
          refine hfield_ext.trans ?_
          have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu, hu_le1]
          have hmr : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmle
          have hmu : (m : ℝ) * u ^ 2 ≤ (m_max : ℝ) := by nlinarith only [hmr, hu2, Nat.cast_nonneg (α := ℝ) m]
          have hfac : 0 ≤ 64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by positivity
          have hnum : 64 * (m : ℝ) * u ^ 2 * (s_a : ℝ) * Real.sqrt (L_max : ℝ) ≤
              64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by
            calc 64 * (m : ℝ) * u ^ 2 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)
                = ((m : ℝ) * u ^ 2) * (64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)) := by ring
              _ ≤ (m_max : ℝ) * (64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)) := mul_le_mul_of_nonneg_right hmu hfac
              _ = 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by ring
          exact div_le_div_of_nonneg_right hnum ht_min_pos.le
        have hlam := hlam_le2 hu hu_le1 hL_u_pos
        have hmr : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmle
        have hpart2 : |2 * u / Real.sqrt (L_u : ℝ)| * (m : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
          have h1 := mul_le_mul hlam hmr (Nat.cast_nonneg _) (by norm_num)
          linarith only [h1, Nat.cast_nonneg (α := ℝ) m_max]
        dsimp only [D_max]; linarith only [hl1, hpart2]
      have hrep := rtCostedRepeat_props (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τs)
        (W := W_slot + W_off + m_max * L_max + 1) (Q := 2 * n) fun τsh => by
        obtain ⟨τm, τcm, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τsh
        have hmP := rtMultiSlotStepCosted_props sk hm cbun.hk cbun.P_pos _ cbun.P_pos _ hα p_bits
          hL_u hmle (by omega) hk2n hD_step τm
        have hmW : CostedBatchProtocol.transcriptWork τm ≤ W_slot := hmP.1
        have hcw := CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
          (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).1) τcm
        have hcq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
          (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).2.1.le) τcm
        have hco := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _
          (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).2.2.le) τcm
        have hS : (∑ i : Fin m, if k' = 0 then (cbun.circ (cbun.grp i)).L else pauliSlotCount m cbun.k u) ≤ m_max * L_max := hSfn_le k'
        exact ⟨hw.trans_le ((Nat.add_le_add hmW hcw).trans (by omega)),
          hq.trans_le (max_le hmP.2.1 (hcq.trans (max_le (Nat.zero_le _) (Nat.zero_le _)))),
          ho.trans (Nat.eq_zero_of_le_zero ((Nat.add_le_add hmP.2.2.le hco).trans (by omega)))⟩
      have hpred_le : (if k' - 1 = 0 then rotStep (pauliR a) 1 * pauliB a else pauliB a) *
            (∑ i : Fin m, if k' - 1 = 0 then (cbun.circ (cbun.grp i)).L else L_u) +
            (1 * rotStep (pauliR a) 1) * m ≤
          pauliB a * (m_max * L_max + s_a * m_max) + (if k' = 1 then pauliN a * (m_max * L_max) else 0) := by
        have hSprev := hSfn_le (k' - 1)
        have hsm : (1 * rotStep (pauliR a) 1) * m ≤ pauliB a * (s_a * m_max) := by
          have h1 : (1 * rotStep (pauliR a) 1) * m = s_a * m := by simp [s_a, pauliS]
          rw [h1]
          exact (Nat.mul_le_mul_left s_a hmle).trans (Nat.le_mul_of_pos_left _ hB1)
        by_cases hk1 : k' = 1
        · have hsub0 : k' - 1 = 0 := by omega
          simp only [hk1, ↓reduceIte]
          have hN_mul : (rotStep (pauliR a) 1 * pauliB a) * (∑ i : Fin m, (cbun.circ (cbun.grp i)).L) ≤
              pauliN a * (m_max * L_max) := Nat.mul_le_mul_left _ (by simpa [hsub0] using hSprev)
          have hB_le : pauliB a * (s_a * m_max) ≤ pauliB a * (m_max * L_max + s_a * m_max) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        · have hsub0 : k' - 1 ≠ 0 := by omega
          simp only [hk1, hsub0, ↓reduceIte, add_zero]
          have hB_mul : pauliB a * (∑ i : Fin m, L_u) ≤ pauliB a * (m_max * L_max) :=
            Nat.mul_le_mul_left _ (by simpa [hsub0] using hSprev)
          have hexp : pauliB a * (m_max * L_max + s_a * m_max) =
              pauliB a * (m_max * L_max) + pauliB a * (s_a * m_max) := by ring
          omega
      have hwR : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τs) ≤
          pauliB a * (W_slot + W_off + m_max * L_max + 1) := by simpa only [hk0, ↓reduceIte] using hrep.1
      have hqR := hrep.2.1
      have hoR := hrep.2.2
      dsimp only [L_u] at hpred_le
      refine ⟨?_, ?_, by omega⟩
      · have hexp : pauliB a * (W_slot + W_off + m_max * L_max + 1) + pauliB a * (m_max * L_max + s_a * m_max) =
            pauliB a * (W_slot + W_off + 2 * m_max * L_max + s_a * m_max + 1) := by ring
        omega
      · rw [hqa]; exact max_le (Nat.zero_le _) hqR
    · revert τs
      dsimp only [rtOneTransitionStepCosted]
      rw [dite_eq_right hk0, dite_eq_right hk_lt]
      simp only [hk0, ↓reduceIte]
      intro τs
      have hrep := rtCostedRepeat_props τs (W := W_off + m_max * L_max + 1) (Q := 2 * n) fun τsh => by
        have hw := CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _ (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).1) τsh
        have hq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _ (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).2.1.le) τsh
        have ho := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _ (fun t => (hoff_le k' _ _ (fun q => hMfn_le k' _) t).2.2.le) τsh
        have hS : (∑ i : Fin m, if k' = 0 then (cbun.circ (cbun.grp i)).L else pauliSlotCount m cbun.k u) ≤ m_max * L_max := hSfn_le k'
        exact ⟨by omega, hq.trans (max_le (Nat.zero_le _) (Nat.zero_le _)), Nat.eq_zero_of_le_zero ho⟩
      have hwR : CostedBatchProtocol.transcriptWork τs ≤ pauliB a * (W_off + m_max * L_max + 1) := by
        simpa only [hk0, ↓reduceIte] using hrep.1
      have hle : pauliB a * (W_off + m_max * L_max + 1) ≤
          pauliB a * (W_slot + W_off + 2 * m_max * L_max + s_a * m_max + 1) :=
        Nat.mul_le_mul_left _ (by have : m_max * L_max ≤ 2 * m_max * L_max := Nat.mul_le_mul_right L_max (by omega); omega)
      exact ⟨by omega, hrep.2.1, hrep.2.2⟩

private lemma rtOneTransitionCosted_props (sk : SolovayKitaevSpec) {n m G m_max L_max M_max : ℕ}
    (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledSavedGroupBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hmle : m ≤ m_max) (hk2n : 4 * cbun.k + n ≤ 2 * n)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_le1 : u ≤ 1)
    (hL_u : pauliSlotCount m cbun.k u ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hgrp : ∀ g : Fin G, cbun.mGrp g ≤ m_max ∧ (cbun.circ g).L ≤ L_max ∧
      (cbun.circ g).nMix ≤ pauliS a ∧ (cbun.circ g).u ≤ 1 ∧
      ∀ j : Fin (cbun.circ g).nMix,
        ∑ r : Fin (cbun.mGrp g), |(cbun.circ g).fieldCoeffs j r| ≤
          64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min) :
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let R_max := rtRMax D_max α_step
    let S_sk := rtSsk sk m_max D_max α_step
    let W_u := rtWorkUnit n m_max s_a L_max M_max R_max S_sk p_bits
    ∀ τ : (rtOneTransitionCosted sk hm a u hu E ha_pos ha_le ha_pow cbun p_pos z_prev hα hα p_bits).Transcript,
      CostedBatchProtocol.transcriptWork τ ≤
        G * pauliN a * W_u +
        pauliN a * (L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1) +
          2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3) +
        2 * pauliV a E * W_u ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
      (∀ j : Fin (CostedBatchProtocol.transcriptOut τ).outCircuit.nMix,
        ∑ r : Fin m, |(CostedBatchProtocol.transcriptOut τ).outCircuit.fieldCoeffs j r| ≤
          64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min) ∧
      (CostedBatchProtocol.transcriptOut τ).outCircuit.L = pauliSlotCount m cbun.k u ∧
      (CostedBatchProtocol.transcriptOut τ).outCircuit.nMix = s_a ∧
      (CostedBatchProtocol.transcriptOut τ).outCircuit.k = cbun.k ∧
      (CostedBatchProtocol.transcriptOut τ).outCircuit.u = u ∧
      (∀ i : Fin m, (CostedBatchProtocol.transcriptOut τ).passed i =
        decide (p_pos i / 2 ≤ |(CostedBatchProtocol.transcriptOut τ).zNew i|)) := by
  intro s_a D_max R_max S_sk W_u τ
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hR1 : 1 ≤ pauliR a := hpb.1
  have hs1 : 1 ≤ s_a := (rotStep_bounds hR1 zero_lt_one le_rfl).1
  have hB1 : 1 ≤ pauliB a := le_max_left 1 _
  have hN_eq : pauliN a = s_a * pauliB a := rfl
  have hN1 : 1 ≤ pauliN a := Nat.mul_pos hs1 hB1
  have hs_le_N : s_a ≤ pauliN a := Nat.le_mul_of_pos_right s_a hB1
  have hVE1 : 1 ≤ pauliV a E := le_max_left 1 _
  let L_u := pauliSlotCount m cbun.k u
  let W_slot := L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1)
  let W_off := m_max * L_max * (M_max * p_bits + 2)
  let W_bell := s_a * p_bits + 1 + L_max * p_bits + 1 +
    L_max * (m_max + 1 + R_max * m_max * (8 * n + 2 * S_sk)) + p_bits + 8 * n + 2
  have hW_bell_le : W_bell + m_max * n + m_max + 1 ≤ 2 * W_u := by
    dsimp only [W_u, rtWorkUnit, W_bell, W_slot, W_off]; omega
  revert τ
  dsimp only [rtOneTransitionCosted]
  intro τ
  obtain ⟨τp, τc, hw_all, hq_all, ho_all, hout_all⟩ := rtCostedBind_transcript_decomp _ _ τ
  let stepCap : ℕ → ℕ := fun k' =>
    if k' = 0 then pauliN a * (G * W_u + W_off + m_max * L_max + 1)
    else pauliB a * (W_slot + W_off + 2 * m_max * L_max + s_a * m_max + 1) +
      (if k' = 1 then pauliN a * (m_max * L_max) else 0)
  have hstep := fun k' pref t => rtOneTransitionStepCosted_props sk hm a u hu ha_pos ha_le ha_pow
    cbun p_pos z_prev hα p_bits ht_min_pos hmle hk2n ht_bun ht_u hu_le1 hL_u hM_max hd0 hgrp k' pref t
  have hpathW := rtCostedDepPath_work_le (oneTransitionStepV a u cbun.toIdeal)
    (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hα p_bits) stepCap
    (fun k' pref t => (hstep k' pref t).1) (1 * rotStep (pauliR a) 1 + 1) τp
  have hpathQ := rtCostedDepPath_peakQubits_le (oneTransitionStepV a u cbun.toIdeal)
    (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hα p_bits) (2 * n)
    (fun k' pref t => (hstep k' pref t).2.1) (1 * rotStep (pauliR a) 1 + 1) τp
  have hpathO := rtCostedDepPath_oracleCalls_eq_zero (oneTransitionStepV a u cbun.toIdeal)
    (rtOneTransitionStepCosted sk hm a u hu cbun p_pos z_prev hα p_bits)
    (fun k' pref t => (hstep k' pref t).2.2) (1 * rotStep (pauliR a) 1 + 1) τp
  have hsum_step : ∑ k' ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1), stepCap k' =
      G * pauliN a * W_u +
      pauliN a * (W_slot + 2 * W_off + 4 * m_max * L_max + s_a * m_max + 2) := by
    rw [Finset.sum_range_succ']
    have hs_eq : 1 * rotStep (pauliR a) 1 = s_a := Nat.one_mul _
    rw [hs_eq]
    simp only [stepCap, ↓reduceIte, Nat.succ_ne_zero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1_sum : ∑ k' ∈ Finset.range s_a, (if k' + 1 = 1 then pauliN a * (m_max * L_max) else 0) =
        pauliN a * (m_max * L_max) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; rw [ite_eq_right (by omega)]
      · intro h0; exact absurd (Finset.mem_range.mpr hs1) h0
    rw [h1_sum, ← mul_assoc, ← hN_eq]
    ring
  let h_pref := CostedBatchProtocol.transcriptOut τp
  let C_out := compiledOneTransitionBuildCircuit a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h_pref
  have hCout_field : ∀ j : Fin C_out.nMix,
      ∑ r : Fin m, |C_out.fieldCoeffs j r| ≤ 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := by
    intro j
    have hL_bun_ideal : ∀ g : Fin G, (cbun.toIdeal.circ g).L ≤ L_max := fun g => (hgrp g).2.1
    have h1 := pauliFeedbackField_coeff_l1_le a u hu cbun.toIdeal p_pos z_prev hd0
      hR1 ht_min_pos ht_bun ht_u hL_bun_ideal hL_u h_pref ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_pos j.val)
    refine h1.trans ?_
    have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu, hu_le1]
    have hmr : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmle
    have hmu : (m : ℝ) * u ^ 2 ≤ (m_max : ℝ) := by nlinarith only [hmr, hu2, Nat.cast_nonneg (α := ℝ) m]
    have hfac : 0 ≤ 64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by positivity
    have hnum : 64 * (m : ℝ) * u ^ 2 * (s_a : ℝ) * Real.sqrt (L_max : ℝ) ≤
        64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by
      calc 64 * (m : ℝ) * u ^ 2 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)
          = ((m : ℝ) * u ^ 2) * (64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)) := by ring
        _ ≤ (m_max : ℝ) * (64 * (s_a : ℝ) * Real.sqrt (L_max : ℝ)) := mul_le_mul_of_nonneg_right hmu hfac
        _ = 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) := by ring
    exact div_le_div_of_nonneg_right hnum ht_min_pos.le
  have hCout_D : ∀ j : Fin C_out.nMix,
      (∑ r : Fin m, |C_out.fieldCoeffs j r|) + |C_out.lam| * (m : ℝ) / 2 ≤ D_max := by
    intro j
    have hlam : |C_out.lam| ≤ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (C_out.L : ℝ) := by
        have : (1 : ℝ) ≤ (C_out.L : ℝ) := by exact_mod_cast C_out.hL
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
      unfold CompiledPauliSavedCircuit.lam
      rw [abs_of_nonneg (by have := C_out.hu; positivity), div_le_iff₀ (by linarith only [hsq1])]
      have hCu : C_out.u = u := rfl
      rw [hCu]; nlinarith only [hu, hu_le1, hsq1]
    have hmr : (m : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hmle
    have hpart2 : |C_out.lam| * (m : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
      have h1 := mul_le_mul hlam hmr (Nat.cast_nonneg _) (by norm_num)
      linarith only [h1, Nat.cast_nonneg (α := ℝ) m_max]
    dsimp only [D_max]; linarith only [hCout_field j, hpart2]
  have hCout_nMix : C_out.nMix ≤ s_a := by
    change 1 * rotStep (pauliR a) 1 ≤ pauliS a; rw [Nat.one_mul]; rfl
  have hwc := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τc
  have hqc := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τc
  have hoc := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τc
  have houtc := CostedBatchProtocol.addEntryCost_transcriptOut _ 0 _ τc
  have hwm := CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
    (CostedBatchProtocol.costedRepeat_transcriptWork_le (pauliV a E) _
      (fun tb => (rtBellCompareCosted_props (s_a := s_a) sk hm C_out hα p_bits hmle hL_u hCout_nMix hCout_D tb).1))
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
  have hqm := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
    (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (pauliV a E) _
      (fun tb => (rtBellCompareCosted_props (s_a := s_a) sk hm C_out hα p_bits hmle hL_u hCout_nMix hCout_D tb).2.1))
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
  have hom := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _
    (CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le (pauliV a E) _
      (fun tb => (rtBellCompareCosted_props (s_a := s_a) sk hm C_out hα p_bits hmle hL_u hCout_nMix hCout_D tb).2.2.le))
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
  simp only [mul_zero] at hom
  have hbuild_le : pauliN a * (m * L_u) + (1 * rotStep (pauliR a) 1) * (1 * rotStep (pauliR a) 1) * m + 1 ≤
      pauliN a * (m_max * L_max + 2 * s_a * m_max + 1) := by
    have h1 : m * L_u ≤ m_max * L_max := Nat.mul_le_mul hmle hL_u
    have h2 : (1 * rotStep (pauliR a) 1) * (1 * rotStep (pauliR a) 1) * m = s_a * (s_a * m) := by
      simp [s_a, pauliS]; ring
    have h3 : s_a * (s_a * m) ≤ pauliN a * (s_a * m_max) :=
      Nat.mul_le_mul hs_le_N (Nat.mul_le_mul_left s_a hmle)
    have h4 : pauliN a * (m * L_u) ≤ pauliN a * (m_max * L_max) := Nat.mul_le_mul_left _ h1
    have h5 : pauliN a * (m_max * L_max + 2 * s_a * m_max + 1) =
        pauliN a * (m_max * L_max) + 2 * (pauliN a * (s_a * m_max)) + pauliN a := by ring
    omega
  have hbell_le : pauliV a E * W_bell + (pauliV a E * m * n + m + 1) ≤ 2 * pauliV a E * W_u := by
    have h1 : pauliV a E * m * n ≤ pauliV a E * (m_max * n) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hmle)
    have h2 : m + 1 ≤ pauliV a E * (m_max + 1) :=
      (Nat.add_le_add_right hmle 1).trans (Nat.le_mul_of_pos_left _ hVE1)
    have h3 : pauliV a E * W_bell + pauliV a E * (m_max * n) + pauliV a E * (m_max + 1) =
        pauliV a E * (W_bell + m_max * n + m_max + 1) := by ring
    have h4 : pauliV a E * (W_bell + m_max * n + m_max + 1) ≤ pauliV a E * (2 * W_u) :=
      Nat.mul_le_mul_left _ hW_bell_le
    have h5 : pauliV a E * (2 * W_u) = 2 * pauliV a E * W_u := by ring
    omega
  have hout_full := hout_all.trans (houtc.trans (rtCostedMap_transcriptOut _ _ 0 _ _))
  have hout_eq : (CostedBatchProtocol.transcriptOut τ).outCircuit = C_out := congrArg (·.outCircuit) hout_full
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hwc' : CostedBatchProtocol.transcriptWork τc =
        (pauliN a * (m * L_u) + (1 * rotStep (pauliR a) 1) * (1 * rotStep (pauliR a) 1) * m + 1) +
        CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc) := hwc
    have hwm' : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc) ≤
        pauliV a E * W_bell + (pauliV a E * m * n + m + 1) := hwm
    have hsum_add : pauliN a * (W_slot + 2 * W_off + 4 * m_max * L_max + s_a * m_max + 2) +
        pauliN a * (m_max * L_max + 2 * s_a * m_max + 1) =
        pauliN a * (W_slot + 2 * W_off + 5 * m_max * L_max + 3 * s_a * m_max + 3) := by ring
    dsimp only [W_slot, W_off] at hsum_step hsum_add
    exact hw_all.trans_le (by omega)
  · exact hq_all.trans_le (max_le hpathQ (hqc.trans_le (max_le (Nat.zero_le _) (hqm.trans (max_le le_rfl (Nat.zero_le _))))))
  · exact ho_all.trans (by rw [hpathO, zero_add, hoc]; exact Nat.eq_zero_of_le_zero hom)
  · rw [hout_eq]; exact hCout_field
  · rw [hout_eq]; rfl
  · rw [hout_eq]; exact Nat.one_mul _
  · rw [hout_eq]; rfl
  · rw [hout_eq]; rfl
  · intro i
    exact (congrArg (fun o : CompiledTransitionAttemptOut n m => o.passed i = decide (p_pos i / 2 ≤ |o.zNew i|)) hout_full).mpr rfl

/-- Costed quarter step mirroring `compiledRetryTreeQuarter`. -/
private noncomputable def rtRetryTreeQuarterCosted {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀) :
    CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2 :=
  if curSt.active.Nonempty then
    CostedBatchProtocol.costedBind (sub qIdx qFin qE curSt) fun o₁ =>
      let missSt : CompiledRetryTreeState n m₀ :=
        if hsub : o₁.missed ⊆ curSt.active then curSt.restrict o₁.missed hsub
        else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
      CostedBatchProtocol.costedMap (fun o₂ =>
        { passedState := o₁.passedState.merge o₂.passedState
          missed := o₂.missed
          voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
        (m₀ + 1) 0
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := curSt.zPrev }
            missed := ∅, voteSign := fun _ => none } 0 0

private lemma rtRetryTreeQuarterCosted_toProtocol {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledRetryTreeState n m₀) :
    (rtRetryTreeQuarterCosted sub qIdx qFin qE curSt).toProtocol =
      compiledRetryTreeQuarter (fun a b c d => (sub a b c d).toProtocol) qIdx qFin qE curSt := by
  dsimp only [rtRetryTreeQuarterCosted, compiledRetryTreeQuarter]
  split_ifs
  · rw [rt_toProtocol_costedBind]; congr 1; funext o₁
    rw [rt_toProtocol_costedMap]
    congr 1
  · rfl

/-- Costed 4-quarter recursive retry-tree sub-protocol mirroring `compiledRetryTreeSubProto`. -/
private noncomputable def rtRetryTreeSubCosted (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (r idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) → CompiledRetryTreeState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2
  | 0, idx, isFinal, E_end, cst =>
      let ν := 2 ^ R
      let H := ν ^ 2
      have hH1 : 1 ≤ H := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
      let t_cur := pauliScheduleStrength H m₀ a idx
      let t_next := pauliScheduleStrength H m₀ a (idx + 1)
      have ht_cur_pos : 0 < t_cur := by
        unfold t_cur pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      have ht_next_pos : 0 < t_next := by
        unfold t_next pauliScheduleStrength; split_ifs
        · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
        · exact mul_pos pauliC1_pos ha_pos
      if hne : cst.active.Nonempty then
        if hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t_cur) ∧
            (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) then
          have hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
          let eA := cst.active.pauliActiveOrder
          let cbun := cst.toBundle P_pos t_cur ht_cur_pos k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          let p_act : Fin cst.active.card → ℝ := fun q => p_pos (eA.symm q).1
          let z_act : Fin cst.active.card → ℝ := fun q => cst.zPrev (eA.symm q).1
          CostedBatchProtocol.costedBind (rtOneTransitionCosted sk hm_act a t_next ht_next_pos E_end
              ha_pos ha_le ha_pow cbun p_act z_act hαs hαp p_bits) fun out =>
            let passedSet : Finset (Fin m₀) :=
              cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := cst.active \ passedSet
            let nextSt : CompiledRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            if isFinal then
              let V_ν := pauliV a ν
              CostedBatchProtocol.costedMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome cst.active.card out.outCircuit.k) =>
                let voteFn : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    let rawSum : ℝ := ∑ s' : Fin V_ν, hashedYOut out.outCircuit.L (reads s') q
                    some (decide (0 ≤ out.zNew q * rawSum))
                  else none
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (V_ν * m₀ * out.outCircuit.L + 2 * m₀ + 1) 0
                (CostedBatchProtocol.costedRepeat V_ν (rtReadoutCosted sk hm_act out.outCircuit hαs p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none } (2 * m₀ + 1) 0
        else
          .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
                  missed := cst.active, voteSign := fun _ => none } 0 0
      else
        .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := cst.zPrev }
                missed := ∅, voteSign := fun _ => none } 0 0
  | r + 1, idx, isFinal, E_end, cst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let Q := rtRetryTreeQuarterCosted (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r)
      CostedBatchProtocol.costedBind (Q idx false kScale cst) fun o0 =>
      CostedBatchProtocol.costedBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
      CostedBatchProtocol.costedBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      CostedBatchProtocol.costedMap (fun o3 =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign })
        (m₀ + 1) 0
        (Q (idx + 3 * qLen) isFinal E_end o2.passedState)

private lemma rtRetryTreeSubCosted_toProtocol (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledRetryTreeState n m₀),
      (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r idx isFinal E_end cst).toProtocol =
        compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r idx isFinal E_end cst
  | 0, idx, isFinal, E_end, cst => by
      dsimp only [rtRetryTreeSubCosted, compiledRetryTreeSubProto]
      by_cases hne : cst.active.Nonempty
      · rw [dite_eq_left hne, dite_eq_left hne]
        by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
            (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
        · rw [dite_eq_left hwf, dite_eq_left hwf, rt_toProtocol_costedBind, rtOneTransitionCosted_toProtocol]
          congr 1; funext out
          cases isFinal
          · simp [CostedBatchProtocol.toProtocol]
          · simp only [↓reduceIte]
            rw [rt_toProtocol_costedMap, rt_toProtocol_costedRepeat]
            congr 1
        · rw [dite_eq_right hwf, dite_eq_right hwf]; rfl
      · rw [dite_eq_right hne, dite_eq_right hne]; rfl
  | r + 1, idx, isFinal, E_end, cst => by
      dsimp only [rtRetryTreeSubCosted, compiledRetryTreeSubProto]
      have hQ : ∀ a' b' c' d',
          (rtRetryTreeQuarterCosted (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r) a' b' c' d').toProtocol =
          compiledRetryTreeQuarter (compiledRetryTreeSubProto sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r) a' b' c' d' := by
        intro a' b' c' d'
        rw [rtRetryTreeQuarterCosted_toProtocol]
        congr 1; funext x y z w
        exact rtRetryTreeSubCosted_toProtocol sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits r x y z w
      rw [rt_toProtocol_costedBind, hQ]; congr 1; funext o0
      rw [rt_toProtocol_costedBind, hQ]; congr 1; funext o1
      rw [rt_toProtocol_costedBind, hQ]; congr 1; funext o2
      rw [rt_toProtocol_costedMap, hQ]

/-- Costed single round protocol mirroring `compiledPauliRoundProto`. -/
private noncomputable def rtPauliRoundCosted (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (_hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  let C₀ := compiledColdStartCircuit P_pos H a hH1 hm₀ ha_pos k hk
  let V_ν := pauliV a ν
  CostedBatchProtocol.costedBind
    (CostedBatchProtocol.costedRepeat V_ν (rtBellCompareCosted sk hm₀ C₀ hαp p_bits)) fun bellOuts =>
    let z₀ : Fin m₀ → ℝ := fun i =>
      (V_ν : ℝ)⁻¹ * ∑ s' : Fin V_ν, bellPauliSign (P_pos i) (bellOuts s') / 4
    let passed₀ : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
    let initSt : CompiledRetryTreeState n m₀ :=
      { active := passed₀
        groups := [⟨m₀, C₀⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm₀
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrev := z₀ }
    CostedBatchProtocol.addEntryCost (V_ν * m₀ * n + m₀ + 1) 0
      (CostedBatchProtocol.costedMap (fun o => { o with missed := missed₀ ∪ o.missed }) (m₀ + 1) 0
        (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits R 0 true ν initSt))

private lemma rtPauliRoundCosted_toProtocol (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos : Fin m₀ → ℝ)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (rtPauliRoundCosted sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits).toProtocol =
      compiledPauliRoundProto sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits := by
  dsimp only [rtPauliRoundCosted, compiledPauliRoundProto]
  rw [rt_toProtocol_costedBind, rt_toProtocol_costedRepeat]
  congr 1
  · congr 1; exact rtBellCompareCosted_toProtocol sk hm₀ _ hαp p_bits
  · funext bellOuts
    rw [CostedBatchProtocol.toProtocol_addEntryCost, rt_toProtocol_costedMap,
      rtRetryTreeSubCosted_toProtocol]

/-- Recurrence capacity for the 4-quarter retry tree (shared between base, inductive, and round bounds). -/
private def rtSubCap (a : ℝ) (R : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, G_in, isFinal, E_end =>
      G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a (2 ^ R) else 0
  | r + 1, G_in, isFinal, E_end =>
      (rtSubCap a R r G_in false (2 ^ (r + 1)) + rtSubCap a R r G_in false (2 ^ (r + 1))) +
      2 * (rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
      (rtSubCap a R r (2 ^ (r + 1)) isFinal E_end + rtSubCap a R r (2 ^ (r + 1)) isFinal E_end)

private lemma rtSubCap_bound (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) (R : ℕ) (hR : 2 ≤ R) :
    2 * pauliV a (2 ^ R) + rtSubCap a R R 1 true (2 ^ R) ≤ 11 * pauliN a * (2 ^ R) ^ 3 := by
  set ν := 2 ^ R with hν
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have h2V1 : 2 * pauliV a 1 ≤ pauliN a := hpb.2.2.2.2.1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hV_mul : ∀ E : ℕ, 1 ≤ E → pauliV a E ≤ E * pauliV a 1 := by
    intro E hE
    have hV1_pos : 1 ≤ pauliV a 1 := le_max_left 1 _
    change max 1 (Nat.ceil ((4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2)) ≤ E * pauliV a 1
    refine max_le (Nat.mul_pos hE hV1_pos) (Nat.ceil_le.mpr ?_)
    have h1 : (4096 : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a 1 : ℝ) := by
      have := (hpb.2.2.2.2.2.2 1 le_rfl).1; simpa using this
    have hmul : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (E : ℝ) * (pauliV a 1 : ℝ) := by
      rw [mul_comm (4096 : ℝ), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg E)
    push_cast; exact hmul
  have hsubCap_eq : ∀ (r G_in : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end →
      rtSubCap a R r G_in isFinal E_end ≤
        pauliN a * (2 ^ r) ^ 3 +
        3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
        (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + if isFinal then 2 ^ r * (ν * pauliV a 1) else 0) := by
    intro r; induction r with
    | zero =>
        intro G_in isFinal E_end hE
        have h1 : 2 * pauliV a E_end ≤ 2 * (E_end * pauliV a 1) := Nat.mul_le_mul_left 2 (hV_mul E_end hE)
        have h2 : pauliV a ν ≤ ν * pauliV a 1 := hV_mul ν (by omega)
        dsimp only [rtSubCap]; simp only [← hν]; split_ifs <;> simp <;> omega
    | succ r ih =>
        intro G_in isFinal E_end hE
        have hkpos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ 2 (by norm_num)
        have h0 := ih G_in false (2 ^ (r + 1)) hkpos
        have h1 := ih (2 ^ (r + 1)) false (2 ^ (r + 1)) hkpos
        have h3 := ih (2 ^ (r + 1)) isFinal E_end hE
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
        have hsum_split : ∑ j ∈ Finset.range (r + 1),
            8 ^ (r + 1 - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) =
            8 * (∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)) +
            (2 * 2 ^ (r + 1) * (2 ^ (r + 1) * pauliV a 1) + (2 ^ (r + 1)) ^ 2 * pauliN a) := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j hj => ?_
          have hlt := Finset.mem_range.mp hj
          rw [show r + 1 - (j + 1) = (r - (j + 1)) + 1 by omega, pow_succ', mul_assoc]
        have h8p : (2 ^ (r + 1)) ^ 3 = 8 * (2 ^ r) ^ 3 := by rw [pow_succ' 2 r, mul_pow]; ring
        have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        dsimp only [rtSubCap]
        split_ifs at h3 ⊢
        · calc _ ≤ 2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                4 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + 2 ^ r * (ν * pauliV a 1))) := by linarith only [h0, h1, h3]
            _ = _ := by rw [hsum_split, h8p, h2r]; ring
        · calc _ ≤ 2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * G_in * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                4 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (2 ^ (r + 1) * pauliV a 1))) +
                2 * (pauliN a * (2 ^ r) ^ 3 +
                  3 * ∑ j ∈ Finset.range r, 8 ^ (r - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) +
                  (2 ^ r * 2 ^ (r + 1) * pauliN a + 2 * 2 ^ r * (E_end * pauliV a 1) + 0)) := by linarith only [h0, h1, h3]
            _ = _ := by rw [hsum_split, h8p, h2r]; ring
  have hsc := hsubCap_eq R 1 true ν (by omega)
  simp only [↓reduceIte, mul_one] at hsc
  have hVν := hV_mul ν (by omega)
  have hterm_le : ∀ j ∈ Finset.range R,
      8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) ≤
      2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := by
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have hmid : 2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a ≤
        2 * ((2 ^ (j + 1)) ^ 2 * pauliN a) := by
      have hsq : 2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) = (2 ^ (j + 1)) ^ 2 * (2 * pauliV a 1) := by ring
      rw [hsq]
      have := Nat.mul_le_mul_left ((2 ^ (j + 1)) ^ 2) h2V1
      omega
    have hdiv_eq : 8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2 = ν ^ 3 / 2 ^ (j + 1) := by
      have hmul : 8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2 * 2 ^ (j + 1) = ν ^ 3 := by
        calc 8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2 * 2 ^ (j + 1)
            = 8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 3 := by ring
          _ = 8 ^ (R - (j + 1)) * 8 ^ (j + 1) := by
              congr 1; rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
          _ = 8 ^ ((R - (j + 1)) + (j + 1)) := (pow_add 8 _ _).symm
          _ = 8 ^ R := by congr 1; omega
          _ = ν ^ 3 := by dsimp only [ν]; rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      rw [← hmul, Nat.mul_div_cancel _ (pow_pos (by norm_num) _)]
    calc 8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a)
        ≤ 8 ^ (R - (j + 1)) * (2 * ((2 ^ (j + 1)) ^ 2 * pauliN a)) := Nat.mul_le_mul_left _ hmid
      _ = 2 * (pauliN a * (8 ^ (R - (j + 1)) * (2 ^ (j + 1)) ^ 2)) := by ring
      _ = 2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := by rw [hdiv_eq]
  have hsum_geo : ∑ j ∈ Finset.range R, ν ^ 3 / 2 ^ (j + 1) ≤ ν ^ 3 := by
    have hsum_r : (∑ j ∈ Finset.range R, (ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ) ≤ (ν ^ 3 : ℝ) := by
      have hgeom : ∑ j ∈ Finset.range R, ((1 / 2 : ℝ) ^ (j + 1)) ≤ 1 := by
        have h1 : ∑ j ∈ Finset.range R, ((1 / 2 : ℝ) ^ (j + 1)) =
            (1 / 2 : ℝ) * ∑ j ∈ Finset.range R, (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hring : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ R - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ R := by ring
        rw [hring]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ R := by positivity
        linarith only [hnn]
      calc (∑ j ∈ Finset.range R, (ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ)
          = ∑ j ∈ Finset.range R, ((ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ) := rfl
        _ ≤ ∑ j ∈ Finset.range R, (ν ^ 3 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hle : ((ν ^ 3 / 2 ^ (j + 1) : ℕ) : ℝ) ≤ ((ν ^ 3 : ℕ) : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ) :=
              Nat.cast_div_le
            exact hle.trans_eq (by rw [one_div, inv_pow, ← div_eq_mul_inv]; push_cast; rfl)
        _ = (ν ^ 3 : ℝ) * ∑ j ∈ Finset.range R, (1 / 2 : ℝ) ^ (j + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (ν ^ 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = (ν ^ 3 : ℝ) := mul_one _
    exact_mod_cast hsum_r
  have hsum_tot : ∑ j ∈ Finset.range R,
      8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) ≤
      2 * pauliN a * ν ^ 3 := by
    calc _ ≤ ∑ j ∈ Finset.range R, 2 * (pauliN a * (ν ^ 3 / 2 ^ (j + 1))) := Finset.sum_le_sum hterm_le
      _ = 2 * pauliN a * ∑ j ∈ Finset.range R, ν ^ 3 / 2 ^ (j + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * pauliN a * ν ^ 3 := Nat.mul_le_mul_left _ hsum_geo
  have hν_le_ν3 : ν ≤ ν ^ 3 := by
    have : 1 ≤ ν ^ 2 := by nlinarith only [hν4]
    nlinarith only [this, hν4]
  have hν2_le_ν3 : ν ^ 2 ≤ ν ^ 3 := by nlinarith only [hν4]
  have htail1 : 2 * pauliV a ν ≤ ν * pauliN a := by
    have h1 := Nat.mul_le_mul_left 2 hVν
    have h2 : 2 * (ν * pauliV a 1) = ν * (2 * pauliV a 1) := by ring
    have h3 := Nat.mul_le_mul_left ν h2V1
    omega
  have htail2 : 2 * ν * (ν * pauliV a 1) ≤ ν ^ 2 * pauliN a := by
    have h1 : 2 * ν * (ν * pauliV a 1) = ν ^ 2 * (2 * pauliV a 1) := by ring
    rw [h1]; exact Nat.mul_le_mul_left (ν ^ 2) h2V1
  have htail3 : ν * (ν * pauliV a 1) ≤ ν ^ 2 * pauliN a := by
    have h1 : ν * (ν * pauliV a 1) ≤ 2 * ν * (ν * pauliV a 1) := by
      rw [mul_assoc 2]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact h1.trans htail2
  have hνN1 : ν * pauliN a ≤ pauliN a * ν ^ 3 := by
    rw [mul_comm ν]; exact Nat.mul_le_mul_left _ hν_le_ν3
  have hνN2 : ν ^ 2 * pauliN a ≤ pauliN a * ν ^ 3 := by
    rw [mul_comm (ν ^ 2)]; exact Nat.mul_le_mul_left _ hν2_le_ν3
  have h3s : 3 * ∑ j ∈ Finset.range R,
      8 ^ (R - (j + 1)) * (2 * 2 ^ (j + 1) * (2 ^ (j + 1) * pauliV a 1) + (2 ^ (j + 1)) ^ 2 * pauliN a) ≤
      6 * (pauliN a * ν ^ 3) := by
    have h1 := Nat.mul_le_mul_left 3 hsum_tot
    rw [show 3 * (2 * pauliN a * ν ^ 3) = 6 * (pauliN a * ν ^ 3) by ring] at h1
    exact h1
  have h11 : 11 * pauliN a * ν ^ 3 = 11 * (pauliN a * ν ^ 3) := by ring
  simp only [← hν] at hsc
  omega

/-- Deterministic extended state invariant for `rtRetryTreeSubCosted` carrying `fieldCoeffs` `L^1` bounds. -/
private def rtTreeWf {n m₀ : ℕ} (m_max s_a L_max : ℕ) (t_min : ℝ) (p_pos : Fin m₀ → ℝ)
    (G_in : ℕ) (cst : CompiledRetryTreeState n m₀) : Prop :=
  cst.groups.length ≤ G_in ∧
  (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max ∧
    (cst.groups.get g).2.L ≤ L_max ∧
    (cst.groups.get g).2.nMix ≤ s_a ∧
    t_min ≤ (cst.groups.get g).2.u ∧ (cst.groups.get g).2.u ≤ 1 ∧
    ∀ j : Fin (cst.groups.get g).2.nMix,
      ∑ r : Fin (cst.groups.get g).1, |(cst.groups.get g).2.fieldCoeffs j r| ≤
        64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min) ∧
  (∀ i ∈ cst.active, |p_pos i / cst.zPrev i| ≤ 2)

private lemma rtTreeWf_restrict {n m₀ m_max s_a L_max G_in : ℕ} {t_min : ℝ} {p_pos : Fin m₀ → ℝ}
    {cst : CompiledRetryTreeState n m₀} (S : Finset (Fin m₀)) (hS : S ⊆ cst.active)
    (h : rtTreeWf m_max s_a L_max t_min p_pos G_in cst) :
    rtTreeWf m_max s_a L_max t_min p_pos G_in (cst.restrict S hS) :=
  ⟨h.1, h.2.1, fun i hi => h.2.2 i (hS hi)⟩

private lemma rtTreeWf_merge {n m₀ m_max s_a L_max G₁ G₂ : ℕ} {t_min : ℝ} {p_pos : Fin m₀ → ℝ}
    {cst₁ cst₂ : CompiledRetryTreeState n m₀}
    (h₁ : rtTreeWf m_max s_a L_max t_min p_pos G₁ cst₁)
    (h₂ : rtTreeWf m_max s_a L_max t_min p_pos G₂ cst₂) :
    rtTreeWf m_max s_a L_max t_min p_pos (G₁ + G₂) (cst₁.merge cst₂) := by
  refine ⟨by have := h₁.1; have := h₂.1; simp [CompiledRetryTreeState.merge]; omega, fun g => ?_, fun i hi => ?_⟩
  · by_cases hg : g.val < cst₁.groups.length
    · have hget : ((cst₁.merge cst₂).groups).get g = cst₁.groups.get ⟨g.val, hg⟩ := by
        dsimp only [CompiledRetryTreeState.merge]; exact List.getElem_append_left hg
      rw [hget]; exact h₁.2.1 ⟨g.val, hg⟩
    · have hg2 : g.val - cst₁.groups.length < cst₂.groups.length := by
        have hlen : (cst₁.merge cst₂).groups.length = cst₁.groups.length + cst₂.groups.length := List.length_append
        have hlt := g.isLt; omega
      have hget : ((cst₁.merge cst₂).groups).get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hg2⟩ := by
        dsimp only [CompiledRetryTreeState.merge]; exact List.getElem_append_right (Nat.le_of_not_lt hg)
      rw [hget]; exact h₂.2.1 ⟨g.val - cst₁.groups.length, hg2⟩
  · dsimp only [CompiledRetryTreeState.merge] at hi ⊢
    by_cases hi1 : i ∈ cst₁.active
    · rw [ite_eq_left hi1]; exact h₁.2.2 i hi1
    · rw [ite_eq_right hi1]; exact h₂.2.2 i ((Finset.mem_union.mp hi).resolve_left hi1)

private lemma rtTreeWf_empty {n m₀ m_max s_a L_max G_in : ℕ} {t_min : ℝ} {p_pos : Fin m₀ → ℝ}
    (zP : Fin m₀ → ℝ) :
    rtTreeWf m_max s_a L_max t_min p_pos G_in
      ({ active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
         assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := zP } : CompiledRetryTreeState n m₀) :=
  ⟨Nat.zero_le _, fun g => Fin.elim0 g, fun _ h => (Finset.notMem_empty _ h).elim⟩

/-- Base (`r = 0`) resource and invariant lemma for `rtRetryTreeSubCosted` (split out for fast compilation). -/
private lemma rtRetryTreeSubCosted_zero_props (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (hk2n : 4 * k + n ≤ 2 * n)
    (p_pos : Fin m₀ → ℝ) (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {m_max L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ a)
    (hL_max : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max)
    (idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (cst : CompiledRetryTreeState n m₀)
    (hwf_st : rtTreeWf m_max (pauliS a) L_max t_min p_pos G_in cst) :
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let W_u := rtWorkUnit n m_max s_a L_max M_max (rtRMax D_max α_step) (rtSsk sk m_max D_max α_step) p_bits
    ∀ τs : (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hα hα p_bits 0 idx isFinal E_end cst).Transcript,
      CostedBatchProtocol.transcriptWork τs ≤ rtSubCap a R 0 G_in isFinal E_end * W_u ∧
      CostedBatchProtocol.transcriptPeakQubits τs ≤ 2 * n ∧
      CostedBatchProtocol.transcriptOracleCalls τs = 0 ∧
      rtTreeWf m_max s_a L_max t_min p_pos 1 (CostedBatchProtocol.transcriptOut τs).passedState ∧
      (CostedBatchProtocol.transcriptOut τs).passedState.active ⊆ cst.active ∧
      (CostedBatchProtocol.transcriptOut τs).missed ⊆ cst.active := by
  intro s_a D_max W_u τs
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hs1 : 1 ≤ s_a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
  have hB1 : 1 ≤ pauliB a := le_max_left 1 _
  have hN1 : 1 ≤ pauliN a := Nat.mul_pos hs1 hB1
  set ν := 2 ^ R
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  have ht_bds : ∀ j : ℕ, t_min ≤ pauliScheduleStrength (ν ^ 2) m₀ a j ∧
      pauliScheduleStrength (ν ^ 2) m₀ a j ≤ pauliC1 * a := fun j => by
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    unfold pauliScheduleStrength; split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith only [ht0.1, ht_min_le, h1]
      · have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ν ^ 2) := pow_le_pow_right₀ (by norm_num) hlt.le
        nlinarith only [ht0.2.2.2.2.2, ht0.1, hpow]
    · exact ⟨ht_min_le.trans (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
        nlinarith only [ht0.1, ht0.2.2.2.2.2, h1]), le_rfl⟩
  have hphi_le1 : pauliC1 * a ≤ 1 := by unfold pauliC1; linarith only [ha_le]
  have ht_pos : ∀ j, 0 < pauliScheduleStrength (ν ^ 2) m₀ a j := fun j => lt_of_lt_of_le ht_min_pos (ht_bds j).1
  have hL_nxt : ∀ m' : ℕ, m' ≤ m₀ → pauliSlotCount m' k (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) ≤ L_max :=
    fun m' hm' => (pauliSlotCount_mono hk hm' (ht_pos (idx + 1)).le (ht_bds (idx + 1)).2).trans hL_max
  revert τs
  dsimp only [rtRetryTreeSubCosted]
  by_cases hne : cst.active.Nonempty
  · rw [dite_eq_left hne]
    by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength (ν ^ 2) m₀ a idx) ∧
        (∀ g : Fin cst.groups.length, (cst.groups.get g).2.k = k) ∧
        (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
        (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
          (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
          hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
    · rw [dite_eq_left hwf]
      intro τs
      have hm_act : 1 ≤ cst.active.card := Finset.Nonempty.card_pos hne
      have hm_act_le : cst.active.card ≤ m₀ := by simpa using Finset.card_le_univ cst.active
      let eA := cst.active.pauliActiveOrder
      let cbun := cst.toBundle P_pos (pauliScheduleStrength (ν ^ 2) m₀ a idx) (ht_pos idx) k hk
        hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
      let p_act : Fin cst.active.card → ℝ := fun q => p_pos (eA.symm q).1
      let z_act : Fin cst.active.card → ℝ := fun q => cst.zPrev (eA.symm q).1
      have hgrp_cbun : ∀ g : Fin cst.groups.length, cbun.mGrp g ≤ m_max ∧ (cbun.circ g).L ≤ L_max ∧
          (cbun.circ g).nMix ≤ s_a ∧ (cbun.circ g).u ≤ 1 ∧
          ∀ j : Fin (cbun.circ g).nMix,
            ∑ r : Fin (cbun.mGrp g), |(cbun.circ g).fieldCoeffs j r| ≤
              64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := fun g =>
        ⟨(hwf_st.2.1 g).1, (hwf_st.2.1 g).2.1, (hwf_st.2.1 g).2.2.1, (hwf_st.2.1 g).2.2.2.2.1, (hwf_st.2.1 g).2.2.2.2.2⟩
      have hd0_act : ∀ q : Fin cst.active.card, |p_act q / z_act q| ≤ 2 :=
        fun q => hwf_st.2.2 (eA.symm q).1 (eA.symm q).2
      obtain ⟨τt, τk, hw, hq, ho, hout⟩ := rtCostedBind_transcript_decomp _ _ τs
      have ht := rtOneTransitionCosted_props sk hm_act a
        (pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1)) (ht_pos (idx + 1)) E_end ha_pos ha_le ha_pow
        cbun p_act z_act hα p_bits ht_min_pos (hm_act_le.trans hm₀_le) hk2n
        (ht_bds idx).1 (ht_bds (idx + 1)).1 ((ht_bds (idx + 1)).2.trans hphi_le1)
        (hL_nxt cst.active.card hm_act_le) hM_max hd0_act hgrp_cbun τt
      let out := CostedBatchProtocol.transcriptOut τt
      have hCout_L : out.outCircuit.L ≤ L_max := ht.2.2.2.2.1.symm ▸ hL_nxt cst.active.card hm_act_le
      have hCout_nMix : out.outCircuit.nMix ≤ s_a := ht.2.2.2.2.2.1.le
      have hCout_k : 4 * out.outCircuit.k + n ≤ 2 * n := ht.2.2.2.2.2.2.1.symm ▸ hk2n
      have hCout_u1 : t_min ≤ out.outCircuit.u := ht.2.2.2.2.2.2.2.1.symm ▸ (ht_bds (idx + 1)).1
      have hCout_u2 : out.outCircuit.u ≤ 1 := ht.2.2.2.2.2.2.2.1.symm ▸ (ht_bds (idx + 1)).2.trans hphi_le1
      have hpassed_eq := ht.2.2.2.2.2.2.2.2
      have hnext_wf : rtTreeWf m_max s_a L_max t_min p_pos 1
          { active := cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            groups := [⟨cst.active.card, out.outCircuit⟩]
            hgrp_pos := fun g => by fin_cases g; exact hm_act
            assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
            zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i } := by
        refine ⟨by simp, fun g => by fin_cases g; exact ⟨hm_act_le.trans hm₀_le, hCout_L, hCout_nMix, hCout_u1, hCout_u2, ht.2.2.2.1⟩, fun i hi => ?_⟩
        have hi_act : i ∈ cst.active := (Finset.mem_filter.mp hi).1
        have htrue : out.passed (eA ⟨i, hi_act⟩) = true := by
          have hp := (Finset.mem_filter.mp hi).2; simpa [hi_act] using hp
        dsimp only; rw [dite_eq_left hi_act]
        have hge : p_act (eA ⟨i, hi_act⟩) / 2 ≤ |out.zNew (eA ⟨i, hi_act⟩)| := by
          rw [hpassed_eq] at htrue; exact of_decide_eq_true htrue
        have hpeq : p_act (eA ⟨i, hi_act⟩) = p_pos i := by dsimp only [p_act]; simp
        rw [hpeq] at hge
        have hzpos : 0 < |out.zNew (eA ⟨i, hi_act⟩)| := lt_of_lt_of_le (by have := hp_pos i; positivity) hge
        rw [abs_div, abs_of_pos (hp_pos i), div_le_iff₀ hzpos]; linarith only [hge]
      have hG : cst.groups.length * pauliN a * W_u ≤ G_in * pauliN a * W_u :=
        Nat.mul_le_mul_right W_u (Nat.mul_le_mul_right (pauliN a) hwf_st.1)
      have h56 : 5 * m_max * L_max ≤ 6 * m_max * L_max := Nat.mul_le_mul_right L_max (by omega)
      have h16 : m_max * L_max ≤ 6 * m_max * L_max := Nat.mul_le_mul_right L_max (by omega)
      have hk_props :
          CostedBatchProtocol.transcriptWork τk ≤ (if isFinal then pauliV a ν * W_u else 2 * m₀ + 1) ∧
          CostedBatchProtocol.transcriptPeakQubits τk ≤ 2 * n ∧
          CostedBatchProtocol.transcriptOracleCalls τk = 0 ∧
          rtTreeWf m_max s_a L_max t_min p_pos 1 (CostedBatchProtocol.transcriptOut τk).passedState ∧
          (CostedBatchProtocol.transcriptOut τk).passedState.active ⊆ cst.active ∧
          (CostedBatchProtocol.transcriptOut τk).missed ⊆ cst.active := by
        revert τk
        cases isFinal
        · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
          intro τk _ _ _ _
          exact ⟨(CostedBatchProtocol.transcriptWork_halt _ _ _ τk).le, Nat.zero_le _, rfl,
            hnext_wf, Finset.filter_subset _ _, Finset.sdiff_subset⟩
        · rw [ite_eq_left rfl, ite_eq_left rfl]
          intro τk _ _ _ _
          have hCout_D : ∀ j : Fin out.outCircuit.nMix,
              (∑ r : Fin cst.active.card, |out.outCircuit.fieldCoeffs j r|) + |out.outCircuit.lam| * (cst.active.card : ℝ) / 2 ≤ D_max := by
            intro j
            have hlam : |out.outCircuit.lam| ≤ 2 := by
              have hsq1 : (1 : ℝ) ≤ Real.sqrt (out.outCircuit.L : ℝ) := by
                have : (1 : ℝ) ≤ (out.outCircuit.L : ℝ) := by exact_mod_cast out.outCircuit.hL
                rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
              unfold CompiledPauliSavedCircuit.lam
              rw [abs_of_nonneg (by have := out.outCircuit.hu; positivity), div_le_iff₀ (by linarith only [hsq1])]
              nlinarith only [out.outCircuit.hu, hCout_u2, hsq1]
            have hmr : (cst.active.card : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_act_le.trans hm₀_le
            have hpart2 : |out.outCircuit.lam| * (cst.active.card : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
              have h1 := mul_le_mul hlam hmr (Nat.cast_nonneg _) (by norm_num)
              linarith only [h1, Nat.cast_nonneg (α := ℝ) m_max]
            dsimp only [D_max]; linarith only [ht.2.2.2.1 j, hpart2]
          have hrW := CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
            (CostedBatchProtocol.costedRepeat_transcriptWork_le (pauliV a ν) _
              (fun tr0 => (rtReadoutCosted_props sk hm_act out.outCircuit hα p_bits (hm_act_le.trans hm₀_le) hCout_L hCout_nMix hCout_k hCout_D tr0).1)) τk
          have hrQ := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
            (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (pauliV a ν) _
              (fun tr0 => (rtReadoutCosted_props sk hm_act out.outCircuit hα p_bits (hm_act_le.trans hm₀_le) hCout_L hCout_nMix hCout_k hCout_D tr0).2.1)) τk
          have hrO := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ _ 0 _
            (CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le (pauliV a ν) _
              (fun tr0 => (rtReadoutCosted_props sk hm_act out.outCircuit hα p_bits (hm_act_le.trans hm₀_le) hCout_L hCout_nMix hCout_k hCout_D tr0).2.2.le)) τk
          simp only [mul_zero] at hrO
          have hVν1 : 1 ≤ pauliV a ν := le_max_left 1 _
          have hread_fin : pauliV a ν * (s_a * p_bits + 1 +
                L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                  4 * m_max * p_bits + 18 * n + 1)) +
              (pauliV a ν * m₀ * out.outCircuit.L + 2 * m₀ + 1) ≤ pauliV a ν * W_u := by
            have h1 : pauliV a ν * m₀ * out.outCircuit.L ≤ pauliV a ν * (m_max * L_max) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hm₀_le hCout_L)
            have h2 : 2 * m₀ + 1 ≤ pauliV a ν * (2 * m_max + 1) :=
              (by omega : 2 * m₀ + 1 ≤ 2 * m_max + 1).trans (Nat.le_mul_of_pos_left _ hVν1)
            have h3 : (s_a * p_bits + 1 +
                L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                  4 * m_max * p_bits + 18 * n + 1)) +
                m_max * L_max + (2 * m_max + 1) ≤ W_u := by
              dsimp only [W_u, rtWorkUnit]; omega
            have h4 := Nat.mul_le_mul_left (pauliV a ν) h3
            have h5 : pauliV a ν * ((s_a * p_bits + 1 +
                L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                  4 * m_max * p_bits + 18 * n + 1)) +
                m_max * L_max + (2 * m_max + 1)) =
                pauliV a ν * (s_a * p_bits + 1 +
                  L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                    4 * m_max * p_bits + 18 * n + 1)) +
                pauliV a ν * (m_max * L_max) + pauliV a ν * (2 * m_max + 1) := by ring
            omega
          have hout_k := rtCostedMap_transcriptOut _ _ 0 _ τk
          refine ⟨hrW.trans hread_fin, hrQ.trans (max_le le_rfl (Nat.zero_le _)),
            Nat.eq_zero_of_le_zero hrO, ?_, ?_, ?_⟩
          · rw [hout_k]; exact hnext_wf
          · rw [hout_k]; exact Finset.filter_subset _ _
          · rw [hout_k]; exact Finset.sdiff_subset
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hW_le : CostedBatchProtocol.transcriptWork τt + CostedBatchProtocol.transcriptWork τk ≤
            rtSubCap a R 0 G_in isFinal E_end * W_u := by
          have htW : CostedBatchProtocol.transcriptWork τt ≤
              cst.groups.length * pauliN a * W_u +
              pauliN a * (L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                4 * m_max * p_bits + 18 * n + 1) +
                2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3) +
              2 * pauliV a E_end * W_u := ht.1
          have hkW := hk_props.1
          cases isFinal
          · simp only [Bool.false_eq_true, ↓reduceIte] at hkW
            have h2m : 2 * m₀ + 1 ≤ pauliN a * (2 * m_max + 1) :=
              (by omega : 2 * m₀ + 1 ≤ 2 * m_max + 1).trans (Nat.le_mul_of_pos_left _ hN1)
            have hmid_le : L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                4 * m_max * p_bits + 18 * n + 1) +
                2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3 + (2 * m_max + 1) ≤ W_u := by
              dsimp only [W_u, rtWorkUnit]; omega
            have hN_mid := Nat.mul_le_mul_left (pauliN a) hmid_le
            have hmul_add : pauliN a * (L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                  4 * m_max * p_bits + 18 * n + 1) +
                  2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3) +
                pauliN a * (2 * m_max + 1) =
                pauliN a * (L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                  4 * m_max * p_bits + 18 * n + 1) +
                  2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3 + (2 * m_max + 1)) := by ring
            have hW_exp : rtSubCap a R 0 G_in false E_end * W_u =
                G_in * pauliN a * W_u + pauliN a * W_u + 2 * pauliV a E_end * W_u := by
              dsimp only [rtSubCap]; simp; ring
            omega
          · simp only [↓reduceIte] at hkW
            have hmid_le : L_max * (rtRMax D_max α_step * (2 * m_max) * (16 * n + 2 * rtSsk sk m_max D_max α_step) +
                4 * m_max * p_bits + 18 * n + 1) +
                2 * (m_max * L_max * (M_max * p_bits + 2)) + 5 * m_max * L_max + 3 * s_a * m_max + 3 ≤ W_u := by
              dsimp only [W_u, rtWorkUnit]; omega
            have hN_mid := Nat.mul_le_mul_left (pauliN a) hmid_le
            have hW_exp : rtSubCap a R 0 G_in true E_end * W_u =
                G_in * pauliN a * W_u + pauliN a * W_u + 2 * pauliV a E_end * W_u + pauliV a ν * W_u := by
              dsimp only [rtSubCap]; simp [ν]; ring
            omega
        exact hw.trans_le hW_le
      · exact hq.trans_le (max_le ht.2.1 hk_props.2.1)
      · exact ho.trans (by rw [ht.2.2.1, hk_props.2.2.1])
      · rw [hout]; exact hk_props.2.2.2.1
      · rw [hout]; exact hk_props.2.2.2.2.1
      · rw [hout]; exact hk_props.2.2.2.2.2
    · rw [dite_eq_right hwf]; intro τs
      exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rtTreeWf_empty _, Finset.empty_subset _, Finset.Subset.rfl⟩
  · rw [dite_eq_right hne]; intro τs
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rtTreeWf_empty _, Finset.empty_subset _, Finset.empty_subset _⟩

/-- Generic quarter resource & invariant lemma (polymorphic over opaque `sub` for zero `whnf` blowup). -/
private lemma rtRetryTreeQuarterCosted_props {n m₀ m_max s_a L_max : ℕ} {t_min : ℝ} {p_pos : Fin m₀ → ℝ}
    (sub : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE Gq G_out W_sub Q_sub : ℕ) (qSt : CompiledRetryTreeState n m₀)
    (hwfq : rtTreeWf m_max s_a L_max t_min p_pos Gq qSt)
    (hsub : ∀ st, rtTreeWf m_max s_a L_max t_min p_pos Gq st →
      ∀ τ : (sub qIdx qFin qE st).Transcript,
        CostedBatchProtocol.transcriptWork τ ≤ W_sub ∧
        CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_sub ∧
        CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
        rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τ).passedState ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active ∧
        (CostedBatchProtocol.transcriptOut τ).missed ⊆ st.active) :
    ∀ τQ : (rtRetryTreeQuarterCosted sub qIdx qFin qE qSt).Transcript,
      CostedBatchProtocol.transcriptWork τQ ≤ W_sub + W_sub + (m₀ + 1) ∧
      CostedBatchProtocol.transcriptPeakQubits τQ ≤ Q_sub ∧
      CostedBatchProtocol.transcriptOracleCalls τQ = 0 ∧
      rtTreeWf m_max s_a L_max t_min p_pos (G_out + G_out) (CostedBatchProtocol.transcriptOut τQ).passedState ∧
      (CostedBatchProtocol.transcriptOut τQ).passedState.active ⊆ qSt.active ∧
      (CostedBatchProtocol.transcriptOut τQ).missed ⊆ qSt.active := by
  dsimp only [rtRetryTreeQuarterCosted]
  by_cases hne : qSt.active.Nonempty
  · rw [ite_eq_left hne]
    intro τQ
    obtain ⟨τ₁, τ₂, hw, hq, ho, hout⟩ := rtCostedBindMap_transcript_decomp _ _ _ (m₀ + 1) 0 τQ
    have h1 := hsub qSt hwfq τ₁
    have hwf_miss : rtTreeWf m_max s_a L_max t_min p_pos Gq
        (if hsub' : (CostedBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
          qSt.restrict (CostedBatchProtocol.transcriptOut τ₁).missed hsub'
          else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }) := by
      rw [dite_eq_left h1.2.2.2.2.2]; exact rtTreeWf_restrict _ h1.2.2.2.2.2 hwfq
    have h2 := hsub _ hwf_miss τ₂
    have hact_miss : (if hsub' : (CostedBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
        qSt.restrict (CostedBatchProtocol.transcriptOut τ₁).missed hsub'
        else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrev := qSt.zPrev }).active ⊆ qSt.active := by
      rw [dite_eq_left h1.2.2.2.2.2]; exact h1.2.2.2.2.2
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩
    · rw [hq]; exact max_le h1.2.1 (max_le h2.2.1 (Nat.zero_le _))
    · rw [hout]; exact rtTreeWf_merge h1.2.2.2.1 h2.2.2.2.1
    · rw [hout]; exact Finset.union_subset h1.2.2.2.2.1 (h2.2.2.2.2.1.trans hact_miss)
    · rw [hout]; exact h2.2.2.2.2.2.trans hact_miss
  · rw [ite_eq_right hne]
    intro τQ
    exact ⟨Nat.zero_le _, Nat.zero_le _, rfl, rtTreeWf_empty _, Finset.empty_subset _, Finset.empty_subset _⟩

/-- Generic 4-quarter chain resource & invariant lemma (polymorphic over opaque `Q` for instant elaboration). -/
private lemma rtRetryTree4Quarter_props {n m₀ m_max s_a L_max : ℕ} {t_min : ℝ} {p_pos : Fin m₀ → ℝ}
    (Q : ℕ → Bool → ℕ → CompiledRetryTreeState n m₀ → CostedBatchProtocol (QubitVec n) (CompiledRetryTreeOut n m₀) 2)
    (idx qLen kScale E_end G_out W0 W1 W2 W3 Q_sub : ℕ) (isFinal : Bool)
    (cst : CompiledRetryTreeState n m₀)
    (hQ0 : ∀ τ : (Q idx false kScale cst).Transcript,
      CostedBatchProtocol.transcriptWork τ ≤ W0 ∧ CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_sub ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
      rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τ).passedState ∧
      (CostedBatchProtocol.transcriptOut τ).passedState.active ⊆ cst.active ∧
      (CostedBatchProtocol.transcriptOut τ).missed ⊆ cst.active)
    (hQ1 : ∀ st, rtTreeWf m_max s_a L_max t_min p_pos G_out st →
      ∀ τ : (Q (idx + qLen) false kScale st).Transcript,
        CostedBatchProtocol.transcriptWork τ ≤ W1 ∧ CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_sub ∧
        CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
        rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τ).passedState ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active ∧
        (CostedBatchProtocol.transcriptOut τ).missed ⊆ st.active)
    (hQ2 : ∀ st, rtTreeWf m_max s_a L_max t_min p_pos G_out st →
      ∀ τ : (Q (idx + 2 * qLen) false kScale st).Transcript,
        CostedBatchProtocol.transcriptWork τ ≤ W2 ∧ CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_sub ∧
        CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
        rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τ).passedState ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active ∧
        (CostedBatchProtocol.transcriptOut τ).missed ⊆ st.active)
    (hQ3 : ∀ st, rtTreeWf m_max s_a L_max t_min p_pos G_out st →
      ∀ τ : (Q (idx + 3 * qLen) isFinal E_end st).Transcript,
        CostedBatchProtocol.transcriptWork τ ≤ W3 ∧ CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_sub ∧
        CostedBatchProtocol.transcriptOracleCalls τ = 0 ∧
        rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τ).passedState ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.active ⊆ st.active ∧
        (CostedBatchProtocol.transcriptOut τ).missed ⊆ st.active)
    (τs : (CostedBatchProtocol.costedBind (Q idx false kScale cst) fun o0 =>
      CostedBatchProtocol.costedBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
      CostedBatchProtocol.costedBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      CostedBatchProtocol.costedMap (fun o3 =>
        ({ passedState := o3.passedState
           missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
           voteSign := o3.voteSign } : CompiledRetryTreeOut n m₀)) (m₀ + 1) 0
        (Q (idx + 3 * qLen) isFinal E_end o2.passedState)).Transcript) :
    CostedBatchProtocol.transcriptWork τs ≤ W0 + W1 + W2 + W3 + (m₀ + 1) ∧
    CostedBatchProtocol.transcriptPeakQubits τs ≤ Q_sub ∧
    CostedBatchProtocol.transcriptOracleCalls τs = 0 ∧
    rtTreeWf m_max s_a L_max t_min p_pos G_out (CostedBatchProtocol.transcriptOut τs).passedState ∧
    (CostedBatchProtocol.transcriptOut τs).passedState.active ⊆ cst.active ∧
    (CostedBatchProtocol.transcriptOut τs).missed ⊆ cst.active := by
  obtain ⟨τ₀, τr1, hw0, hq0, ho0, hout0⟩ := rtCostedBind_transcript_decomp _ _ τs
  obtain ⟨τ₁, τr2, hw1, hq1, ho1, hout1⟩ := rtCostedBind_transcript_decomp _ _ τr1
  obtain ⟨τ₂, τ₃m, hw2, hq2, ho2, hout2⟩ := rtCostedBind_transcript_decomp _ _ τr2
  have h0 := hQ0 τ₀
  have h1 := hQ1 _ h0.2.2.2.1 τ₁
  have h2 := hQ2 _ h1.2.2.2.1 τ₂
  have h3_all := hQ3 _ h2.2.2.2.1
  have hw3 := CostedBatchProtocol.costedMap_transcriptWork_le _ (m₀ + 1) 0 _ (fun t => (h3_all t).1) τ₃m
  have hq3 := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ (m₀ + 1) 0 _ (fun t => (h3_all t).2.1) τ₃m
  have ho3 := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ (m₀ + 1) 0 _ (fun t => (h3_all t).2.2.1.le) τ₃m
  have hout3 := rtCostedMap_transcriptOut _ (m₀ + 1) 0 _ τ₃m
  have h3 := h3_all (CostedBatchProtocol.costedBindTranscriptEquiv _ _ τ₃m).1
  refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩
  · rw [hq0, hq1, hq2]
    exact max_le h0.2.1 (max_le h1.2.1 (max_le h2.2.1 (hq3.trans (max_le le_rfl (Nat.zero_le _)))))
  · rw [hout0, hout1, hout2, hout3]; exact h3.2.2.2.1
  · rw [hout0, hout1, hout2, hout3]; exact h3.2.2.2.2.1.trans (h2.2.2.2.2.1.trans (h1.2.2.2.2.1.trans h0.2.2.2.2.1))
  · rw [hout0, hout1, hout2, hout3]
    have hs0 := h0.2.2.2.2.1
    have hs1 := h1.2.2.2.2.1.trans hs0
    have hs2 := h2.2.2.2.2.1.trans hs1
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0.2.2.2.2.2
      (h1.2.2.2.2.2.trans hs0)) (h2.2.2.2.2.2.trans hs1)) (h3.2.2.2.2.2.trans hs2)

/-- Inductive resource and invariant lemma for `rtRetryTreeSubCosted` at arbitrary depth `r`. -/
private lemma rtRetryTreeSubCosted_props (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (hk2n : 4 * k + n ≤ 2 * n)
    (p_pos : Fin m₀ → ℝ) (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {m_max L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ a)
    (hL_max : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max) :
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let W_u := rtWorkUnit n m_max s_a L_max M_max (rtRMax D_max α_step) (rtSsk sk m_max D_max α_step) p_bits
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (cst : CompiledRetryTreeState n m₀),
      rtTreeWf m_max s_a L_max t_min p_pos G_in cst →
      ∀ τs : (rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hα hα p_bits r idx isFinal E_end cst).Transcript,
        CostedBatchProtocol.transcriptWork τs ≤ rtSubCap a R r G_in isFinal E_end * W_u + (8 ^ r - 1) * (m₀ + 1) ∧
        CostedBatchProtocol.transcriptPeakQubits τs ≤ 2 * n ∧
        CostedBatchProtocol.transcriptOracleCalls τs = 0 ∧
        rtTreeWf m_max s_a L_max t_min p_pos (2 ^ r) (CostedBatchProtocol.transcriptOut τs).passedState ∧
        (CostedBatchProtocol.transcriptOut τs).passedState.active ⊆ cst.active ∧
        (CostedBatchProtocol.transcriptOut τs).missed ⊆ cst.active := by
  intro s_a D_max W_u r
  induction r with
  | zero =>
      intro idx isFinal E_end G_in cst hwf_st τs
      have h0 := rtRetryTreeSubCosted_zero_props sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk hk2n
        p_pos hp_pos hα p_bits ht_min_pos hm₀_le ht_min_le hL_max hM_max idx isFinal E_end G_in cst hwf_st τs
      simpa using h0
  | succ r ih =>
      intro idx isFinal E_end G_in cst hwf_st τs
      let cSub := rtRetryTreeSubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk p_pos hα hα p_bits r
      let cQ := rtRetryTreeQuarterCosted cSub
      have h2pow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']; ring
      have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE Gq : ℕ) (qSt : CompiledRetryTreeState n m₀),
          rtTreeWf m_max s_a L_max t_min p_pos Gq qSt →
          ∀ τQ : (cQ qIdx qFin qE qSt).Transcript,
            CostedBatchProtocol.transcriptWork τQ ≤
              (rtSubCap a R r Gq qFin qE + rtSubCap a R r Gq qFin qE) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1) ∧
            CostedBatchProtocol.transcriptPeakQubits τQ ≤ 2 * n ∧
            CostedBatchProtocol.transcriptOracleCalls τQ = 0 ∧
            rtTreeWf m_max s_a L_max t_min p_pos (2 ^ (r + 1)) (CostedBatchProtocol.transcriptOut τQ).passedState ∧
            (CostedBatchProtocol.transcriptOut τQ).passedState.active ⊆ qSt.active ∧
            (CostedBatchProtocol.transcriptOut τQ).missed ⊆ qSt.active := by
        intro qIdx qFin qE Gq qSt hwfq τQ
        have hq := rtRetryTreeQuarterCosted_props cSub qIdx qFin qE Gq (2 ^ r)
          (rtSubCap a R r Gq qFin qE * W_u + (8 ^ r - 1) * (m₀ + 1)) (2 * n) qSt hwfq
          (fun st hst => ih qIdx qFin qE Gq st hst) τQ
        have hexpW : (rtSubCap a R r Gq qFin qE * W_u + (8 ^ r - 1) * (m₀ + 1)) +
            (rtSubCap a R r Gq qFin qE * W_u + (8 ^ r - 1) * (m₀ + 1)) + (m₀ + 1) =
            (rtSubCap a R r Gq qFin qE + rtSubCap a R r Gq qFin qE) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1) := by ring
        exact ⟨hq.1.trans_eq hexpW, hq.2.1, hq.2.2.1, h2pow ▸ hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      dsimp only [rtRetryTreeSubCosted] at τs ⊢
      have h4 := rtRetryTree4Quarter_props cQ idx (4 ^ r) (2 ^ (r + 1)) E_end (2 ^ (r + 1))
        ((rtSubCap a R r G_in false (2 ^ (r + 1)) + rtSubCap a R r G_in false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1))
        ((rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1))
        ((rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1))
        ((rtSubCap a R r (2 ^ (r + 1)) isFinal E_end + rtSubCap a R r (2 ^ (r + 1)) isFinal E_end) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1))
        (2 * n) isFinal cst
        (hQ_all idx false (2 ^ (r + 1)) G_in cst hwf_st)
        (fun st hst => hQ_all (idx + 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) st hst)
        (fun st hst => hQ_all (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) (2 ^ (r + 1)) st hst)
        (fun st hst => hQ_all (idx + 3 * 4 ^ r) isFinal E_end (2 ^ (r + 1)) st hst) τs
      have h8ge1 : 1 ≤ 8 ^ r := Nat.one_le_pow r 8 (by norm_num)
      have h8step : 4 * (2 * (8 ^ r - 1) + 1) + 1 ≤ 8 ^ (r + 1) - 1 := by
        have hpow : 8 ^ (r + 1) = 8 * 8 ^ r := pow_succ' 8 r
        omega
      have hsubCap_eq : rtSubCap a R (r + 1) G_in isFinal E_end =
          (rtSubCap a R r G_in false (2 ^ (r + 1)) + rtSubCap a R r G_in false (2 ^ (r + 1))) +
          (rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
          (rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
          (rtSubCap a R r (2 ^ (r + 1)) isFinal E_end + rtSubCap a R r (2 ^ (r + 1)) isFinal E_end) := by
        dsimp only [rtSubCap]; ring
      refine ⟨?_, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2⟩
      have h8mul := Nat.mul_le_mul_right (m₀ + 1) h8step
      have hW_lin : ((rtSubCap a R r G_in false (2 ^ (r + 1)) + rtSubCap a R r G_in false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1)) +
          ((rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1)) +
          ((rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1)) + rtSubCap a R r (2 ^ (r + 1)) false (2 ^ (r + 1))) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1)) +
          ((rtSubCap a R r (2 ^ (r + 1)) isFinal E_end + rtSubCap a R r (2 ^ (r + 1)) isFinal E_end) * W_u + (2 * (8 ^ r - 1) + 1) * (m₀ + 1)) +
          (m₀ + 1) =
          rtSubCap a R (r + 1) G_in isFinal E_end * W_u + (4 * (2 * (8 ^ r - 1) + 1) + 1) * (m₀ + 1) := by
        rw [hsubCap_eq]; ring
      have hw4 := h4.1
      omega

private lemma rtPauliRoundCosted_props (sk : SolovayKitaevSpec) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (hk2n : 4 * k + n ≤ 2 * n) (p_pos : Fin m₀ → ℝ)
    (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {m_max L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ a)
    (hL_max : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max) :
    let ν := 2 ^ R
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let W_u := rtWorkUnit n m_max s_a L_max M_max (rtRMax D_max α_step) (rtSsk sk m_max D_max α_step) p_bits
    ∀ τ : (rtPauliRoundCosted sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hα hα p_bits).Transcript,
      CostedBatchProtocol.transcriptWork τ ≤ 11 * pauliN a * ν ^ 3 * (W_u + m_max + 1) ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  intro ν s_a D_max W_u τ
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hs1 : 1 ≤ s_a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
  have hB1 : 1 ≤ pauliB a := le_max_left 1 _
  have hN1 : 1 ≤ pauliN a := Nat.mul_pos hs1 hB1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (by omega)
  have hphi_le1 : pauliC1 * a ≤ 1 := by unfold pauliC1; linarith only [ha_le]
  revert τ
  dsimp only [rtPauliRoundCosted]
  intro τ
  obtain ⟨τb, τa, hw_all, hq_all, ho_all, _⟩ := rtCostedBind_transcript_decomp _ _ τ
  let C₀ := compiledColdStartCircuit P_pos (ν ^ 2) a hH1 hm₀ ha_pos k hk
  have hC₀_L : C₀.L ≤ L_max := by
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    have hle : pauliStartStrength (ν ^ 2) m₀ a ≤ pauliC1 * a := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
      nlinarith only [ht0.1, ht0.2.2.2.2.2, h1]
    exact (pauliSlotCount_mono hk le_rfl ht0.1.le hle).trans hL_max
  have hC₀_u2 : C₀.u ≤ 1 := by
    change pauliStartStrength (ν ^ 2) m₀ a ≤ 1
    have ht0 := pauliStartStrength_spec hH1 hm₀ ha_pos
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
    nlinarith only [ht0.1, ht0.2.2.2.2.2, h1, hphi_le1]
  have hC₀_D : ∀ j : Fin C₀.nMix,
      (∑ r : Fin m₀, |C₀.fieldCoeffs j r|) + |C₀.lam| * (m₀ : ℝ) / 2 ≤ D_max := by
    intro j
    have hf0 : ∑ r : Fin m₀, |C₀.fieldCoeffs j r| = 0 := by simp [C₀, compiledColdStartCircuit]
    have hlam : |C₀.lam| ≤ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (C₀.L : ℝ) := by
        have : (1 : ℝ) ≤ (C₀.L : ℝ) := by exact_mod_cast C₀.hL
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
      unfold CompiledPauliSavedCircuit.lam
      rw [abs_of_nonneg (by have := C₀.hu; positivity), div_le_iff₀ (by linarith only [hsq1])]
      nlinarith only [C₀.hu, hC₀_u2, hsq1]
    have hmr : (m₀ : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm₀_le
    have hpart2 : |C₀.lam| * (m₀ : ℝ) / 2 ≤ 2 * (m_max : ℝ) := by
      have h1 := mul_le_mul hlam hmr (Nat.cast_nonneg _) (by norm_num)
      linarith only [h1, Nat.cast_nonneg (α := ℝ) m_max]
    rw [hf0, zero_add]
    dsimp only [D_max]
    linarith only [hpart2, show 0 ≤ 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min by positivity]
  have hbW := CostedBatchProtocol.costedRepeat_transcriptWork_le (pauliV a ν) _
    (fun tb0 => (rtBellCompareCosted_props sk hm₀ C₀ hα p_bits hm₀_le hC₀_L hs1 hC₀_D tb0).1) τb
  have hbQ := CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (pauliV a ν) _
    (fun tb0 => (rtBellCompareCosted_props sk hm₀ C₀ hα p_bits hm₀_le hC₀_L hs1 hC₀_D tb0).2.1) τb
  have hbO := CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le (pauliV a ν) _
    (fun tb0 => (rtBellCompareCosted_props sk hm₀ C₀ hα p_bits hm₀_le hC₀_L hs1 hC₀_D tb0).2.2.le) τb
  simp only [mul_zero] at hbO
  have hwa := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τa
  have hqa := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τa
  have hoa := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τa
  let z₀ : Fin m₀ → ℝ := fun i =>
    (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (CostedBatchProtocol.transcriptOut τb s') / 4
  have hC₀_fc : ∀ j : Fin C₀.nMix, ∑ r : Fin m₀, |C₀.fieldCoeffs j r| ≤
      64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min := fun j => by
    have h0 : ∑ r : Fin m₀, |C₀.fieldCoeffs j r| = 0 := by
      change ∑ r : Fin m₀, |(0 : ℝ)| = 0; simp
    rw [h0]; positivity
  have hinit_wf : rtTreeWf m_max s_a L_max t_min p_pos 1
      { active := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
        groups := [⟨m₀, C₀⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm₀
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrev := z₀ } := by
    refine ⟨by simp, fun g => by fin_cases g; exact ⟨hm₀_le, hC₀_L, hs1, ht_min_le, hC₀_u2, hC₀_fc⟩, fun i hi => ?_⟩
    have hge : p_pos i / 2 ≤ |z₀ i| := (Finset.mem_filter.mp hi).2
    have hzpos : 0 < |z₀ i| := lt_of_lt_of_le (by have := hp_pos i; positivity) hge
    rw [abs_div, abs_of_pos (hp_pos i), div_le_iff₀ hzpos]; linarith only [hge]
  have hsub := rtRetryTreeSubCosted_props sk P_pos R a ha_pos ha_le ha_pow hm₀ k hk hk2n
    p_pos hp_pos hα p_bits ht_min_pos hm₀_le ht_min_le hL_max hM_max R 0 true ν 1 _ hinit_wf
  have hwm := CostedBatchProtocol.costedMap_transcriptWork_le _ (m₀ + 1) 0 _ (fun t => (hsub t).1)
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τa)
  have hqm := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ (m₀ + 1) 0 _ (fun t => (hsub t).2.1)
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τa)
  have hom := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ (m₀ + 1) 0 _ (fun t => (hsub t).2.2.1.le)
    (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τa)
  have hVν1 : 1 ≤ pauliV a ν := le_max_left 1 _
  have hbell_init : pauliV a ν * (s_a * p_bits + 1 + L_max * p_bits + 1 +
        L_max * (m_max + 1 + rtRMax D_max α_step * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_step)) +
        p_bits + 8 * n + 2) +
      (pauliV a ν * m₀ * n + m₀ + 1) ≤ 2 * pauliV a ν * W_u := by
    have h1 : pauliV a ν * m₀ * n ≤ pauliV a ν * (m_max * n) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hm₀_le)
    have h2 : m₀ + 1 ≤ pauliV a ν * (m_max + 1) :=
      (Nat.add_le_add_right hm₀_le 1).trans (Nat.le_mul_of_pos_left _ hVν1)
    have h3 : (s_a * p_bits + 1 + L_max * p_bits + 1 +
        L_max * (m_max + 1 + rtRMax D_max α_step * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_step)) +
        p_bits + 8 * n + 2) + m_max * n + (m_max + 1) ≤ 2 * W_u := by
      dsimp only [W_u, rtWorkUnit]; omega
    have h4 := Nat.mul_le_mul_left (pauliV a ν) h3
    have h5 : pauliV a ν * (2 * W_u) = 2 * pauliV a ν * W_u := by ring
    have h6 : pauliV a ν * ((s_a * p_bits + 1 + L_max * p_bits + 1 +
        L_max * (m_max + 1 + rtRMax D_max α_step * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_step)) +
        p_bits + 8 * n + 2) + m_max * n + (m_max + 1)) =
        pauliV a ν * (s_a * p_bits + 1 + L_max * p_bits + 1 +
          L_max * (m_max + 1 + rtRMax D_max α_step * m_max * (8 * n + 2 * rtSsk sk m_max D_max α_step)) +
          p_bits + 8 * n + 2) +
        pauliV a ν * (m_max * n) + pauliV a ν * (m_max + 1) := by ring
    omega
  have hcap11 := rtSubCap_bound a ha_pos ha_le ha_pow R hR
  have h8R : 8 ^ R = ν ^ 3 := by
    dsimp only [ν]; rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have h8R_ge1 : 1 ≤ ν ^ 3 := Nat.one_le_pow 3 ν (by omega)
  have htail_m : (8 ^ R - 1) * (m₀ + 1) + (m₀ + 1) ≤ 11 * pauliN a * ν ^ 3 * (m_max + 1) := by
    rw [h8R]
    have h1 : (ν ^ 3 - 1) * (m₀ + 1) + (m₀ + 1) = ν ^ 3 * (m₀ + 1) := by
      calc (ν ^ 3 - 1) * (m₀ + 1) + (m₀ + 1) = (ν ^ 3 - 1 + 1) * (m₀ + 1) := by ring
        _ = ν ^ 3 * (m₀ + 1) := by rw [Nat.sub_add_cancel h8R_ge1]
    rw [h1]
    have h2 : ν ^ 3 ≤ 11 * pauliN a * ν ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
    exact Nat.mul_le_mul h2 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hwa' : CostedBatchProtocol.transcriptWork τa = (pauliV a ν * m₀ * n + m₀ + 1) +
        CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τa) := hwa
    have hwm' : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τa) ≤
        rtSubCap a R R 1 true ν * W_u + (8 ^ R - 1) * (m₀ + 1) + (m₀ + 1) := hwm
    have hmul11 : (2 * pauliV a ν + rtSubCap a R R 1 true ν) * W_u ≤ 11 * pauliN a * ν ^ 3 * W_u :=
      Nat.mul_le_mul_right W_u hcap11
    have hdist1 : 2 * pauliV a ν * W_u + rtSubCap a R R 1 true ν * W_u =
        (2 * pauliV a ν + rtSubCap a R R 1 true ν) * W_u := by ring
    have hdist2 : 11 * pauliN a * ν ^ 3 * (W_u + m_max + 1) =
        11 * pauliN a * ν ^ 3 * W_u + 11 * pauliN a * ν ^ 3 * (m_max + 1) := by ring
    exact hw_all.trans_le (by omega)
  · exact hq_all.trans_le (max_le hbQ (hqa.trans_le (max_le (Nat.zero_le _) (hqm.trans (max_le le_rfl (Nat.zero_le _))))))
  · exact ho_all.trans (by rw [Nat.eq_zero_of_le_zero hbO, zero_add, hoa]; exact Nat.eq_zero_of_le_zero hom)

/-- Costed weighted-voting loop mirroring `compiledPauliVotingLoopProto`. -/
private noncomputable def rtPauliVotingLoopCosted (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    (tLeft : ℕ) → (voteCounts : Fin (max 2 L) → ℕ) →
      CostedBatchProtocol (QubitVec n) (Fin tLeft → Fin L → Option Bool) 2
  | 0, _ => .halt Fin.elim0 0 0
  | tLeft + 1, voteCounts =>
      let M₀ := max 2 L
      let ν := 2 ^ R
      let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * (ν : ℤ)))
      let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      if hm₀ : 1 ≤ m₀ then
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1
          if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        CostedBatchProtocol.addEntryCost (2 * M₀ + L + 1) 0
          (CostedBatchProtocol.costedBind
            (rtPauliRoundCosted sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk p_pos hαs hαp p_bits) fun roundOut =>
            let roundVote : Fin L → Option Bool := fun l =>
              if hl : l.val < M₀ then
                let i : Fin M₀ := ⟨l.val, hl⟩
                if hr : 0 < r_cnt i then roundOut.voteSign (ePos ⟨i, ⟨0, hr⟩⟩)
                else none
              else none
            let nextCounts : Fin M₀ → ℕ := fun i =>
              voteCounts i +
                if (if hi : i.val < L then
                      if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                    else true) then 1 else 0
            CostedBatchProtocol.costedMap (fun rest => Fin.cons roundVote rest) (2 * M₀ + L + 1) 0
              (rtPauliVotingLoopCosted sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft nextCounts))
      else
        .halt (fun _ _ => none) (2 * M₀ + L + 1) 0

private lemma rtPauliVotingLoopCosted_toProtocol (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_slot α_pulse : ℝ} (hαs : 0 < α_slot) (hαp : 0 < α_pulse) (p_bits : ℕ) :
    ∀ (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ),
      (rtPauliVotingLoopCosted sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft voteCounts).toProtocol =
        compiledPauliVotingLoopProto sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hαs hαp p_bits tLeft voteCounts
  | 0, _ => rfl
  | tLeft + 1, voteCounts => by
      dsimp only [rtPauliVotingLoopCosted, compiledPauliVotingLoopProto]
      split_ifs with hm₀
      · rw [CostedBatchProtocol.toProtocol_addEntryCost, rt_toProtocol_costedBind, rtPauliRoundCosted_toProtocol]
        congr 1; funext roundOut
        rw [rt_toProtocol_costedMap, rtPauliVotingLoopCosted_toProtocol]
      · rfl

private lemma rtPauliVotingLoopCosted_props (sk : SolovayKitaevSpec) {n L : ℕ}
    (labels : Fin L → PauliString n) (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (k : ℕ) (hk : 1 ≤ k) (hk2n : 4 * k + n ≤ 2 * n)
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < p_pilot l)
    {α_step : ℝ} (hα : 0 < α_step) (p_bits : ℕ)
    {L_max M_max : ℕ} {t_min : ℝ} (ht_min_pos : 0 < t_min)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) (2 * max 2 L) a)
    (hL_max : pauliSlotCount (2 * max 2 L) k (pauliC1 * a) ≤ L_max)
    (hM_max : max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) ≤ M_max) :
    let M₀ := max 2 L
    let m_max := 2 * M₀
    let ν := 2 ^ R
    let s_a := pauliS a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let W_u := rtWorkUnit n m_max s_a L_max M_max (rtRMax D_max α_step) (rtSsk sk m_max D_max α_step) p_bits
    ∀ (tLeft : ℕ) (voteCounts : Fin M₀ → ℕ)
      (τ : (rtPauliVotingLoopCosted sk labels R hR a ha_pos ha_le ha_pow k hk p_pilot activeMask hα hα p_bits tLeft voteCounts).Transcript),
      CostedBatchProtocol.transcriptWork τ ≤ tLeft * (11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3)) ∧
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n ∧
      CostedBatchProtocol.transcriptOracleCalls τ = 0 := by
  intro M₀ m_max ν s_a D_max W_u tLeft
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hs1 : 1 ≤ s_a := (rotStep_bounds hpb.1 zero_lt_one le_rfl).1
  have hB1 : 1 ≤ pauliB a := le_max_left 1 _
  have hN1 : 1 ≤ pauliN a := Nat.mul_pos hs1 hB1
  have hν4 : 4 ≤ ν := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (by omega)
  have hL_le_M0 : L ≤ M₀ := le_max_right 2 L
  have h11_ge1 : 1 ≤ 11 * pauliN a * ν ^ 3 := by
    have : 1 ≤ ν ^ 3 := Nat.one_le_pow 3 ν (by omega)
    nlinarith only [hN1, this]
  induction tLeft with
  | zero =>
      intro voteCounts ⟨⟩
      exact ⟨Nat.zero_le _, Nat.zero_le _, rfl⟩
  | succ tLeft ih =>
      intro voteCounts
      dsimp only [rtPauliVotingLoopCosted]
      by_cases hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
          if hi : i.val < L then
            if activeMask ⟨i.val, hi⟩ = true then
              pauliPositionCount (max 2 L) (fun i => ((2 : ℝ) ^ (-(2 * ((2 : ℤ) ^ R)))) ^ voteCounts i) i
            else 0
          else 0
      · rw [dite_eq_left hm₀]
        intro τ
        let Q_inv2 : ℝ := (2 : ℝ) ^ (-(2 * ((2 : ℤ) ^ R)))
        let w : Fin M₀ → ℝ := fun i => Q_inv2 ^ (voteCounts i)
        let r_cnt : Fin M₀ → ℕ := fun i =>
          if hi : i.val < L then if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0 else 0
        let m₀ := ∑ i : Fin M₀, r_cnt i
        have hm₀_le : m₀ ≤ m_max := by
          have hw_nn : ∀ i : Fin M₀, 0 ≤ w i := fun i => by dsimp only [w, Q_inv2]; positivity
          have hW_pos : 0 < ∑ i : Fin M₀, w i := lt_of_lt_of_le (by dsimp only [w, Q_inv2]; positivity)
            (Finset.single_le_sum (fun i _ => hw_nn i) (Finset.mem_univ ⟨0, by dsimp only [M₀]; omega⟩))
          have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by dsimp only [M₀]; omega) w hw_nn hW_pos).2
          exact (Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega).trans hpc
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then labels ⟨i.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          let i := (ePos.symm q).1; if hi : i.val < L then p_pilot ⟨i.val, hi⟩ else 1
        have hp_pos : ∀ q : Fin m₀, 0 < p_pos q := fun q => by
          dsimp only [p_pos]; split_ifs with hi
          · have hrc_pos : 0 < r_cnt (ePos.symm q).1 := lt_of_le_of_lt (Nat.zero_le _) (ePos.symm q).2.isLt
            have hact : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true := by
              by_contra hna; simp [r_cnt, hi, hna] at hrc_pos
            exact hact_pos _ hact
          · norm_num
        have ht_min_m₀ : t_min ≤ pauliStartStrength (ν ^ 2) m₀ a := by
          refine ht_min_le.trans ?_
          have h1 := pauliStartStrength_spec hH1 (show 1 ≤ 2 * M₀ by dsimp only [M₀]; omega) ha_pos
          have h2 := pauliStartStrength_spec hH1 hm₀ ha_pos
          obtain ⟨e₁, he₁⟩ := h1.2.2.2.1
          obtain ⟨e₂, he₂⟩ := h2.2.2.2.1
          by_contra hlt; push Not at hlt
          have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt ((2 * M₀ : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm₀_le)
          have hm0_pos : (0 : ℝ) < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm₀)
          have hmin : pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt ((2 * M₀ : ℕ) : ℝ)) ≤
              pauliC1 * min (a * (2 : ℝ) ^ (-((ν ^ 2 : ℕ) : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (min_le_min_left _ (one_div_le_one_div_of_le hm0_pos hsqrt_le)) pauliC1_pos.le
          have he_lt : e₁ < e₂ := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ^ (-(e₁ : ℤ)) ≤ (2 : ℝ) ^ (-(e₂ : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
            rw [← he₁, ← he₂] at this; linarith only [this, hlt]
          have h2mul : 2 * pauliStartStrength (ν ^ 2) m₀ a ≤ pauliStartStrength (ν ^ 2) (2 * M₀) a := by
            rw [he₁, he₂]
            have : (2 : ℝ) * (2 : ℝ) ^ (-(e₂ : ℤ)) = (2 : ℝ) ^ (1 - (e₂ : ℤ)) := by
              rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]
            rw [this]
            exact zpow_le_zpow_right₀ (by norm_num) (by omega)
          linarith only [h1.2.1, h2.2.2.1, hmin, h2mul]
        have hL_m₀ : pauliSlotCount m₀ k (pauliC1 * a) ≤ L_max :=
          (pauliSlotCount_mono hk hm₀_le (mul_nonneg pauliC1_pos.le ha_pos.le) le_rfl).trans hL_max
        have hwa := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τ
        have hqa := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τ
        have hoa := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τ
        obtain ⟨τr, τlm, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _
          (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τ)
        have hrnd := rtPauliRoundCosted_props sk P_pos R hR a ha_pos ha_le ha_pow hm₀ k hk hk2n p_pos hp_pos
          hα p_bits ht_min_pos hm₀_le ht_min_m₀ hL_m₀ hM_max τr
        have hrndW : CostedBatchProtocol.transcriptWork τr ≤ 11 * pauliN a * ν ^ 3 * (W_u + m_max + 1) := hrnd.1
        have hlw := CostedBatchProtocol.costedMap_transcriptWork_le _ (2 * M₀ + L + 1) 0 _
          (fun t => (ih _ t).1) τlm
        have hlq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ (2 * M₀ + L + 1) 0 _
          (fun t => (ih _ t).2.1) τlm
        have hlo := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ (2 * M₀ + L + 1) 0 _
          (fun t => (ih _ t).2.2.le) τlm
        have hoverhead : (2 * M₀ + L + 1) + (2 * M₀ + L + 1) ≤ 11 * pauliN a * ν ^ 3 * (3 * m_max + 2) := by
          have h1 : (2 * M₀ + L + 1) + (2 * M₀ + L + 1) ≤ 3 * m_max + 2 := by dsimp only [m_max]; omega
          exact h1.trans (Nat.le_mul_of_pos_left _ h11_ge1)
        have hstep_sum : 11 * pauliN a * ν ^ 3 * (W_u + m_max + 1) + 11 * pauliN a * ν ^ 3 * (3 * m_max + 2) =
            11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3) := by ring
        have htot_eq : (tLeft + 1) * (11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3)) =
            11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3) +
            tLeft * (11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3)) := by ring
        refine ⟨by omega, ?_, ?_⟩
        · exact hqa.trans_le (max_le (Nat.zero_le _) (hq.trans_le (max_le hrnd.2.1 (hlq.trans (max_le le_rfl (Nat.zero_le _))))))
        · exact hoa.trans (ho.trans (by rw [hrnd.2.2, zero_add]; exact Nat.eq_zero_of_le_zero hlo))
      · rw [dite_eq_right hm₀]
        intro τ
        have hwh : CostedBatchProtocol.transcriptWork τ = 2 * M₀ + L + 1 := CostedBatchProtocol.transcriptWork_halt _ _ _ τ
        have h1 : 2 * M₀ + L + 1 ≤ W_u + 4 * m_max + 3 := by dsimp only [m_max]; omega
        have h2 : W_u + 4 * m_max + 3 ≤ 11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3) :=
          Nat.le_mul_of_pos_left _ h11_ge1
        have h3 : 11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3) ≤
            (tLeft + 1) * (11 * pauliN a * ν ^ 3 * (W_u + 4 * m_max + 3)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos tLeft)
        exact ⟨by omega, Nat.zero_le _, rfl⟩

end CostedTree

/-! ## Section 5: Main Costed Protocols, Polynomial Runtime Bounds & Public Main Theorem 1 -/

section MainCompiledFullRuntime

/-- **Full executed-runtime compiled single Pauli run (`compiledPauliRunCosted`):**
    exact `CostedBatchProtocol` mirror of `compiledPauliRunProto` charging EVERY executed
    Clifford+T gate, Solovay-Kitaev synthesis bit-op, CountSketch/Bell-compare/voting classical
    bit-op, `0` oracle calls, and actual live qubit register width (`≤ 2 * n`). -/
noncomputable def compiledPauliRunCosted (sk : SolovayKitaevSpec) {n M : ℕ} (_hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  let d := (pauliCommMatrix P).rank / 2
  let eps_eff := min ε (1 / 2)
  have heps0 : 0 < eps_eff := lt_min hε0 (by norm_num)
  have heps1 : eps_eff < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ max 2 L by omega) d heps0 heps1)
  let M₀ := max 2 L
  let a := prm.a
  let J := prm.J
  let R := prm.hExp
  let ν := prm.ν
  let T := 16 * J / ν
  let mapBack : (Fin L → ℝ) → (Fin M → ℝ) := fun est i =>
    if hId : P i = pauliId n then 1
    else
      have hmem : P i ∈ labelSet := Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩
      est (eL ⟨P i, hmem⟩)
  if hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    CostedBatchProtocol.costedMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (L * K_dir + M + 1) 0
      (CostedBatchProtocol.costedSeq L fun l =>
        CostedBatchProtocol.costedRepeat K_dir (rtPauliDirectStepCosted (labels l)))
  else
    if hcond : 4 ≤ n ∧ 2 ≤ R then
      let k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose
      have hk : 1 ≤ k := (pauli_countsketch_width_le_two_n hcond.1).choose_spec.choose_spec.2.1
      have ha_pos : 0 < a := prm.ha_pos
      have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
      have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
      have hH1 : 1 ≤ (2 ^ R) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
      let m_max := 2 * M₀
      let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
      have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 (by omega) ha_pos).1
      let L_max := pauliSlotCount m_max k (pauliC1 * a)
      have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk _).1
      let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
      let C_loop : ℕ := max 1 (T * (11 * pauliN a * (2 ^ R) ^ 3))
      let s_a := pauliS a
      let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
      let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
      let α_step : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
      have hα_pos : 0 < α_step := by
        have hC : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
        have hL : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
        positivity
      let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
      let V_J := pauliV a J
      CostedBatchProtocol.costedBind (CostedBatchProtocol.costedRepeat V_J (rtBellPilotStepCosted n)) fun pilotOuts =>
        let p_pilot : Fin L → ℝ := fun l =>
          (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4
        let activeMask : Fin L → Bool := fun l => decide (2 * a ^ 2 ≤ p_pilot l)
        CostedBatchProtocol.addEntryCost (V_J * L * n + L + 1) 0
          (CostedBatchProtocol.costedMap (fun roundVotes : Fin T → Fin L → Option Bool =>
            mapBack fun l =>
              if activeMask l = false then 0
              else
                let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
                let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
                let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
                let mag : ℝ := a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ)
                sgn * mag)
            ((M + L) * (T + 2) + 1) 0
            (rtPauliVotingLoopCosted sk labels R hcond.2 a ha_pos ha_le ha_pow k hk p_pilot activeMask
              hα_pos hα_pos p_bits T (fun _ : Fin M₀ => 0)))
    else
      .halt (fun _ => 0) 0 0

/-- Exact resource-erasure identity: `compiledPauliRunCosted` erases to `compiledPauliRunProto`. -/
lemma compiledPauliRunCosted_toProtocol (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (compiledPauliRunCosted sk hM P ε hε0 hε1).toProtocol =
      compiledPauliRunProto sk hM P ε hε0 hε1 := by
  dsimp only [compiledPauliRunCosted, compiledPauliRunProto]
  split_ifs with hsmall hcond
  · rw [rt_toProtocol_costedMap, rt_toProtocol_costedSeq]
    congr 1; congr 1; funext l
    rw [rt_toProtocol_costedRepeat]; rfl
  · rw [rt_toProtocol_costedBind, rt_toProtocol_costedRepeat]
    congr 1
    funext pilotOuts
    rw [CostedBatchProtocol.toProtocol_addEntryCost, rt_toProtocol_costedMap,
      rtPauliVotingLoopCosted_toProtocol]
  · rfl

/-- **Full executed-runtime compiled Main Theorem 1 protocol (`compiledPauliMainCosted`):**
    median-of-`b` amplification of `compiledPauliRunCosted`, charging EVERY quantum gate,
    classical bit-op (including median post-processing), `0` oracle calls, and `≤ 2 * n` live qubits. -/
noncomputable def compiledPauliMainCosted (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) :
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d₀ : ℕ := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  CostedBatchProtocol.costedMap
    (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
    (M * b * b + 1) 0
    (CostedBatchProtocol.costedRepeat b (compiledPauliRunCosted sk hM P ε hε0 hε1))

/-- Exact resource-erasure identity: `compiledPauliMainCosted` erases to the exact
    median-of-`b` `AdaptiveBatchProtocol` verified by `thm_main_pauli_compiled_resources`. -/
lemma compiledPauliMainCosted_toProtocol (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / prm.J) / 2 + 1
    let b : ℕ := 2 * kMed + 1
    (compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1).toProtocol =
      protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
        (protoRepeat b (compiledPauliRunProto sk hM P ε hε0 hε1)) := by
  dsimp only [compiledPauliMainCosted]
  rw [rt_toProtocol_costedMap, rt_toProtocol_costedRepeat, compiledPauliRunCosted_toProtocol]

/-! ### Universal Polynomial Runtime Constants & Modular Work Bounds -/

private def rtKN : ℝ := 2 ^ 55 * pauliLambda
private def rtKV : ℝ := 8192 / pauliC1 ^ 2
private def rtKL : ℝ := 1 + 1 / (4 * pauliZeta)
private def rtKtmin : ℝ := (2 : ℝ) ^ 73 / pauliC1
private def rtKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def rtKC : ℝ := max 1 (16 * 16 * 128 * 11 * rtKN * 65536)
private def rtKD : ℝ := 128 * rtKS * rtKL * rtKtmin + 4
private def rtKM : ℝ := 1 + rtKL * rtKtmin
private def rtKB : ℝ := rtKS + rtKL + rtKD + 2 * rtKL * rtKM + 4 * rtKL + 1
private def rtKα : ℝ := 4 * rtKC * rtKL * (4 : ℝ) ^ 32
private def rtKR : ℝ := 1 + rtKD + rtKD ^ 2 * rtKα
private def rtKpsk : ℝ := 1 + 8 * rtKR * rtKα + 97
private def rtKpb : ℝ := 1 + 2 * rtKC * rtKB * (4 : ℝ) ^ 32 + 47
private def rtKSsk (sk : SolovayKitaevSpec) : ℝ :=
  sk.constC * (2 : ℝ) ^ sk.polyDeg * rtKpsk ^ sk.polyDeg + 1
private def rtKWslot (sk : SolovayKitaevSpec) : ℝ :=
  rtKL * (4 * rtKR * (16 + 2 * rtKSsk sk) + 8 * rtKpb + 19)
private def rtKWread (sk : SolovayKitaevSpec) : ℝ :=
  rtKS * rtKpb + 1 + rtKWslot sk
private def rtKWoff : ℝ := 2 * rtKL * (rtKM * rtKpb + 2)
private def rtKWbell (sk : SolovayKitaevSpec) : ℝ :=
  rtKS * rtKpb + rtKL * rtKpb + rtKL * (3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) + rtKpb + 12
private def rtKWu (sk : SolovayKitaevSpec) : ℝ :=
  rtKWread sk + rtKWbell sk + 2 * rtKWoff + 12 * rtKL + 6 * rtKS + 25
private def rtKRun2 (sk : SolovayKitaevSpec) : ℝ :=
  10 * rtKV * 16 * 65536 + rtKC * rtKWu sk + 520
private def rtPolyDeg (sk : SolovayKitaevSpec) : ℕ := sk.polyDeg + 68
private def rtTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max (100 * 65536) (6 * rtKRun2 sk + 37)

private lemma rtKN_pos : 0 < rtKN := by
  have : (0 : ℝ) < pauliLambda := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  unfold rtKN; positivity
private lemma rtKV_pos : 0 < rtKV := by have := pauliC1_pos; unfold rtKV; positivity
private lemma rtKL_pos : 0 < rtKL := by have := pauliZeta_pos; unfold rtKL; positivity
private lemma rtKtmin_pos : 0 < rtKtmin := by have := pauliC1_pos; unfold rtKtmin; positivity
private lemma rtKS_pos : 0 < rtKS := by unfold rtKS; positivity
private lemma rtKC_pos : 0 < rtKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
private lemma rtKD_pos : 0 < rtKD := by have := rtKS_pos; have := rtKL_pos; have := rtKtmin_pos; unfold rtKD; positivity
private lemma rtKM_pos : 0 < rtKM := by have := rtKL_pos; have := rtKtmin_pos; unfold rtKM; positivity
private lemma rtKB_pos : 0 < rtKB := by
  have := rtKS_pos; have := rtKL_pos; have := rtKD_pos; have := rtKM_pos; unfold rtKB; positivity
private lemma rtKα_pos : 0 < rtKα := by have := rtKC_pos; have := rtKL_pos; unfold rtKα; positivity
private lemma rtKR_pos : 0 < rtKR := by have := rtKD_pos; have := rtKα_pos; unfold rtKR; positivity
private lemma rtKpsk_pos : 0 < rtKpsk := by have := rtKR_pos; have := rtKα_pos; unfold rtKpsk; positivity
private lemma rtKpb_pos : 0 < rtKpb := by have := rtKC_pos; have := rtKB_pos; unfold rtKpb; positivity
private lemma rtKSsk_pos (sk : SolovayKitaevSpec) : 0 < rtKSsk sk := by
  have := sk.constC_pos; have := rtKpsk_pos; unfold rtKSsk; positivity
private lemma rtKWslot_pos (sk : SolovayKitaevSpec) : 0 < rtKWslot sk := by
  have := rtKL_pos; have := rtKR_pos; have := rtKSsk_pos sk; have := rtKpb_pos; unfold rtKWslot; positivity
private lemma rtKWread_pos (sk : SolovayKitaevSpec) : 0 < rtKWread sk := by
  have := rtKS_pos; have := rtKpb_pos; have := rtKWslot_pos sk; unfold rtKWread; positivity
private lemma rtKWoff_pos : 0 < rtKWoff := by
  have := rtKL_pos; have := rtKM_pos; have := rtKpb_pos; unfold rtKWoff; positivity
private lemma rtKWbell_pos (sk : SolovayKitaevSpec) : 0 < rtKWbell sk := by
  have := rtKS_pos; have := rtKpb_pos; have := rtKL_pos; have := rtKR_pos; have := rtKSsk_pos sk
  unfold rtKWbell; positivity
private lemma rtKWu_pos (sk : SolovayKitaevSpec) : 0 < rtKWu sk := by
  have := rtKWread_pos sk; have := rtKWbell_pos sk; have := rtKWoff_pos; have := rtKL_pos; have := rtKS_pos
  unfold rtKWu; positivity
private lemma rtKRun2_pos (sk : SolovayKitaevSpec) : 0 < rtKRun2 sk := by
  have := rtKV_pos; have := rtKC_pos; have := rtKWu_pos sk; unfold rtKRun2; positivity
private lemma rtTimeConst_pos (sk : SolovayKitaevSpec) : 0 < rtTimeConst sk :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private lemma rt_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]

private lemma rt_branch1_work_poly (sk : SolovayKitaevSpec) {n M L b J : ℕ} {a X : ℝ}
    (hX4 : 4 ≤ X) (hJ1 : 1 ≤ J) (ha_pos : 0 < a) (ha_le8 : a ≤ 1 / 8)
    (ha_inv_X : a⁻¹ ≤ 16 * X) (hJ_le : (J : ℝ) ≤ 16 * X)
    (hb_le : (b : ℝ) ≤ 6 * X) (hM_X : (M : ℝ) ≤ X) (hL_X : (L : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X) :
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    ((b * (L * K_dir * (8 * n + 2) + M + 1) + (M * b * b + 1) : ℕ) : ℝ) ≤
      rtTimeConst sk * X ^ rtPolyDeg sk := by
  intro K_dir
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hK_le : (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := by
    have hbig : (1 : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 := by
      have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      rw [one_le_div (sq_pos_of_pos ha_pos)]
      nlinarith only [ha_pos, ha_le8, hJ1r]
    have hce : (K_dir : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 + 1 := by
      dsimp only [K_dir]
      have hpos : 1 ≤ Nat.ceil (40 * (J : ℝ) / a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
      rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
    rw [div_eq_mul_inv, ← inv_pow] at hce hbig
    linarith only [hce, hbig]
  have hK_X : (K_dir : ℝ) ≤ 327680 * X ^ 3 := by
    have ha2 : a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    calc (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := hK_le
      _ ≤ 80 * (16 * X) * (256 * X ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity)
      _ = 327680 * X ^ 3 := by ring
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have hX15 : X ≤ X ^ 5 := by simpa only [pow_one] using hX_mono (show 1 ≤ 5 by omega)
  have hX36 : X ^ 3 ≤ X ^ 6 := hX_mono (by omega)
  have hX03 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX1
  have hrun : ((L * K_dir * (8 * n + 2) + M + 1 : ℕ) : ℝ) ≤ 3276802 * X ^ 5 := by
    push_cast
    have h8n : 8 * (n : ℝ) + 2 ≤ 10 * X := by linarith only [hn_X, hX1]
    have h1 : (L : ℝ) * (K_dir : ℝ) * (8 * (n : ℝ) + 2) ≤ X * (327680 * X ^ 3) * (10 * X) :=
      mul_le_mul (mul_le_mul hL_X hK_X (Nat.cast_nonneg _) (by positivity)) h8n (by positivity) (by positivity)
    have h2 : X * (327680 * X ^ 3) * (10 * X) = 3276800 * X ^ 5 := by ring
    linarith only [h1, h2, hM_X, hX1, hX15]
  have hmed : ((M * b * b + 1 : ℕ) : ℝ) ≤ 37 * X ^ 3 := by
    push_cast
    have h1 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
      mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
    have h2 : X * (6 * X) * (6 * X) = 36 * X ^ 3 := by ring
    linarith only [h1, h2, hX03]
  have hwork7 : ((b * (L * K_dir * (8 * n + 2) + M + 1) + (M * b * b + 1) : ℕ) : ℝ) ≤
      (100 * 65536) * X ^ 7 := by
    have hsplit : ((b * (L * K_dir * (8 * n + 2) + M + 1) + (M * b * b + 1) : ℕ) : ℝ) =
        (b : ℝ) * ((L * K_dir * (8 * n + 2) + M + 1 : ℕ) : ℝ) + ((M * b * b + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsplit]
    have h1 : (b : ℝ) * ((L * K_dir * (8 * n + 2) + M + 1 : ℕ) : ℝ) ≤ (6 * X) * (3276802 * X ^ 5) :=
      mul_le_mul hb_le hrun (Nat.cast_nonneg _) (by positivity)
    have h2 : (6 * X) * (3276802 * X ^ 5) = 19660812 * X ^ 6 := by ring
    have h3 : (19660812 + 37 : ℝ) * X ^ 6 ≤ (100 * 65536) * X ^ 7 := by
      rw [show (100 * 65536 : ℝ) * X ^ 7 = (100 * 65536 * X) * X ^ 6 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hX4]) (by positivity)
    linarith only [h1, h2, h3, hmed, hX36]
  have hpow : X ^ 7 ≤ X ^ rtPolyDeg sk := hX_mono (by unfold rtPolyDeg; omega)
  exact hwork7.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (rtTimeConst_pos sk).le)

/-- Part 1 of Branch 2 polynomial bounds: bounds every intermediate parameter (`L_max`, `s_a`,
    `C_loop`, `M_max`, `R_max`, `p_bits`, `S_sk`) by explicit powers of `X`. -/
private lemma rt_branch2_param_bounds (sk : SolovayKitaevSpec) {M M₀ d₀ k_cs : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hk1 : 1 ≤ k_cs) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hεinv_X : ε⁻¹ ≤ X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    (L_max : ℝ) ≤ rtKL * X ∧
    (s_a : ℝ) ≤ rtKS * X ^ 2 ∧
    (C_loop : ℝ) ≤ rtKC * X ^ 6 ∧
    (M_max : ℝ) ≤ rtKM * X ^ 6 ∧
    (rtRMax D_max α_step : ℝ) ≤ rtKR * X ^ 57 ∧
    (p_bits : ℝ) ≤ rtKpb * X ∧
    (rtSsk sk m_max D_max α_step : ℝ) ≤ rtKSsk sk * X ^ sk.polyDeg := by
  intro m_max t_min L_max M_max T C_loop s_a D_max B_coin α_step p_bits
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := rtKN_pos; have := rtKL_pos; have := rtKtmin_pos; have := rtKS_pos
  have := rtKC_pos; have := rtKD_pos; have := rtKM_pos; have := rtKB_pos
  have := rtKα_pos; have := rtKR_pos; have := rtKpsk_pos; have := rtKpb_pos
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
  have hα_pos : 0 < α_step := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
    dsimp only [α_step]; positivity
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
  have h2H_X : (2 : ℝ) ^ prm.H ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
    have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
    have hlt := prm.hH_min (prm.hExp - 1) (by omega)
    have hH_div : (prm.H : ℝ) = 4 * ((4 ^ (prm.hExp - 1) : ℕ) : ℝ) := by
      have : prm.H = 4 * 4 ^ (prm.hExp - 1) := by
        calc prm.H = 4 ^ prm.hExp := prm.hH_eq
          _ = 4 ^ ((prm.hExp - 1) + 1) := by congr 1; omega
          _ = 4 * 4 ^ (prm.hExp - 1) := pow_succ' 4 (prm.hExp - 1)
      exact_mod_cast this
    have hH_ub : (prm.H : ℝ) ≤ max 64 (4 * Real.logb 2 (1 + (d₀ : ℝ))) := by
      rcases max_cases (16 : ℝ) (Real.logb 2 (1 + (d₀ : ℝ))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_left _ _)
      · rw [hm] at hlt; exact le_trans (by linarith only [hH_div, hlt]) (le_max_right _ _)
    have h1d_X : 1 + (d₀ : ℝ) ≤ 2 * X := by
      have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
      linarith only [hd_M, hM_X, hX1]
    have hpow_max : (2 : ℝ) ^ (prm.H : ℝ) ≤ max ((2 : ℝ) ^ (64 : ℝ)) ((2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ)))) := by
      rcases le_max_iff.mp hH_ub with h1 | h2
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h1) (le_max_left _ _)
      · exact le_trans (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (le_max_right _ _)
    have hright_le : (2 : ℝ) ^ (4 * Real.logb 2 (1 + (d₀ : ℝ))) ≤ (2 * X) ^ 4 := by
      rw [mul_comm 4, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h1d_X 4
    have hleft_le : (2 : ℝ) ^ (64 : ℝ) ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [show (2 : ℝ) ^ (64 : ℝ) = (2 : ℝ) ^ (64 : ℕ) by norm_num]
      have hX4p : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ hX1
      nlinarith only [hX4p, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity, show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]
    exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ rtKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 : (2 * t_min)⁻¹ ≤ (pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ :=
        inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤
        (2 : ℝ) ^ 72 * X ^ 5 := by
      rcases min_cases (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, mul_inv, _root_.zpow_neg, inv_inv, zpow_natCast]
        calc prm.a⁻¹ * (2 : ℝ) ^ prm.H
            ≤ (16 * X) * ((2 : ℝ) ^ 68 * X ^ 4) := mul_le_mul ha_inv_X h2H_X (by positivity) (by positivity)
          _ = (2 : ℝ) ^ 72 * X ^ 5 := by ring
      · rw [hm, one_div, inv_inv]
        have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by exact_mod_cast hm_max_pos
        have hsq : Real.sqrt (m_max : ℝ) ≤ (m_max : ℝ) := by
          nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (m_max : ℝ)), Real.sqrt_nonneg (m_max : ℝ)]
        have hX5 : X ≤ X ^ 5 := by simpa only [pow_one] using hX_mono (show 1 ≤ 5 by omega)
        nlinarith only [hsq, hm_max_X, hX5, hX1]
    calc t_min⁻¹ ≤ (2 / pauliC1) * ((2 : ℝ) ^ 72 * X ^ 5) :=
          hinv_le.trans (mul_le_mul_of_nonneg_left hmax_inv (by have := pauliC1_pos; positivity))
      _ = rtKtmin * X ^ 5 := by unfold rtKtmin; ring
  have hL_max_X : (L_max : ℝ) ≤ rtKL * X := by
    have hLs := (pauliSlotCount_spec (m := m_max) hk1 (pauliC1 * prm.a)).2
    obtain ⟨eL, heL_eq, _, heL_min⟩ := hLs
    by_cases he0 : eL = 0
    · dsimp only [L_max]; rw [heL_eq, he0]; norm_num
      have hKL1 : (1 : ℝ) ≤ rtKL := by unfold rtKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
      nlinarith only [hKL1, hX1]
    · have hprev := heL_min (eL - 1) (by omega)
      have h4eq : ((4 ^ eL : ℕ) : ℝ) = 4 * ((4 ^ (eL - 1) : ℕ) : ℝ) := by
        have : 4 ^ eL = 4 * 4 ^ (eL - 1) := by
          calc 4 ^ eL = 4 ^ ((eL - 1) + 1) := by congr 1; omega
            _ = 4 * 4 ^ (eL - 1) := pow_succ' 4 (eL - 1)
        exact_mod_cast this
      have hca : (pauliC1 * prm.a) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ pauliC1 * prm.a := mul_nonneg pauliC1_pos.le ha_pos.le
        have h2 : pauliC1 * prm.a ≤ 1 := by unfold pauliC1; linarith only [ha_le8]
        nlinarith only [h1, h2]
      have hk1r : (1 : ℝ) ≤ (k_cs : ℝ) := by exact_mod_cast hk1
      have hzpos : 0 < pauliZeta := pauliZeta_pos
      have hdiv_lt : ((4 ^ (eL - 1) : ℕ) : ℝ) < (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have hlt' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((4 ^ (eL - 1) : ℕ) : ℝ))).mp hprev
        linarith only [hlt']
      have hL4 : (L_max : ℝ) ≤ 4 * ((m_max : ℝ) / (32 * pauliZeta)) := by
        dsimp only [L_max]; rw [heL_eq, h4eq]
        have hnum : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 ≤ (m_max : ℝ) := by
          nlinarith only [hca, Nat.cast_nonneg (α := ℝ) m_max]
        have hden : 32 * pauliZeta ≤ 32 * pauliZeta * (k_cs : ℝ) := by nlinarith only [hzpos, hk1r]
        have hstep : (m_max : ℝ) * (pauliC1 * prm.a) ^ 2 / (32 * pauliZeta * (k_cs : ℝ)) ≤
            (m_max : ℝ) / (32 * pauliZeta) :=
          (div_le_div_of_nonneg_right hnum (by positivity)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
        linarith only [hdiv_lt, hstep]
      calc (L_max : ℝ) ≤ 4 * ((2 * X) / (32 * pauliZeta)) :=
            hL4.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm_max_X (by positivity)) (by norm_num))
        _ = (1 / (4 * pauliZeta)) * X := by ring
        _ ≤ rtKL * X := by unfold rtKL; nlinarith only [hX1]
  have hsqrtL_X : Real.sqrt (L_max : ℝ) ≤ rtKL * X := by
    have h1 : (1 : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hL_max_pos
    have hsq : Real.sqrt (L_max : ℝ) ≤ (L_max : ℝ) := by
      nlinarith only [h1, Real.sq_sqrt (by linarith only [h1] : (0 : ℝ) ≤ (L_max : ℝ)), Real.sqrt_nonneg (L_max : ℝ)]
    exact hsq.trans hL_max_X
  have hs_a_X : (s_a : ℝ) ≤ rtKS * X ^ 2 := by
    have hs_eq : (s_a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      dsimp only [s_a, pauliS, rotStep]; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    have ha2 : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by norm_num)
      _ = rtKS * X ^ 2 := by unfold rtKS; ring
  have hC_loop_X : (C_loop : ℝ) ≤ rtKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hν_eq : prm.ν = 2 ^ prm.hExp := prm.hν_eq
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hdiv : T * prm.ν ≤ 16 * prm.J := Nat.div_mul_le_self (16 * prm.J) prm.ν
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ hdiv
      exact_mod_cast hmul
    have hprod : ((T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ rtKC * X ^ 6 := by
      have hN_X : (pauliN prm.a : ℝ) ≤ rtKN * 65536 * X ^ 4 := by
        have h1 : (pauliN prm.a : ℝ) ≤ rtKN * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left ha4_X rtKN_pos.le)
        linarith only [h2]
      push_cast at hTν ⊢
      calc (T : ℝ) * (11 * (pauliN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 11 * (pauliN prm.a : ℝ) * ((T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) := by ring
        _ ≤ 11 * (rtKN * 65536 * X ^ 4) * (16 * (16 * X) * (128 * X)) := by
            have hT_X : (T : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3 ≤ 16 * (16 * X) * (128 * X) :=
              hTν.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hT_X (by positivity) (by positivity)
        _ = (16 * 16 * 128 * 11 * rtKN * 65536) * X ^ 6 := by ring
        _ ≤ rtKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hD_max_X : D_max ≤ rtKD * X ^ 9 := by
    dsimp only [D_max]; rw [div_eq_mul_inv]
    have h1 : 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤
        64 * (2 * X) * (rtKS * X ^ 2) * (rtKL * X) * (rtKtmin * X ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X (Nat.cast_nonneg _) (by positivity))
        hsqrtL_X (Real.sqrt_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
    have h2 : 2 * (m_max : ℝ) ≤ 4 * X ^ 9 := by
      have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
      linarith only [hm_max_X, hX19]
    have h3 : 64 * (2 * X) * (rtKS * X ^ 2) * (rtKL * X) * (rtKtmin * X ^ 5) + 4 * X ^ 9 = rtKD * X ^ 9 := by
      unfold rtKD; ring
    linarith only [h1, h2, h3]
  have hM_max_X : (M_max : ℝ) ≤ rtKM * X ^ 6 := by
    have hceil : (M_max : ℝ) ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ + 1 := by
      dsimp only [M_max]
      have hnn : 0 ≤ Real.sqrt (L_max : ℝ) / t_min := by positivity
      rcases max_cases 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [show 0 ≤ Real.sqrt (L_max : ℝ) * t_min⁻¹ by positivity]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one hnn).le; rwa [div_eq_mul_inv] at h1
    have hprod : Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (rtKL * rtKtmin) * X ^ 6 := by
      calc Real.sqrt (L_max : ℝ) * t_min⁻¹ ≤ (rtKL * X) * (rtKtmin * X ^ 5) :=
            mul_le_mul hsqrtL_X htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
        _ = (rtKL * rtKtmin) * X ^ 6 := by ring
    have hX6 : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ hX1
    unfold rtKM; nlinarith only [hceil, hprod, hX6]
  have hB_coin_X : B_coin + 1 ≤ rtKB * X ^ 9 := by
    have hX29 : X ^ 2 ≤ X ^ 9 := hX_mono (by omega)
    have hX19 : X ≤ X ^ 9 := by simpa only [pow_one] using hX_mono (show 1 ≤ 9 by omega)
    have hX89 : X ^ 8 ≤ X ^ 9 := hX_mono (by omega)
    have hX09 : (1 : ℝ) ≤ X ^ 9 := one_le_pow₀ hX1
    have h1 : (s_a : ℝ) ≤ rtKS * X ^ 9 := hs_a_X.trans (mul_le_mul_of_nonneg_left hX29 rtKS_pos.le)
    have h2 : (L_max : ℝ) ≤ rtKL * X ^ 9 := hL_max_X.trans (mul_le_mul_of_nonneg_left hX19 rtKL_pos.le)
    have h3 : (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) ≤ 2 * rtKL * rtKM * X ^ 9 := by
      calc (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ)
          ≤ (2 * X) * (rtKL * X) * (rtKM * X ^ 6) :=
            mul_le_mul (mul_le_mul hm_max_X hL_max_X (Nat.cast_nonneg _) (by positivity)) hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * rtKL * rtKM * X ^ 8 := by ring
        _ ≤ 2 * rtKL * rtKM * X ^ 9 := mul_le_mul_of_nonneg_left hX89 (by positivity)
    have h4 : 2 * (L_max : ℝ) * (m_max : ℝ) ≤ 4 * rtKL * X ^ 9 := by
      calc 2 * (L_max : ℝ) * (m_max : ℝ)
          ≤ 2 * (rtKL * X) * (2 * X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_max_X (by norm_num)) hm_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 4 * rtKL * X ^ 2 := by ring
        _ ≤ 4 * rtKL * X ^ 9 := mul_le_mul_of_nonneg_left hX29 (by positivity)
    dsimp only [B_coin]; unfold rtKB; linarith only [h1, h2, hD_max_X, h3, h4, hX09]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_eq : α_step⁻¹ = 4 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_step]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_inv_X : α_step⁻¹ ≤ rtKα * X ^ 39 := by
    rw [hα_eq]
    calc 4 * (C_loop : ℝ) * (L_max : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 4 * (rtKC * X ^ 6) * (rtKL * X) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hL_max_X (Nat.cast_nonneg _) (by positivity))
            h2J_poly (by positivity) (by positivity)
      _ = rtKα * X ^ 39 := by unfold rtKα; ring
  have hR_max_X : (rtRMax D_max α_step : ℝ) ≤ rtKR * X ^ 57 := by
    have hD_nn : 0 ≤ D_max := by dsimp only [D_max]; positivity
    have hceil : (rtRMax D_max α_step : ℝ) ≤ D_max + D_max ^ 2 * α_step⁻¹ + 1 := by
      unfold rtRMax
      rcases max_cases 1 (Nat.ceil (D_max + D_max ^ 2 * α_step⁻¹)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [show 0 ≤ D_max + D_max ^ 2 * α_step⁻¹ by positivity]
      · rw [hm]; exact (Nat.ceil_lt_add_one (by positivity)).le
    have hD2α : D_max ^ 2 * α_step⁻¹ ≤ rtKD ^ 2 * rtKα * X ^ 57 := by
      have hD2 : D_max ^ 2 ≤ (rtKD * X ^ 9) ^ 2 := pow_le_pow_left₀ hD_nn hD_max_X 2
      calc D_max ^ 2 * α_step⁻¹ ≤ (rtKD * X ^ 9) ^ 2 * (rtKα * X ^ 39) :=
            mul_le_mul hD2 hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = rtKD ^ 2 * rtKα * X ^ 57 := by ring
    have hD57 : D_max ≤ rtKD * X ^ 57 :=
      hD_max_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) rtKD_pos.le)
    have h157 : (1 : ℝ) ≤ X ^ 57 := one_le_pow₀ hX1
    unfold rtKR; linarith only [hceil, hD2α, hD57, h157]
  have hp_sk_X : (rtPsk m_max D_max α_step : ℝ) ≤ rtKpsk * X := by
    have harg_eq : 2 * (rtRMax D_max α_step : ℝ) * ((2 * m_max : ℕ) : ℝ) / α_step =
        8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ := by
      dsimp only [m_max]; push_cast; rw [div_eq_mul_inv]; ring
    have harg_ge1 : 1 ≤ 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ := by
      have hR1 : (1 : ℝ) ≤ (rtRMax D_max α_step : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hα1 : 1 ≤ α_step⁻¹ := by
        have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
        have hL1 : (1 : ℝ) ≤ (L_max : ℝ) := Nat.one_le_cast.mpr hL_max_pos
        have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
        rw [hα_eq]; nlinarith only [hC1, hL1, h2J1, mul_le_mul hC1 hL1 (by norm_num) (by linarith only [hC1])]
      nlinarith only [hR1, hM1, hα1, mul_le_mul hR1 hM1 (by norm_num) (by linarith only [hR1])]
    have hceil : (rtPsk m_max D_max α_step : ℝ) ≤ Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹) + 1 := by
      unfold rtPsk; rw [harg_eq]
      have hnn : 0 ≤ Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹) :=
        Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹ ≤ (8 * rtKR * rtKα) * X ^ 97 := by
      calc 8 * (rtRMax D_max α_step : ℝ) * (M₀ : ℝ) * α_step⁻¹
          ≤ 8 * (rtKR * X ^ 57) * X * (rtKα * X ^ 39) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_max_X (by norm_num)) hM0_X (Nat.cast_nonneg _) (by positivity))
              hα_inv_X (inv_nonneg.mpr hα_pos.le) (by positivity)
        _ = (8 * rtKR * rtKα) * X ^ 97 := by ring
    have h8_ge1 : (1 : ℝ) ≤ 8 * rtKR * rtKα := by
      have hKR1 : (1 : ℝ) ≤ rtKR := by unfold rtKR; linarith only [show 0 ≤ rtKD + rtKD ^ 2 * rtKα by positivity]
      have hKα1 : (1 : ℝ) ≤ rtKα := by
        have hKL1 : (1 : ℝ) ≤ rtKL := by unfold rtKL; exact le_add_of_nonneg_right (by have := pauliZeta_pos; positivity)
        have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
        unfold rtKα
        nlinarith only [hKL1, hKC1, mul_le_mul hKC1 hKL1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith only [hKR1, hKα1]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (rt_log_poly hX1 (8 * rtKR * rtKα) 97 h8_ge1)
    unfold rtKpsk; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hp_bits_X : (p_bits : ℝ) ≤ rtKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, D_max]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn : 0 ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) :=
        Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * rtKC * rtKB * (4 : ℝ) ^ 32) * X ^ 47 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (rtKC * X ^ 6) * (rtKB * X ^ 9) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * rtKC * rtKB * (4 : ℝ) ^ 32) * X ^ 47 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * rtKC * rtKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ rtKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ rtKB := by
        unfold rtKB; linarith only [show 0 ≤ rtKS + rtKL + rtKD + 2 * rtKL * rtKM + 4 * rtKL by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans (rt_log_poly hX1 (2 * rtKC * rtKB * (4 : ℝ) ^ 32) 47 h2C_ge1)
    unfold rtKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hS_sk_X : (rtSsk sk m_max D_max α_step : ℝ) ≤ rtKSsk sk * X ^ sk.polyDeg := by
    unfold rtSsk rtSkBudget
    have hce : (Nat.ceil (sk.constC * (2 : ℝ) ^ sk.polyDeg * (rtPsk m_max D_max α_step : ℝ) ^ sk.polyDeg) : ℝ) ≤
        sk.constC * (2 : ℝ) ^ sk.polyDeg * (rtPsk m_max D_max α_step : ℝ) ^ sk.polyDeg + 1 :=
      (Nat.ceil_lt_add_one (by have := sk.constC_pos; positivity)).le
    have hp_pow : (rtPsk m_max D_max α_step : ℝ) ^ sk.polyDeg ≤ rtKpsk ^ sk.polyDeg * X ^ sk.polyDeg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_sk_X sk.polyDeg
    have hXp1 : (1 : ℝ) ≤ X ^ sk.polyDeg := one_le_pow₀ hX1
    have hmul : sk.constC * (2 : ℝ) ^ sk.polyDeg * (rtPsk m_max D_max α_step : ℝ) ^ sk.polyDeg ≤
        sk.constC * (2 : ℝ) ^ sk.polyDeg * rtKpsk ^ sk.polyDeg * X ^ sk.polyDeg := by
      have h1 := mul_le_mul_of_nonneg_left hp_pow (by have := sk.constC_pos; positivity : 0 ≤ sk.constC * (2 : ℝ) ^ sk.polyDeg)
      linarith only [h1]
    unfold rtKSsk; linarith only [hce, hmul, hXp1]
  exact ⟨hL_max_X, hs_a_X, hC_loop_X, hM_max_X, hR_max_X, hp_bits_X, hS_sk_X⟩

/-- Part 2 of Branch 2 polynomial bounds: assembles total executed work from `rt_branch2_param_bounds`. -/
private lemma rt_branch2_work_poly (sk : SolovayKitaevSpec) {n M L M₀ d₀ b k_cs : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hk1 : 1 ≤ k_cs) (hL_le_M : L ≤ M) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X)
    (hεinv_X : ε⁻¹ ≤ X) (hb_le : (b : ℝ) ≤ 6 * X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
    let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
    let s_a := pauliS prm.a
    let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
    let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let R_max : ℕ := rtRMax D_max α_step
    let S_sk : ℕ := rtSsk sk m_max D_max α_step
    let W_u : ℕ := rtWorkUnit n m_max s_a L_max M_max R_max S_sk p_bits
    let V_J : ℕ := pauliV prm.a prm.J
    ((b * (V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2) +
      (M * b * b + 1) : ℕ) : ℝ) ≤ rtTimeConst sk * X ^ rtPolyDeg sk := by
  intro m_max t_min L_max M_max T C_loop s_a D_max B_coin α_step p_bits R_max S_sk W_u V_J
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := rtKV_pos; have := rtKL_pos; have := rtKS_pos; have := rtKC_pos
  have := rtKM_pos; have := rtKR_pos; have := rtKpb_pos; have := rtKSsk_pos sk
  have := rtKWslot_pos sk; have := rtKWread_pos sk; have := rtKWoff_pos; have := rtKWbell_pos sk
  have := rtKWu_pos sk; have := rtKRun2_pos sk
  obtain ⟨hL_max_X, hs_a_X, hC_loop_X, hM_max_X, hR_max_X, hp_bits_X, hS_sk_X⟩ :=
    rt_branch2_param_bounds sk prm hM₀_ge2 hk1 hM₀_le_M hd₀_le_M hX4 hM_X hεinv_X ha_le8 ha_inv_le hJ_le h2J_poly
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pauliParams_bounds ha_pos ha_le8 ha_pow
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha4_X : prm.a⁻¹ ^ 4 ≤ 65536 * X ^ 4 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 4
    rw [mul_pow, show (16 : ℝ) ^ 4 = 65536 by norm_num] at h1; exact h1
  have hX1_p1 : X ≤ X ^ (sk.polyDeg + 1) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 1 by omega)
  have hXp_p1 : X ^ sk.polyDeg ≤ X ^ (sk.polyDeg + 1) := hX_mono (by omega)
  have hX1_59 : X ≤ X ^ (sk.polyDeg + 59) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 59 by omega)
  have hX2_59 : X ^ 2 ≤ X ^ (sk.polyDeg + 59) := hX_mono (by omega)
  have hX1_60 : X ≤ X ^ (sk.polyDeg + 60) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 60 by omega)
  have hX2_60 : X ^ 2 ≤ X ^ (sk.polyDeg + 60) := hX_mono (by omega)
  have hX3_60 : X ^ 3 ≤ X ^ (sk.polyDeg + 60) := hX_mono (by omega)
  have hX9_60 : X ^ 9 ≤ X ^ (sk.polyDeg + 60) := hX_mono (by omega)
  have hX0_60 : (1 : ℝ) ≤ X ^ (sk.polyDeg + 60) := one_le_pow₀ hX1
  have h16_2S : 16 * (n : ℝ) + 2 * (S_sk : ℝ) ≤ (16 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 1) := by
    nlinarith only [hn_X, hS_sk_X, hX1_p1, hXp_p1, rtKSsk_pos sk]
  have h8_2S : 8 * (n : ℝ) + 2 * (S_sk : ℝ) ≤ (8 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 1) := by
    nlinarith only [hn_X, hS_sk_X, hX1_p1, hXp_p1, rtKSsk_pos sk]
  have hX_57_59 : X ^ 57 * X * X ^ (sk.polyDeg + 1) = X ^ (sk.polyDeg + 59) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hX_1_60 : X * X ^ (sk.polyDeg + 59) = X ^ (sk.polyDeg + 60) := (pow_succ' X _).symm
  have hWslot_X : ((L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1) : ℕ) : ℝ) ≤
      rtKWslot sk * X ^ (sk.polyDeg + 60) := by
    push_cast
    have ht1 : (R_max : ℝ) * (2 * (m_max : ℝ)) * (16 * (n : ℝ) + 2 * (S_sk : ℝ)) ≤
        4 * rtKR * (16 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 59) := by
      calc _ ≤ (rtKR * X ^ 57) * (4 * X) * ((16 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 1)) :=
            mul_le_mul (mul_le_mul hR_max_X (by linarith only [hm_max_X]) (by positivity) (by positivity)) h16_2S (by positivity) (by positivity)
        _ = 4 * rtKR * (16 + 2 * rtKSsk sk) * (X ^ 57 * X * X ^ (sk.polyDeg + 1)) := by ring
        _ = 4 * rtKR * (16 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 59) := by rw [hX_57_59]
    have ht2 : 4 * (m_max : ℝ) * (p_bits : ℝ) ≤ 8 * rtKpb * X ^ (sk.polyDeg + 59) := by
      calc 4 * (m_max : ℝ) * (p_bits : ℝ) ≤ 4 * (2 * X) * (rtKpb * X) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
        _ = 8 * rtKpb * X ^ 2 := by ring
        _ ≤ 8 * rtKpb * X ^ (sk.polyDeg + 59) := mul_le_mul_of_nonneg_left hX2_59 (by positivity)
    have ht3 : 18 * (n : ℝ) + 1 ≤ 19 * X ^ (sk.polyDeg + 59) := by nlinarith only [hn_X, hX1, hX1_59]
    have hinner : (R_max : ℝ) * (2 * (m_max : ℝ)) * (16 * (n : ℝ) + 2 * (S_sk : ℝ)) + 4 * (m_max : ℝ) * (p_bits : ℝ) + 18 * (n : ℝ) + 1 ≤
        (4 * rtKR * (16 + 2 * rtKSsk sk) + 8 * rtKpb + 19) * X ^ (sk.polyDeg + 59) := by linarith only [ht1, ht2, ht3]
    calc (L_max : ℝ) * _ ≤ (rtKL * X) * ((4 * rtKR * (16 + 2 * rtKSsk sk) + 8 * rtKpb + 19) * X ^ (sk.polyDeg + 59)) :=
          mul_le_mul hL_max_X hinner (by positivity) (by positivity)
      _ = rtKWslot sk * (X * X ^ (sk.polyDeg + 59)) := by unfold rtKWslot; ring
      _ = rtKWslot sk * X ^ (sk.polyDeg + 60) := by rw [hX_1_60]
  have hsapb : (s_a : ℝ) * (p_bits : ℝ) ≤ rtKS * rtKpb * X ^ (sk.polyDeg + 60) := by
    calc (s_a : ℝ) * (p_bits : ℝ) ≤ (rtKS * X ^ 2) * (rtKpb * X) :=
          mul_le_mul hs_a_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
      _ = rtKS * rtKpb * X ^ 3 := by ring
      _ ≤ rtKS * rtKpb * X ^ (sk.polyDeg + 60) := mul_le_mul_of_nonneg_left hX3_60 (by positivity)
  have hWoff_X : ((m_max * L_max * (M_max * p_bits + 2) : ℕ) : ℝ) ≤ rtKWoff * X ^ (sk.polyDeg + 60) := by
    push_cast
    have hMp : (M_max : ℝ) * (p_bits : ℝ) + 2 ≤ (rtKM * rtKpb + 2) * X ^ 7 := by
      have h1 : (M_max : ℝ) * (p_bits : ℝ) ≤ (rtKM * X ^ 6) * (rtKpb * X) :=
        mul_le_mul hM_max_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
      have h2 : (rtKM * X ^ 6) * (rtKpb * X) = rtKM * rtKpb * X ^ 7 := by ring
      have h3 : (1 : ℝ) ≤ X ^ 7 := one_le_pow₀ hX1
      linarith only [h1, h2, h3]
    calc (m_max : ℝ) * (L_max : ℝ) * ((M_max : ℝ) * (p_bits : ℝ) + 2)
        ≤ (2 * X) * (rtKL * X) * ((rtKM * rtKpb + 2) * X ^ 7) :=
          mul_le_mul (mul_le_mul hm_max_X hL_max_X (Nat.cast_nonneg _) (by positivity)) hMp (by positivity) (by positivity)
      _ = rtKWoff * X ^ 9 := by unfold rtKWoff; ring
      _ ≤ rtKWoff * X ^ (sk.polyDeg + 60) := mul_le_mul_of_nonneg_left hX9_60 rtKWoff_pos.le
  have hWbell_X : ((s_a * p_bits + 1 + L_max * p_bits + 1 +
        L_max * (m_max + 1 + R_max * m_max * (8 * n + 2 * S_sk)) + p_bits + 8 * n + 2 : ℕ) : ℝ) ≤
      rtKWbell sk * X ^ (sk.polyDeg + 60) := by
    push_cast
    have hLp : (L_max : ℝ) * (p_bits : ℝ) ≤ rtKL * rtKpb * X ^ (sk.polyDeg + 60) := by
      calc (L_max : ℝ) * (p_bits : ℝ) ≤ (rtKL * X) * (rtKpb * X) :=
            mul_le_mul hL_max_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
        _ = rtKL * rtKpb * X ^ 2 := by ring
        _ ≤ rtKL * rtKpb * X ^ (sk.polyDeg + 60) := mul_le_mul_of_nonneg_left hX2_60 (by positivity)
    have hLbr : (L_max : ℝ) * ((m_max : ℝ) + 1 + (R_max : ℝ) * (m_max : ℝ) * (8 * (n : ℝ) + 2 * (S_sk : ℝ))) ≤
        rtKL * (3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) * X ^ (sk.polyDeg + 60) := by
      have ht1 : (R_max : ℝ) * (m_max : ℝ) * (8 * (n : ℝ) + 2 * (S_sk : ℝ)) ≤
          2 * rtKR * (8 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 59) := by
        calc _ ≤ (rtKR * X ^ 57) * (2 * X) * ((8 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 1)) :=
              mul_le_mul (mul_le_mul hR_max_X hm_max_X (Nat.cast_nonneg _) (by positivity)) h8_2S (by positivity) (by positivity)
          _ = 2 * rtKR * (8 + 2 * rtKSsk sk) * (X ^ 57 * X * X ^ (sk.polyDeg + 1)) := by ring
          _ = 2 * rtKR * (8 + 2 * rtKSsk sk) * X ^ (sk.polyDeg + 59) := by rw [hX_57_59]
      have ht2 : (m_max : ℝ) + 1 ≤ 3 * X ^ (sk.polyDeg + 59) := by nlinarith only [hm_max_X, hX1, hX1_59]
      have hinner : (m_max : ℝ) + 1 + (R_max : ℝ) * (m_max : ℝ) * (8 * (n : ℝ) + 2 * (S_sk : ℝ)) ≤
          (3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) * X ^ (sk.polyDeg + 59) := by linarith only [ht1, ht2]
      calc (L_max : ℝ) * _ ≤ (rtKL * X) * ((3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) * X ^ (sk.polyDeg + 59)) :=
            mul_le_mul hL_max_X hinner (by positivity) (by positivity)
        _ = rtKL * (3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) * (X * X ^ (sk.polyDeg + 59)) := by ring
        _ = rtKL * (3 + 2 * rtKR * (8 + 2 * rtKSsk sk)) * X ^ (sk.polyDeg + 60) := by rw [hX_1_60]
    have hpb60 : (p_bits : ℝ) ≤ rtKpb * X ^ (sk.polyDeg + 60) :=
      hp_bits_X.trans (mul_le_mul_of_nonneg_left hX1_60 rtKpb_pos.le)
    have hrest : 8 * (n : ℝ) + 4 ≤ 12 * X ^ (sk.polyDeg + 60) := by nlinarith only [hn_X, hX1, hX1_60]
    unfold rtKWbell; linarith only [hsapb, hLp, hLbr, hpb60, hrest]
  have h6mL : 6 * (m_max : ℝ) * (L_max : ℝ) ≤ 12 * rtKL * X ^ (sk.polyDeg + 60) := by
    calc 6 * (m_max : ℝ) * (L_max : ℝ) ≤ 6 * (2 * X) * (rtKL * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hL_max_X (Nat.cast_nonneg _) (by positivity)
      _ = 12 * rtKL * X ^ 2 := by ring
      _ ≤ 12 * rtKL * X ^ (sk.polyDeg + 60) := mul_le_mul_of_nonneg_left hX2_60 (by positivity)
  have h3sm : 3 * (s_a : ℝ) * (m_max : ℝ) ≤ 6 * rtKS * X ^ (sk.polyDeg + 60) := by
    calc 3 * (s_a : ℝ) * (m_max : ℝ) ≤ 3 * (rtKS * X ^ 2) * (2 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_a_X (by norm_num)) hm_max_X (Nat.cast_nonneg _) (by positivity)
      _ = 6 * rtKS * X ^ 3 := by ring
      _ ≤ 6 * rtKS * X ^ (sk.polyDeg + 60) := mul_le_mul_of_nonneg_left hX3_60 (by positivity)
  have hmn : (m_max : ℝ) * (n : ℝ) + 8 * (m_max : ℝ) + 7 ≤ 25 * X ^ (sk.polyDeg + 60) := by
    have h1 : (m_max : ℝ) * (n : ℝ) ≤ (2 * X) * X :=
      mul_le_mul hm_max_X hn_X (Nat.cast_nonneg _) (by positivity)
    have h2 : (2 * X) * X = 2 * X ^ 2 := by ring
    have hX1_2 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
    have hX0_2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX1
    nlinarith only [h1, h2, hm_max_X, hX1_2, hX0_2, hX2_60]
  have hW_u_X : ((W_u + 4 * m_max + 3 : ℕ) : ℝ) ≤ rtKWu sk * X ^ (sk.polyDeg + 60) := by
    dsimp only [W_u, rtWorkUnit]
    have hsplit : ((s_a * p_bits + 1 +
        L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1) +
        (s_a * p_bits + 1 + L_max * p_bits + 1 +
          L_max * (m_max + 1 + R_max * m_max * (8 * n + 2 * S_sk)) + p_bits + 8 * n + 2) +
        2 * (m_max * L_max * (M_max * p_bits + 2)) + 6 * m_max * L_max + 3 * s_a * m_max + m_max * n + 4 * m_max + 4 +
        4 * m_max + 3 : ℕ) : ℝ) =
        ((s_a : ℝ) * (p_bits : ℝ) + 1 +
          ((L_max * (R_max * (2 * m_max) * (16 * n + 2 * S_sk) + 4 * m_max * p_bits + 18 * n + 1) : ℕ) : ℝ)) +
        ((s_a * p_bits + 1 + L_max * p_bits + 1 +
          L_max * (m_max + 1 + R_max * m_max * (8 * n + 2 * S_sk)) + p_bits + 8 * n + 2 : ℕ) : ℝ) +
        2 * ((m_max * L_max * (M_max * p_bits + 2) : ℕ) : ℝ) +
        6 * (m_max : ℝ) * (L_max : ℝ) + 3 * (s_a : ℝ) * (m_max : ℝ) +
        ((m_max : ℝ) * (n : ℝ) + 8 * (m_max : ℝ) + 7) := by push_cast; ring
    rw [hsplit]; unfold rtKWu rtKWread
    linarith only [hsapb, hX0_60, hWslot_X, hWbell_X, hWoff_X, h6mL, h3sm, hmn]
  have hVJ_X : ((V_J * (8 * n + L * n + 1) : ℕ) : ℝ) ≤ 10 * rtKV * 16 * 65536 * X ^ (sk.polyDeg + 66) := by
    have hV1 : (V_J : ℝ) ≤ rtKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
    have hV2 : (V_J : ℝ) ≤ rtKV * 16 * 65536 * X ^ 5 := by
      calc (V_J : ℝ) ≤ rtKV * (16 * X) * (65536 * X ^ 4) :=
            hV1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le rtKV_pos.le) ha4_X (by positivity) (by positivity))
        _ = rtKV * 16 * 65536 * X ^ 5 := by ring
    have h8Ln : 8 * (n : ℝ) + (L : ℝ) * (n : ℝ) + 1 ≤ 10 * X ^ 2 := by
      have h1 : (L : ℝ) * (n : ℝ) ≤ X * X := mul_le_mul hL_X hn_X (Nat.cast_nonneg _) (by positivity)
      have hX1_2 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
      have hX0_2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX1
      nlinarith only [h1, hn_X, hX1_2, hX0_2]
    push_cast
    calc (V_J : ℝ) * (8 * (n : ℝ) + (L : ℝ) * (n : ℝ) + 1)
        ≤ (rtKV * 16 * 65536 * X ^ 5) * (10 * X ^ 2) := mul_le_mul hV2 h8Ln (by positivity) (by positivity)
      _ = 10 * rtKV * 16 * 65536 * X ^ 7 := by ring
      _ ≤ 10 * rtKV * 16 * 65536 * X ^ (sk.polyDeg + 66) := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
  have hloop_X : ((C_loop * (W_u + 4 * m_max + 3) : ℕ) : ℝ) ≤ rtKC * rtKWu sk * X ^ (sk.polyDeg + 66) := by
    rw [Nat.cast_mul]
    have hpow6 : X ^ 6 * X ^ (sk.polyDeg + 60) = X ^ (sk.polyDeg + 66) := by
      rw [← pow_add]; congr 1; omega
    calc (C_loop : ℝ) * ((W_u + 4 * m_max + 3 : ℕ) : ℝ)
        ≤ (rtKC * X ^ 6) * (rtKWu sk * X ^ (sk.polyDeg + 60)) := mul_le_mul hC_loop_X hW_u_X (Nat.cast_nonneg _) (by positivity)
      _ = rtKC * rtKWu sk * (X ^ 6 * X ^ (sk.polyDeg + 60)) := by ring
      _ = rtKC * rtKWu sk * X ^ (sk.polyDeg + 66) := by rw [hpow6]
  have htail_X : (((M + L) * (T + 2) + L + 2 : ℕ) : ℝ) ≤ 520 * X ^ (sk.polyDeg + 66) := by
    have hT_le : (T : ℝ) ≤ 256 * X := by
      have h1 : T ≤ 16 * prm.J := Nat.div_le_self (16 * prm.J) prm.ν
      have h2 : (T : ℝ) ≤ 16 * (prm.J : ℝ) := by exact_mod_cast h1
      linarith only [h2, hJ_le]
    have hX1_2 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
    have hX0_2 : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ hX1
    have hX2_66 : X ^ 2 ≤ X ^ (sk.polyDeg + 66) := hX_mono (by omega)
    push_cast
    have hprod : ((M : ℝ) + (L : ℝ)) * ((T : ℝ) + 2) ≤ (2 * X) * (258 * X) :=
      mul_le_mul (by linarith only [hM_X, hL_X]) (by linarith only [hT_le, hX1]) (by positivity) (by positivity)
    have h1 : (2 * X) * (258 * X) = 516 * X ^ 2 := by ring
    linarith only [hprod, h1, hL_X, hX1_2, hX0_2, hX2_66]
  have hrun_X : ((V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2 : ℕ) : ℝ) ≤
      rtKRun2 sk * X ^ (sk.polyDeg + 66) := by
    have hsp : ((V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2 : ℕ) : ℝ) =
        ((V_J * (8 * n + L * n + 1) : ℕ) : ℝ) + ((C_loop * (W_u + 4 * m_max + 3) : ℕ) : ℝ) +
        (((M + L) * (T + 2) + L + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hsp]; unfold rtKRun2; linarith only [hVJ_X, hloop_X, htail_X]
  have hmed_X : ((M * b * b + 1 : ℕ) : ℝ) ≤ 37 * X ^ (sk.polyDeg + 67) := by
    push_cast
    have h1 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
      mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
    have h2 : X * (6 * X) * (6 * X) = 36 * X ^ 3 := by ring
    have hX0_3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX1
    have hX3_67 : X ^ 3 ≤ X ^ (sk.polyDeg + 67) := hX_mono (by omega)
    linarith only [h1, h2, hX0_3, hX3_67]
  have htot_67 : ((b * (V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2) +
        (M * b * b + 1) : ℕ) : ℝ) ≤ (6 * rtKRun2 sk + 37) * X ^ (sk.polyDeg + 67) := by
    have hsp : ((b * (V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2) +
          (M * b * b + 1) : ℕ) : ℝ) =
        (b : ℝ) * ((V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2 : ℕ) : ℝ) +
        ((M * b * b + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsp]
    have hpow67 : X * X ^ (sk.polyDeg + 66) = X ^ (sk.polyDeg + 67) := (pow_succ' X _).symm
    have h1 : (b : ℝ) * ((V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2 : ℕ) : ℝ) ≤
        (6 * X) * (rtKRun2 sk * X ^ (sk.polyDeg + 66)) :=
      mul_le_mul hb_le hrun_X (Nat.cast_nonneg _) (by positivity)
    have h2 : (6 * X) * (rtKRun2 sk * X ^ (sk.polyDeg + 66)) = 6 * rtKRun2 sk * X ^ (sk.polyDeg + 67) := by
      rw [← hpow67]; ring
    linarith only [h1, h2, hmed_X]
  have hpow : X ^ (sk.polyDeg + 67) ≤ X ^ rtPolyDeg sk := hX_mono (by unfold rtPolyDeg; omega)
  exact htot_67.trans (mul_le_mul (le_max_right _ _) hpow (by positivity) (rtTimeConst_pos sk).le)

/-! ### Upgraded Compiled Main Theorem 1 Interface & Witness (`PauliTomoCompiledFullSpec`) -/

/-- Full executed-runtime specification for compiled Main Theorem 1 under `SolovayKitaevSpec`:
    exposes ONE concrete state-independent `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2`
    with deterministic worst-case copy, peak live-qubit (`≤ 2 n`), zero-oracle (`= 0`),
    polynomial total executed Clifford+T + classical work, and uniform Born-rule accuracy bounds. -/
structure PauliTomoCompiledFullSpec (sk : SolovayKitaevSpec) : Type 1 where
  /-- Universal constant prefactor in the copy bound. -/
  constC : ℝ
  constC_pos : 0 < constC
  /-- Polynomial degree exponent in `(n + M + ε⁻¹ + paperLog (1 / δ))`. -/
  polyDeg : ℕ
  /-- Universal constant prefactor in the executed work bound. -/
  timeConst : ℝ
  timeConst_pos : 0 < timeConst
  /-- Concrete state-independent compiled `CostedBatchProtocol` (`B = 2`). -/
  proto : ∀ {n M : ℕ}, 2 ≤ M → (Fin M → PauliString n) →
    ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2
  /-- Worst-case copy bound along every transcript. -/
  copies_le : ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (proto hM P ε δ hε0 hε1 hδ0 hδ1).Transcript),
    ((proto hM P ε δ hε0 hε1 hδ0 hδ1).transcriptCopies τ : ℝ) ≤
      constC * ε⁻¹ ^ 4 * paperLog (2 + (((pauliCommMatrix P).rank / 2 : ℕ) : ℝ)) * paperLog ((M : ℝ) / δ)
  /-- Worst-case peak live-qubit bound (`≤ 2 * n`, zero extra ancillas). -/
  peakQubits_le : ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (proto hM P ε δ hε0 hε1 hδ0 hδ1).Transcript),
    (proto hM P ε δ hε0 hε1 hδ0 hδ1).transcriptPeakQubits τ ≤ 2 * n
  /-- Zero oracle / block-encoding queries along every transcript. -/
  oracleCalls_eq_zero : ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (proto hM P ε δ hε0 hε1 hδ0 hδ1).Transcript),
    (proto hM P ε δ hε0 hε1 hδ0 hδ1).transcriptOracleCalls τ = 0
  /-- Worst-case executed total Clifford+T + classical work bound along every transcript. -/
  work_le : ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (τ : (proto hM P ε δ hε0 hε1 hδ0 hδ1).Transcript),
    ((proto hM P ε δ hε0 hε1 hδ0 hδ1).transcriptWork τ : ℝ) ≤
      timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg
  /-- Uniform Born-rule simultaneous estimation accuracy `≥ 1 - δ` across EVERY `ρ : MState (QubitVec n)`. -/
  accuracy_ge : ∀ {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ρ : MState (QubitVec n)),
    1 - δ ≤ probEvent ((proto hM P ε δ hε0 hε1 hδ0 hδ1).toProtocol.transcriptLaw
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
        ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)

private lemma rtMain_resources (sk : SolovayKitaevSpec) {n M : ℕ} (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let prot := compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1
    (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
    (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
    (∀ τ : prot.Transcript,
      (prot.transcriptWork τ : ℝ) ≤
        rtTimeConst sk * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ rtPolyDeg sk) := by
  intro prot
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let d₀ : ℕ := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_ge_eps16 : ε / 16 ≤ prm.a := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin_ge : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    linarith only [h1, hmin_ge]
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h := inv_anti₀ (by positivity) ha_ge_eps16
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
  have hX_ge4 : 4 ≤ X := by
    have hε_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [X]; linarith only [hM_r, hε_gt1, hpl1, hn0]
  have hX_ge1 : 1 ≤ X := by linarith only [hX_ge4]
  have hM_le_X : (M : ℝ) ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hn0, hεp, hplp]
  have hn_le_X : (n : ℝ) ≤ X := by
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hM_r, hεp, hplp]
  have hεinv_le_X : ε⁻¹ ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
    dsimp only [X]; linarith only [hn0, hM_r, hplp]
  have hplδ_le_X : paperLog (1 / δ) ≤ X := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
    dsimp only [X]; linarith only [hn0, hM_r, hεp]
  have hFδ_le_4pl : (Fδ : ℝ) ≤ 4 * paperLog (1 / δ) := by
    have h1 : 1 < 1 / δ := by rw [one_lt_div hδ0]; linarith only [hδ1]
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1.le)
    have hpl : Real.logb 2 (1 / δ) ≤ paperLog (1 / δ) := logb_two_le_paperLog _
    have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
    dsimp only [Fδ]; push_cast; linarith only [hlt, hpl, hpl1]
  have hb_le_6X : (b : ℝ) ≤ 6 * X := by
    have hb_nat : b ≤ Fδ + 3 := by dsimp only [b, kMed]; have := Nat.div_le_self Fδ prm.J; omega
    have hb_r : (b : ℝ) ≤ (Fδ : ℝ) + 3 := by exact_mod_cast hb_nat
    linarith only [hb_r, hFδ_le_4pl, hplδ_le_X, hX_ge4]
  have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (logb_two_le_self (by linarith only [hX_ge1]))
    linarith only [prm.hJ_lt, h1]
  have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith only [h1, hM_le_X, hX_ge1]
    have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ Real.logb 2 (4 * X) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
      linarith only [prm.hJ_lt, h1]
    calc (2 : ℝ) ^ (8 * prm.J)
        = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
      _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
          rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hsingle : ∃ W_run : ℕ,
      (∀ τr : (compiledPauliRunCosted sk hM P ε hε0 hε1).Transcript,
        CostedBatchProtocol.transcriptWork τr ≤ W_run ∧
        CostedBatchProtocol.transcriptPeakQubits τr ≤ 2 * n ∧
        CostedBatchProtocol.transcriptOracleCalls τr = 0) ∧
      ((b * W_run + (M * b * b + 1) : ℕ) : ℝ) ≤ rtTimeConst sk * X ^ rtPolyDeg sk := by
    by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
    · let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
      refine ⟨L * K_dir * (8 * n + 2) + M + 1, ?_, ?_⟩
      · dsimp only [compiledPauliRunCosted]
        rw [dite_eq_left hsmall]
        intro τr
        have hw := CostedBatchProtocol.costedMap_transcriptWork_le _ (L * K_dir + M + 1) 0 _
          (CostedBatchProtocol.costedSeq_transcriptWork_le L _ (fun _ => K_dir * (8 * n + 1)) (fun l =>
            CostedBatchProtocol.costedRepeat_transcriptWork_le K_dir _ (fun td => by
              have h1 := rtPauliDirectStepCosted_work ((labelSet.pauliLabelOrder.symm l).1) td
              omega))) τr
        have hq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ (L * K_dir + M + 1) 0 _
          (CostedBatchProtocol.costedSeq_transcriptPeakQubits_le L _ (2 * n) (fun l =>
            CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le K_dir _ (fun td => by
              have h1 := rtPauliDirectStepCosted_peakQubits ((labelSet.pauliLabelOrder.symm l).1) td
              omega))) τr
        have ho := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ (L * K_dir + M + 1) 0 _
          (CostedBatchProtocol.costedSeq_transcriptOracleCalls_le L _ (fun _ => 0) (fun l =>
            CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le K_dir _ (fun td =>
              (rtPauliDirectStepCosted_oracleCalls ((labelSet.pauliLabelOrder.symm l).1) td).le))) τr
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_zero] at hw ho
        have hlin : L * (K_dir * (8 * n + 1)) + (L * K_dir + M + 1) = L * K_dir * (8 * n + 2) + M + 1 := by ring
        exact ⟨by omega, hq.trans (max_le le_rfl (Nat.zero_le _)), Nat.eq_zero_of_le_zero ho⟩
      · have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_le_X
        have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_le_X])
        exact rt_branch1_work_poly sk hX_ge4 hJ1 ha_pos ha_le8 ha_inv_X hJ_le hb_le_6X hM_le_X hL_X hn_le_X
    · have hM0_gt64 : 64 < M₀ := by
        have ha8 : (8 : ℝ) ≤ prm.a⁻¹ := by
          have := inv_anti₀ ha_pos ha_le8; norm_num at this; exact this
        have hlt : (64 : ℝ) < (M₀ : ℝ) := by nlinarith only [ha8, not_le.mp hsmall]
        exact_mod_cast hlt
      have hn4 : 4 ≤ n := by
        have hL_lt : L < 4 ^ n := by
          calc L = labelSet.card := rfl
            _ < (Finset.univ : Finset (PauliString n)).card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
                  have hmem : pauliId n ∈ labelSet := h ▸ Finset.mem_univ (pauliId n)
                  exact (Finset.mem_erase.mp hmem).1 rfl⟩)
            _ = 4 ^ n := by
                simp [PauliString, Fintype.card_fin, show Fintype.card Pauli1 = 4 by decide]
        have hM0_eq_L : M₀ = L := by dsimp only [M₀] at hM0_gt64 ⊢; exact max_eq_right (by omega)
        by_contra hlt; have hn3 : n ≤ 3 := by omega
        have h4 : 4 ^ n ≤ 4 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn3
        norm_num at h4; omega
      have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
      have hcond : 4 ≤ n ∧ 2 ≤ prm.hExp := ⟨hn4, hR2⟩
      let k_cs := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose
      have hk_spec := (pauli_countsketch_width_le_two_n hn4).choose_spec.choose_spec
      have hk1 : 1 ≤ k_cs := hk_spec.2.1
      have hk2n : 4 * k_cs + n ≤ 2 * n := hk_spec.2.2.2.2.1
      have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
      have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
      let m_max := 2 * M₀
      have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
      let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
      have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
      let L_max := pauliSlotCount m_max k_cs (pauliC1 * prm.a)
      have hL_max_pos : 1 ≤ L_max := (pauliSlotCount_spec hk1 _).1
      let M_max := max 1 (Nat.ceil (Real.sqrt (L_max : ℝ) / t_min))
      let T := 16 * prm.J / prm.ν
      let C_loop : ℕ := max 1 (T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3))
      let s_a := pauliS prm.a
      let D_max : ℝ := 64 * (m_max : ℝ) * (s_a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
      let B_coin : ℝ := (s_a : ℝ) + (L_max : ℝ) + D_max + (m_max : ℝ) * (L_max : ℝ) * (M_max : ℝ) + 2 * (L_max : ℝ) * (m_max : ℝ)
      let α_step : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (4 * (C_loop : ℝ) * (L_max : ℝ))
      have hα_pos : 0 < α_step := by
        have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
        have : (0 : ℝ) < (L_max : ℝ) := Nat.cast_pos.mpr hL_max_pos
        positivity
      let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
      let R_max : ℕ := rtRMax D_max α_step
      let S_sk : ℕ := rtSsk sk m_max D_max α_step
      let W_u : ℕ := rtWorkUnit n m_max s_a L_max M_max R_max S_sk p_bits
      let V_J : ℕ := pauliV prm.a prm.J
      refine ⟨V_J * (8 * n + L * n + 1) + C_loop * (W_u + 4 * m_max + 3) + (M + L) * (T + 2) + L + 2, ?_, ?_⟩
      · let labels : Fin L → PauliString n := fun l => (labelSet.pauliLabelOrder.symm l).1
        dsimp only [compiledPauliRunCosted]
        rw [dite_eq_right hsmall, dite_eq_left hcond]
        intro τr
        obtain ⟨τp, τc, hw, hq, ho, _⟩ := rtCostedBind_transcript_decomp _ _ τr
        have hpW := CostedBatchProtocol.costedRepeat_transcriptWork_le (C := 8 * n + 1) V_J (rtBellPilotStepCosted n)
          (fun tb => by have := rtBellPilotStepCosted_work n tb; omega) τp
        have hpQ := CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := 2 * n) V_J (rtBellPilotStepCosted n)
          (fun tb => by have := rtBellPilotStepCosted_peakQubits n tb; omega) τp
        have hpO := CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le (C := 0) V_J (rtBellPilotStepCosted n)
          (fun tb => (rtBellPilotStepCosted_oracleCalls n tb).le) τp
        simp only [mul_zero] at hpO
        have hwc := CostedBatchProtocol.addEntryCost_transcriptWork _ 0 _ τc
        have hqc := CostedBatchProtocol.addEntryCost_transcriptPeakQubits _ 0 _ τc
        have hoc := CostedBatchProtocol.addEntryCost_transcriptOracleCalls _ 0 _ τc
        have hact_pos : ∀ l : Fin L, decide (2 * prm.a ^ 2 ≤ (V_J : ℝ)⁻¹ *
            ∑ s' : Fin V_J, bellPauliSign (labels l) (CostedBatchProtocol.transcriptOut τp s') / 4) = true →
            0 < (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (CostedBatchProtocol.transcriptOut τp s') / 4 :=
          fun l hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
        have hloop := rtPauliVotingLoopCosted_props sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
          k_cs hk1 hk2n _ _ hact_pos hα_pos p_bits ht_min_pos le_rfl le_rfl le_rfl T (fun _ => 0)
        have hwm := CostedBatchProtocol.costedMap_transcriptWork_le _ ((M + L) * (T + 2) + 1) 0 _ (fun tl => (hloop tl).1)
          (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
        have hqm := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ ((M + L) * (T + 2) + 1) 0 _ (fun tl => (hloop tl).2.1)
          (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
        have hom := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ ((M + L) * (T + 2) + 1) 0 _ (fun tl => (hloop tl).2.2.le)
          (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc)
        have hC_ge : T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := le_max_right 1 _
        have hloop_C : T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 * (W_u + 4 * m_max + 3)) ≤
            C_loop * (W_u + 4 * m_max + 3) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hC_ge
        have hVJ_add : V_J * (8 * n + 1) + V_J * L * n = V_J * (8 * n + L * n + 1) := by ring
        have hwc' : CostedBatchProtocol.transcriptWork τc = (V_J * L * n + L + 1) +
            CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc) := hwc
        have hwm' : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ 0 _ τc) ≤
            T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3 * (W_u + 4 * m_max + 3)) + ((M + L) * (T + 2) + 1) := hwm
        refine ⟨hw.trans_le (by omega), ?_, ?_⟩
        · exact hq.trans_le (max_le hpQ (hqc.trans_le (max_le (Nat.zero_le _) (hqm.trans (max_le le_rfl (Nat.zero_le _))))))
        · exact ho.trans (by rw [Nat.eq_zero_of_le_zero hpO, zero_add, hoc]; exact Nat.eq_zero_of_le_zero hom)
      · exact rt_branch2_work_poly sk prm (show 2 ≤ M₀ by dsimp only [M₀]; omega) hk1
          hL_le_M hM₀_le_M hd₀_le_M hX_ge4 hM_le_X hn_le_X hεinv_le_X hb_le_6X
          ha_le8 ha_inv_le hJ_le h2J_poly
  obtain ⟨W_run, hrun_props, hpoly⟩ := hsingle
  refine ⟨fun τ => ?_, fun τ => ?_, fun τ => ?_⟩
  · have hq := CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ (M * b * b + 1) 0 _
      (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le b _ (fun t => (hrun_props t).2.1)) τ
    exact hq.trans (max_le le_rfl (Nat.zero_le _))
  · have ho := CostedBatchProtocol.costedMap_transcriptOracleCalls_le _ (M * b * b + 1) 0 _
      (CostedBatchProtocol.costedRepeat_transcriptOracleCalls_le b _ (fun t => (hrun_props t).2.2.le)) τ
    simp only [mul_zero] at ho
    exact Nat.eq_zero_of_le_zero ho
  · have hw := CostedBatchProtocol.costedMap_transcriptWork_le _ (M * b * b + 1) 0 _
      (CostedBatchProtocol.costedRepeat_transcriptWork_le b _ (fun t => (hrun_props t).1)) τ
    exact (Nat.cast_le.mpr hw).trans hpoly

/-- **Concrete full executed-runtime witness for Main Theorem 1 (`pauliTomoCompiledFullWitness`):**
    exposes `compiledPauliMainCosted` directly under `SolovayKitaevSpec` only, with zero
    undischarged hypotheses, for direct downstream consumption by `WUP.ADAPTGradients`. -/
noncomputable def pauliTomoCompiledFullWitness (sk : SolovayKitaevSpec) :
    PauliTomoCompiledFullSpec sk :=
  let hres := thm_main_pauli_compiled_resources sk
  { constC := hres.choose
    constC_pos := hres.choose_spec.choose_spec.choose_spec.1
    polyDeg := rtPolyDeg sk
    timeConst := rtTimeConst sk
    timeConst_pos := rtTimeConst_pos sk
    proto := fun hM P ε δ hε0 hε1 hδ0 hδ1 => compiledPauliMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1
    copies_le := fun {n M} hM P ε δ hε0 hε1 hδ0 hδ1 τ => by
      have hspec := hres.choose_spec.choose_spec.choose_spec.2.2 n M hM P ε δ hε0 hε1 hδ0 hδ1
      have heq := compiledPauliMainCosted_toProtocol sk hM P ε δ hε0 hε1 hδ0 hδ1
      have htr : ∀ {P₁ P₂ : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2} (h : P₁ = P₂)
          (τ' : P₁.Transcript), AdaptiveBatchProtocol.transcriptCopies τ' =
          AdaptiveBatchProtocol.transcriptCopies (h ▸ τ') := fun h _ => by subst h; rfl
      change (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ _
      rw [htr heq τ]
      exact hspec.1 (heq ▸ τ)
    peakQubits_le := fun hM P ε δ hε0 hε1 hδ0 hδ1 =>
      (rtMain_resources sk hM P ε δ hε0 hε1 hδ0 hδ1).1
    oracleCalls_eq_zero := fun hM P ε δ hε0 hε1 hδ0 hδ1 =>
      (rtMain_resources sk hM P ε δ hε0 hε1 hδ0 hδ1).2.1
    work_le := fun hM P ε δ hε0 hε1 hδ0 hδ1 =>
      (rtMain_resources sk hM P ε δ hε0 hε1 hδ0 hδ1).2.2
    accuracy_ge := fun {n M} hM P ε δ hε0 hε1 hδ0 hδ1 ρ => by
      have hspec := hres.choose_spec.choose_spec.choose_spec.2.2 n M hM P ε δ hε0 hε1 hδ0 hδ1
      have heq := compiledPauliMainCosted_toProtocol sk hM P ε δ hε0 hε1 hδ0 hδ1
      have hprob : ∀ {P₁ P₂ : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2} (h : P₁ = P₂),
          probEvent (P₁.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) =
          probEvent (P₂.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) :=
        fun h => by subst h; rfl
      rw [hprob heq]
      exact hspec.2.2 ρ }

/-- **Main Theorem 1 — Full Executed Compiled Runtime (`thm:main-pauli`, `app_pauli_gates.tex:1–78`):**
    Under `SolovayKitaevSpec` ONLY, constructs ONE state-independent compiled Clifford+T
    `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B` (`B ≤ 2`) whose EVERY transcript obeys:
    - copy bound `≤ constC * ε⁻¹ ^ 4 * paperLog (2 + d₀) * paperLog (M / δ)`,
    - peak live qubits `≤ 2 * n` (zero extra ancillas),
    - oracle calls `= 0`,
    - total executed Clifford+T + classical work `≤ timeConst * (n + M + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg`,
    - AND simultaneous Born-rule estimation accuracy `≤ ε` with probability `≥ 1 - δ` on EVERY
      `ρ : MState (QubitVec n)`. -/
theorem thm_main_pauli_compiled_full_runtime (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
          B ≤ 2 ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
          (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  let w := pauliTomoCompiledFullWitness sk
  exact ⟨w.constC, w.polyDeg, w.timeConst, w.constC_pos, w.timeConst_pos,
    fun n M hM P ε δ hε0 hε1 hδ0 hδ1 =>
      ⟨2, w.proto hM P ε δ hε0 hε1 hδ0 hδ1, le_rfl,
       w.copies_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.peakQubits_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.oracleCalls_eq_zero hM P ε δ hε0 hε1 hδ0 hδ1,
       w.work_le hM P ε δ hε0 hε1 hδ0 hδ1,
       w.accuracy_ge hM P ε δ hε0 hε1 hδ0 hδ1⟩⟩

end MainCompiledFullRuntime

end WUP.PauliTomography
