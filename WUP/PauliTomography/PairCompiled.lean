import WUP.PauliTomography.PairCompiledCore
import WUP.PauliTomography.PairNoCap

/-!
# Two-Copy Empirical-Square Pauli Tomography — Compiled Retry Tree & Main Theorem
  (`WUP.PauliTomography.PairCompiled`)

End-to-end Clifford+T compiled protocol and executed-resource certification for
**Proposition E.4** (`prop:pair-nocap`, `app_full_pair.tex:6–56`):

1. **Compiled 4-Quarter Retry Tree (`compiledPairRetryQuarterCosted`,
   `compiledPairRetrySubCosted`, `compiledPairRoundCosted`):**
   - Exact erasure to `pairRetrySubProto` and `pairRoundProto` with uniform state-independent
     `ProtoOutTVLe` `≤ (9 * pairN a * ν^3) * pairCopyTVErr`.
   - Exact deterministic copy cap `≤ 9 * pairN a * ν^3`, peak live qubits `≤ 2 * n + m_max`
     (`0` extra ancillas), and executed work `≤ (9 * pairN a * ν^3) * (pairWorkUnit + m_max)`.
2. **Compiled Adaptive Weighted Voting Loop & Single Run (`compiledPairVotingLoopCosted`,
   `compiledPairRunCosted`):**
   - Works for **ALL `n : ℕ`** (no `4 ≤ n` CountSketch restriction).
   - Replaces 0-copy `offsetCellsProto` with `compiledOffsetCellsCosted`, chooses `(α_pulse, p_bits)`
     polynomially so total single-run TV error is `≤ 2 ^ (-(8 * J))` uniformly over ALL `ρ`.
3. **Compiled Proposition E.4 (`compiledPairMainCosted`, `prop_pair_nocap_compiled`):**
   - Single state-independent `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2` (`∀ ρ` inside).
   - Along EVERY transcript `τ`:
     - `transcriptCopies τ ≤ constC * ε⁻¹ ^ 4 * paperLog (2 + d₀) * paperLog (M / δ)`,
     - `transcriptPeakQubits τ ≤ 2 * n + 2 * M`,
     - `transcriptWork τ ≤ timeConst * (n + M + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg`
       (actual executed Clifford+T gates + Solovay-Kitaev bit-ops + classical rounding/voting/median
       bit-ops from `CostedBatchProtocol`).
   - For EVERY `ρ : MState (QubitVec n)`, discharged Born-rule simultaneous accuracy `≥ 1 - δ`
     combining uniform `ProtoOutTVLe ≤ 2^(-8 J)` + ideal `prop_pair_run` (`< 4 * 2^(-8 J)`) +
     `pauli_median_amplification`.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 1: General `CostedBatchProtocol` & Schedule Helpers -/

section CostedHelpers

private lemma toProtocol_costedBind_eq_protoBind {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B) :
    (CostedBatchProtocol.costedBind P f).toProtocol =
      protoBind P.toProtocol (fun a => (f a).toProtocol) :=
  (CostedBatchProtocol.toProtocol_costedBind P f).trans (batchBind_eq_protoBind _ _)

private lemma toProtocol_costedMap_eq_protoMap {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedMap g b q P).toProtocol = protoMap g P.toProtocol :=
  (CostedBatchProtocol.toProtocol_costedMap g b q P).trans (batchMap_eq_protoMap _ _)

private lemma toProtocol_costedRepeat_eq_protoRepeat {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedRepeat N P).toProtocol = protoRepeat N P.toProtocol :=
  (CostedBatchProtocol.toProtocol_costedRepeat N P).trans (batchRepeat_eq_protoRepeat _ _)

private lemma toProtocol_costedSeq_eq_protoSeq {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (Ps : Fin N → CostedBatchProtocol d α B) :
    (CostedBatchProtocol.costedSeq N Ps).toProtocol = protoSeq N (fun i => (Ps i).toProtocol) :=
  (CostedBatchProtocol.toProtocol_costedSeq N Ps).trans (batchSeq_eq_protoSeq _ _)

private lemma costedTranscriptOut_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂)
    (Φ : Out → Prop) (h₂ : ∀ τ : P₂.Transcript, Φ (P₂.transcriptOut τ)) :
    ∀ τ : P₁.Transcript, Φ (P₁.transcriptOut τ) := by
  subst h; exact h₂

private lemma costedTranscriptCopies_real_le_of_proto_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B} (h : P₁ = P₂) {C : ℝ}
    (h₂ : ∀ τ : P₂.Transcript, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C) :
    ∀ τ : P₁.Transcript, (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤ C := by
  subst h; exact h₂

private lemma costedTranscriptCopies_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptCopies τ ≤ C) :
    ∀ τ : P₁.Transcript, P₁.transcriptCopies τ ≤ C := by
  subst h; exact h₂

private lemma costedTranscriptWork_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (C : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptWork τ ≤ C) :
    ∀ τ : P₁.Transcript, P₁.transcriptWork τ ≤ C := by
  subst h; exact h₂

private lemma costedTranscriptPeakQubits_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : CostedBatchProtocol d Out B} (h : P₁ = P₂) (Q : ℕ)
    (h₂ : ∀ τ : P₂.Transcript, P₂.transcriptPeakQubits τ ≤ Q) :
    ∀ τ : P₁.Transcript, P₁.transcriptPeakQubits τ ≤ Q := by
  subst h; exact h₂

private lemma costedBind_out_exists {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    ∃ (τ₁ : P.Transcript) (τ₂ : (f (P.transcriptOut τ₁)).Transcript),
      CostedBatchProtocol.transcriptOut τ = CostedBatchProtocol.transcriptOut τ₂ :=
  ⟨(CostedBatchProtocol.costedBindTranscriptEquiv P f τ).1,
   (CostedBatchProtocol.costedBindTranscriptEquiv P f τ).2,
   CostedBatchProtocol.costedBind_transcriptOut P f τ⟩

private lemma costedMap_out_exists {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B)
    (τ : (CostedBatchProtocol.costedMap g b q P).Transcript) :
    ∃ (τ₁ : P.Transcript),
      CostedBatchProtocol.transcriptOut τ = g (P.transcriptOut τ₁) := by
  obtain ⟨τ₁, _, h⟩ := costedBind_out_exists P (fun a => .halt (g a) b q) τ
  exact ⟨τ₁, h⟩

private lemma costedBind_transcriptCopies_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ₁ : P.Transcript, P.transcriptCopies τ₁ ≤ C₁)
    (h₂ : ∀ (τ₁ : P.Transcript) (τ₂ : (f (P.transcriptOut τ₁)).Transcript),
      (f (P.transcriptOut τ₁)).transcriptCopies τ₂ ≤ C₂)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [CostedBatchProtocol.costedBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

private lemma costedBind_transcriptWork_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ₁ : P.Transcript, P.transcriptWork τ₁ ≤ C₁)
    (h₂ : ∀ (τ₁ : P.Transcript) (τ₂ : (f (P.transcriptOut τ₁)).Transcript),
      (f (P.transcriptOut τ₁)).transcriptWork τ₂ ≤ C₂)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤ C₁ + C₂ := by
  rw [CostedBatchProtocol.costedBind_transcriptWork]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

private lemma costedBind_transcriptPeakQubits_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B Q₁ Q₂ : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (h₁ : ∀ τ₁ : P.Transcript, P.transcriptPeakQubits τ₁ ≤ Q₁)
    (h₂ : ∀ (τ₁ : P.Transcript) (τ₂ : (f (P.transcriptOut τ₁)).Transcript),
      (f (P.transcriptOut τ₁)).transcriptPeakQubits τ₂ ≤ Q₂)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ max Q₁ Q₂ := by
  rw [CostedBatchProtocol.costedBind_transcriptPeakQubits]
  exact max_le_max (h₁ _) (h₂ _ _)

private lemma costed_pauliV_le_mul_one {a : ℝ} (E : ℕ) (hE : 1 ≤ E) :
    pauliV a E ≤ E * pauliV a 1 := by
  unfold pauliV
  refine max_le (by
    have h1 : 1 ≤ max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) := le_max_left 1 _
    nlinarith) ?_
  have h1 : 4096 * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 =
      (E : ℝ) * (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2) := by
    push_cast; ring
  rw [h1]
  refine Nat.ceil_le.mpr ?_
  have h2 : 4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤
      (max 1 (Nat.ceil (4096 * ((1 : ℕ) : ℝ) / ((pauliC1 * a) * a) ^ 2)) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  push_cast at h2 ⊢
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg E)

private lemma pair_pauliS_ge_one {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 1 ≤ pauliS a := by
  have hR := (pairParams_bounds ha_pos ha_le ha_pow).2.1
  have hR1 : 1 ≤ pauliR a := by
    have : (1 : ℝ) ≤ (pauliR a : ℝ) := by
      rw [hR, one_le_div (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast this
  unfold pauliS rotStep
  rw [div_one, Nat.ceil_natCast]
  omega

private lemma pair_pairN_ge_one {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 1 ≤ pairN a := by
  have hS := pair_pauliS_ge_one ha_pos ha_le ha_pow
  have hB : 1 ≤ pairB a := le_max_left 1 _
  unfold pairN; nlinarith

private lemma pauliStartStrength_antitone_m {H m₀ m_max : ℕ} {a : ℝ}
    (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (hle : m₀ ≤ m_max) (ha : 0 < a) :
    pauliStartStrength H m_max a ≤ pauliStartStrength H m₀ a := by
  have hm_max : 1 ≤ m_max := le_trans hm₀ hle
  have hspec_max := pauliStartStrength_spec hH hm_max ha
  have hspec_0 := pauliStartStrength_spec hH hm₀ ha
  obtain ⟨e_max, he_max⟩ := hspec_max.2.2.2.1
  obtain ⟨e₀, he₀⟩ := hspec_0.2.2.2.1
  have hsqrt_le : Real.sqrt (m₀ : ℝ) ≤ Real.sqrt (m_max : ℝ) :=
    Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
  have hsqrt0_pos : 0 < Real.sqrt (m₀ : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm₀)
  have hdiv_le : 1 / Real.sqrt (m_max : ℝ) ≤ 1 / Real.sqrt (m₀ : ℝ) :=
    one_div_le_one_div_of_le hsqrt0_pos hsqrt_le
  have hmin_le : min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m_max : ℝ)) ≤
      min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
    min_le_min_left _ hdiv_le
  have htarget_le : pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m_max : ℝ)) ≤
      pauliC1 * min (a * (2 : ℝ) ^ (-(H : ℤ))) (1 / Real.sqrt (m₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left hmin_le pauliC1_pos.le
  have hlt : (2 : ℝ) ^ (-(e_max : ℤ)) < (2 : ℝ) ^ (1 - (e₀ : ℤ)) := by
    have h1 : (2 : ℝ) ^ (-(e_max : ℤ)) < 2 * (2 : ℝ) ^ (-(e₀ : ℤ)) := by
      rw [← he_max, ← he₀]; linarith [hspec_max.2.1, htarget_le, hspec_0.2.2.1]
    have h2 : 2 * (2 : ℝ) ^ (-(e₀ : ℤ)) = (2 : ℝ) ^ (1 - (e₀ : ℤ)) := by
      rw [show (1 : ℤ) - (e₀ : ℤ) = 1 + -(e₀ : ℤ) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    linarith
  have hexp : -(e_max : ℤ) < 1 - (e₀ : ℤ) := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlt
  rw [he_max, he₀]
  exact zpow_le_zpow_right₀ one_le_two (by omega)

private lemma pauliScheduleStrength_bounds {H m₀ m_max : ℕ} {a : ℝ}
    (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (hle : m₀ ≤ m_max) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (idx : ℕ) :
    pauliStartStrength H m_max a ≤ pauliScheduleStrength H m₀ a idx ∧
    pauliScheduleStrength H m₀ a idx ≤ 1 := by
  have hspec := pauliStartStrength_spec hH hm₀ ha_pos
  have hanti := pauliStartStrength_antitone_m hH hm₀ hle ha_pos
  have hca_le1 : pauliC1 * a ≤ 1 := by unfold pauliC1; linarith only [ha_le]
  unfold pauliScheduleStrength
  split_ifs with hlt
  · constructor
    · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ idx := one_le_pow₀ (by norm_num)
      nlinarith [hspec.1, hanti]
    · have h2 : (2 : ℝ) ^ idx ≤ (2 : ℝ) ^ H := pow_le_pow_right₀ (by norm_num) hlt.le
      have h1 : (2 : ℝ) ^ idx * pauliStartStrength H m₀ a ≤ (2 : ℝ) ^ H * pauliStartStrength H m₀ a :=
        mul_le_mul_of_nonneg_right h2 hspec.1.le
      linarith [h1, hspec.2.2.2.2.2, hca_le1]
  · constructor
    · have h2H : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
      nlinarith [hspec.1, hspec.2.2.2.2.2, hanti]
    · exact hca_le1

private lemma pair_logb_two_le_self {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  have hsub : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx0.ne' (by norm_num)
  nlinarith

private lemma pair_log_poly {X : ℝ} (hX1 : 1 ≤ X) (A : ℝ) (e : ℕ) (hA1 : 1 ≤ A) :
    Real.logb 2 (A * X ^ e) ≤ (A + (e : ℝ)) * X := by
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
  have h1 : Real.logb 2 A ≤ A := pair_logb_two_le_self hA1
  have h2 : Real.logb 2 X ≤ X := pair_logb_two_le_self hX1
  have he : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  nlinarith only [h1, h2, hX1, hA1, he]

end CostedHelpers

/-! ## Section 2: Compiled Retry-Tree State, Quarter Combinator & `compiledPairRoundCosted` -/

section CompiledPairRetryTree

/-- Compiled classical state carried between quarters of the PairNoCap 4-quarter retry tree. -/
structure CompiledPairRetryState (n m₀ : ℕ) where
  active : Finset (Fin m₀)
  groups : List (Σ m_g : ℕ, CompiledPairVerifCircuit n m_g)
  assign : ∀ i : Fin m₀, i ∈ active → Σ gIdx : Fin groups.length, Fin (groups.get gIdx).1
  zPrev : Fin m₀ → ℝ

/-- Exact erasure to the ideal `PairRetryState n m₀`. -/
def CompiledPairRetryState.toIdeal {n m₀ : ℕ} (cst : CompiledPairRetryState n m₀) :
    PairRetryState n m₀ where
  active := cst.active
  groups := cst.groups.map fun g => ⟨g.1, g.2.toIdeal⟩
  assign := fun i hi =>
    let a := cst.assign i hi
    have hlen : a.1.val < (cst.groups.map fun g => (⟨g.1, g.2.toIdeal⟩ : Σ m_g : ℕ, PairVerifCircuit n m_g)).length := by
      rw [List.length_map]; exact a.1.isLt
    have hget : ((cst.groups.map fun g => (⟨g.1, g.2.toIdeal⟩ : Σ m_g : ℕ, PairVerifCircuit n m_g)).get ⟨a.1.val, hlen⟩).1 =
        (cst.groups.get a.1).1 := by
      rw [List.get_eq_getElem, List.getElem_map, List.get_eq_getElem]
    ⟨⟨a.1.val, hlen⟩, hget.symm ▸ a.2⟩
  zPrev := cst.zPrev

/-- Restrict a `CompiledPairRetryState` to a subset of active positions (keeping identical saved groups). -/
def CompiledPairRetryState.restrict {n m₀ : ℕ} (cst : CompiledPairRetryState n m₀)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) : CompiledPairRetryState n m₀ where
  active := S
  groups := cst.groups
  assign := fun i hi => cst.assign i (hS hi)
  zPrev := cst.zPrev

/-- Merge two disjoint-active `CompiledPairRetryState`s (forwarding first-try passes + retry passes). -/
def CompiledPairRetryState.merge {n m₀ : ℕ} (cst₁ cst₂ : CompiledPairRetryState n m₀) :
    CompiledPairRetryState n m₀ where
  active := cst₁.active ∪ cst₂.active
  groups := cst₁.groups ++ cst₂.groups
  assign := fun i hi =>
    if h1 : i ∈ cst₁.active then
      let a₁ := cst₁.assign i h1
      ⟨⟨a₁.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨a₁.1.val, by rw [List.length_append]; omega⟩ =
            cst₁.groups.get a₁.1 := List.getElem_append_left a₁.1.isLt
        exact hget ▸ a₁.2⟩
    else
      have h2 : i ∈ cst₂.active := (Finset.mem_union.mp hi).resolve_left h1
      let a₂ := cst₂.assign i h2
      ⟨⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩, by
        have hget : (cst₁.groups ++ cst₂.groups).get ⟨cst₁.groups.length + a₂.1.val, by rw [List.length_append]; omega⟩ =
            cst₂.groups.get a₂.1 := by simp [List.getElem_append_right]
        exact hget ▸ a₂.2⟩
  zPrev := fun i => if i ∈ cst₁.active then cst₁.zPrev i else cst₂.zPrev i

/-- Convert a well-formed `CompiledPairRetryState` into a `CompiledPairSavedBundle`. -/
def CompiledPairRetryState.toBundle {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (t : ℝ) (ht : 0 < t) (cst : CompiledPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hu : ∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t)
    (hP_ok : ∀ i (hi : i ∈ cst.active),
      (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i)
    (hinj : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
      (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
      hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) :
    CompiledPairSavedBundle n cst.active.card cst.groups.length :=
  let eA := cst.active.pauliActiveOrder
  { t := t
    ht_pos := ht
    P_pos := fun idx => P_pos (eA.symm idx).1
    mGrp := fun g => (cst.groups.get g).1
    circ := fun g => (cst.groups.get g).2
    grp := fun idx => (cst.assign (eA.symm idx).1 (eA.symm idx).2).1
    posInGrp := fun idx => (cst.assign (eA.symm idx).1 (eA.symm idx).2).2
    hP_eq := fun idx => hP_ok (eA.symm idx).1 (eA.symm idx).2
    ht_eq := hu
    hG_pos := by obtain ⟨i, hi⟩ := hne; have := (cst.assign i hi).1.isLt; omega
    hpos_inj := fun idx₁ idx₂ hg hpos => by
      have hi := hinj _ (eA.symm idx₁).2 _ (eA.symm idx₂).2 hg hpos
      exact eA.symm.injective (Subtype.ext hi) }

/-- Well-formedness invariant preserved by `compiledPairRetrySubCosted`: every saved group has
    width `≤ m_max`, mixture size `≤ pauliS a`, linear verification-field `L¹` norm
    `≤ pairVerifFieldBound`, and every active position satisfies `p_pos i / 2 ≤ |zPrev i|`. -/
def CompiledPairRetryState.WF {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ)
    (cst : CompiledPairRetryState n m₀) : Prop :=
  (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max) ∧
  (∀ g : Fin cst.groups.length, (cst.groups.get g).2.L_mix ≤ pauliS a) ∧
  (∀ g : Fin cst.groups.length, ∀ l : Fin (cst.groups.get g).2.L_mix,
    ∑ i : Fin (cst.groups.get g).1, |(cst.groups.get g).2.cF l i| ≤
      pairVerifFieldBound a m_max t_min u_max) ∧
  (∀ i ∈ cst.active, p_pos i / 2 ≤ |cst.zPrev i|)

private lemma CompiledPairRetryState.WF_empty {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ) (z : Fin m₀ → ℝ) :
    CompiledPairRetryState.WF p_pos a m_max t_min u_max
      ({ active := ∅, groups := [], assign := fun _ h => False.elim (Finset.notMem_empty _ h), zPrev := z } :
        CompiledPairRetryState n m₀) :=
  ⟨fun g => Fin.elim0 g, fun g => Fin.elim0 g, fun g => Fin.elim0 g,
   fun _ h => False.elim (Finset.notMem_empty _ h)⟩

private lemma CompiledPairRetryState.WF_restrict {n m₀ : ℕ}
    {p_pos : Fin m₀ → ℝ} {a : ℝ} {m_max : ℕ} {t_min u_max : ℝ}
    {cst : CompiledPairRetryState n m₀} (h : cst.WF p_pos a m_max t_min u_max)
    (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) :
    (cst.restrict S hS).WF p_pos a m_max t_min u_max :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi => h.2.2.2 i (hS hi)⟩

private lemma CompiledPairRetryState.WF_merge {n m₀ : ℕ}
    {p_pos : Fin m₀ → ℝ} {a : ℝ} {m_max : ℕ} {t_min u_max : ℝ}
    {cst₁ cst₂ : CompiledPairRetryState n m₀}
    (h₁ : cst₁.WF p_pos a m_max t_min u_max) (h₂ : cst₂.WF p_pos a m_max t_min u_max) :
    (cst₁.merge cst₂).WF p_pos a m_max t_min u_max := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    change ((cst₁.groups ++ cst₂.groups)[g.val]'hgis).1 ≤ m_max
    by_cases hlt : g.val < cst₁.groups.length
    · rw [List.getElem_append_left hlt]; exact h₁.1 ⟨g.val, hlt⟩
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact h₂.1 ⟨g.val - cst₁.groups.length, by rw [List.length_append] at hgis; omega⟩
  · intro g
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    change ((cst₁.groups ++ cst₂.groups)[g.val]'hgis).2.L_mix ≤ pauliS a
    by_cases hlt : g.val < cst₁.groups.length
    · rw [List.getElem_append_left hlt]; exact h₁.2.1 ⟨g.val, hlt⟩
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact h₂.2.1 ⟨g.val - cst₁.groups.length, by rw [List.length_append] at hgis; omega⟩
  · intro g l
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    by_cases hlt : g.val < cst₁.groups.length
    · have hget : (cst₁.merge cst₂).groups.get g = cst₁.groups.get ⟨g.val, hlt⟩ := by
        change (cst₁.groups ++ cst₂.groups)[g.val]'hgis = cst₁.groups[g.val]'hlt
        exact List.getElem_append_left hlt
      have hcast : ∀ (x y : Σ m_g : ℕ, CompiledPairVerifCircuit n m_g) (hxy : x = y)
          (l' : Fin x.2.L_mix),
          (∀ l₀ : Fin y.2.L_mix, ∑ i : Fin y.1, |y.2.cF l₀ i| ≤ pairVerifFieldBound a m_max t_min u_max) →
          ∑ i : Fin x.1, |x.2.cF l' i| ≤ pairVerifFieldBound a m_max t_min u_max := by
        intro x y hxy l' hy; subst hxy; exact hy l'
      exact hcast _ _ hget l (h₁.2.2.1 ⟨g.val, hlt⟩)
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      have hidx : g.val - cst₁.groups.length < cst₂.groups.length := by
        rw [List.length_append] at hgis; omega
      have hget : (cst₁.merge cst₂).groups.get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hidx⟩ := by
        change (cst₁.groups ++ cst₂.groups)[g.val]'hgis = cst₂.groups[g.val - cst₁.groups.length]'hidx
        exact List.getElem_append_right hge
      have hcast : ∀ (x y : Σ m_g : ℕ, CompiledPairVerifCircuit n m_g) (hxy : x = y)
          (l' : Fin x.2.L_mix),
          (∀ l₀ : Fin y.2.L_mix, ∑ i : Fin y.1, |y.2.cF l₀ i| ≤ pairVerifFieldBound a m_max t_min u_max) →
          ∑ i : Fin x.1, |x.2.cF l' i| ≤ pairVerifFieldBound a m_max t_min u_max := by
        intro x y hxy l' hy; subst hxy; exact hy l'
      exact hcast _ _ hget l (h₂.2.2.1 ⟨g.val - cst₁.groups.length, hidx⟩)
  · intro i hi
    change p_pos i / 2 ≤ |if i ∈ cst₁.active then cst₁.zPrev i else cst₂.zPrev i|
    by_cases h1 : i ∈ cst₁.active
    · rw [ite_eq_left h1]; exact h₁.2.2.2 i h1
    · rw [ite_eq_right h1]; exact h₂.2.2.2 i ((Finset.mem_union.mp hi).resolve_left h1)

private lemma pairRetryState_ext_eq {n m₀ : ℕ} {st₁ st₂ : PairRetryState n m₀}
    (hact : st₁.active = st₂.active) (hgrp : st₁.groups = st₂.groups)
    (hassign : ∀ i (h₁ : i ∈ st₁.active) (h₂ : i ∈ st₂.active),
      (st₁.assign i h₁).1.val = (st₂.assign i h₂).1.val ∧
      HEq (st₁.assign i h₁).2 (st₂.assign i h₂).2)
    (hz : st₁.zPrev = st₂.zPrev) : st₁ = st₂ := by
  cases st₁ with
  | mk a₁ g₁ as₁ z₁ =>
    cases st₂ with
    | mk a₂ g₂ as₂ z₂ =>
      dsimp only at hact hgrp hassign hz
      subst hact; subst hgrp; subst hz
      congr 1; funext i hi
      obtain ⟨hv, h2⟩ := hassign i hi hi
      cases h1 : as₁ i hi with
      | mk idx₁ pos₁ =>
        cases h2' : as₂ i hi with
        | mk idx₂ pos₂ =>
          rw [h1, h2'] at hv h2
          have hg : idx₁ = idx₂ := Fin.ext hv
          subst hg
          exact Sigma.ext rfl (heq_iff_eq.mpr (eq_of_heq h2))

private lemma CompiledPairRetryState.restrict_toIdeal {n m₀ : ℕ}
    (cst : CompiledPairRetryState n m₀) (S : Finset (Fin m₀)) (hS : S ⊆ cst.active) :
    (cst.restrict S hS).toIdeal = cst.toIdeal.restrict S hS := by
  refine pairRetryState_ext_eq rfl rfl (fun i hi _ => ⟨rfl, HEq.rfl⟩) rfl

private lemma fin_heq_of_eq_rec {G : ℕ} {f : Fin G → ℕ} {g₁ g₂ : Fin G}
    (hg : g₁ = g₂) {x₁ : Fin (f g₁)} {x₂ : Fin (f g₂)} (h : hg ▸ x₁ = x₂) : HEq x₁ x₂ := by
  subst hg; exact heq_iff_eq.mpr h

private lemma fin_eq_rec_of_heq {G : ℕ} {f : Fin G → ℕ} {g₁ g₂ : Fin G}
    (hg : g₁ = g₂) {x₁ : Fin (f g₁)} {x₂ : Fin (f g₂)} (h : HEq x₁ x₂) : hg ▸ x₁ = x₂ := by
  subst hg; exact eq_of_heq h

private lemma heq_dite_pos {p : Prop} [Decidable p] {α : Type*} {β : α → Type*}
    (hp : p) (a : p → Sigma β) (b : ¬ p → Sigma β) :
    HEq (dite p a b).2 (a hp).2 := by
  have h : ∀ (x y : Sigma β), x = y → HEq x.2 y.2 := fun x y hxy => by subst hxy; rfl
  exact h _ _ (dite_eq_left hp)

private lemma heq_dite_neg {p : Prop} [Decidable p] {α : Type*} {β : α → Type*}
    (hp : ¬ p) (a : p → Sigma β) (b : ¬ p → Sigma β) :
    HEq (dite p a b).2 (b hp).2 := by
  have h : ∀ (x y : Sigma β), x = y → HEq x.2 y.2 := fun x y hxy => by subst hxy; rfl
  exact h _ _ (dite_eq_right hp)

private lemma cast_sigma_fin_heq {F : ℕ → Type*} {x y : Σ m, F m} (h : x = y) (z : Fin y.1) :
    HEq (h ▸ z) z := by
  subst h; rfl

private lemma CompiledPairRetryState.merge_toIdeal {n m₀ : ℕ}
    (cst₁ cst₂ : CompiledPairRetryState n m₀) :
    (cst₁.merge cst₂).toIdeal = cst₁.toIdeal.merge cst₂.toIdeal := by
  refine pairRetryState_ext_eq rfl List.map_append (fun i h₁ h₂ => ?_) rfl
  constructor
  · dsimp only [CompiledPairRetryState.merge, CompiledPairRetryState.toIdeal, PairRetryState.merge]
    by_cases ha : i ∈ cst₁.active
    · simp only [ha, ↓reduceDIte]
    · simp only [ha, ↓reduceDIte, List.length_map]
  · by_cases ha : i ∈ cst₁.active
    · have hL : HEq (((cst₁.merge cst₂).toIdeal.assign i h₁).2) (cst₁.assign i ha).2 := by
        dsimp only [CompiledPairRetryState.toIdeal, CompiledPairRetryState.merge]
        refine (eqRec_heq _ _).trans ?_
        refine (heq_dite_pos ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.groups ++ cst₂.groups).get
            ⟨(cst₁.assign i ha).1.val, by rw [List.length_append]; omega⟩ =
            cst₁.groups.get (cst₁.assign i ha).1 := List.getElem_append_left (cst₁.assign i ha).1.isLt
        exact cast_sigma_fin_heq hget _
      have hR : HEq (((cst₁.toIdeal.merge cst₂.toIdeal).assign i h₂).2) (cst₁.assign i ha).2 := by
        dsimp only [CompiledPairRetryState.toIdeal, PairRetryState.merge]
        refine (heq_dite_pos ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.toIdeal.groups ++ cst₂.toIdeal.groups).get
            ⟨(cst₁.toIdeal.assign i ha).1.val, by rw [List.length_append]; omega⟩ =
            cst₁.toIdeal.groups.get (cst₁.toIdeal.assign i ha).1 :=
          List.getElem_append_left (cst₁.toIdeal.assign i ha).1.isLt
        refine (cast_sigma_fin_heq hget _).trans ?_
        exact eqRec_heq _ _
      exact hL.trans hR.symm
    · have hb : i ∈ cst₂.active := (Finset.mem_union.mp h₁).resolve_left ha
      have hL : HEq (((cst₁.merge cst₂).toIdeal.assign i h₁).2) (cst₂.assign i hb).2 := by
        dsimp only [CompiledPairRetryState.toIdeal, CompiledPairRetryState.merge]
        refine (eqRec_heq _ _).trans ?_
        refine (heq_dite_neg ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.groups ++ cst₂.groups).get
            ⟨cst₁.groups.length + (cst₂.assign i hb).1.val, by rw [List.length_append]; omega⟩ =
            cst₂.groups.get (cst₂.assign i hb).1 := by simp [List.getElem_append_right]
        exact cast_sigma_fin_heq hget _
      have hR : HEq (((cst₁.toIdeal.merge cst₂.toIdeal).assign i h₂).2) (cst₂.assign i hb).2 := by
        dsimp only [CompiledPairRetryState.toIdeal, PairRetryState.merge]
        refine (heq_dite_neg ha _ _).trans ?_
        dsimp only
        have hget : (cst₁.toIdeal.groups ++ cst₂.toIdeal.groups).get
            ⟨cst₁.toIdeal.groups.length + (cst₂.toIdeal.assign i hb).1.val, by rw [List.length_append]; omega⟩ =
            cst₂.toIdeal.groups.get (cst₂.toIdeal.assign i hb).1 := by simp [List.getElem_append_right]
        refine (cast_sigma_fin_heq hget _).trans ?_
        exact eqRec_heq _ _
      exact hL.trans hR.symm

private lemma pairTransitionProto_bundle_congr {n m G₁ G₂ : ℕ}
    (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (b₁ : PairSavedBundle n m G₁) (b₂ : PairSavedBundle n m G₂)
    (hG : G₁ = G₂) (ht : b₁.t = b₂.t) (hP : b₁.P_pos = b₂.P_pos)
    (hmGrp : ∀ g : Fin G₁, b₁.mGrp g = b₂.mGrp (Fin.cast hG g))
    (hcirc : ∀ g : Fin G₁, HEq (b₁.circ g) (b₂.circ (Fin.cast hG g)))
    (hgrp : ∀ i : Fin m, (b₁.grp i).val = (b₂.grp i).val)
    (hpos : ∀ i : Fin m, HEq (b₁.posInGrp i) (b₂.posInGrp i))
    (p_pos z_prev : Fin m → ℝ) :
    pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow b₁ p_pos z_prev =
      pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow b₂ p_pos z_prev := by
  subst hG
  have hb : b₁ = b₂ := by
    cases b₁ with
    | mk t₁ ht₁ P₁ m₁ c₁ g₁ p₁ _ _ _ _ =>
      cases b₂ with
      | mk t₂ ht₂ P₂ m₂ c₂ g₂ p₂ _ _ _ _ =>
        dsimp only at ht hP hmGrp hcirc hgrp hpos
        subst ht; subst hP
        have hm : m₁ = m₂ := funext fun g => hmGrp g
        subst hm
        have hc : c₁ = c₂ := funext fun g => eq_of_heq (hcirc g)
        subst hc
        have hg : g₁ = g₂ := funext fun i => Fin.ext (hgrp i)
        subst hg
        have hp : p₁ = p₂ := funext fun i => eq_of_heq (hpos i)
        subst hp
        rfl
  rw [hb]

/-- Outcome of a compiled scale-`2^r` PairNoCap retry-tree call. -/
structure CompiledPairRetryOut (n m₀ : ℕ) where
  passedState : CompiledPairRetryState n m₀
  missed : Finset (Fin m₀)
  voteSign : Fin m₀ → Option Bool

/-- Exact erasure to the ideal `PairRetryOut n m₀`. -/
def CompiledPairRetryOut.toIdeal {n m₀ : ℕ} (out : CompiledPairRetryOut n m₀) :
    PairRetryOut n m₀ where
  passedState := out.passedState.toIdeal
  missed := out.missed
  voteSign := out.voteSign

/-- Named single-quarter compiled retry combinator (keeps recursive AST compact!). -/
noncomputable def compiledPairRetryQuarterCosted {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledPairRetryState n m₀) :
    CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2 :=
  if curSt.active.Nonempty then
    CostedBatchProtocol.costedBind (sub qIdx qFin qE curSt) fun out₁ =>
      let missSt : CompiledPairRetryState n m₀ :=
        if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
        else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
      CostedBatchProtocol.costedMap (fun out₂ : CompiledPairRetryOut n m₀ =>
        { passedState := out₁.passedState.merge out₂.passedState
          missed := out₂.missed
          voteSign := fun i => match out₁.voteSign i with
            | some v => some v
            | none => out₂.voteSign i }) m₀ 0
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
            missed := ∅, voteSign := fun _ => none } 0 0

private lemma compiledPairRetryQuarterCosted_pos {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledPairRetryState n m₀)
    (hne : curSt.active.Nonempty) :
    compiledPairRetryQuarterCosted sub qIdx qFin qE curSt =
      CostedBatchProtocol.costedBind (sub qIdx qFin qE curSt) (fun out₁ =>
        CostedBatchProtocol.costedMap (fun out₂ : CompiledPairRetryOut n m₀ =>
          { passedState := out₁.passedState.merge out₂.passedState
            missed := out₂.missed
            voteSign := fun i => match out₁.voteSign i with
              | some v => some v
              | none => out₂.voteSign i }) m₀ 0
          (sub qIdx qFin qE
            (if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
             else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩))) := by
  unfold compiledPairRetryQuarterCosted; exact ite_eq_left hne

private lemma compiledPairRetryQuarterCosted_neg {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : CompiledPairRetryState n m₀)
    (hne : ¬ curSt.active.Nonempty) :
    compiledPairRetryQuarterCosted sub qIdx qFin qE curSt =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } 0 0 := by
  unfold compiledPairRetryQuarterCosted; exact ite_eq_right hne

/-- **Compiled recursive 4-quarter PairNoCap retry-tree `CostedBatchProtocol` (`app_full_pair.tex:48–54`):**
    exact compiled mirror of `pairRetrySubProto`. -/
noncomputable def compiledPairRetrySubCosted (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    (r : ℕ) → (idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) →
      CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2
  | 0, idx, isFinal, E_end, cst =>
      if hne : cst.active.Nonempty then
        let H := (2 ^ R) ^ 2
        have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
        let t_cur := pauliScheduleStrength H m₀ a idx
        let t_next := pauliScheduleStrength H m₀ a (idx + 1)
        have ht_cur_pos : 0 < t_cur := by
          dsimp only [t_cur, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        have ht_next_pos : 0 < t_next := by
          dsimp only [t_next, pauliScheduleStrength]; split_ifs
          · exact mul_pos (by positivity) (pauliStartStrength_spec hH1 hm₀ ha_pos).1
          · exact mul_pos pauliC1_pos ha_pos
        if hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = t_cur) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂) then
          let cbun := cst.toBundle P_pos t_cur ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2
          let eA := cst.active.pauliActiveOrder
          have hm_act : 1 ≤ cst.active.card := Finset.card_pos.mpr hne
          let p_sub : Fin cst.active.card → ℝ := fun q => p_pos (eA.symm q).1
          let z_sub : Fin cst.active.card → ℝ := fun q => cst.zPrev (eA.symm q).1
          CostedBatchProtocol.costedMap (fun out : CompiledPairTransitionOut n cst.active.card =>
            let passedSet : Finset (Fin m₀) :=
              cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := cst.active \ passedSet
            let newState : CompiledPairRetryState n m₀ :=
              { active := passedSet
                groups := [⟨cst.active.card, out.outVerif⟩]
                assign := fun i hi =>
                  have hiA : i ∈ cst.active := (Finset.mem_filter.mp hi).1
                  ⟨⟨0, by simp⟩, eA ⟨i, hiA⟩⟩
                zPrev := fun i => if hi : i ∈ cst.active then out.zNew (eA ⟨i, hi⟩) else cst.zPrev i }
            { passedState := newState
              missed := missedSet
              voteSign := fun i => if hi : i ∈ cst.active then out.voteSign (eA ⟨i, hi⟩) else none })
            m₀ 0
            (compiledPairTransitionCosted sk hm_act a t_next ht_next_pos E_end isFinal
              ha_pos ha_le ha_pow hα p_bits cbun p_sub z_sub)
        else
          .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                  missed := cst.active, voteSign := fun _ => none } 0 0
      else
        .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
                missed := ∅, voteSign := fun _ => none } 0 0
  | r + 1, idx, isFinal, E_end, cst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let sub := compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r
      CostedBatchProtocol.costedBind (compiledPairRetryQuarterCosted sub idx false kScale cst) fun o0 =>
      CostedBatchProtocol.costedBind (compiledPairRetryQuarterCosted sub (idx + qLen) false kScale o0.passedState) fun o1 =>
      CostedBatchProtocol.costedBind (compiledPairRetryQuarterCosted sub (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      CostedBatchProtocol.costedMap (fun o3 : CompiledPairRetryOut n m₀ =>
        { passedState := o3.passedState
          missed := o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed
          voteSign := o3.voteSign }) m₀ 0
        (compiledPairRetryQuarterCosted sub (idx + 3 * qLen) isFinal E_end o2.passedState)

private lemma compiledPairRetrySubCosted_zero_pos (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))
    (ht_cur_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx)
    (ht_next_pos : 0 < pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) :
    compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits 0 idx isFinal E_end cst =
      CostedBatchProtocol.costedMap (fun out : CompiledPairTransitionOut n cst.active.card =>
        let passedSet : Finset (Fin m₀) :=
          cst.active.filter fun i => if hi : i ∈ cst.active then out.passed (cst.active.pauliActiveOrder ⟨i, hi⟩) = true else false
        let missedSet : Finset (Fin m₀) := cst.active \ passedSet
        let newState : CompiledPairRetryState n m₀ :=
          { active := passedSet
            groups := [⟨cst.active.card, out.outVerif⟩]
            assign := fun i hi => ⟨⟨0, by simp⟩, cst.active.pauliActiveOrder ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
            zPrev := fun i => if hi : i ∈ cst.active then out.zNew (cst.active.pauliActiveOrder ⟨i, hi⟩) else cst.zPrev i }
        { passedState := newState
          missed := missedSet
          voteSign := fun i => if hi : i ∈ cst.active then out.voteSign (cst.active.pauliActiveOrder ⟨i, hi⟩) else none })
        m₀ 0
        (compiledPairTransitionCosted sk (Finset.card_pos.mpr hne) a
          (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a (idx + 1)) ht_next_pos E_end isFinal
          ha_pos ha_le ha_pow hα p_bits
          (cst.toBundle P_pos (pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2)
          (fun q => p_pos (cst.active.pauliActiveOrder.symm q).1)
          (fun q => cst.zPrev (cst.active.pauliActiveOrder.symm q).1)) := by
  dsimp only [compiledPairRetrySubCosted]; rw [dite_eq_left hne, dite_eq_left hwf]

private lemma compiledPairRetrySubCosted_zero_neg_wf (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
    (hne : cst.active.Nonempty)
    (hwf : ¬ ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength ((2 ^ R) ^ 2) m₀ a idx) ∧
      (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
      (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
        (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
        hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂))) :
    compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits 0 idx isFinal E_end cst =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
              missed := cst.active, voteSign := fun _ => none } 0 0 := by
  dsimp only [compiledPairRetrySubCosted]; rw [dite_eq_left hne, dite_eq_right hwf]

private lemma compiledPairRetrySubCosted_zero_neg_ne (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
    (hne : ¬ cst.active.Nonempty) :
    compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits 0 idx isFinal E_end cst =
      .halt { passedState := ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩,
              missed := ∅, voteSign := fun _ => none } 0 0 := by
  dsimp only [compiledPairRetrySubCosted]; exact dite_eq_right hne

/-- Abstract 4-quarter invariant + copy/work/qubit combinator over opaque `Q`
    (prevents `whnf` from unfolding recursive `CostedBatchProtocol.Transcript`!). -/
private lemma pairCosted_fourQuarters_inv {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min : ℝ)
    (Q : ℕ → Bool → ℕ → CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2)
    (C₀ C₁ C₃ W_u B_q Q_peak G_mid G_in : ℕ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
    (hG : cst.groups.length ≤ G_in)
    (hWF : cst.WF p_pos a m_max t_min 1)
    (hQ₀ : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q idx false (2 ^ (r + 1)) curSt).Transcript,
        let o := (Q idx false (2 ^ (r + 1)) curSt).transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        CostedBatchProtocol.transcriptCopies τ ≤ C₀ ∧
        CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_peak ∧
        CostedBatchProtocol.transcriptWork τ ≤ C₀ * W_u + B_q)
    (hQ₁ : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q qIdx false (2 ^ (r + 1)) curSt).Transcript,
        let o := (Q qIdx false (2 ^ (r + 1)) curSt).transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        CostedBatchProtocol.transcriptCopies τ ≤ C₁ ∧
        CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_peak ∧
        CostedBatchProtocol.transcriptWork τ ≤ C₁ * W_u + B_q)
    (hQ₃ : ∀ curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q (idx + 3 * 4 ^ r) isFinal E_end curSt).Transcript,
        let o := (Q (idx + 3 * 4 ^ r) isFinal E_end curSt).transcriptOut τ
        o.passedState.groups.length ≤ G_mid ∧
        o.passedState.active ⊆ curSt.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ curSt.active ∧
        CostedBatchProtocol.transcriptCopies τ ≤ C₃ ∧
        CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_peak ∧
        CostedBatchProtocol.transcriptWork τ ≤ C₃ * W_u + B_q)
    (τ : (CostedBatchProtocol.costedBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      CostedBatchProtocol.costedBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      CostedBatchProtocol.costedBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      CostedBatchProtocol.costedMap (fun o3 : CompiledPairRetryOut n m₀ =>
        CompiledPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign) m₀ 0
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)).Transcript) :
    let o := CostedBatchProtocol.transcriptOut τ
    o.passedState.groups.length ≤ G_mid ∧
    o.passedState.active ⊆ cst.active ∧
    o.passedState.WF p_pos a m_max t_min 1 ∧
    o.missed ⊆ cst.active ∧
    CostedBatchProtocol.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ ∧
    CostedBatchProtocol.transcriptPeakQubits τ ≤ Q_peak ∧
    CostedBatchProtocol.transcriptWork τ ≤ (C₀ + 2 * C₁ + C₃) * W_u + (4 * B_q + m₀) := by
  let P_all :=
    CostedBatchProtocol.costedBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
    CostedBatchProtocol.costedBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
    CostedBatchProtocol.costedBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
    CostedBatchProtocol.costedMap (fun o3 : CompiledPairRetryOut n m₀ =>
      CompiledPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign) m₀ 0
      (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)
  change let o := P_all.transcriptOut τ; _
  have hout :
      (P_all.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
      (P_all.transcriptOut τ).passedState.active ⊆ cst.active ∧
      (P_all.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
      (P_all.transcriptOut τ).missed ⊆ cst.active := by
    obtain ⟨τ₀, r0, h0⟩ := costedBind_out_exists _ _ τ
    obtain ⟨τ₁, r1, h1⟩ := costedBind_out_exists _ _ r0
    obtain ⟨τ₂, r2, h2⟩ := costedBind_out_exists _ _ r1
    obtain ⟨τ₃, h3⟩ := costedMap_out_exists _ _ _ _ r2
    rw [h0, h1, h2, h3]
    have s0 := hQ₀ cst hG hWF τ₀
    have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
    have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
    have s3 := hQ₃ _ s2.1 s2.2.2.1 τ₃
    have hact1 : (CostedBatchProtocol.transcriptOut τ₁).passedState.active ⊆ cst.active := s1.2.1.trans s0.2.1
    have hact2 : (CostedBatchProtocol.transcriptOut τ₂).passedState.active ⊆ cst.active := s2.2.1.trans hact1
    exact ⟨s3.1, s3.2.1.trans hact2, s3.2.2.1,
      Finset.union_subset (Finset.union_subset (Finset.union_subset s0.2.2.2.1
        (s1.2.2.2.1.trans s0.2.1)) (s2.2.2.2.1.trans hact1)) (s3.2.2.2.1.trans hact2)⟩
  have hcop : P_all.transcriptCopies τ ≤ C₀ + 2 * C₁ + C₃ := by
    refine (costedBind_transcriptCopies_dep_le (C₁ := C₀) (C₂ := C₁ + (C₁ + C₃)) _ _
      (fun τ₀ => (hQ₀ cst hG hWF τ₀).2.2.2.2.1)
      (fun τ₀ r0 => by
        have s0 := hQ₀ cst hG hWF τ₀
        refine costedBind_transcriptCopies_dep_le (C₁ := C₁) (C₂ := C₁ + C₃) _ _
          (fun τ₁ => (hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁).2.2.2.2.1)
          (fun τ₁ r1 => by
            have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
            refine costedBind_transcriptCopies_dep_le (C₁ := C₁) (C₂ := C₃) _ _
              (fun τ₂ => (hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂).2.2.2.2.1)
              (fun τ₂ r2 => by
                have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
                exact CostedBatchProtocol.costedMap_transcriptCopies_le _ m₀ 0 _
                  (fun τ₃ => (hQ₃ _ s2.1 s2.2.2.1 τ₃).2.2.2.2.1) r2) r1) r0) τ).trans_eq (by omega)
  have hpeak : P_all.transcriptPeakQubits τ ≤ Q_peak := by
    refine (costedBind_transcriptPeakQubits_dep_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
      (fun τ₀ => (hQ₀ cst hG hWF τ₀).2.2.2.2.2.1)
      (fun τ₀ r0 => by
        have s0 := hQ₀ cst hG hWF τ₀
        refine (costedBind_transcriptPeakQubits_dep_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
          (fun τ₁ => (hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁).2.2.2.2.2.1)
          (fun τ₁ r1 => by
            have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
            refine (costedBind_transcriptPeakQubits_dep_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
              (fun τ₂ => (hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂).2.2.2.2.2.1)
              (fun τ₂ r2 => by
                have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
                exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m₀ 0 _
                  (fun τ₃ => (hQ₃ _ s2.1 s2.2.2.1 τ₃).2.2.2.2.2.1) r2).trans
                  (max_le le_rfl (Nat.zero_le _))) r1).trans (max_le le_rfl le_rfl)) r0).trans
          (max_le le_rfl le_rfl)) τ).trans (max_le le_rfl le_rfl)
  have hwork : P_all.transcriptWork τ ≤ (C₀ + 2 * C₁ + C₃) * W_u + (4 * B_q + m₀) := by
    refine (costedBind_transcriptWork_dep_le
      (C₁ := C₀ * W_u + B_q) (C₂ := (C₁ * W_u + B_q) + ((C₁ * W_u + B_q) + ((C₃ * W_u + B_q) + m₀))) _ _
      (fun τ₀ => (hQ₀ cst hG hWF τ₀).2.2.2.2.2.2)
      (fun τ₀ r0 => by
        have s0 := hQ₀ cst hG hWF τ₀
        refine costedBind_transcriptWork_dep_le
          (C₁ := C₁ * W_u + B_q) (C₂ := (C₁ * W_u + B_q) + ((C₃ * W_u + B_q) + m₀)) _ _
          (fun τ₁ => (hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁).2.2.2.2.2.2)
          (fun τ₁ r1 => by
            have s1 := hQ₁ (idx + 4 ^ r) _ s0.1 s0.2.2.1 τ₁
            refine costedBind_transcriptWork_dep_le
              (C₁ := C₁ * W_u + B_q) (C₂ := (C₃ * W_u + B_q) + m₀) _ _
              (fun τ₂ => (hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂).2.2.2.2.2.2)
              (fun τ₂ r2 => by
                have s2 := hQ₁ (idx + 2 * 4 ^ r) _ s1.1 s1.2.2.1 τ₂
                exact CostedBatchProtocol.costedMap_transcriptWork_le _ m₀ 0 _
                  (fun τ₃ => (hQ₃ _ s2.1 s2.2.2.1 τ₃).2.2.2.2.2.2) r2) r1) r0) τ).trans_eq (by ring)
  exact ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2, hcop, hpeak, hwork⟩

/-- Abstract 4-quarter TV combinator over opaque `Q` and `Q_id` (zero `whnf` blowup!). -/
private lemma pairCosted_fourQuarters_tv {n m₀ : ℕ}
    (p_pos : Fin m₀ → ℝ) (a : ℝ) (m_max : ℕ) (t_min : ℝ)
    (Q : ℕ → Bool → ℕ → CompiledPairRetryState n m₀ →
      CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2)
    (Q_id : ℕ → Bool → ℕ → PairRetryState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (PairRetryOut n m₀) 2)
    (C₀ C₁ C₃ G_mid G_in : ℕ) (err_copy : ℝ)
    (r idx : ℕ) (isFinal : Bool) (E_end : ℕ) (cst : CompiledPairRetryState n m₀)
    (hG : cst.groups.length ≤ G_in)
    (hWF : cst.WF p_pos a m_max t_min 1)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (hQ₀_inv : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q idx false (2 ^ (r + 1)) curSt).Transcript,
        (CostedBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1)
    (hQ₁_inv : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ∀ τ : (Q qIdx false (2 ^ (r + 1)) curSt).Transcript,
        (CostedBatchProtocol.transcriptOut τ).passedState.groups.length ≤ G_mid ∧
        (CostedBatchProtocol.transcriptOut τ).passedState.WF p_pos a m_max t_min 1)
    (hQ₀_tv : ∀ curSt, curSt.groups.length ≤ G_in → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe CompiledPairRetryOut.toIdeal
        (Q idx false (2 ^ (r + 1)) curSt).toProtocol
        (Q_id idx false (2 ^ (r + 1)) curSt.toIdeal) sup ((C₀ : ℝ) * err_copy))
    (hQ₁_tv : ∀ qIdx curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe CompiledPairRetryOut.toIdeal
        (Q qIdx false (2 ^ (r + 1)) curSt).toProtocol
        (Q_id qIdx false (2 ^ (r + 1)) curSt.toIdeal) sup ((C₁ : ℝ) * err_copy))
    (hQ₃_tv : ∀ curSt, curSt.groups.length ≤ G_mid → curSt.WF p_pos a m_max t_min 1 →
      ProtoOutTVLe CompiledPairRetryOut.toIdeal
        (Q (idx + 3 * 4 ^ r) isFinal E_end curSt).toProtocol
        (Q_id (idx + 3 * 4 ^ r) isFinal E_end curSt.toIdeal) sup ((C₃ : ℝ) * err_copy)) :
    ProtoOutTVLe CompiledPairRetryOut.toIdeal
      (CostedBatchProtocol.costedBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
        CostedBatchProtocol.costedBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
        CostedBatchProtocol.costedBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
        CostedBatchProtocol.costedMap (fun o3 : CompiledPairRetryOut n m₀ =>
          CompiledPairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign) m₀ 0
          (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState)).toProtocol
      (protoBind (Q_id idx false (2 ^ (r + 1)) cst.toIdeal) fun o0 =>
        protoBind (Q_id (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
        protoBind (Q_id (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
        protoMap (fun o3 : PairRetryOut n m₀ =>
          PairRetryOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
          (Q_id (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
      sup (((C₀ + 2 * C₁ + C₃ : ℕ) : ℝ) * err_copy) := by
  rw [toProtocol_costedBind_eq_protoBind]
  refine ProtoOutTVLe.mono
    (ε₁ := (C₀ : ℝ) * err_copy + ((C₁ : ℝ) * err_copy + ((C₁ : ℝ) * err_copy + (C₃ : ℝ) * err_copy))) ?_
    (by push_cast; ring_nf; exact le_rfl)
  refine ProtoOutTVLe.protoBind (hQ₀_tv cst hG hWF) (fun τ₀ => ?_)
  have s0 := hQ₀_inv cst hG hWF τ₀
  rw [toProtocol_costedBind_eq_protoBind]
  refine ProtoOutTVLe.protoBind (hQ₁_tv (idx + 4 ^ r) _ s0.1 s0.2) (fun τ₁ => ?_)
  have s1 := hQ₁_inv (idx + 4 ^ r) _ s0.1 s0.2 τ₁
  rw [toProtocol_costedBind_eq_protoBind]
  refine ProtoOutTVLe.protoBind (hQ₁_tv (idx + 2 * 4 ^ r) _ s1.1 s1.2) (fun τ₂ => ?_)
  have s2 := hQ₁_inv (idx + 2 * 4 ^ r) _ s1.1 s1.2 τ₂
  rw [toProtocol_costedMap_eq_protoMap]
  exact ProtoOutTVLe.protoMap (π' := CompiledPairRetryOut.toIdeal)
    (hQ₃_tv _ s2.1 s2.2) (fun _ => rfl)

/-- Combined resource, invariant, and uniform TV specification for `compiledPairRetrySubCosted`:
    exact mirror of `pairRetrySubProto_copies_le` (`9 * (2^r)^3 * pairN a` fixed point),
    peak live qubits `≤ 2 * n + m_max`, executed work `≤ copyCap * pairWorkUnit + (3 * (2^r)^3 - 2 * 2^r) * m₀`,
    and uniform `ProtoOutTVLe` `≤ copyCap * pairCopyTVErr` against `pairRetrySubProto`. -/
private lemma compiledPairRetrySubCosted_spec (sk : SolovayKitaevSpec)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos : Fin m₀ → ℝ) (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    let H := (2 ^ R) ^ 2
    let t_min := pauliStartStrength H m_max a
    let W_u := pairWorkUnit sk n m_max a t_min 1 α_pulse p_bits
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end → ∀ (G_in : ℕ)
      (cst : CompiledPairRetryState n m₀),
      cst.groups.length ≤ G_in →
      cst.WF p_pos a m_max t_min 1 →
      let subCap : ℕ :=
        2 ^ r * G_in * pairN a + (9 * (2 ^ r) ^ 3 - 6 * (2 ^ r) ^ 2) * pairN a +
          (if isFinal then 5 else 2) * 2 ^ r * E_end * pauliV a 1
      let P_sub := compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits
        r idx isFinal E_end cst
      (∀ τ : P_sub.Transcript,
        let o := P_sub.transcriptOut τ
        o.passedState.groups.length ≤ 2 ^ r ∧
        o.passedState.active ⊆ cst.active ∧
        o.passedState.WF p_pos a m_max t_min 1 ∧
        o.missed ⊆ cst.active ∧
        P_sub.transcriptCopies τ ≤ subCap ∧
        P_sub.transcriptPeakQubits τ ≤ 2 * n + m_max ∧
        P_sub.transcriptWork τ ≤ subCap * W_u + (3 * (2 ^ r) ^ 3 - 2 * 2 ^ r) * m₀) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe CompiledPairRetryOut.toIdeal P_sub.toProtocol
          (pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r idx isFinal E_end cst.toIdeal)
          (AdaptiveBatchProtocol.iidSupply ρ) ((subCap : ℝ) * err_copy)) := by
  intro H t_min W_u err_copy
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := le_trans hm₀ hm₀_le
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have herr_nn : 0 ≤ err_copy := by
    dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end hE G_in cst hG hWF subCap P_sub
      have ht_cur_bds := pauliScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le idx
      have ht_next_bds := pauliScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le (idx + 1)
      have ht_cur_pos : 0 < pauliScheduleStrength H m₀ a idx := lt_of_lt_of_le ht_min_pos ht_cur_bds.1
      have ht_next_pos : 0 < pauliScheduleStrength H m₀ a (idx + 1) := lt_of_lt_of_le ht_min_pos ht_next_bds.1
      have hsubCap_eq : subCap = (G_in + 3) * pairN a + (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
        dsimp only [subCap]; simp only [pow_zero, one_pow, mul_one, one_mul]; ring
      have hbook_eq : (3 * (2 ^ 0) ^ 3 - 2 * 2 ^ 0) * m₀ = m₀ := by norm_num
      have hV_le : pauliV a E_end ≤ E_end * pauliV a 1 := costed_pauliV_le_mul_one E_end hE
      by_cases hne : cst.active.Nonempty
      · have hne_id : cst.toIdeal.active.Nonempty := hne
        have hwf_iff :
            ((∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
              (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
                (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
                hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)) ↔
            ((∀ g : Fin cst.toIdeal.groups.length, (cst.toIdeal.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
              (∀ i (hi : i ∈ cst.toIdeal.active), (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 = P_pos i) ∧
              (∀ i₁ (h₁ : i₁ ∈ cst.toIdeal.active) i₂ (h₂ : i₂ ∈ cst.toIdeal.active)
                (hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1),
                hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2 → i₁ = i₂)) := by
          have hget_map : ∀ (g : Fin cst.groups.length) (hg' : g.val < cst.toIdeal.groups.length),
              cst.toIdeal.groups.get ⟨g.val, hg'⟩ = ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
            intro g hg'
            have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := hg'
            change (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis = _
            rw [List.getElem_map, List.get_eq_getElem]
          have hP_eq_assign : ∀ i (hi : i ∈ cst.active),
              (cst.toIdeal.groups.get (cst.toIdeal.assign i hi).1).2.P_pos (cst.toIdeal.assign i hi).2 =
              (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 := by
            intro i hi
            have hcast : ∀ (x : Σ m_g, PairVerifCircuit n m_g) (y : Σ m_g, CompiledPairVerifCircuit n m_g)
                (hxy : x = ⟨y.1, y.2.toIdeal⟩) (p : Fin y.1),
                x.2.P_pos ((congrArg Sigma.fst hxy).symm ▸ p) = y.2.P_pos p := by
              intro x y hxy p; subst hxy; rfl
            have hg_eq := hget_map (cst.assign i hi).1 (by dsimp only [CompiledPairRetryState.toIdeal]; rw [List.length_map]; exact (cst.assign i hi).1.isLt)
            exact hcast _ _ hg_eq (cst.assign i hi).2
          have hassign_heq : ∀ i (hi : i ∈ cst.active),
              HEq (cst.toIdeal.assign i hi).2 (cst.assign i hi).2 := fun i hi => eqRec_heq _ _
          have hinj_iff : ∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active),
              (∃ hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1, hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2) ↔
              (∃ hg : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1, hg ▸ (cst.toIdeal.assign i₁ h₁).2 = (cst.toIdeal.assign i₂ h₂).2) := by
            intro i₁ h₁ i₂ h₂
            constructor
            · rintro ⟨hg, hpos⟩
              have hval : (cst.assign i₁ h₁).1.val = (cst.assign i₂ h₂).1.val := congrArg Fin.val hg
              have hg' : (cst.toIdeal.assign i₁ h₁).1 = (cst.toIdeal.assign i₂ h₂).1 := Fin.ext hval
              refine ⟨hg', ?_⟩
              have hpos_heq : HEq (cst.assign i₁ h₁).2 (cst.assign i₂ h₂).2 :=
                fin_heq_of_eq_rec (f := fun g => (cst.groups.get g).1) hg hpos
              exact fin_eq_rec_of_heq (f := fun g => (cst.toIdeal.groups.get g).1) hg'
                (((hassign_heq i₁ h₁).trans hpos_heq).trans (hassign_heq i₂ h₂).symm)
            · rintro ⟨hg, hpos⟩
              have hval : (cst.toIdeal.assign i₁ h₁).1.val = (cst.toIdeal.assign i₂ h₂).1.val := congrArg Fin.val hg
              have hg' : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1 := Fin.ext hval
              refine ⟨hg', ?_⟩
              have hpos_heq : HEq (cst.toIdeal.assign i₁ h₁).2 (cst.toIdeal.assign i₂ h₂).2 :=
                fin_heq_of_eq_rec (f := fun g => (cst.toIdeal.groups.get g).1) hg hpos
              exact fin_eq_rec_of_heq (f := fun g => (cst.groups.get g).1) hg'
                (((hassign_heq i₁ h₁).symm.trans hpos_heq).trans (hassign_heq i₂ h₂))
          constructor
          · rintro ⟨hu, hP, hinj⟩
            refine ⟨fun g => ?_, fun i hi => by rw [hP_eq_assign i hi]; exact hP i hi,
              fun i₁ h₁ i₂ h₂ hg hpos => by
                obtain ⟨hg', hpos'⟩ := (hinj_iff i₁ h₁ i₂ h₂).mpr ⟨hg, hpos⟩
                exact hinj i₁ h₁ i₂ h₂ hg' hpos'⟩
            have hlt : g.val < cst.groups.length := by have := g.isLt; simp [CompiledPairRetryState.toIdeal] at this; exact this
            have h1 := hget_map ⟨g.val, hlt⟩ g.isLt
            have hfin : (⟨g.val, g.isLt⟩ : Fin cst.toIdeal.groups.length) = g := Fin.ext rfl
            rw [hfin] at h1; rw [h1]; exact hu ⟨g.val, hlt⟩
          · rintro ⟨hu, hP, hinj⟩
            refine ⟨fun g => ?_, fun i hi => by rw [← hP_eq_assign i hi]; exact hP i hi,
              fun i₁ h₁ i₂ h₂ hg hpos => by
                obtain ⟨hg', hpos'⟩ := (hinj_iff i₁ h₁ i₂ h₂).mp ⟨hg, hpos⟩
                exact hinj i₁ h₁ i₂ h₂ hg' hpos'⟩
            have hg' : g.val < cst.toIdeal.groups.length := by simp [CompiledPairRetryState.toIdeal, g.isLt]
            have h1 := hget_map g hg'
            have hu' := hu ⟨g.val, hg'⟩
            rw [h1] at hu'; exact hu'
        by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.u = pauliScheduleStrength H m₀ a idx) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
        · have hwf_id := hwf_iff.mp hwf
          have hc_eq := compiledPairRetrySubCosted_zero_pos sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits
            idx isFinal E_end cst hne hwf ht_cur_pos ht_next_pos
          have hi_eq := pairRetrySubProto_zero_pos P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
            idx isFinal E_end cst.toIdeal hne_id hwf_id ht_cur_pos ht_next_pos
          let cbun := cst.toBundle P_pos (pauliScheduleStrength H m₀ a idx) ht_cur_pos hne hwf.1 hwf.2.1 hwf.2.2
          let p_sub : Fin cst.active.card → ℝ := fun q => p_pos (cst.active.pauliActiveOrder.symm q).1
          let z_sub : Fin cst.active.card → ℝ := fun q => cst.zPrev (cst.active.pauliActiveOrder.symm q).1
          have hd0 : ∀ q : Fin cst.active.card, |p_sub q / z_sub q| ≤ 2 := fun q => by
            let i := (cst.active.pauliActiveOrder.symm q).1
            have hi : i ∈ cst.active := (cst.active.pauliActiveOrder.symm q).2
            have hp0 : 0 < p_pos i := hp_pos i
            have hz : p_pos i / 2 ≤ |cst.zPrev i| := hWF.2.2.2 i hi
            have hz_pos : 0 < |cst.zPrev i| := by linarith
            change |p_pos i / cst.zPrev i| ≤ 2
            rw [abs_div, abs_of_pos hp0, div_le_iff₀ hz_pos]
            linarith
          have hm_act_le : cst.active.card ≤ m_max :=
            (cst.active.card_le_univ.trans_eq (Fintype.card_fin m₀)).trans hm₀_le
          have htr := compiledPairTransitionCosted_spec sk (Finset.card_pos.mpr hne) a
            (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos E_end isFinal ha_pos ha_le ha_pow hα p_bits
            cbun p_sub z_sub hd0 hm_act_le hWF.1 ht_min_pos ht_cur_bds.1 ht_next_bds.1 ht_cur_bds.2 ht_next_bds.2
            hWF.2.1 hWF.2.2.1
          have hcap_le : (cst.groups.length + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E_end ≤ subCap := by
            rw [hsubCap_eq]
            have h1 : (cst.groups.length + 3) * pairN a ≤ (G_in + 3) * pairN a := Nat.mul_le_mul_right _ (by omega)
            have h2 : (if isFinal then 5 else 2) * pauliV a E_end ≤ (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ hV_le
            omega
          constructor
          · intro τ
            have hout_all :
                (P_sub.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
                (P_sub.transcriptOut τ).passedState.active ⊆ cst.active ∧
                (P_sub.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
                (P_sub.transcriptOut τ).missed ⊆ cst.active := by
              refine costedTranscriptOut_of_eq hc_eq (fun o : CompiledPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun τ' => ?_) τ
              obtain ⟨τ₁, heq⟩ := costedMap_out_exists _ _ _ _ τ'
              rw [heq]
              have hof := htr.2.2.2.1 τ₁
              refine ⟨by simp, Finset.filter_subset _ _, ?_, Finset.sdiff_subset⟩
              refine ⟨fun g => by fin_cases g; exact hm_act_le,
                fun g => by fin_cases g; exact hof.2.2.1,
                fun g l => by fin_cases g; exact hof.2.2.2.1 l,
                fun i hi => ?_⟩
              have hiA : i ∈ cst.active := (Finset.mem_filter.mp hi).1
              have hpass : (CostedBatchProtocol.transcriptOut τ₁).passed (cst.active.pauliActiveOrder ⟨i, hiA⟩) = true := by
                have hfilt := (Finset.mem_filter.mp hi).2
                rwa [dite_eq_left hiA] at hfilt
              change p_pos i / 2 ≤ |if hi' : i ∈ cst.active then (CostedBatchProtocol.transcriptOut τ₁).zNew (cst.active.pauliActiveOrder ⟨i, hi'⟩) else cst.zPrev i|
              rw [dite_eq_left hiA]
              have hz_ok := hof.2.2.2.2.2.1 (cst.active.pauliActiveOrder ⟨i, hiA⟩) hpass
              simpa [p_sub] using hz_ok
            have hcop : P_sub.transcriptCopies τ ≤ subCap :=
              costedTranscriptCopies_le_of_eq hc_eq subCap (fun τ' =>
                (CostedBatchProtocol.costedMap_transcriptCopies_le _ m₀ 0 _ htr.1 τ').trans hcap_le) τ
            have hpeak : P_sub.transcriptPeakQubits τ ≤ 2 * n + m_max :=
              costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun τ' => by
                refine (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m₀ 0 _
                  (fun τ₁ => (htr.2.1 τ₁).trans ?_) τ').trans (max_le le_rfl (Nat.zero_le _))
                have hsup : Finset.univ.sup cbun.mGrp ≤ m_max :=
                  Finset.sup_le fun g _ => hWF.1 g
                have hmx : max cst.active.card (Finset.univ.sup cbun.mGrp) ≤ m_max :=
                  max_le hm_act_le hsup
                omega) τ
            have hwork : P_sub.transcriptWork τ ≤ subCap * W_u + (3 * (2 ^ 0) ^ 3 - 2 * 2 ^ 0) * m₀ := by
              rw [hbook_eq]
              exact costedTranscriptWork_le_of_eq hc_eq (subCap * W_u + m₀) (fun τ' =>
                (CostedBatchProtocol.costedMap_transcriptWork_le _ m₀ 0 _
                  (fun τ₁ => (htr.2.2.1 τ₁).trans (Nat.mul_le_mul_right W_u hcap_le)) τ')) τ
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2, hcop, hpeak, hwork⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
            rw [toProtocol_costedMap_eq_protoMap]
            have htr_proto : pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos
                  E_end isFinal ha_pos ha_le ha_pow cbun.toIdeal p_sub z_sub =
                pairTransitionProto a (pauliScheduleStrength H m₀ a (idx + 1)) ht_next_pos
                  E_end isFinal ha_pos ha_le ha_pow
                  (cst.toIdeal.toBundle P_pos (pauliScheduleStrength H m₀ a idx) ht_cur_pos hne_id hwf_id.1 hwf_id.2.1 hwf_id.2.2)
                  p_sub z_sub := by
              have hG_len : cst.groups.length = cst.toIdeal.groups.length := (List.length_map _).symm
              refine pairTransitionProto_bundle_congr a _ ht_next_pos E_end isFinal ha_pos ha_le ha_pow
                cbun.toIdeal _ hG_len rfl rfl (fun g => ?_) (fun g => ?_) (fun i => rfl) (fun i => ?_) p_sub z_sub
              · change (cst.groups.get g).1 = (cst.toIdeal.groups.get ⟨g.val, _⟩).1
                have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := by
                  rw [List.length_map]; exact g.isLt
                change (cst.groups.get g).1 = ((cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis).1
                rw [List.getElem_map, List.get_eq_getElem]
              · change HEq (cst.groups.get g).2.toIdeal (cst.toIdeal.groups.get ⟨g.val, _⟩).2
                have hgis : g.val < (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g)).length := by
                  rw [List.length_map]; exact g.isLt
                have hget : cst.toIdeal.groups.get ⟨g.val, hgis⟩ =
                    ⟨(cst.groups.get g).1, (cst.groups.get g).2.toIdeal⟩ := by
                  change (cst.groups.map fun x => (⟨x.1, x.2.toIdeal⟩ : Σ m_g, PairVerifCircuit n m_g))[g.val]'hgis = _
                  rw [List.getElem_map, List.get_eq_getElem]
                rw [hget]
              · exact (eqRec_heq _ _).symm
            have htr_tv := htr.2.2.2.2 ρ
            rw [htr_proto] at htr_tv
            refine ProtoOutTVLe.mono (ProtoOutTVLe.protoMap (π' := CompiledPairRetryOut.toIdeal) htr_tv (fun out => ?_)) ?_
            · refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              refine pairRetryState_ext_eq rfl rfl (fun i hi _ => ?_) rfl
              dsimp only [CompiledPairRetryState.toIdeal]
              exact ⟨rfl, HEq.rfl⟩
            · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcap_le) herr_nn
        · have hwf_id : ¬ _ := fun h => hwf (hwf_iff.mpr h)
          have hc_eq := compiledPairRetrySubCosted_zero_neg_wf sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits
            idx isFinal E_end cst hne hwf
          have hi_eq := pairRetrySubProto_zero_neg_wf P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
            idx isFinal E_end cst.toIdeal hne_id hwf_id
          constructor
          · intro τ
            have hout_all :
                (P_sub.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
                (P_sub.transcriptOut τ).passedState.active ⊆ cst.active ∧
                (P_sub.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
                (P_sub.transcriptOut τ).missed ⊆ cst.active :=
              costedTranscriptOut_of_eq hc_eq (fun o : CompiledPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun ⟨⟩ =>
                ⟨Nat.zero_le _, Finset.empty_subset _, CompiledPairRetryState.WF_empty _ _ _ _ _ _, Finset.Subset.rfl⟩) τ
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
              costedTranscriptCopies_le_of_eq hc_eq subCap (fun _ => Nat.zero_le _) τ,
              costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun _ => Nat.zero_le _) τ,
              costedTranscriptWork_le_of_eq hc_eq _ (fun _ => Nat.zero_le _) τ⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
            intro f _ _
            change |probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (CompiledPairRetryOut.toIdeal (AdaptiveBatchProtocol.transcriptOut τ))) -
              probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
            rw [halt_probExpect (f := fun o : CompiledPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
            have heq : (CompiledPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩ cst.active (fun _ => none)).toIdeal =
                PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.toIdeal.zPrev⟩ cst.toIdeal.active (fun _ => none) := by
              refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [heq, sub_self, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) herr_nn
      · have hne_id : ¬ cst.toIdeal.active.Nonempty := hne
        have hc_eq := compiledPairRetrySubCosted_zero_neg_ne sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits
          idx isFinal E_end cst hne
        have hi_eq := pairRetrySubProto_zero_neg_ne P_pos R a ha_pos ha_le ha_pow hm₀ p_pos
          idx isFinal E_end cst.toIdeal hne_id
        constructor
        · intro τ
          have hout_all :
              (P_sub.transcriptOut τ).passedState.groups.length ≤ 2 ^ 0 ∧
              (P_sub.transcriptOut τ).passedState.active ⊆ cst.active ∧
              (P_sub.transcriptOut τ).passedState.WF p_pos a m_max t_min 1 ∧
              (P_sub.transcriptOut τ).missed ⊆ cst.active :=
            costedTranscriptOut_of_eq hc_eq (fun o : CompiledPairRetryOut n m₀ =>
              o.passedState.groups.length ≤ 2 ^ 0 ∧ o.passedState.active ⊆ cst.active ∧
              o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ cst.active) (fun ⟨⟩ =>
              ⟨Nat.zero_le _, Finset.empty_subset _, CompiledPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩) τ
          exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
            costedTranscriptCopies_le_of_eq hc_eq subCap (fun _ => Nat.zero_le _) τ,
            costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun _ => Nat.zero_le _) τ,
            costedTranscriptWork_le_of_eq hc_eq _ (fun _ => Nat.zero_le _) τ⟩
        · intro ρ
          refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
          intro f _ _
          change |probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (CompiledPairRetryOut.toIdeal (AdaptiveBatchProtocol.transcriptOut τ))) -
            probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
          rw [halt_probExpect (f := fun o : CompiledPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
          have heq : (CompiledPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.zPrev⟩ ∅ (fun _ => none)).toIdeal =
              PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), cst.toIdeal.zPrev⟩ ∅ (fun _ => none) := by
            refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
            exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
          rw [heq, sub_self, abs_zero]
          exact mul_nonneg (Nat.cast_nonneg _) herr_nn
  | succ r ih =>
      intro idx isFinal E_end hE G_in cst hG hWF subCap P_sub
      set k := 2 ^ r
      have hk1 : 1 ≤ k := Nat.one_le_pow r 2 (by norm_num)
      have h2k_eq : 2 ^ (r + 1) = 2 * k := pow_succ' 2 r
      have h2k_pos : 1 ≤ 2 ^ (r + 1) := by omega
      let cSub := compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits r
      let iSub := pairRetrySubProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos r
      let cQ := compiledPairRetryQuarterCosted cSub
      let iQ := pairRetryQuarter iSub
      let B_r : ℕ := (3 * k ^ 3 - 2 * k) * m₀
      let B_q : ℕ := 2 * B_r + m₀
      have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ), 1 ≤ qE → ∀ (G_q : ℕ)
          (curSt : CompiledPairRetryState n m₀),
          curSt.groups.length ≤ G_q → curSt.WF p_pos a m_max t_min 1 →
          let qCap : ℕ := 2 * (k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
            (if qFin then 5 else 2) * k * qE * pauliV a 1)
          (∀ τq : (cQ qIdx qFin qE curSt).Transcript,
            let o := (cQ qIdx qFin qE curSt).transcriptOut τq
            o.passedState.groups.length ≤ 2 * k ∧
            o.passedState.active ⊆ curSt.active ∧
            o.passedState.WF p_pos a m_max t_min 1 ∧
            o.missed ⊆ curSt.active ∧
            CostedBatchProtocol.transcriptCopies τq ≤ qCap ∧
            CostedBatchProtocol.transcriptPeakQubits τq ≤ 2 * n + m_max ∧
            CostedBatchProtocol.transcriptWork τq ≤ qCap * W_u + B_q) ∧
          (∀ ρ : MState (QubitVec n),
            ProtoOutTVLe CompiledPairRetryOut.toIdeal (cQ qIdx qFin qE curSt).toProtocol
              (iQ qIdx qFin qE curSt.toIdeal) (AdaptiveBatchProtocol.iidSupply ρ) ((qCap : ℝ) * err_copy)) := by
        intro qIdx qFin qE hqE G_q curSt hGq hWFq qCap
        let cap1 : ℕ := k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
          (if qFin then 5 else 2) * k * qE * pauliV a 1
        have hqCap_eq : qCap = cap1 + cap1 := by dsimp only [qCap, cap1]; omega
        by_cases hne : curSt.active.Nonempty
        · have hne_id : curSt.toIdeal.active.Nonempty := hne
          have hc_eq := compiledPairRetryQuarterCosted_pos cSub qIdx qFin qE curSt hne
          have hi_eq := pairRetryQuarter_pos iSub qIdx qFin qE curSt.toIdeal hne_id
          have h1 := ih qIdx qFin qE hqE G_q curSt hGq hWFq
          have hmiss_wf : ∀ out₁ : CompiledPairRetryOut n m₀,
              let missSt : CompiledPairRetryState n m₀ :=
                if hsub : out₁.missed ⊆ curSt.active then curSt.restrict out₁.missed hsub
                else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩
              missSt.groups.length ≤ G_q ∧ missSt.WF p_pos a m_max t_min 1 ∧ missSt.active ⊆ curSt.active := by
            intro out₁ missSt
            dsimp only [missSt]
            split_ifs with hsub
            · exact ⟨hGq, CompiledPairRetryState.WF_restrict hWFq out₁.missed hsub, hsub⟩
            · exact ⟨by simp, CompiledPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩
          constructor
          · intro τq
            have hout_all :
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.groups.length ≤ 2 * k ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.active ⊆ curSt.active ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.WF p_pos a m_max t_min 1 ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).missed ⊆ curSt.active := by
              refine costedTranscriptOut_of_eq hc_eq (fun o : CompiledPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 * k ∧ o.passedState.active ⊆ curSt.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ curSt.active) (fun τ' => ?_) τq
              obtain ⟨τ₁, τ₂, heq1⟩ := costedBind_out_exists _ _ τ'
              obtain ⟨τ₂', heq2⟩ := costedMap_out_exists _ _ _ _ τ₂
              rw [heq1, heq2]
              have s1 := h1.1 τ₁
              have hm := hmiss_wf (cSub qIdx qFin qE curSt |>.transcriptOut τ₁)
              have s2 := (ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂'
              refine ⟨?_, Finset.union_subset s1.2.1 (s2.2.1.trans hm.2.2),
                CompiledPairRetryState.WF_merge s1.2.2.1 s2.2.2.1,
                s2.2.2.2.1.trans hm.2.2⟩
              dsimp only [CompiledPairRetryState.merge]
              rw [List.length_append]
              have g1 := s1.1; have g2 := s2.1; omega
            have hcop : CostedBatchProtocol.transcriptCopies τq ≤ qCap := by
              refine costedTranscriptCopies_le_of_eq hc_eq qCap (fun τ' => ?_) τq
              rw [hqCap_eq]
              exact costedBind_transcriptCopies_dep_le _ _ (fun τ₁ => (h1.1 τ₁).2.2.2.2.1)
                (fun τ₁ τ₂ => by
                  have hm := hmiss_wf (cSub qIdx qFin qE curSt |>.transcriptOut τ₁)
                  exact CostedBatchProtocol.costedMap_transcriptCopies_le _ m₀ 0 _
                    (fun τ₂' => ((ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂').2.2.2.2.1) τ₂) τ'
            have hpeak : CostedBatchProtocol.transcriptPeakQubits τq ≤ 2 * n + m_max := by
              refine costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun τ' => ?_) τq
              exact (costedBind_transcriptPeakQubits_dep_le (Q₁ := 2 * n + m_max) (Q₂ := 2 * n + m_max) _ _
                (fun τ₁ => (h1.1 τ₁).2.2.2.2.2.1)
                (fun τ₁ τ₂ => by
                  have hm := hmiss_wf (cSub qIdx qFin qE curSt |>.transcriptOut τ₁)
                  exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m₀ 0 _
                    (fun τ₂' => ((ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂').2.2.2.2.2.1) τ₂).trans
                    (max_le le_rfl (Nat.zero_le _))) τ').trans (max_le le_rfl le_rfl)
            have hwork : CostedBatchProtocol.transcriptWork τq ≤ qCap * W_u + B_q := by
              refine costedTranscriptWork_le_of_eq hc_eq (qCap * W_u + B_q) (fun τ' => ?_) τq
              refine (costedBind_transcriptWork_dep_le (C₁ := cap1 * W_u + B_r)
                (C₂ := (cap1 * W_u + B_r) + m₀) _ _
                (fun τ₁ => (h1.1 τ₁).2.2.2.2.2.2)
                (fun τ₁ τ₂ => by
                  have hm := hmiss_wf (cSub qIdx qFin qE curSt |>.transcriptOut τ₁)
                  exact CostedBatchProtocol.costedMap_transcriptWork_le _ m₀ 0 _
                    (fun τ₂' => ((ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).1 τ₂').2.2.2.2.2.2) τ₂) τ').trans_eq ?_
              rw [hqCap_eq]; dsimp only [B_q]; ring
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2, hcop, hpeak, hwork⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
            rw [toProtocol_costedBind_eq_protoBind]
            refine ProtoOutTVLe.mono (ε₁ := (cap1 : ℝ) * err_copy + (cap1 : ℝ) * err_copy) ?_
              (by rw [hqCap_eq]; push_cast; ring_nf; exact le_rfl)
            refine ProtoOutTVLe.protoBind (h1.2 ρ) (fun τ₁ => ?_)
            rw [toProtocol_costedMap_eq_protoMap]
            have hm := hmiss_wf (cSub qIdx qFin qE curSt |>.transcriptOut τ₁)
            have h2 := (ih qIdx qFin qE hqE G_q _ hm.1 hm.2.1).2 ρ
            have hmiss_id :
                (if hsub : (CostedBatchProtocol.transcriptOut τ₁).missed ⊆ curSt.active then
                    curSt.restrict (CostedBatchProtocol.transcriptOut τ₁).missed hsub
                  else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩).toIdeal =
                (if hsub : (CostedBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active then
                    curSt.toIdeal.restrict (CostedBatchProtocol.transcriptOut τ₁).toIdeal.missed hsub
                  else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.toIdeal.zPrev⟩) := by
              by_cases hsub : (CostedBatchProtocol.transcriptOut τ₁).missed ⊆ curSt.active
              · have hsub' : (CostedBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active := hsub
                rw [dite_eq_left hsub, dite_eq_left hsub']
                exact curSt.restrict_toIdeal _ hsub
              · have hsub' : ¬ (CostedBatchProtocol.transcriptOut τ₁).toIdeal.missed ⊆ curSt.toIdeal.active := hsub
                rw [dite_eq_right hsub, dite_eq_right hsub']
                exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [hmiss_id] at h2
            exact ProtoOutTVLe.protoMap (π' := CompiledPairRetryOut.toIdeal) h2 (fun out₂ => by
              unfold CompiledPairRetryOut.toIdeal
              dsimp only
              rw [CompiledPairRetryState.merge_toIdeal]; rfl)
        · have hne_id : ¬ curSt.toIdeal.active.Nonempty := hne
          have hc_eq := compiledPairRetryQuarterCosted_neg cSub qIdx qFin qE curSt hne
          have hi_eq := pairRetryQuarter_neg iSub qIdx qFin qE curSt.toIdeal hne_id
          constructor
          · intro τq
            have hout_all :
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.groups.length ≤ 2 * k ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.active ⊆ curSt.active ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).passedState.WF p_pos a m_max t_min 1 ∧
                ((cQ qIdx qFin qE curSt).transcriptOut τq).missed ⊆ curSt.active :=
              costedTranscriptOut_of_eq hc_eq (fun o : CompiledPairRetryOut n m₀ =>
                o.passedState.groups.length ≤ 2 * k ∧ o.passedState.active ⊆ curSt.active ∧
                o.passedState.WF p_pos a m_max t_min 1 ∧ o.missed ⊆ curSt.active) (fun ⟨⟩ =>
                ⟨Nat.zero_le _, Finset.empty_subset _, CompiledPairRetryState.WF_empty _ _ _ _ _ _, Finset.empty_subset _⟩) τq
            exact ⟨hout_all.1, hout_all.2.1, hout_all.2.2.1, hout_all.2.2.2,
              costedTranscriptCopies_le_of_eq hc_eq qCap (fun _ => Nat.zero_le _) τq,
              costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun _ => Nat.zero_le _) τq,
              costedTranscriptWork_le_of_eq hc_eq (qCap * W_u + B_q) (fun _ => Nat.zero_le _) τq⟩
          · intro ρ
            refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
            intro f _ _
            change |probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (CompiledPairRetryOut.toIdeal (AdaptiveBatchProtocol.transcriptOut τ))) -
              probExpect ((AdaptiveBatchProtocol.halt _).transcriptLaw _) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))| ≤ _
            rw [halt_probExpect (f := fun o : CompiledPairRetryOut n m₀ => f o.toIdeal), halt_probExpect (f := f)]
            have heq : (CompiledPairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.zPrev⟩ ∅ (fun _ => none)).toIdeal =
                PairRetryOut.mk (n := n) ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), curSt.toIdeal.zPrev⟩ ∅ (fun _ => none) := by
              refine congrArg (fun st => PairRetryOut.mk st _ _) ?_
              exact pairRetryState_ext_eq rfl rfl (fun _ h _ => False.elim (Finset.notMem_empty _ h)) rfl
            rw [heq, sub_self, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) herr_nn
      -- Apply the abstract 4-quarter combinators with exact caps `C₀`, `C₁`, `C₃`!
      let C₀ : ℕ := 2 * (k * G_in * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₁ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₃ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        (if isFinal then 5 else 2) * k * E_end * pauliV a 1)
      have hsum_cap : C₀ + 2 * C₁ + C₃ ≤ subCap := by
        have h69 : 6 * k ^ 2 ≤ 9 * k ^ 3 := by nlinarith [hk1]
        have h69n : 6 * k ^ 2 * pairN a ≤ 9 * k ^ 3 * pairN a := Nat.mul_le_mul_right _ h69
        have h4kv : 2 * k * 2 ^ (r + 1) * pauliV a 1 ≤ 2 * k ^ 2 * pairN a := by
          rw [h2k_eq]; nlinarith [h2V]
        have hsub : (9 * k ^ 3 - 6 * k ^ 2) * pairN a = 9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a :=
          Nat.sub_mul _ _ _
        have h2kG : 2 * (k * G_in * pairN a) = 2 * k * G_in * pairN a := by ring
        have h2k2 : k * (2 * k) * pairN a = 2 * k ^ 2 * pairN a := by ring
        have h2_9 : 2 * (9 * k ^ 3 * pairN a) = 18 * k ^ 3 * pairN a := by ring
        have h2_6 : 2 * (6 * k ^ 2 * pairN a) = 12 * k ^ 2 * pairN a := by ring
        have h12 : 12 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 8 * k ^ 2 * pairN a := by ring
        have h8eq : 8 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 4 * k ^ 2 * pairN a := by ring
        have h2_2 : 2 * (2 * k ^ 2 * pairN a) = 4 * k ^ 2 * pairN a := by ring
        have hC₀_le : C₀ + 8 * k ^ 2 * pairN a ≤ 2 * k * G_in * pairN a + 18 * k ^ 3 * pairN a := by
          dsimp only [C₀]; rw [hsub]
          have hd : 2 * (k * G_in * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (k * G_in * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2kG, h2_9, h2_6]; omega
        have hC₁_le : C₁ + 4 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a := by
          dsimp only [C₁]; rw [hsub, h2k2]
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6]; omega
        have hC₃_le : C₃ + 8 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a +
            (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [C₃]; rw [hsub, h2k2]
          have hfin : 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by ring
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + (if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6, hfin]; omega
        have hsubCap_2 : subCap + 24 * k ^ 2 * pairN a =
            2 * k * G_in * pairN a + 72 * k ^ 3 * pairN a +
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [subCap]; rw [h2k_eq]
          have hsub2 : (9 * (2 * k) ^ 3 - 6 * (2 * k) ^ 2) * pairN a =
              72 * k ^ 3 * pairN a - 24 * k ^ 2 * pairN a := by
            rw [Nat.sub_mul]; congr 1 <;> ring
          have h2472 : 24 * k ^ 2 * pairN a ≤ 72 * k ^ 3 * pairN a :=
            Nat.mul_le_mul_right _ (by nlinarith [hk1])
          rw [hsub2]; omega
        have h24eq : 8 * k ^ 2 * pairN a + 2 * (4 * k ^ 2 * pairN a) + 8 * k ^ 2 * pairN a = 24 * k ^ 2 * pairN a := by ring
        have h72eq : 18 * k ^ 3 * pairN a + 2 * (18 * k ^ 3 * pairN a) + 18 * k ^ 3 * pairN a = 72 * k ^ 3 * pairN a := by ring
        omega
      have hbook_le : 4 * B_q + m₀ ≤ (3 * (2 ^ (r + 1)) ^ 3 - 2 * 2 ^ (r + 1)) * m₀ := by
        dsimp only [B_q, B_r]
        rw [h2k_eq]
        have hk3 : k ≤ k ^ 3 := by
          calc k = k * 1 * 1 := by ring
            _ ≤ k * k * k := by nlinarith [hk1]
            _ = k ^ 3 := by ring
        have h1 : 4 * (2 * (3 * k ^ 3 - 2 * k) + 1) + 1 ≤ 3 * (2 * k) ^ 3 - 2 * (2 * k) := by
          have hpow : 3 * (2 * k) ^ 3 = 24 * k ^ 3 := by ring
          omega
        calc 4 * (2 * ((3 * k ^ 3 - 2 * k) * m₀) + m₀) + m₀
            = (4 * (2 * (3 * k ^ 3 - 2 * k) + 1) + 1) * m₀ := by ring
          _ ≤ (3 * (2 * k) ^ 3 - 2 * (2 * k)) * m₀ := Nat.mul_le_mul_right m₀ h1
      have hQ₀_spec := fun curSt hcur hwf => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hQ_all idx false (2 ^ (r + 1)) h2k_pos G_in curSt hcur hwf
      have hQ₁_spec := fun qIdx curSt hcur hwf => by
        simpa only [Bool.false_eq_true, ↓reduceIte] using hQ_all qIdx false (2 ^ (r + 1)) h2k_pos (2 * k) curSt hcur hwf
      have hQ₃_spec := fun curSt hcur hwf => hQ_all (idx + 3 * 4 ^ r) isFinal E_end hE (2 * k) curSt hcur hwf
      constructor
      · intro τ
        have hinv := pairCosted_fourQuarters_inv p_pos a m_max t_min cQ C₀ C₁ C₃ W_u B_q (2 * n + m_max)
          (2 * k) G_in r idx isFinal E_end cst hG hWF
          (fun curSt hcur hwf => (hQ₀_spec curSt hcur hwf).1)
          (fun qIdx curSt hcur hwf => (hQ₁_spec qIdx curSt hcur hwf).1)
          (fun curSt hcur hwf => (hQ₃_spec curSt hcur hwf).1) τ
        exact ⟨hinv.1.trans_eq h2k_eq.symm, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1,
          hinv.2.2.2.2.1.trans hsum_cap, hinv.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.trans (Nat.add_le_add (Nat.mul_le_mul_right W_u hsum_cap) hbook_le)⟩
      · intro ρ
        have htv := pairCosted_fourQuarters_tv p_pos a m_max t_min cQ iQ C₀ C₁ C₃ (2 * k) G_in err_copy
          r idx isFinal E_end cst hG hWF (AdaptiveBatchProtocol.iidSupply ρ)
          (fun curSt hcur hwf τq => let s := (hQ₀_spec curSt hcur hwf).1 τq; ⟨s.1, s.2.2.1⟩)
          (fun qIdx curSt hcur hwf τq => let s := (hQ₁_spec qIdx curSt hcur hwf).1 τq; ⟨s.1, s.2.2.1⟩)
          (fun curSt hcur hwf => (hQ₀_spec curSt hcur hwf).2 ρ)
          (fun qIdx curSt hcur hwf => (hQ₁_spec qIdx curSt hcur hwf).2 ρ)
          (fun curSt hcur hwf => (hQ₃_spec curSt hcur hwf).2 ρ)
        exact htv.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsum_cap) herr_nn)

/-- **Full compiled single-round `CostedBatchProtocol` for PairNoCap (`app_full_pair.tex:48–54`):**
    cold-start zero-field Bell comparison at `t₀` with confidence `ν = 2^R`, followed by
    `compiledPairRetrySubCosted R 0 true ν`. -/
noncomputable def compiledPairRoundCosted (sk : SolovayKitaevSpec)
    {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (p_pos : Fin m₀ → ℝ)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (CompiledPairRetryOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  let C₀ := compiledPairColdStartCircuit P_pos H a hH1 hm₀ ha_pos
  let V_ν := pauliV a ν
  CostedBatchProtocol.costedBind
    (CostedBatchProtocol.costedRepeat V_ν (C₀.compiledBellCompareCosted sk hα p_bits))
    fun bellOuts =>
      let z₀ : Fin m₀ → ℝ := fun i =>
        (V_ν : ℝ)⁻¹ * ∑ s' : Fin V_ν, bellPauliSign (P_pos i) (bellOuts s') / 4
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
      let initMiss : Finset (Fin m₀) := Finset.univ \ initActive
      let initState : CompiledPairRetryState n m₀ :=
        { active := initActive
          groups := [⟨m₀, C₀⟩]
          assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
          zPrev := z₀ }
      CostedBatchProtocol.costedMap (fun out : CompiledPairRetryOut n m₀ =>
        { passedState := out.passedState
          missed := initMiss ∪ out.missed
          voteSign := out.voteSign }) (V_ν * m₀ + m₀) 0
        (compiledPairRetrySubCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits R 0 true ν initState)

/-- **Master compiled single-round specification (`app_full_pair.tex:48–54`):**
    for `2 ≤ R`, `1 ≤ m₀ ≤ m_max`, `∀ i, 0 < p_pos i`:
    1. `transcriptCopies τ ≤ 9 * pairN a * (2^R)^3`,
    2. `transcriptPeakQubits τ ≤ 2 * n + m_max` (`0` extra ancillas),
    3. `transcriptWork τ ≤ (9 * pairN a * (2^R)^3) * (pairWorkUnit + m_max)`,
    4. Uniform `ProtoOutTVLe` `≤ (9 * pairN a * (2^R)^3) * pairCopyTVErr` against `pairRoundProto`. -/
theorem compiledPairRoundCosted_spec (sk : SolovayKitaevSpec)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos : Fin m₀ → ℝ) (hp_pos : ∀ i : Fin m₀, 0 < p_pos i)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    let ν := 2 ^ R
    let H := ν ^ 2
    let t_min := pauliStartStrength H m_max a
    let W_u := pairWorkUnit sk n m_max a t_min 1 α_pulse p_bits
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    let P_rd := compiledPairRoundCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits
    (∀ τ : P_rd.Transcript, P_rd.transcriptCopies τ ≤ 9 * pairN a * ν ^ 3) ∧
    (∀ τ : P_rd.Transcript, P_rd.transcriptPeakQubits τ ≤ 2 * n + m_max) ∧
    (∀ τ : P_rd.Transcript, P_rd.transcriptWork τ ≤ (9 * pairN a * ν ^ 3) * (W_u + m_max)) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe CompiledPairRetryOut.toIdeal P_rd.toProtocol
        (pairRoundProto P_pos R a ha_pos ha_le ha_pow hm₀ p_pos)
        (AdaptiveBatchProtocol.iidSupply ρ) (((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy)) := by
  intro ν H t_min W_u err_copy P_rd
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := le_trans hm₀ hm₀_le
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have hS1 : 1 ≤ pauliS a := pair_pauliS_ge_one ha_pos ha_le ha_pow
  have hN1 : 1 ≤ pairN a := pair_pairN_ge_one ha_pos ha_le ha_pow
  have hVν_le : pauliV a ν ≤ ν * pauliV a 1 := costed_pauliV_le_mul_one ν (by omega)
  let C₀ := compiledPairColdStartCircuit P_pos H a hH1 hm₀ ha_pos
  have hC0_u_le1 : C₀.u ≤ 1 := by
    have h0 := pauliScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le 0
    have hEq : pauliScheduleStrength H m₀ a 0 = C₀.u := by
      unfold pauliScheduleStrength; rw [ite_eq_left (by omega : 0 < H)]; simp [C₀, compiledPairColdStartCircuit]
    linarith [h0.2]
  have hC0_cF : ∀ l : Fin C₀.L_mix, ∑ i : Fin m₀, |C₀.cF l i| ≤ 0 := fun _ => by
    simp [C₀, compiledPairColdStartCircuit]
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min 1 := by unfold pairVerifFieldBound; positivity
  have hC0_work : ∀ τ1 : (C₀.compiledBellCompareCosted sk hα p_bits).Transcript,
      CostedBatchProtocol.transcriptWork τ1 ≤ 2 * W_u := fun τ1 => by
    have hw := C₀.compiledBellCompareCosted_work_le sk hα p_bits hC0_cF hC0_u_le1 τ1
    have hpulse : pauliPulseWorkBound sk n m₀ (0 + 1 * (m₀ : ℝ) / 2) α_pulse ≤
        pauliPulseWorkBound sk n m_max (pairVerifFieldBound a m_max t_min 1 + 1 * (m_max : ℝ) / 2) α_pulse :=
      pauliPulseWorkBound_mono sk le_rfl hm₀ hm₀_le (by positivity) (by
        have hmr : (m₀ : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm₀_le; linarith) hα
    have hL_eq : C₀.L_mix = 1 := rfl
    rw [hL_eq] at hw
    have h1p : 1 * p_bits + p_bits ≤ pauliS a * p_bits + p_bits := by
      have := Nat.mul_le_mul_right p_bits hS1; omega
    have hw_le_1 : CostedBatchProtocol.transcriptWork τ1 ≤ W_u := by
      dsimp only [W_u, pairWorkUnit]
      omega
    omega
  have hC0_tv : ∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id (C₀.compiledBellCompareCosted sk hα p_bits).toProtocol
        (pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos).bellCompareProto
        (AdaptiveBatchProtocol.iidSupply ρ) (2 * err_copy) := fun ρ => by
    have htv := C₀.compiledBellCompareCosted_tv sk hα p_bits hC0_cF ρ
    rw [compiledPairColdStartCircuit_toIdeal] at htv
    refine htv.mono ?_
    dsimp only [err_copy, pairCopyTVErr]
    have hL_eq : (C₀.L_mix : ℝ) = 1 := by simp [C₀, compiledPairColdStartCircuit]
    have hS_ge1 : (1 : ℝ) ≤ (pauliS a : ℝ) := Nat.one_le_cast.mpr hS1
    have hm_le_r : (m₀ : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm₀_le
    have hu_abs : |C₀.u| ≤ 1 := by rw [abs_of_pos C₀.hu_pos]; exact hC0_u_le1
    have hum : |C₀.u| * (m₀ : ℝ) / 2 ≤ 1 * (m_max : ℝ) / 2 := by
      have := mul_le_mul hu_abs hm_le_r (Nat.cast_nonneg _) zero_le_one; linarith
    have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    have hnn1 : 0 ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    have herr0 : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
        pairVerifFieldBound a m_max t_min 1 + 1 * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
    rw [hL_eq]; nlinarith
  let subCapR : ℕ :=
    ν * 1 * pairN a + (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a + 5 * ν * ν * pauliV a 1
  have htot_cap : 2 * pauliV a ν + subCapR ≤ 9 * pairN a * ν ^ 3 := by
    have h1 : 2 * pauliV a ν ≤ 2 * (ν * pauliV a 1) := Nat.mul_le_mul_left 2 hVν_le
    have h2V_1 : 2 * (ν * pauliV a 1) ≤ ν * pairN a := by nlinarith [h2V]
    have h2V_2 : 5 * ν * ν * pauliV a 1 ≤ 3 * ν ^ 2 * pairN a := by nlinarith [h2V]
    have hν2 : 2 * ν * pairN a ≤ 3 * ν ^ 2 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    have hsub6 : (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a = 9 * ν ^ 3 * pairN a - 6 * ν ^ 2 * pairN a :=
      Nat.sub_mul _ _ _
    have h69 : 6 * ν ^ 2 * pairN a ≤ 9 * ν ^ 3 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    dsimp only [subCapR]; rw [hsub6]
    have hcomm : 9 * pairN a * ν ^ 3 = 9 * ν ^ 3 * pairN a := by ring
    have h1m : ν * 1 * pairN a = ν * pairN a := by ring
    have h2v : ν * pairN a + ν * pairN a = 2 * ν * pairN a := by ring
    have h6eq : 3 * ν ^ 2 * pairN a + 3 * ν ^ 2 * pairN a = 6 * ν ^ 2 * pairN a := by ring
    rw [hcomm, h1m]; omega
  have hinit_wf : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
      let z₀ : Fin m₀ → ℝ := fun i =>
        (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => p_pos i / 2 ≤ |z₀ i|
      CompiledPairRetryState.WF p_pos a m_max t_min 1
        ⟨initActive, [⟨m₀, C₀⟩], fun i _ => ⟨⟨0, by simp⟩, i⟩, z₀⟩ := fun bellOuts => by
    refine ⟨fun g => by fin_cases g; exact hm₀_le,
      fun g => by fin_cases g; exact hS1,
      fun g l => by fin_cases g; exact (hC0_cF l).trans hDf_nn,
      fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hsub_spec := fun bellOuts =>
    compiledPairRetrySubCosted_spec sk P_pos R a ha_pos ha_le ha_pow hm₀ hm₀_le p_pos hp_pos hα p_bits
      R 0 true ν (by omega) 1 _ (by simp) (hinit_wf bellOuts)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    refine (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 2 * pauliV a ν) (C₂ := subCapR) _ _
      (fun τ1 => (CostedBatchProtocol.costedRepeat_transcriptCopies_le (pauliV a ν) _
        (fun τc => C₀.compiledBellCompareCosted_copies sk hα p_bits τc) τ1).trans_eq (by ring))
      (fun bellOuts τ2 => CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _
        (fun τs => ((hsub_spec bellOuts).1 τs).2.2.2.2.1) τ2) τ).trans htot_cap
  · intro τ
    refine (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 2 * n + m_max) (Q₂ := 2 * n + m_max) _ _
      (fun τ1 => CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (pauliV a ν) _
        (fun τc => (C₀.compiledBellCompareCosted_peakQubits sk hα p_bits τc).trans (by omega)) τ1)
      (fun bellOuts τ2 => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
        (fun τs => ((hsub_spec bellOuts).1 τs).2.2.2.2.2.1) τ2).trans (max_le le_rfl (Nat.zero_le _)))
      τ).trans (max_le le_rfl le_rfl)
  · intro τ
    have hwork_bound :
        (pauliV a ν * (2 * W_u)) + ((subCapR * W_u + (3 * ν ^ 3 - 2 * ν) * m₀) + (pauliV a ν * m₀ + m₀)) ≤
          (9 * pairN a * ν ^ 3) * (W_u + m_max) := by
      have hW_part : pauliV a ν * (2 * W_u) + subCapR * W_u ≤ (9 * pairN a * ν ^ 3) * W_u := by
        have hrew : pauliV a ν * (2 * W_u) + subCapR * W_u = (2 * pauliV a ν + subCapR) * W_u := by ring
        rw [hrew]; exact Nat.mul_le_mul_right W_u htot_cap
      have hm_part : (3 * ν ^ 3 - 2 * ν) * m₀ + (pauliV a ν * m₀ + m₀) ≤ (9 * pairN a * ν ^ 3) * m_max := by
        have hV_N : pauliV a ν ≤ ν * pairN a := by nlinarith [hVν_le, h2V]
        have hν_le : ν * pairN a ≤ pairN a * ν ^ 3 := by
          have hν3 : ν ≤ ν ^ 3 := by
            calc ν = ν * 1 * 1 := by ring
              _ ≤ ν * ν * ν := by nlinarith [hν4]
              _ = ν ^ 3 := by ring
          calc ν * pairN a = pairN a * ν := by ring
            _ ≤ pairN a * ν ^ 3 := Nat.mul_le_mul_left _ hν3
        have h3_le : 3 * ν ^ 3 ≤ 3 * pairN a * ν ^ 3 := by
          calc 3 * ν ^ 3 = 3 * 1 * ν ^ 3 := by ring
            _ ≤ 3 * pairN a * ν ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hN1)
        have h1_le : 1 ≤ pairN a * ν ^ 3 := by nlinarith [hN1, hν4]
        have h9eq : 9 * pairN a * ν ^ 3 = 3 * pairN a * ν ^ 3 + pairN a * ν ^ 3 + pairN a * ν ^ 3 + 4 * pairN a * ν ^ 3 := by ring
        have hcoef : (3 * ν ^ 3 - 2 * ν) + pauliV a ν + 1 ≤ 9 * pairN a * ν ^ 3 := by omega
        calc (3 * ν ^ 3 - 2 * ν) * m₀ + (pauliV a ν * m₀ + m₀)
            = ((3 * ν ^ 3 - 2 * ν) + pauliV a ν + 1) * m₀ := by ring
          _ ≤ (9 * pairN a * ν ^ 3) * m_max := Nat.mul_le_mul hcoef hm₀_le
      have hdist : (9 * pairN a * ν ^ 3) * (W_u + m_max) =
          (9 * pairN a * ν ^ 3) * W_u + (9 * pairN a * ν ^ 3) * m_max := by ring
      omega
    exact (CostedBatchProtocol.costedBind_transcriptWork_le
      (C₁ := pauliV a ν * (2 * W_u))
      (C₂ := (subCapR * W_u + (3 * ν ^ 3 - 2 * ν) * m₀) + (pauliV a ν * m₀ + m₀)) _ _
      (fun τ1 => CostedBatchProtocol.costedRepeat_transcriptWork_le (pauliV a ν) _ hC0_work τ1)
      (fun bellOuts τ2 => CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
        (fun τs => ((hsub_spec bellOuts).1 τs).2.2.2.2.2.2) τ2) τ).trans hwork_bound
  · intro ρ
    dsimp only [P_rd, compiledPairRoundCosted, pairRoundProto]
    rw [toProtocol_costedBind_eq_protoBind, toProtocol_costedRepeat_eq_protoRepeat]
    have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
    refine ProtoOutTVLe.mono (ε₁ := ((pauliV a ν : ℝ) * (2 * err_copy)) + (subCapR : ℝ) * err_copy) ?_ ?_
    · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := CompiledPairRetryOut.toIdeal)
        (ProtoOutTVLe.protoRepeat (hC0_tv ρ) (pauliV a ν)) (fun bellOuts => ?_)
      rw [toProtocol_costedMap_eq_protoMap]
      have hsub_tv := (hsub_spec bellOuts).2 ρ
      have hinit_id :
          ({ active := Finset.univ.filter fun i : Fin m₀ =>
                p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4|,
             groups := [⟨m₀, C₀⟩],
             assign := fun i _ => ⟨⟨0, by simp⟩, i⟩,
             zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4 } :
            CompiledPairRetryState n m₀).toIdeal =
          { active := Finset.univ.filter fun i : Fin m₀ =>
                p_pos i / 2 ≤ |(pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4|,
            groups := [⟨m₀, pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos⟩],
            assign := fun i _ => ⟨⟨0, by simp⟩, i⟩,
            zPrev := fun i => (pauliV a ν : ℝ)⁻¹ * ∑ s' : Fin (pauliV a ν), bellPauliSign (P_pos i) (bellOuts s') / 4 } := by
        refine pairRetryState_ext_eq rfl ?_ (fun i hi _ => by
          dsimp only [CompiledPairRetryState.toIdeal]; exact ⟨rfl, HEq.rfl⟩) rfl
        change ([⟨m₀, C₀.toIdeal⟩] : List (Σ m_g, PairVerifCircuit n m_g)) =
          [⟨m₀, pairColdStartCircuit P_pos H a hH1 hm₀ ha_pos⟩]
        rw [compiledPairColdStartCircuit_toIdeal]
      rw [hinit_id] at hsub_tv
      exact ProtoOutTVLe.protoMap (π' := CompiledPairRetryOut.toIdeal) hsub_tv (fun _ => rfl)
    · have hle : ((2 * pauliV a ν + subCapR : ℕ) : ℝ) ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr htot_cap
      have hrew : (pauliV a ν : ℝ) * (2 * err_copy) + (subCapR : ℝ) * err_copy =
          ((2 * pauliV a ν + subCapR : ℕ) : ℝ) * err_copy := by push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hle herr_nn

end CompiledPairRetryTree

/-! ## Section 3: Compiled Adaptive Weighted Voting Loop & Single Run -/

section CompiledPairVotingAndRun

/-- Compiled adaptive `T`-round weighted-voting loop for PairNoCap (`app_full_pair.tex:48–54`):
    uses `compiledPairRoundCosted` + `compiledOffsetCellsCosted` (0 copies, `p_bits` rounding). -/
noncomputable def compiledPairVotingLoopCosted (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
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
        CostedBatchProtocol.costedBind
          (compiledPairRoundCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits)
          fun roundOut =>
            CostedBatchProtocol.costedBind
              (compiledOffsetCellsCosted (B := 2) M₀ (fun i => max 1 (r_cnt i))
                (fun _ => le_max_left 1 _) p_bits)
              fun picks =>
                let roundVote : Fin L → Option Bool := fun l =>
                  if hl : l.val < M₀ then
                    let i : Fin M₀ := ⟨l.val, hl⟩
                    if hr : 0 < r_cnt i then
                      let t' : Fin (r_cnt i) := ⟨(picks i).val, by have := (picks i).isLt; omega⟩
                      roundOut.voteSign (ePos ⟨i, t'⟩)
                    else none
                  else none
                let nextCounts : Fin M₀ → ℕ := fun i =>
                  voteCounts i +
                    if (if hi : i.val < L then
                          if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                        else true) then 1 else 0
                CostedBatchProtocol.costedMap (fun rest => Fin.cons roundVote rest) M₀ 0
                  (compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot
                    activeMask hα p_bits tLeft nextCounts)
      else
        .halt (fun _ _ => none) 0 0

private lemma compiledPairVotingLoopCosted_succ_pos (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    let M₀ := max 2 L
    let r_cnt : Fin M₀ → ℕ := fun i =>
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount M₀ (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0
    let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin (∑ i : Fin M₀, r_cnt i) :=
      Fintype.pauliRowsOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    let P_pos : Fin (∑ i : Fin M₀, r_cnt i) → PauliString n := fun q =>
      if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
    let p_pos : Fin (∑ i : Fin M₀, r_cnt i) → ℝ := fun q =>
      if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else 1
    compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot activeMask hα p_bits (tLeft + 1) voteCounts =
      CostedBatchProtocol.costedBind
        (compiledPairRoundCosted sk P_pos R a ha_pos ha_le ha_pow hm₀ p_pos hα p_bits)
        (fun roundOut =>
          CostedBatchProtocol.costedBind
            (compiledOffsetCellsCosted (B := 2) M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits)
            fun picks =>
              let roundVote : Fin L → Option Bool := fun l =>
                if hl : l.val < M₀ then
                  let i : Fin M₀ := ⟨l.val, hl⟩
                  if hr : 0 < r_cnt i then
                    roundOut.voteSign (ePos ⟨i, ⟨(picks i).val, by have := (picks i).isLt; omega⟩⟩)
                  else none
                else none
              let nextCounts : Fin M₀ → ℕ := fun i =>
                voteCounts i +
                  if (if hi : i.val < L then
                        if activeMask ⟨i.val, hi⟩ = true then (roundVote ⟨i.val, hi⟩).isSome else true
                      else true) then 1 else 0
              CostedBatchProtocol.costedMap (fun rest => Fin.cons roundVote rest) M₀ 0
                (compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot
                  activeMask hα p_bits tLeft nextCounts)) := by
  dsimp only [compiledPairVotingLoopCosted]; exact dite_eq_left hm₀

private lemma compiledPairVotingLoopCosted_succ_neg (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (tLeft : ℕ) (voteCounts : Fin (max 2 L) → ℕ)
    (hm₀ : ¬ 1 ≤ ∑ i : Fin (max 2 L),
      if hi : i.val < L then
        if activeMask ⟨i.val, hi⟩ = true then
          pauliPositionCount (max 2 L) (fun j => ((2 : ℝ) ^ (-(2 * (2 ^ R : ℤ)))) ^ (voteCounts j)) i
        else 0
      else 0) :
    compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot activeMask hα p_bits (tLeft + 1) voteCounts =
      .halt (fun _ _ => none) 0 0 := by
  dsimp only [compiledPairVotingLoopCosted]; exact dite_eq_right hm₀

/-- Resource and uniform TV specification for `compiledPairVotingLoopCosted`:
    `tLeft` rounds use `≤ tLeft * (9 * pairN a * ν^3)` copies, peak live qubits `≤ 2 * n + 2 * M₀`,
    explicit executed work, and TV `≤ tLeft * (18 * pairN a * ν^3) * pairCopyTVErr` vs `pairVotingLoopProto`. -/
theorem compiledPairVotingLoopCosted_spec (sk : SolovayKitaevSpec)
    {n L : ℕ} (labels : Fin L → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (a : ℝ) (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (p_pilot : Fin L → ℝ) (activeMask : Fin L → Bool)
    (hact_pos : ∀ l : Fin L, activeMask l = true → 0 < p_pilot l)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    let M₀ := max 2 L
    let m_max := 2 * M₀
    let ν := 2 ^ R
    let H := ν ^ 2
    let t_min := pauliStartStrength H m_max a
    let W_u := pairWorkUnit sk n m_max a t_min 1 α_pulse p_bits
    let err_copy := pairCopyTVErr a m_max t_min 1 α_pulse p_bits
    ∀ (tLeft : ℕ) (voteCounts : Fin M₀ → ℕ),
      let P_lp := compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow p_pilot
        activeMask hα p_bits tLeft voteCounts
      (∀ τ : P_lp.Transcript, P_lp.transcriptCopies τ ≤ tLeft * (9 * pairN a * ν ^ 3)) ∧
      (∀ τ : P_lp.Transcript, P_lp.transcriptPeakQubits τ ≤ 2 * n + m_max) ∧
      (∀ τ : P_lp.Transcript, P_lp.transcriptWork τ ≤
        tLeft * ((9 * pairN a * ν ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀)) ∧
      (∀ ρ : MState (QubitVec n),
        ProtoOutTVLe id P_lp.toProtocol
          (pairVotingLoopProto labels R a ha_pos ha_le ha_pow p_pilot activeMask tLeft voteCounts)
          (AdaptiveBatchProtocol.iidSupply ρ)
          ((tLeft : ℝ) * (((18 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy))) := by
  intro M₀ m_max ν H t_min W_u err_copy
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hN1 : 1 ≤ pairN a := pair_pairN_ge_one ha_pos ha_le ha_pow
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]; positivity
  intro tLeft; induction tLeft with
  | zero =>
      intro voteCounts P_lp
      refine ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun ρ => ?_⟩
      dsimp only [P_lp, compiledPairVotingLoopCosted, pairVotingLoopProto]
      exact (ProtoOutTVLe.refl _ _).mono (by simp)
  | succ tLeft ih =>
      intro voteCounts P_lp
      let w : Fin M₀ → ℝ := fun i => ((2 : ℝ) ^ (-(2 * (ν : ℤ)))) ^ (voteCounts i)
      let r_cnt : Fin M₀ → ℕ := fun i =>
        if hi : i.val < L then
          if activeMask ⟨i.val, hi⟩ = true then pauliPositionCount M₀ w i else 0
        else 0
      let m₀ := ∑ i : Fin M₀, r_cnt i
      by_cases hm₀ : 1 ≤ m₀
      · have hc_eq := compiledPairVotingLoopCosted_succ_pos sk labels R a ha_pos ha_le ha_pow p_pilot
          activeMask hα p_bits tLeft voteCounts hm₀
        have hi_eq := pairVotingLoopProto_succ_pos labels R a ha_pos ha_le ha_pow p_pilot
          activeMask tLeft voteCounts hm₀
        have hw_pos : ∀ i : Fin M₀, 0 < w i := fun i => by dsimp only [w]; positivity
        have hW_pos : 0 < ∑ j : Fin M₀, w j :=
          Finset.sum_pos (fun j _ => hw_pos j) ⟨⟨0, by dsimp only [M₀]; omega⟩, Finset.mem_univ _⟩
        have hpc := (pauliPositionCount_spec (show 1 ≤ M₀ by dsimp only [M₀]; omega) w
          (fun i => (hw_pos i).le) hW_pos).2
        have hm₀_le : m₀ ≤ m_max := by
          calc m₀ ≤ ∑ i : Fin M₀, pauliPositionCount M₀ w i :=
                Finset.sum_le_sum fun i _ => by dsimp only [r_cnt]; split_ifs <;> omega
            _ ≤ 2 * M₀ := hpc
        have hsum_max1 : ∑ i : Fin M₀, max 1 (r_cnt i) ≤ 3 * M₀ := by
          calc ∑ i : Fin M₀, max 1 (r_cnt i)
              ≤ ∑ i : Fin M₀, (1 + r_cnt i) := Finset.sum_le_sum fun i _ => by omega
            _ = M₀ + m₀ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ ≤ 3 * M₀ := by dsimp only [m_max] at hm₀_le; omega
        have hoff_work : ∑ i : Fin M₀, (max 1 (r_cnt i) * p_bits + p_bits) ≤ 4 * M₀ * p_bits := by
          calc ∑ i : Fin M₀, (max 1 (r_cnt i) * p_bits + p_bits)
              = (∑ i : Fin M₀, max 1 (r_cnt i)) * p_bits + M₀ * p_bits := by
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ (3 * M₀) * p_bits + M₀ * p_bits := Nat.add_le_add_right (Nat.mul_le_mul_right p_bits hsum_max1) _
            _ = 4 * M₀ * p_bits := by ring
        have hoff_tv : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤
            ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy := by
          have h3M : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) ≤ 2 * (m_max : ℝ) := by
            have h1 : (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) ≤ ((3 * M₀ : ℕ) : ℝ) := by
              rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_max1
            have h2 : ((3 * M₀ : ℕ) : ℝ) ≤ 2 * (m_max : ℝ) := by dsimp only [m_max]; push_cast; linarith
            exact h1.trans h2
          have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          have hMmax1 : (1 : ℝ) ≤ (max 1 (Nat.ceil (1 / t_min)) : ℝ) := le_max_left 1 _
          have hm_le_err : (m_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ err_copy := by
            dsimp only [err_copy, pairCopyTVErr, pairVerifFieldBound]
            have h1 : (m_max : ℝ) ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) m_max, hMmax1]
            have hnn : 0 ≤ ((pauliS a : ℝ) + 64 * (1 : ℝ) ^ 2 * (m_max : ℝ) * (pauliS a : ℝ) / t_min +
                1 * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
            nlinarith
          have h2_le_9 : (2 : ℝ) ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) := by
            have hν3 : 1 ≤ ν ^ 3 := Nat.one_le_pow 3 ν (by omega)
            have : 2 ≤ 9 * pairN a * ν ^ 3 := by nlinarith [hN1, hν3]
            exact_mod_cast this
          calc (∑ i : Fin M₀, ((max 1 (r_cnt i) : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))
              ≤ (2 * (m_max : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) := mul_le_mul_of_nonneg_right h3M h2p
            _ = 2 * ((m_max : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by ring
            _ ≤ 2 * err_copy := mul_le_mul_of_nonneg_left hm_le_err (by norm_num)
            _ ≤ ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy := mul_le_mul_of_nonneg_right h2_le_9 herr_nn
        let ePos : (Σ i : Fin M₀, Fin (r_cnt i)) ≃ Fin m₀ :=
          Fintype.pauliRowsOfCardEq (by simp [m₀, Fintype.card_sigma, Fintype.card_fin])
        let P_pos : Fin m₀ → PauliString n := fun q =>
          if hi : (ePos.symm q).1.val < L then labels ⟨(ePos.symm q).1.val, hi⟩ else pauliId n
        let p_pos : Fin m₀ → ℝ := fun q =>
          if hi : (ePos.symm q).1.val < L then p_pilot ⟨(ePos.symm q).1.val, hi⟩ else 1
        have hp_pos : ∀ q : Fin m₀, 0 < p_pos q := fun q => by
          dsimp only [p_pos]
          split_ifs with hi
          · have hlt0 : 0 < r_cnt (ePos.symm q).1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (ePos.symm q).2.isLt
            have hrc : r_cnt (ePos.symm q).1 =
                if activeMask ⟨(ePos.symm q).1.val, hi⟩ = true then pauliPositionCount M₀ w (ePos.symm q).1 else 0 := by
              dsimp only [r_cnt]; exact dite_eq_left hi
            rw [hrc] at hlt0
            by_cases hact : activeMask ⟨(ePos.symm q).1.val, hi⟩ = true
            · exact hact_pos _ hact
            · simp [hact] at hlt0
          · norm_num
        have hrd := compiledPairRoundCosted_spec sk P_pos R hR a ha_pos ha_le ha_pow hm₀ hm₀_le p_pos hp_pos hα p_bits
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro τ
          refine (costedTranscriptCopies_le_of_eq hc_eq
            (9 * pairN a * ν ^ 3 + (0 + tLeft * (9 * pairN a * ν ^ 3))) (fun τ' =>
              CostedBatchProtocol.costedBind_transcriptCopies_le _ _ hrd.1 (fun _ τ2 =>
                CostedBatchProtocol.costedBind_transcriptCopies_le _ _
                  (fun τp => (compiledOffsetCellsCosted_copies _ _ _ _ τp).le)
                  (fun _ τ3 => CostedBatchProtocol.costedMap_transcriptCopies_le _ M₀ 0 _ (ih _).1 τ3) τ2) τ') τ).trans_eq (by ring)
        · intro τ
          refine costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + m_max) (fun τ' =>
            (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 2 * n + m_max) (Q₂ := 2 * n + m_max) _ _ hrd.2.1
              (fun _ τ2 => (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := 2 * n + m_max) _ _
                (fun τp => compiledOffsetCellsCosted_peakQubits _ _ _ _ τp)
                (fun _ τ3 => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ M₀ 0 _ (ih _).2.1 τ3).trans
                  (max_le le_rfl (Nat.zero_le _))) τ2).trans (max_le (Nat.zero_le _) le_rfl)) τ').trans
              (max_le le_rfl le_rfl)) τ
        · intro τ
          refine (costedTranscriptWork_le_of_eq hc_eq
            ((9 * pairN a * ν ^ 3) * (W_u + m_max) +
              (4 * M₀ * p_bits + (tLeft * ((9 * pairN a * ν ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) + M₀)))
            (fun τ' => CostedBatchProtocol.costedBind_transcriptWork_le _ _ hrd.2.2.1 (fun _ τ2 =>
              CostedBatchProtocol.costedBind_transcriptWork_le _ _
                (fun τp => (compiledOffsetCellsCosted_work_le _ _ _ _ τp).trans hoff_work)
                (fun _ τ3 => CostedBatchProtocol.costedMap_transcriptWork_le _ M₀ 0 _ (ih _).2.2.1 τ3) τ2) τ') τ).trans_eq (by ring)
        · intro ρ
          refine ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq ?_
          rw [toProtocol_costedBind_eq_protoBind]
          refine ProtoOutTVLe.mono
            (ε₁ := ((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy +
              (((9 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy +
                (tLeft : ℝ) * (((18 * pairN a * ν ^ 3 : ℕ) : ℝ) * err_copy))) ?_
            (by push_cast; ring_nf; exact le_rfl)
          refine ProtoOutTVLe.protoBindVal (πα := CompiledPairRetryOut.toIdeal) (πβ := id) (hrd.2.2.2 ρ) (fun roundOut => ?_)
          rw [toProtocol_costedBind_eq_protoBind]
          refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
            ((compiledOffsetCellsCosted_tv M₀ (fun i => max 1 (r_cnt i)) (fun _ => le_max_left 1 _) p_bits
              (AdaptiveBatchProtocol.iidSupply ρ)).mono hoff_tv) (fun picks => ?_)
          rw [toProtocol_costedMap_eq_protoMap]
          exact ProtoOutTVLe.protoMap (π' := id) ((ih _).2.2.2 ρ) (fun _ => rfl)
      · have hc_eq := compiledPairVotingLoopCosted_succ_neg sk labels R a ha_pos ha_le ha_pow p_pilot
          activeMask hα p_bits tLeft voteCounts hm₀
        have hi_eq := pairVotingLoopProto_succ_neg labels R a ha_pos ha_le ha_pow p_pilot
          activeMask tLeft voteCounts hm₀
        refine ⟨fun τ => costedTranscriptCopies_le_of_eq hc_eq _ (fun _ => Nat.zero_le _) τ,
          fun τ => costedTranscriptPeakQubits_le_of_eq hc_eq _ (fun _ => Nat.zero_le _) τ,
          fun τ => costedTranscriptWork_le_of_eq hc_eq _ (fun _ => Nat.zero_le _) τ,
          fun ρ => ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq
            ((ProtoOutTVLe.refl _ _).mono (by positivity))⟩

private noncomputable def pairBranch2PilotProb {n L : ℕ} (labels : Fin L → PauliString n)
    (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → ℝ :=
  fun l => (V_J : ℝ)⁻¹ * ∑ s' : Fin V_J, bellPauliSign (labels l) (pilotOuts s') / 4

private noncomputable def pairBranch2ActiveMask {n L : ℕ} (labels : Fin L → PauliString n)
    (a : ℝ) (V_J : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) : Fin L → Bool :=
  fun l => decide (2 * a ^ 2 ≤ pairBranch2PilotProb labels V_J pilotOuts l)

private noncomputable def pairBranch2Post {n M : ℕ} (P : Fin M → PauliString n)
    (a : ℝ) (V_J T : ℕ) (pilotOuts : Fin V_J → Fin n → Qubit × Qubit)
    (roundVotes : Fin T → Fin ((Finset.univ.image P).erase (pauliId n)).card → Option Bool) : Fin M → ℝ :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let eL := labelSet.pauliLabelOrder
  let labels : Fin labelSet.card → PauliString n := fun l => (eL.symm l).1
  let p_pilot := pairBranch2PilotProb labels V_J pilotOuts
  let activeMask := pairBranch2ActiveMask labels a V_J pilotOuts
  fun i =>
    if hId : P i = pauliId n then 1
    else
      let l := eL ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩
      if activeMask l = false then 0
      else
        let posVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some true).card
        let negVotes := (Finset.univ.filter fun t' : Fin T => roundVotes t' l = some false).card
        let sgn : ℝ := if negVotes ≤ posVotes then 1 else -1
        sgn * (a * (Int.floor (2 * Real.sqrt (p_pilot l) / a) : ℝ))

/-- **Compiled single-run two-copy empirical-square `CostedBatchProtocol` (`app_full_pair.tex:6–56`):**
    works for ALL `n : ℕ` (no `4 ≤ n` restriction), using direct single-copy Clifford measurements
    when `M₀ ≤ a⁻²` and Bell pilot + compiled `T`-round weighted voting when `M₀ > a⁻²`. -/
noncomputable def compiledPairRunCosted (sk : SolovayKitaevSpec)
    {n M : ℕ} (_hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε : ℝ) (hε0 : 0 < ε) (_hε1 : ε < 1) :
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
  if _hsmall : (M₀ : ℝ) ≤ a⁻¹ ^ 2 then
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    CostedBatchProtocol.costedMap (fun res : Fin L → Fin K_dir → Qubit =>
      mapBack fun l => (K_dir : ℝ)⁻¹ * ∑ s' : Fin K_dir, if res l s' = 0 then (1 : ℝ) else -1)
      (M * K_dir + M) 0
      (CostedBatchProtocol.costedSeq L fun l =>
        CostedBatchProtocol.costedRepeat K_dir (pauliDirectStepCosted (labels l)))
  else
    have ha_pos : 0 < a := prm.ha_pos
    have ha_le : a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
    have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ R) ^ 2) m_max a
    let C_loop : ℕ := max 1 (T * (18 * pairN a * (2 ^ R) ^ 3))
    let B_coin : ℝ := (pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (J : ℤ))) / (2 * (C_loop : ℝ))
    have hα_pos : 0 < α_pulse := by
      have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
      dsimp only [α_pulse]; positivity
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * J))))
    let V_J := pauliV a J
    CostedBatchProtocol.costedBind (CostedBatchProtocol.costedRepeat V_J (bellPilotCosted n)) fun pilotOuts =>
      CostedBatchProtocol.costedMap (pairBranch2Post P a V_J T pilotOuts) (L * V_J + M * T + M) 0
        (compiledPairVotingLoopCosted sk labels R a ha_pos ha_le ha_pow
          (pairBranch2PilotProb labels V_J pilotOuts) (pairBranch2ActiveMask labels a V_J pilotOuts)
          hα_pos p_bits T (fun _ : Fin M₀ => 0))

/-- **Compiled median-of-`b` full `CostedBatchProtocol` for Proposition E.4 (`app_full_pair.tex:6–56`).** -/
noncomputable def compiledPairMainCosted (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) :
    CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let M₀ := max 2 labelSet.card
  let d₀ := (pauliCommMatrix P).rank / 2
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  CostedBatchProtocol.costedMap
    (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
    (M * b * b) 0
    (CostedBatchProtocol.costedRepeat b (compiledPairRunCosted sk hM P ε hε0 hε1))

end CompiledPairVotingAndRun

/-! ## Section 4: Polynomial Executed-Work Analysis & `prop_pair_nocap_compiled` -/

section PropPairNoCapCompiled

-- Explicit positive polynomial constants for `compiledPairMainCosted` executed work:
private def pairKV : ℝ := 8192 / pauliC1 ^ 2
private def pairKN : ℝ := (2 : ℝ) ^ 55 * pairLambda * 65536
private def pairKS : ℝ := 256 * (2 : ℝ) ^ 18 * 256
private def pairKtmin : ℝ := (2 / pauliC1) * (2 : ℝ) ^ 72
private def pairKC : ℝ := max 1 (18 * pairKN * 32768)
private def pairKvf : ℝ := 128 * pairKS * pairKtmin
private def pairKcMax : ℝ := 4 * pairKS * pairKtmin
private def pairKD : ℝ := max (2 * (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1)) (pairKvf + 1)
private def pairKB : ℝ := pairKS + 2 * (pairKtmin + 1) + pairKvf + 2
private def pairKα : ℝ := 2 * pairKC * (4 : ℝ) ^ 32
private def pairKpb : ℝ := 2 * pairKC * pairKB * (4 : ℝ) ^ 32 + 47
private def pairKR : ℝ := pairKD + pairKD ^ 2 * pairKα + 1
private def pairKpmax : ℝ := 24 * pairKR * pairKα + 108
private def pairKpulse (sk : SolovayKitaevSpec) : ℝ :=
  12 * pairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg) + 1
private def pairKwu (sk : SolovayKitaevSpec) : ℝ :=
  (pairKS * pairKpb + pairKpb) + (2 * ((pairKtmin + 1) * pairKpb + pairKpb) + 2) +
  (2 * pairKS + 1) * 2 * pairKpb + (2 + 6 * pairKpb + 12 + pairKpb) + 3 * pairKpulse sk
private def pairKrun (sk : SolovayKitaevSpec) : ℝ :=
  (4 * pairKV * 16 * 65536) + pairKC * (pairKwu sk + 2) + (256 * (4 * pairKpb + 1)) +
  (pairKV * 16 * 65536 + 257)
private def pairPolyDeg (sk : SolovayKitaevSpec) : ℕ := sk.polyDeg + 77
private def pairTimeConst (sk : SolovayKitaevSpec) : ℝ :=
  max (2 * (100 * 65536)) (6 * pairKrun sk + 36)

private lemma pairKV_pos : 0 < pairKV := by have := pauliC1_pos; unfold pairKV; positivity
private lemma pairKN_pos : 0 < pairKN := by have := pairLambda_pos; unfold pairKN; positivity
private lemma pairKS_pos : 0 < pairKS := by unfold pairKS; positivity
private lemma pairKtmin_pos : 0 < pairKtmin := by have := pauliC1_pos; unfold pairKtmin; positivity
private lemma pairKC_pos : 0 < pairKC := lt_of_lt_of_le (by norm_num) (le_max_left 1 _)
private lemma pairKvf_pos : 0 < pairKvf := by have := pairKS_pos; have := pairKtmin_pos; unfold pairKvf; positivity
private lemma pairKcMax_pos : 0 < pairKcMax := by have := pairKS_pos; have := pairKtmin_pos; unfold pairKcMax; positivity
private lemma pairKD_pos : 0 < pairKD := lt_of_lt_of_le (by have := pairKvf_pos; positivity) (le_max_right _ _)
private lemma pairKB_pos : 0 < pairKB := by have := pairKS_pos; have := pairKtmin_pos; have := pairKvf_pos; unfold pairKB; positivity
private lemma pairKα_pos : 0 < pairKα := by have := pairKC_pos; unfold pairKα; positivity
private lemma pairKpb_pos : 0 < pairKpb := by have := pairKC_pos; have := pairKB_pos; unfold pairKpb; positivity
private lemma pairKR_pos : 0 < pairKR := by have := pairKD_pos; have := pairKα_pos; unfold pairKR; positivity
private lemma pairKpmax_pos : 0 < pairKpmax := by have := pairKR_pos; have := pairKα_pos; unfold pairKpmax; positivity
private lemma pairKpulse_pos (sk : SolovayKitaevSpec) : 0 < pairKpulse sk := by
  have := pairKR_pos; have := sk.constC_pos; have := pairKpmax_pos; unfold pairKpulse; positivity
private lemma pairKwu_pos (sk : SolovayKitaevSpec) : 0 < pairKwu sk := by
  have := pairKS_pos; have := pairKpb_pos; have := pairKtmin_pos; have := pairKpulse_pos sk; unfold pairKwu; positivity
private lemma pairKrun_pos (sk : SolovayKitaevSpec) : 0 < pairKrun sk := by
  have := pairKV_pos; have := pairKC_pos; have := pairKwu_pos sk; have := pairKpb_pos; unfold pairKrun; positivity
private lemma pairTimeConst_pos (sk : SolovayKitaevSpec) : 0 < pairTimeConst sk :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Generic polynomial bound for `pauliPulseWorkBound sk q K D α_pulse` covering all three
    pulse families (`W_tr`, `W_v`, `W_br`) inside `pairWorkUnit`. -/
private lemma pauliPulseWorkBound_poly_le (sk : SolovayKitaevSpec) {q K : ℕ} {D α X : ℝ}
    (hX1 : 1 ≤ X) (hq : (q : ℝ) ≤ 4 * X) (hK1 : 1 ≤ K) (hK : (K : ℝ) ≤ 12 * X)
    (hD0 : 0 ≤ D) (hD : D ≤ pairKD * X ^ 15)
    (hα0 : 0 < α) (hα1 : 1 ≤ α⁻¹) (hα_inv : α⁻¹ ≤ pairKα * X ^ 38) :
    (pauliPulseWorkBound sk q K D α : ℝ) ≤ pairKpulse sk * X ^ (sk.polyDeg + 70) := by
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := pairKD_pos; have := pairKα_pos; have := pairKR_pos; have := pairKpmax_pos
  set Rmax : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
  set pmax : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) / α)))
  have hR_le : (Rmax : ℝ) ≤ pairKR * X ^ 68 := by
    have harg_nn : 0 ≤ max D (D ^ 2 / α) := le_trans hD0 (le_max_left _ _)
    have hceil : (Rmax : ℝ) ≤ max D (D ^ 2 / α) + 1 := by
      dsimp only [Rmax]
      rcases max_cases 1 (Nat.ceil (max D (D ^ 2 / α))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one harg_nn).le
    have hD68 : D ≤ pairKD * X ^ 68 := hD.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKD_pos.le)
    have hD2α : D ^ 2 / α ≤ pairKD ^ 2 * pairKα * X ^ 68 := by
      rw [div_eq_mul_inv]
      calc D ^ 2 * α⁻¹ ≤ (pairKD * X ^ 15) ^ 2 * (pairKα * X ^ 38) :=
            mul_le_mul (pow_le_pow_left₀ hD0 hD 2) hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = pairKD ^ 2 * pairKα * X ^ 68 := by ring
    have hmx : max D (D ^ 2 / α) ≤ (pairKD + pairKD ^ 2 * pairKα) * X ^ 68 := by
      refine max_le ?_ ?_
      · have : 0 ≤ pairKD ^ 2 * pairKα * X ^ 68 := by positivity
        linarith
      · have : 0 ≤ pairKD * X ^ 68 := by positivity
        linarith
    have h168 : (1 : ℝ) ≤ X ^ 68 := one_le_pow₀ hX1
    unfold pairKR; linarith
  have hp_le : (pmax : ℝ) ≤ pairKpmax * X := by
    have hR1 : (1 : ℝ) ≤ (Rmax : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have hK1r : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    have harg_ge1 : 1 ≤ 2 * (Rmax : ℝ) * (K : ℝ) / α := by
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul hR1 hK1r (by norm_num) (by linarith)]
    have hceil : (pmax : ℝ) ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) + 1 := by
      dsimp only [pmax]
      rw [div_eq_mul_inv]
      have hnn : 0 ≤ Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹) :=
        Real.logb_nonneg one_lt_two (by rwa [← div_eq_mul_inv])
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹ ≤ (24 * pairKR * pairKα) * X ^ 107 := by
      calc 2 * (Rmax : ℝ) * (K : ℝ) * α⁻¹
          ≤ 2 * (pairKR * X ^ 68) * (12 * X) * (pairKα * X ^ 38) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by norm_num)) hK (Nat.cast_nonneg _) (by positivity))
              hα_inv (inv_nonneg.mpr hα0.le) (by positivity)
        _ = (24 * pairKR * pairKα) * X ^ 107 := by ring
    have h24_ge1 : (1 : ℝ) ≤ 24 * pairKR * pairKα := by
      have hKR1 : 1 ≤ pairKR := by unfold pairKR; linarith [show 0 ≤ pairKD + pairKD ^ 2 * pairKα by positivity]
      have hKα1 : 1 ≤ pairKα := by
        have hKC1 : 1 ≤ pairKC := le_max_left 1 _
        unfold pairKα; nlinarith [show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
      nlinarith
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (pair_log_poly hX1 (24 * pairKR * pairKα) 107 h24_ge1)
    unfold pairKpmax; push_cast at hlb; linarith
  have hinner : 8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg ≤
      (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by
    have hppow : (pmax : ℝ) ^ sk.polyDeg ≤ pairKpmax ^ sk.polyDeg * X ^ sk.polyDeg := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le sk.polyDeg
    have hX1p : X ≤ X ^ (sk.polyDeg + 1) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 1 by omega)
    have hXp : X ^ sk.polyDeg ≤ X ^ (sk.polyDeg + 1) := hX_mono (by omega)
    have hC0 := sk.constC_pos
    have ht1 : 8 * (q : ℝ) ≤ 32 * X ^ (sk.polyDeg + 1) := by nlinarith
    have ht2 : 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg ≤
        (2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by
      calc 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg
          ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pairKpmax ^ sk.polyDeg * X ^ sk.polyDeg) :=
            mul_le_mul_of_nonneg_left hppow (by positivity)
        _ ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pairKpmax ^ sk.polyDeg * X ^ (sk.polyDeg + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXp (by positivity)) (by positivity)
        _ = (2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1) := by ring
    linarith
  have hprod : (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg) ≤
      (12 * pairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg)) * X ^ (sk.polyDeg + 70) := by
    have hC0 := sk.constC_pos
    calc (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg)
        ≤ ((pairKR * X ^ 68) * (12 * X)) *
          ((32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg) * X ^ (sk.polyDeg + 1)) :=
          mul_le_mul (mul_le_mul hR_le hK (Nat.cast_nonneg _) (by positivity)) hinner (by positivity) (by positivity)
      _ = (12 * pairKR * (32 + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * pairKpmax ^ sk.polyDeg)) * X ^ (sk.polyDeg + 70) := by
          rw [show sk.polyDeg + 70 = 68 + 1 + (sk.polyDeg + 1) by omega, pow_add, pow_add, pow_one]; ring
  have hceil_out : (pauliPulseWorkBound sk q K D α : ℝ) ≤
      (Rmax : ℝ) * (K : ℝ) * (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg) + 1 := by
    unfold pauliPulseWorkBound
    exact (Nat.ceil_lt_add_one (by have := sk.constC_pos; positivity)).le
  have h1p : (1 : ℝ) ≤ X ^ (sk.polyDeg + 70) := one_le_pow₀ hX1
  unfold pairKpulse; linarith

private lemma pair_branch1_work (sk : SolovayKitaevSpec) {n M L b J : ℕ} {a X : ℝ}
    (hX4 : 4 ≤ X) (hJ1 : 1 ≤ J) (ha_pos : 0 < a) (ha_le8 : a ≤ 1 / 8)
    (ha_inv_X : a⁻¹ ≤ 16 * X) (hJ_le : (J : ℝ) ≤ 16 * X)
    (hb_le : (b : ℝ) ≤ 6 * X) (hL_X : (L : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X) :
    let K_dir := max 1 (Nat.ceil (40 * (J : ℝ) / a ^ 2))
    ((b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b : ℕ) : ℝ) ≤
      pairTimeConst sk * X ^ pairPolyDeg sk := by
  intro K_dir
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hK_le : (K_dir : ℝ) ≤ 80 * (J : ℝ) * a⁻¹ ^ 2 := by
    have hbig : (1 : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 := by
      have hJ1r : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      rw [one_le_div (sq_pos_of_pos ha_pos)]; nlinarith only [ha_pos, ha_le8, hJ1r]
    have hce : (K_dir : ℝ) ≤ 40 * (J : ℝ) / a ^ 2 + 1 := by
      dsimp only [K_dir]
      have hpos : 1 ≤ Nat.ceil (40 * (J : ℝ) / a ^ 2) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith only [hbig])).ne'
      rw [max_eq_right hpos]; exact (Nat.ceil_lt_add_one (by linarith only [hbig])).le
    rw [div_eq_mul_inv, ← inv_pow] at hce hbig; linarith only [hce, hbig]
  have hK_X : (K_dir : ℝ) ≤ 80 * (16 * X) * (256 * X ^ 2) := by
    have ha2 : a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
      have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
      rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
    exact hK_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) ha2 (by positivity) (by positivity))
  have hwork7 : ((b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b : ℕ) : ℝ) ≤
      (2 * (100 * 65536)) * X ^ 7 := by
    push_cast
    have h1 : (L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) ≤ X * ((80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) :=
      mul_le_mul hL_X (mul_le_mul hK_X (by linarith only [hn_X]) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h2 : (M : ℝ) * (K_dir : ℝ) ≤ X * (80 * (16 * X) * (256 * X ^ 2)) :=
      mul_le_mul hM_X hK_X (Nat.cast_nonneg _) (by positivity)
    have h3 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
      mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
    have hX15 : X ≤ X ^ 5 := by simpa only [pow_one] using pow_le_pow_right₀ hX1 (show 1 ≤ 5 by omega)
    have hX45 : X ^ 4 ≤ X ^ 5 := pow_le_pow_right₀ hX1 (by omega)
    have hX37 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ hX1 (by omega)
    have hinner : (L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) + ((M : ℝ) * (K_dir : ℝ) + (M : ℝ)) ≤ 3276801 * X ^ 5 := by
      have h1' : X * ((80 * (16 * X) * (256 * X ^ 2)) * (9 * X)) = 2949120 * X ^ 5 := by ring
      have h2' : X * (80 * (16 * X) * (256 * X ^ 2)) = 327680 * X ^ 4 := by ring
      linarith only [h1, h2, h1', h2', hM_X, hX15, hX45]
    have hb_in : (b : ℝ) * ((L : ℝ) * ((K_dir : ℝ) * (9 * (n : ℝ))) + ((M : ℝ) * (K_dir : ℝ) + (M : ℝ))) ≤
        (6 * X) * (3276801 * X ^ 5) :=
      mul_le_mul hb_le hinner (by positivity) (by positivity)
    have h6 : (6 * X) * (3276801 * X ^ 5) = 19660806 * X ^ 6 := by ring
    have h3' : X * (6 * X) * (6 * X) = 36 * X ^ 3 := by ring
    have hX67 : 19660806 * X ^ 6 + 36 * X ^ 3 ≤ (2 * (100 * 65536)) * X ^ 7 := by
      have hX6 : (19660806 : ℝ) * X ^ 6 ≤ (4 * 19660806 / 4) * X ^ 6 := by linarith
      have h4_le : (19660806 : ℝ) * X ^ 6 + 36 * X ^ 7 ≤ (2 * (100 * 65536)) * X ^ 7 := by
        rw [show (2 * (100 * 65536) : ℝ) * X ^ 7 = (2 * (100 * 65536) * X) * X ^ 6 by ring]
        have h36 : (36 : ℝ) * X ^ 7 = (36 * X) * X ^ 6 := by ring
        rw [h36]
        have : 19660806 + 36 * X ≤ 2 * (100 * 65536) * X := by linarith only [hX4]
        nlinarith [show (0 : ℝ) < X ^ 6 by positivity]
      linarith only [h4_le, hX37]
    linarith only [hb_in, h6, h3, h3', hX67]
  have hpow : X ^ 7 ≤ X ^ pairPolyDeg sk := pow_le_pow_right₀ hX1 (by unfold pairPolyDeg; omega)
  exact hwork7.trans (mul_le_mul (le_max_left _ _) hpow (by positivity) (pairTimeConst_pos sk).le)

private lemma pair_branch2_work (sk : SolovayKitaevSpec) {n M L M₀ d₀ b : ℕ} {ε X : ℝ}
    (prm : PairNoCapParams M₀ d₀ (min ε (1 / 2)))
    (hM₀_ge2 : 2 ≤ M₀) (hL_le_M : L ≤ M) (hM₀_le_M : M₀ ≤ M) (hd₀_le_M : d₀ ≤ M)
    (hX4 : 4 ≤ X) (hM_X : (M : ℝ) ≤ X) (hn_X : (n : ℝ) ≤ X)
    (hεinv_X : ε⁻¹ ≤ X) (hb_le : (b : ℝ) ≤ 6 * X)
    (ha_le8 : prm.a ≤ 1 / 8) (ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹)
    (hJ_le : (prm.J : ℝ) ≤ 16 * X) (h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32) :
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let W_u := pairWorkUnit sk n m_max prm.a t_min 1 α_pulse p_bits
    let V_J := pauliV prm.a prm.J
    ((b * (V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) ≤
      pairTimeConst sk * X ^ pairPolyDeg sk := by
  intro m_max t_min T C_loop B_coin α_pulse p_bits W_u V_J
  have hX1 : 1 ≤ X := by linarith only [hX4]
  have hX_mono : ∀ {a₁ a₂ : ℕ}, a₁ ≤ a₂ → X ^ a₁ ≤ X ^ a₂ := fun h => pow_le_pow_right₀ hX1 h
  have := pairKV_pos; have := pairKN_pos; have := pairKS_pos; have := pairKtmin_pos
  have := pairKC_pos; have := pairKvf_pos; have := pairKcMax_pos; have := pairKD_pos
  have := pairKB_pos; have := pairKα_pos; have := pairKpb_pos; have := pairKR_pos
  have := pairKpmax_pos; have := pairKpulse_pos sk; have := pairKwu_pos sk; have := pairKrun_pos sk
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hM0_X : (M₀ : ℝ) ≤ X := le_trans (by exact_mod_cast hM₀_le_M) hM_X
  have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
  have hm_max_X : (m_max : ℝ) ≤ 2 * X := by dsimp only [m_max]; push_cast; linarith only [hM0_X]
  have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
  have ha2_X : prm.a⁻¹ ^ 2 ≤ 256 * X ^ 2 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr ha_pos.le) ha_inv_X 2
    rw [mul_pow, show (16 : ℝ) ^ 2 = 256 by norm_num] at h1; exact h1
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
      nlinarith only [one_le_pow₀ (n := 4) hX1, show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity,
        show (2 : ℝ) ^ 68 = 16 * (2 : ℝ) ^ 64 by norm_num]
    have hright_le2 : (2 * X) ^ 4 ≤ (2 : ℝ) ^ 68 * X ^ 4 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    rw [← Real.rpow_natCast]; exact hpow_max.trans (max_le hleft_le (hright_le.trans hright_le2))
  have htmin_inv_X : t_min⁻¹ ≤ pairKtmin * X ^ 5 := by
    have hts := pauliStartStrength_spec hH1 hm_max_pos ha_pos
    have hgt : pauliC1 * min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) < 2 * t_min := by
      have hH_eq : (2 ^ prm.hExp) ^ 2 = prm.H := by
        rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      simpa [t_min, hH_eq] using hts.2.2.1
    have hmin_pos : 0 < min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)) := by
      have : (0 : ℝ) < (m_max : ℝ) := Nat.cast_pos.mpr hm_max_pos
      exact lt_min (by positivity) (by positivity)
    have hinv_le : t_min⁻¹ ≤ (2 / pauliC1) * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ := by
      have h1 := inv_anti₀ (mul_pos pauliC1_pos hmin_pos) hgt.le
      rw [mul_inv, mul_inv] at h1
      have h2 : t_min⁻¹ ≤ 2 * (pauliC1⁻¹ * (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹) := by
        linarith only [h1]
      simpa [div_eq_mul_inv, mul_assoc] using h2
    have hmax_inv : (min (prm.a * (2 : ℝ) ^ (-((prm.H : ℕ) : ℤ))) (1 / Real.sqrt (m_max : ℝ)))⁻¹ ≤ (2 : ℝ) ^ 72 * X ^ 5 := by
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
      _ = pairKtmin * X ^ 5 := by unfold pairKtmin; ring
  have hs_a_X : (pauliS prm.a : ℝ) ≤ pairKS * X ^ 2 := by
    have hs_eq : (pauliS prm.a : ℝ) = 256 * (pauliR prm.a : ℝ) := by
      unfold pauliS rotStep; rw [div_one, Nat.ceil_natCast]; push_cast; ring
    rw [hs_eq, hpb.2.1, div_eq_mul_inv, ← inv_pow]
    calc 256 * ((2 : ℝ) ^ 18 * prm.a⁻¹ ^ 2)
        ≤ 256 * ((2 : ℝ) ^ 18 * (256 * X ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2_X (by positivity)) (by norm_num)
      _ = pairKS * X ^ 2 := by unfold pairKS; ring
  have hN_X : (pairN prm.a : ℝ) ≤ pairKN * X ^ 4 := by
    calc (pairN prm.a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4 := hpb.2.2.2.2.2.1
      _ ≤ (2 : ℝ) ^ 55 * pairLambda * (65536 * X ^ 4) :=
          mul_le_mul_of_nonneg_left ha4_X (by have := pairLambda_pos; positivity)
      _ = pairKN * X ^ 4 := by unfold pairKN; ring
  have hVJ_X : (V_J : ℝ) ≤ pairKV * 16 * 65536 * X ^ 5 := by
    have hV_ub : (V_J : ℝ) ≤ pairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
    calc (V_J : ℝ) ≤ pairKV * (prm.J : ℝ) * prm.a⁻¹ ^ 4 := hV_ub
      _ ≤ pairKV * (16 * X) * (65536 * X ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le pairKV_pos.le) ha4_X (by positivity) (by positivity)
      _ = pairKV * 16 * 65536 * X ^ 5 := by ring
  have hT_X : (T : ℝ) ≤ 256 * X := by
    have hT_le : T ≤ 16 * prm.J := Nat.div_le_self (16 * prm.J) prm.ν
    have hT_r : (T : ℝ) ≤ 16 * (prm.J : ℝ) := by exact_mod_cast hT_le
    linarith only [hT_r, hJ_le]
  have hTν_X : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 32768 * X ^ 2 := by
    have hH_X : (prm.H : ℝ) ≤ 128 * X := by
      have h2d_X : 2 + (d₀ : ℝ) ≤ 2 * X := by
        have hd_M : (d₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd₀_le_M
        linarith only [hd_M, hM_X, hX4]
      have hpl_X : paperLog (2 + (d₀ : ℝ)) ≤ 2 * X := by
        unfold paperLog
        exact max_le (by linarith only [hX1]) ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2d_X).trans
          (pair_logb_two_le_self (by linarith only [hX1])))
      linarith only [prm.hH_le, hpl_X]
    have hTν : ((T : ℕ) : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    calc (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := hTν
      _ ≤ 16 * (16 * X) * (128 * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hH_X (Nat.cast_nonneg _) (by positivity)
      _ = 32768 * X ^ 2 := by ring
  have hC_loop_X : (C_loop : ℝ) ≤ pairKC * X ^ 6 := by
    have hKC1 : (1 : ℝ) ≤ pairKC := le_max_left 1 _
    have hprod : ((T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) : ℕ) : ℝ) ≤ pairKC * X ^ 6 := by
      push_cast
      calc (T : ℝ) * (18 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)
          = 18 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by push_cast; ring
        _ ≤ 18 * (pairKN * X ^ 4) * (32768 * X ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hN_X (by norm_num)) hTν_X (by positivity) (by positivity)
        _ = (18 * pairKN * 32768) * X ^ 6 := by ring
        _ ≤ pairKC * X ^ 6 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [C_loop]
    rcases max_cases 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; push_cast; nlinarith only [hKC1, one_le_pow₀ (n := 6) hX1]
    · rw [hm]; exact hprod
  have hM_max_X : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ (pairKtmin + 1) * X ^ 5 := by
    have hceil : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) ≤ t_min⁻¹ + 1 := by
      rcases max_cases 1 (Nat.ceil (1 / t_min)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [inv_pos.mpr ht_min_pos]
      · rw [hm]; have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / t_min)).le
        linarith only [h1, show 1 / t_min = t_min⁻¹ from one_div t_min]
    have h15 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX1
    nlinarith only [hceil, htmin_inv_X, h15]
  have hvf_X : pairVerifFieldBound prm.a m_max t_min 1 ≤ pairKvf * X ^ 8 := by
    unfold pairVerifFieldBound; rw [one_pow, mul_one, div_eq_mul_inv]
    calc 64 * (m_max : ℝ) * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 64 * (2 * X) * (pairKS * X ^ 2) * (pairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hs_a_X
            (Nat.cast_nonneg _) (by positivity)) htmin_inv_X (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = pairKvf * X ^ 8 := by unfold pairKvf; ring
  have hcMax_X : 4 * (pauliS prm.a : ℝ) / t_min ≤ pairKcMax * X ^ 7 := by
    rw [div_eq_mul_inv]
    calc 4 * (pauliS prm.a : ℝ) * t_min⁻¹
        ≤ 4 * (pairKS * X ^ 2) * (pairKtmin * X ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs_a_X (by norm_num)) htmin_inv_X
            (inv_nonneg.mpr ht_min_pos.le) (by positivity)
      _ = pairKcMax * X ^ 7 := by unfold pairKcMax; ring
  have hB_coin_X : B_coin + 1 ≤ pairKB * X ^ 8 := by
    have h1 : (pauliS prm.a : ℝ) ≤ pairKS * X ^ 8 := hs_a_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKS_pos.le)
    have h2 : (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) ≤ 2 * (pairKtmin + 1) * X ^ 8 := by
      have hM_eq : (max 1 (Nat.ceil (1 / t_min)) : ℝ) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by push_cast; rfl
      rw [hM_eq]
      calc (m_max : ℝ) * ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ)
          ≤ (2 * X) * ((pairKtmin + 1) * X ^ 5) := mul_le_mul hm_max_X hM_max_X (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (pairKtmin + 1) * X ^ 6 := by ring
        _ ≤ 2 * (pairKtmin + 1) * X ^ 8 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h3 : (m_max : ℝ) / 2 + 1 ≤ 2 * X ^ 8 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h18 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
      linarith only [hm_max_X, hX18, h18]
    dsimp only [B_coin]; unfold pairKB; linarith only [h1, h2, hvf_X, h3]
  have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
  have hα_pos : 0 < α_pulse := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    dsimp only [α_pulse]; positivity
  have hα_eq : α_pulse⁻¹ = 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J) := by
    dsimp only [α_pulse]; rw [h8J, div_eq_mul_inv, mul_inv, inv_inv, _root_.zpow_neg, inv_inv, zpow_natCast]; ring
  have hα_ge1 : 1 ≤ α_pulse⁻¹ := by
    have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
    have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
    rw [hα_eq]; nlinarith only [hC1, h2J1]
  have hα_inv_X : α_pulse⁻¹ ≤ pairKα * X ^ 38 := by
    rw [hα_eq]
    calc 2 * (C_loop : ℝ) * (2 : ℝ) ^ (8 * prm.J)
        ≤ 2 * (pairKC * X ^ 6) * (4 * X) ^ 32 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) h2J_poly (by positivity) (by positivity)
      _ = pairKα * X ^ 38 := by unfold pairKα; ring
  have hp_bits_X : (p_bits : ℝ) ≤ pairKpb * X := by
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
    have harg_ge1 : 1 ≤ 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) := by
      have hC1 : (1 : ℝ) ≤ (C_loop : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 _)
      have hB1 : (1 : ℝ) ≤ B_coin + 1 := by linarith only [hB_nn]
      have h2J1 : (1 : ℝ) ≤ (2 : ℝ) ^ (8 * prm.J) := one_le_pow₀ (by norm_num)
      nlinarith only [hC1, hB1, h2J1, mul_le_mul hC1 hB1 (by norm_num) (by linarith only [hC1])]
    have hceil : (p_bits : ℝ) ≤ Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) + 1 := by
      dsimp only [p_bits]
      have hnn := Real.logb_nonneg one_lt_two harg_ge1
      rcases max_cases 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; push_cast; linarith only [hnn]
      · rw [hm]; exact (Nat.ceil_lt_add_one hnn).le
    have harg_ub : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤
        (2 * pairKC * pairKB * (4 : ℝ) ^ 32) * X ^ 46 := by
      calc 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)
          ≤ 2 * (pairKC * X ^ 6) * (pairKB * X ^ 8) * (4 * X) ^ 32 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC_loop_X (by norm_num)) hB_coin_X
              (by linarith only [hB_nn]) (by positivity)) h2J_poly (by positivity) (by positivity)
        _ = (2 * pairKC * pairKB * (4 : ℝ) ^ 32) * X ^ 46 := by ring
    have h2C_ge1 : (1 : ℝ) ≤ 2 * pairKC * pairKB * (4 : ℝ) ^ 32 := by
      have hKC1 : (1 : ℝ) ≤ pairKC := le_max_left 1 _
      have hKB1 : (1 : ℝ) ≤ pairKB := by unfold pairKB; linarith [show 0 ≤ pairKS + 2 * (pairKtmin + 1) + pairKvf by positivity]
      nlinarith only [hKC1, hKB1, mul_le_mul hKC1 hKB1 (by norm_num) (by linarith only [hKC1]), show (1 : ℝ) ≤ (4 : ℝ) ^ 32 by norm_num]
    have hlb := (Real.logb_le_logb_of_le one_lt_two (by positivity) harg_ub).trans
      (pair_log_poly hX1 (2 * pairKC * pairKB * (4 : ℝ) ^ 32) 46 h2C_ge1)
    unfold pairKpb; push_cast at hlb; linarith only [hceil, hlb, hX1]
  have hWu_X : (W_u : ℝ) ≤ pairKwu sk * X ^ (sk.polyDeg + 70) := by
    let cMax : ℝ := 4 * (pauliS prm.a : ℝ) / t_min
    let D_tr : ℝ := (m_max : ℝ) * (4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 +
      16 * (1 : ℝ) ^ 2 * cMax + 1 / 2)
    let D_v : ℝ := pairVerifFieldBound prm.a m_max t_min 1 + 1 * (m_max : ℝ) / 2
    have hDtr_le : D_tr ≤ pairKD * X ^ 15 := by
      have hc0 : 0 ≤ cMax := by dsimp only [cMax]; positivity
      have hc2 : cMax ^ 2 ≤ pairKcMax ^ 2 * X ^ 14 := by
        calc cMax ^ 2 ≤ (pairKcMax * X ^ 7) ^ 2 := pow_le_pow_left₀ hc0 hcMax_X 2
          _ = pairKcMax ^ 2 * X ^ 14 := by ring
      have hc1 : cMax ≤ pairKcMax * X ^ 14 := hcMax_X.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) pairKcMax_pos.le)
      have h14 : (1 : ℝ) ≤ X ^ 14 := one_le_pow₀ hX1
      have hin : 4 * (1 : ℝ) ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax ^ 2 + 16 * (1 : ℝ) ^ 2 * cMax + 1 / 2 ≤
          (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1) * X ^ 14 := by
        nlinarith only [hc2, hc1, h14]
      calc D_tr ≤ (2 * X) * ((4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1) * X ^ 14) :=
            mul_le_mul hm_max_X hin (by positivity) (by positivity)
        _ = (2 * (4 + 16 * pairKcMax ^ 2 + 16 * pairKcMax + 1)) * X ^ 15 := by ring
        _ ≤ pairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hDv_le : D_v ≤ pairKD * X ^ 15 := by
      have hX18 : X ≤ X ^ 8 := by simpa only [pow_one] using hX_mono (show 1 ≤ 8 by omega)
      have h8 : D_v ≤ (pairKvf + 1) * X ^ 8 := by dsimp only [D_v]; linarith only [hvf_X, hm_max_X, hX18]
      calc D_v ≤ (pairKvf + 1) * X ^ 8 := h8
        _ ≤ (pairKvf + 1) * X ^ 15 := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
        _ ≤ pairKD * X ^ 15 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hWtr := pauliPulseWorkBound_poly_le sk hX1
      (q := 2 * n + m_max) (by push_cast; linarith only [hn_X, hm_max_X])
      (K := 6 * m_max) (by omega) (by push_cast; linarith only [hm_max_X])
      (by dsimp only [D_tr, cMax]; positivity) hDtr_le hα_pos hα_ge1 hα_inv_X
    have hWv := pauliPulseWorkBound_poly_le sk hX1
      (q := n + m_max) (by push_cast; linarith only [hn_X, hm_max_X])
      (K := 2 * m_max) (by omega) (by push_cast; linarith only [hm_max_X])
      (by dsimp only [D_v, pairVerifFieldBound]; positivity) hDv_le hα_pos hα_ge1 hα_inv_X
    have hWbr := pauliPulseWorkBound_poly_le sk hX1
      (q := n) (by linarith only [hn_X, hX1])
      (K := m_max) hm_max_pos (by linarith only [hm_max_X, hX1])
      (by dsimp only [D_v, pairVerifFieldBound]; positivity) hDv_le hα_pos hα_ge1 hα_inv_X
    have hdeg : ∀ {k : ℕ}, k ≤ 7 → X ^ k ≤ X ^ (sk.polyDeg + 70) := fun hk => hX_mono (by omega)
    dsimp only [W_u, pairWorkUnit]
    push_cast
    have ht1 : (pauliS prm.a : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) ≤ (pairKS * pairKpb + pairKpb) * X ^ (sk.polyDeg + 70) := by
      have h1 : (pauliS prm.a : ℝ) * (p_bits : ℝ) ≤ (pairKS * pairKpb) * X ^ (sk.polyDeg + 70) := by
        calc (pauliS prm.a : ℝ) * (p_bits : ℝ) ≤ (pairKS * X ^ 2) * (pairKpb * X) :=
              mul_le_mul hs_a_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = (pairKS * pairKpb) * X ^ 3 := by ring
          _ ≤ (pairKS * pairKpb) * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have h2 : (p_bits : ℝ) ≤ pairKpb * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
        exact hp_bits_X.trans (mul_le_mul_of_nonneg_left hX1p pairKpb_pos.le)
      linarith only [h1, h2]
    have ht2 : (m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) + (m_max : ℝ) ≤
        (2 * ((pairKtmin + 1) * pairKpb + pairKpb) + 2) * X ^ (sk.polyDeg + 70) := by
      have hMp : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) ≤ ((pairKtmin + 1) * pairKpb) * X ^ 6 := by
        calc _ ≤ ((pairKtmin + 1) * X ^ 5) * (pairKpb * X) := mul_le_mul hM_max_X hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = ((pairKtmin + 1) * pairKpb) * X ^ 6 := by ring
      have hp6 : (p_bits : ℝ) ≤ pairKpb * X ^ 6 := by
        have hX16 : X ≤ X ^ 6 := by simpa only [pow_one] using hX_mono (show 1 ≤ 6 by omega)
        exact hp_bits_X.trans (mul_le_mul_of_nonneg_left hX16 pairKpb_pos.le)
      have hin : ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) ≤
          ((pairKtmin + 1) * pairKpb + pairKpb) * X ^ 6 := by linarith only [hMp, hp6]
      have hmul : (m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) ≤
          (2 * ((pairKtmin + 1) * pairKpb + pairKpb)) * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ (2 * X) * (((pairKtmin + 1) * pairKpb + pairKpb) * X ^ 6) := mul_le_mul hm_max_X hin (by positivity) (by positivity)
          _ = (2 * ((pairKtmin + 1) * pairKpb + pairKpb)) * X ^ 7 := by ring
          _ ≤ (2 * ((pairKtmin + 1) * pairKpb + pairKpb)) * X ^ (sk.polyDeg + 70) :=
              mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have hm_p : (m_max : ℝ) ≤ 2 * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
        linarith only [hm_max_X, hX1p]
      linarith only [hmul, hm_p]
    have ht3 : (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ) ≤
        ((2 * pairKS + 1) * 2 * pairKpb) * X ^ (sk.polyDeg + 70) := by
      have h2s : 2 * (pauliS prm.a : ℝ) + 1 ≤ (2 * pairKS + 1) * X ^ 2 := by
        nlinarith only [hs_a_X, one_le_pow₀ (n := 2) hX1]
      calc (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ)
          ≤ ((2 * pairKS + 1) * X ^ 2) * (2 * X) * (pairKpb * X) :=
            mul_le_mul (mul_le_mul h2s hm_max_X (Nat.cast_nonneg _) (by positivity)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
        _ = ((2 * pairKS + 1) * 2 * pairKpb) * X ^ 4 := by ring
        _ ≤ ((2 * pairKS + 1) * 2 * pairKpb) * X ^ (sk.polyDeg + 70) :=
            mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
    have ht4 : (m_max : ℝ) * (n : ℝ) + 3 * (m_max : ℝ) * (p_bits : ℝ) + 4 * (n : ℝ) + 4 * (m_max : ℝ) + (p_bits : ℝ) ≤
        (2 + 6 * pairKpb + 12 + pairKpb) * X ^ (sk.polyDeg + 70) := by
      have hmn : (m_max : ℝ) * (n : ℝ) ≤ 2 * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ (2 * X) * X := mul_le_mul hm_max_X hn_X (Nat.cast_nonneg _) (by positivity)
          _ = 2 * X ^ 2 := by ring
          _ ≤ 2 * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by norm_num)
      have hmp : 3 * (m_max : ℝ) * (p_bits : ℝ) ≤ (6 * pairKpb) * X ^ (sk.polyDeg + 70) := by
        calc _ ≤ 3 * (2 * X) * (pairKpb * X) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hm_max_X (by norm_num)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
          _ = (6 * pairKpb) * X ^ 2 := by ring
          _ ≤ (6 * pairKpb) * X ^ (sk.polyDeg + 70) := mul_le_mul_of_nonneg_left (hdeg (by omega)) (by positivity)
      have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hdeg (k := 1) (by omega)
      have hp1 : (p_bits : ℝ) ≤ pairKpb * X ^ (sk.polyDeg + 70) :=
        hp_bits_X.trans (mul_le_mul_of_nonneg_left hX1p pairKpb_pos.le)
      linarith only [hmn, hmp, hn_X, hm_max_X, hp1, hX1p]
    have hMmax_eq : (max (1 : ℝ) (Nat.ceil (1 / t_min) : ℝ)) = ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hMmax_eq]
    change (pauliS prm.a : ℝ) * (p_bits : ℝ) + (p_bits : ℝ) +
      ((m_max : ℝ) * (((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) * (p_bits : ℝ) + (p_bits : ℝ)) + (m_max : ℝ)) +
      (2 * (pauliS prm.a : ℝ) + 1) * (m_max : ℝ) * (p_bits : ℝ) +
      ((m_max : ℝ) * (n : ℝ) + 3 * (m_max : ℝ) * (p_bits : ℝ) + 4 * (n : ℝ) + 4 * (m_max : ℝ) + (p_bits : ℝ)) +
      (pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse : ℝ) +
      (pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse : ℝ) +
      (pauliPulseWorkBound sk n m_max D_v α_pulse : ℝ) ≤ pairKwu sk * X ^ (sk.polyDeg + 70)
    unfold pairKwu; linarith only [ht1, ht2, ht3, ht4, hWtr, hWv, hWbr]
  have hsingle_X : ((V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M)) : ℕ) : ℝ) ≤ pairKrun sk * X ^ (sk.polyDeg + 76) := by
    push_cast
    have h1 : (V_J : ℝ) * (4 * (n : ℝ)) ≤ (4 * pairKV * 16 * 65536) * X ^ (sk.polyDeg + 76) := by
      have hm : (V_J : ℝ) * (4 * (n : ℝ)) ≤ (pairKV * 16 * 65536 * X ^ 5) * (4 * X) :=
        mul_le_mul hVJ_X (by linarith only [hn_X]) (by positivity) (by positivity)
      have heq : (pairKV * 16 * 65536 * X ^ 5) * (4 * X) = (4 * pairKV * 16 * 65536) * X ^ 6 := by ring
      exact hm.trans (heq.le.trans (mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)))
    have h2 : (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ))) ≤
        pairKC * (pairKwu sk + 2) * X ^ (sk.polyDeg + 76) := by
      have hT9 : (T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) ≤ (C_loop : ℝ) := by
        have hnat : T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := by
          dsimp only [C_loop]
          refine le_trans ?_ (le_max_right 1 _)
          exact Nat.mul_le_mul_left T (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        exact_mod_cast hnat
      have hWm : (W_u : ℝ) + (m_max : ℝ) ≤ (pairKwu sk + 2) * X ^ (sk.polyDeg + 70) := by
        have hX1p : X ≤ X ^ (sk.polyDeg + 70) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 70 by omega)
        linarith only [hWu_X, hm_max_X, hX1p]
      calc (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ)))
          = ((T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3)) * ((W_u : ℝ) + (m_max : ℝ)) := by ring
        _ ≤ (pairKC * X ^ 6) * ((pairKwu sk + 2) * X ^ (sk.polyDeg + 70)) :=
            mul_le_mul (hT9.trans hC_loop_X) hWm (by positivity) (by positivity)
        _ = pairKC * (pairKwu sk + 2) * X ^ (sk.polyDeg + 76) := by
            rw [show sk.polyDeg + 76 = 6 + (sk.polyDeg + 70) by omega, pow_add]; ring
    have h3 : (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) ≤
        (256 * (4 * pairKpb + 1)) * X ^ (sk.polyDeg + 76) := by
      have hin : 4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ) ≤ (4 * pairKpb + 1) * X ^ 2 := by
        have hmp : 4 * (M₀ : ℝ) * (p_bits : ℝ) ≤ 4 * X * (pairKpb * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM0_X (by norm_num)) hp_bits_X (Nat.cast_nonneg _) (by positivity)
        have hX12 : X ≤ X ^ 2 := by simpa only [pow_one] using hX_mono (show 1 ≤ 2 by omega)
        have h4eq : 4 * X * (pairKpb * X) = 4 * pairKpb * X ^ 2 := by ring
        linarith only [hmp, h4eq, hM0_X, hX12]
      calc (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ))
          ≤ (256 * X) * ((4 * pairKpb + 1) * X ^ 2) := mul_le_mul hT_X hin (by positivity) (by positivity)
        _ = (256 * (4 * pairKpb + 1)) * X ^ 3 := by ring
        _ ≤ (256 * (4 * pairKpb + 1)) * X ^ (sk.polyDeg + 76) :=
            mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by positivity)
    have h4 : (L : ℝ) * (V_J : ℝ) + (M : ℝ) * (T : ℝ) + (M : ℝ) ≤
        (pairKV * 16 * 65536 + 257) * X ^ (sk.polyDeg + 76) := by
      have hLV : (L : ℝ) * (V_J : ℝ) ≤ X * (pairKV * 16 * 65536 * X ^ 5) :=
        mul_le_mul hL_X hVJ_X (Nat.cast_nonneg _) (by positivity)
      have hMT : (M : ℝ) * (T : ℝ) ≤ X * (256 * X) := mul_le_mul hM_X hT_X (Nat.cast_nonneg _) (by positivity)
      have hX6 := hX_mono (show 6 ≤ sk.polyDeg + 76 by omega)
      have hX2 := hX_mono (show 2 ≤ sk.polyDeg + 76 by omega)
      have hX1p : X ≤ X ^ (sk.polyDeg + 76) := by simpa only [pow_one] using hX_mono (show 1 ≤ sk.polyDeg + 76 by omega)
      have hLV' : X * (pairKV * 16 * 65536 * X ^ 5) = (pairKV * 16 * 65536) * X ^ 6 := by ring
      have hMT' : X * (256 * X) = 256 * X ^ 2 := by ring
      nlinarith only [hLV, hLV', hMT, hMT', hM_X, hX6, hX2, hX1p, pairKV_pos]
    have hsplit : (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ)) +
          4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) =
        (T : ℝ) * ((9 * (pairN prm.a : ℝ) * ((2 : ℝ) ^ prm.hExp) ^ 3) * ((W_u : ℝ) + (m_max : ℝ))) +
        (T : ℝ) * (4 * (M₀ : ℝ) * (p_bits : ℝ) + (M₀ : ℝ)) := by ring
    rw [hsplit]; unfold pairKrun; linarith only [h1, h2, h3, h4]
  have htot : ((b * (V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) ≤
      (6 * pairKrun sk + 36) * X ^ (sk.polyDeg + 77) := by
    have hcast : ((b * (V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M))) + M * b * b : ℕ) : ℝ) =
        (b : ℝ) * ((V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M)) : ℕ) : ℝ) + (M : ℝ) * (b : ℝ) * (b : ℝ) := by push_cast; ring
    rw [hcast]
    have hb1 : (b : ℝ) * ((V_J * (4 * n) +
          (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
            (L * V_J + M * T + M)) : ℕ) : ℝ) ≤ (6 * pairKrun sk) * X ^ (sk.polyDeg + 77) := by
      calc _ ≤ (6 * X) * (pairKrun sk * X ^ (sk.polyDeg + 76)) :=
            mul_le_mul hb_le hsingle_X (Nat.cast_nonneg _) (by positivity)
        _ = (6 * pairKrun sk) * X ^ (sk.polyDeg + 77) := by
            rw [show sk.polyDeg + 77 = (sk.polyDeg + 76) + 1 by omega, pow_succ]; ring
    have hb2 : (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ 36 * X ^ (sk.polyDeg + 77) := by
      calc (M : ℝ) * (b : ℝ) * (b : ℝ) ≤ X * (6 * X) * (6 * X) :=
            mul_le_mul (mul_le_mul hM_X hb_le (Nat.cast_nonneg _) (by positivity)) hb_le (Nat.cast_nonneg _) (by positivity)
        _ = 36 * X ^ 3 := by ring
        _ ≤ 36 * X ^ (sk.polyDeg + 77) := mul_le_mul_of_nonneg_left (hX_mono (by omega)) (by norm_num)
    linarith only [hb1, hb2]
  exact htot.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Abstract combinator for Branch 2 (`costedBind P_pil (fun po => costedMap (post po) ... (K_lp po))`)
    over opaque protocols `P_pil`, `K_lp` so `whnf` never unfolds `pauliV` / `compiledPairVotingLoopCosted`. -/
private lemma pair_branch2_combine_spec {n M L V_J T : ℕ}
    {P_pil : CostedBatchProtocol (QubitVec n) (Fin V_J → Fin n → Qubit × Qubit) 2}
    {P_pil_id : AdaptiveBatchProtocol (QubitVec n) (Fin V_J → Fin n → Qubit × Qubit) 2}
    (hpil_eq : P_pil.toProtocol = P_pil_id)
    (K_lp : (Fin V_J → Fin n → Qubit × Qubit) → CostedBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2)
    (K_lp_id : (Fin V_J → Fin n → Qubit × Qubit) → AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2)
    (post : (Fin V_J → Fin n → Qubit × Qubit) → (Fin T → Fin L → Option Bool) → (Fin M → ℝ))
    (postBitOps C_pil C_lp Q_pk W_pil W_lp : ℕ) (ε_tv : ℝ)
    (hC_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptCopies τ ≤ C_pil)
    (hC_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptCopies τ ≤ C_lp)
    (hQ_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptPeakQubits τ ≤ Q_pk)
    (hQ_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptPeakQubits τ ≤ Q_pk)
    (hW_pil : ∀ τ : P_pil.Transcript, P_pil.transcriptWork τ ≤ W_pil)
    (hW_lp : ∀ po (τ : (K_lp po).Transcript), (K_lp po).transcriptWork τ ≤ W_lp)
    (hTV_lp : ∀ ρ po, ProtoOutTVLe id (K_lp po).toProtocol (K_lp_id po) (AdaptiveBatchProtocol.iidSupply ρ) ε_tv) :
    let P_all := CostedBatchProtocol.costedBind P_pil fun po =>
      CostedBatchProtocol.costedMap (post po) postBitOps 0 (K_lp po)
    (∀ τ : P_all.Transcript, P_all.transcriptCopies τ ≤ C_pil + C_lp) ∧
    (∀ τ : P_all.Transcript, P_all.transcriptPeakQubits τ ≤ Q_pk) ∧
    (∀ τ : P_all.Transcript, P_all.transcriptWork τ ≤ W_pil + (W_lp + postBitOps)) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id P_all.toProtocol
        (protoBind P_pil_id fun po => protoMap (post po) (K_lp_id po))
        (AdaptiveBatchProtocol.iidSupply ρ) ε_tv) := by
  intro P_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    exact CostedBatchProtocol.costedBind_transcriptCopies_le P_pil _ hC_pil
      (fun po τl => CostedBatchProtocol.costedMap_transcriptCopies_le (post po) postBitOps 0 (K_lp po) (hC_lp po) τl) τ
  · intro τ
    exact (CostedBatchProtocol.costedBind_transcriptPeakQubits_le P_pil _ hQ_pil
      (fun po τl => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le (post po) postBitOps 0 (K_lp po) (hQ_lp po) τl).trans
        (max_le le_rfl (Nat.zero_le _))) τ).trans (max_le le_rfl le_rfl)
  · intro τ
    exact CostedBatchProtocol.costedBind_transcriptWork_le P_pil _ hW_pil
      (fun po τl => CostedBatchProtocol.costedMap_transcriptWork_le (post po) postBitOps 0 (K_lp po) (hW_lp po) τl) τ
  · intro ρ
    dsimp only [P_all]
    rw [toProtocol_costedBind_eq_protoBind, hpil_eq]
    refine (ProtoOutTVLe.protoBindVal (ProtoOutTVLe.refl P_pil_id (AdaptiveBatchProtocol.iidSupply ρ)) fun po => ?_).mono (by rw [zero_add])
    dsimp only [id_eq]
    rw [toProtocol_costedMap_eq_protoMap]
    exact ProtoOutTVLe.protoMap (π' := id) (hTV_lp ρ po) (fun _ => rfl)

/-- Single-run specification for `compiledPairRunCosted` in Branch 2 (`¬ (M₀ ≤ a⁻²)`):
    copy bound, peak qubits `≤ 2 * n + 2 * M`, executed work bound, and uniform
    `ProtoOutTVLe id ... (pairRunProto ...) (iidSupply ρ) (2 ^ (-(8 * J)))`. -/
private lemma compiledPairRunCosted_branch2_spec (sk : SolovayKitaevSpec)
    {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let d₀ := (pauliCommMatrix P).rank / 2
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let m_max := 2 * M₀
    let t_min := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m_max prm.a
    let T := 16 * prm.J / prm.ν
    let C_loop : ℕ := max 1 (T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3))
    let B_coin : ℝ := (pauliS prm.a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
      pairVerifFieldBound prm.a m_max t_min 1 + (m_max : ℝ) / 2
    let α_pulse : ℝ := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ))
    let p_bits : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J))))
    let W_u := pairWorkUnit sk n m_max prm.a t_min 1 α_pulse p_bits
    let V_J := pauliV prm.a prm.J
    ¬ ((M₀ : ℝ) ≤ prm.a⁻¹ ^ 2) →
    let P_run := compiledPairRunCosted sk hM P ε hε0 hε1
    (∀ τ : P_run.Transcript,
      (P_run.transcriptCopies τ : ℝ) ≤
        ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) ∧
    (∀ τ : P_run.Transcript, P_run.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
    (∀ τ : P_run.Transcript, P_run.transcriptWork τ ≤
      V_J * (4 * n) +
        (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀) +
          (L * V_J + M * T + M))) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe id P_run.toProtocol (pairRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) := by
  intro labelSet L M₀ d₀ prm m_max t_min T C_loop B_coin α_pulse p_bits W_u V_J hsmall P_run
  let eL := labelSet.pauliLabelOrder
  let labels : Fin L → PauliString n := fun l => (eL.symm l).1
  have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
    (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hR2 : 2 ≤ prm.hExp := prm.hhExp_ge2
  have ha_pos : 0 < prm.a := prm.ha_pos
  have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
  have ha_pow : ∃ e : ℕ, prm.a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨prm.aExp, prm.ha_eq⟩
  have hH1 : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow prm.hExp 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := by dsimp only [m_max, M₀]; omega
  have ht_min_pos : 0 < t_min := (pauliStartStrength_spec hH1 hm_max_pos ha_pos).1
  have hα_pos : 0 < α_pulse := by
    have : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    dsimp only [α_pulse]; positivity
  have hpb := pairParams_bounds ha_pos ha_le8 ha_pow
  have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
    have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
    have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
    rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
  have ha4 : prm.a⁻¹ ^ 4 ≤ (16 : ℝ) ^ 4 * ε⁻¹ ^ 4 := by
    calc prm.a⁻¹ ^ 4 ≤ (16 * ε⁻¹) ^ 4 := pow_le_pow_left₀ (by positivity) ha_inv_le 4
      _ = 16 ^ 4 * ε⁻¹ ^ 4 := by ring
  let P_pil := CostedBatchProtocol.costedRepeat V_J (bellPilotCosted n)
  let K_lp : (Fin V_J → Fin n → Qubit × Qubit) →
      CostedBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2 :=
    fun pilotOuts => compiledPairVotingLoopCosted sk labels prm.hExp prm.a ha_pos ha_le8 ha_pow
      (pairBranch2PilotProb labels V_J pilotOuts) (pairBranch2ActiveMask labels prm.a V_J pilotOuts)
      hα_pos p_bits T (fun _ : Fin M₀ => 0)
  let P_pil_id := protoRepeat V_J (bellPilotStep n)
  let K_lp_id : (Fin V_J → Fin n → Qubit × Qubit) →
      AdaptiveBatchProtocol (QubitVec n) (Fin T → Fin L → Option Bool) 2 :=
    fun pilotOuts => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow
      (pairBranch2PilotProb labels V_J pilotOuts) (pairBranch2ActiveMask labels prm.a V_J pilotOuts)
      T (fun _ : Fin M₀ => 0)
  let post := pairBranch2Post P prm.a V_J T
  have hc_eq : P_run =
      CostedBatchProtocol.costedBind P_pil fun po =>
        CostedBatchProtocol.costedMap (post po) (L * V_J + M * T + M) 0 (K_lp po) := by
    dsimp only [P_run, compiledPairRunCosted]
    rw [dite_eq_right hsmall]
  have hi_eq : pairRunProto hM P ε hε0 hε1 =
      protoBind P_pil_id fun po => protoMap (post po) (K_lp_id po) := by
    dsimp only [pairRunProto]
    rw [dite_eq_right hsmall]
    refine congrArg (protoBind P_pil_id) ?_
    funext po
    refine congr (congrArg protoMap ?_) ?_
    · funext roundVotes i; rfl
    · exact congrArg₂
        (fun p m => pairVotingLoopProto labels prm.hExp prm.a ha_pos ha_le8 ha_pow p m T (fun _ : Fin M₀ => 0))
        rfl rfl
  have hact_pos : ∀ (pilotOuts : Fin V_J → Fin n → Qubit × Qubit) (l : Fin L),
      pairBranch2ActiveMask labels prm.a V_J pilotOuts l = true →
      0 < pairBranch2PilotProb labels V_J pilotOuts l :=
    fun _ _ hl => lt_of_lt_of_le (by positivity) (of_decide_eq_true hl)
  have hloop_spec := fun pilotOuts =>
    compiledPairVotingLoopCosted_spec sk labels prm.hExp hR2 prm.a ha_pos ha_le8 ha_pow
      (pairBranch2PilotProb labels V_J pilotOuts)
      (pairBranch2ActiveMask labels prm.a V_J pilotOuts)
      (hact_pos pilotOuts) hα_pos p_bits T (fun _ : Fin M₀ => 0)
  have htv_budget : (T : ℝ) * (((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
      pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
    have hC_ge : (T : ℝ) * ((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) ≤ (C_loop : ℝ) := by
      have : T * (18 * pairN prm.a * (2 ^ prm.hExp) ^ 3) ≤ C_loop := le_max_right 1 _
      exact_mod_cast this
    have hC_pos : (0 : ℝ) < (C_loop : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hB_nn : 0 ≤ B_coin := by dsimp only [B_coin, pairVerifFieldBound]; positivity
    have hB1_ne : B_coin + 1 ≠ 0 := by linarith only [hB_nn]
    have h8J : (8 * (prm.J : ℤ)) = ((8 * prm.J : ℕ) : ℤ) := by push_cast; rfl
    have h2p_le : (2 : ℝ) ^ (-(p_bits : ℝ)) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)) := by
      have hp_ge : Real.logb 2 (2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J)) ≤ (p_bits : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      have hpow : 2 * (C_loop : ℝ) * (B_coin + 1) * (2 : ℝ) ^ (8 * prm.J) ≤ (2 : ℝ) ^ (p_bits : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le one_le_two hp_ge
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at this
      rw [h8J, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← one_div, _root_.zpow_neg, zpow_natCast,
        div_eq_mul_inv ((2 : ℝ) ^ (8 * prm.J))⁻¹, ← mul_inv, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
      linarith only [hpow]
    have hpart1 : (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      have h2 : (2 : ℝ) * (C_loop : ℝ) * (B_coin + 1) = 2 * ((C_loop : ℝ) * (B_coin + 1)) := by ring
      calc (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ)))
          ≤ (C_loop : ℝ) * ((B_coin + 1) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ) * (B_coin + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hB_nn]) h2p_le (by positivity) (by linarith only [hB_nn])) hC_pos.le
        _ = ((C_loop : ℝ) * (B_coin + 1)) * ((C_loop : ℝ) * (B_coin + 1))⁻¹ * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by
            rw [h2, ← div_div, div_eq_mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ (mul_ne_zero hC_pos.ne' hB1_ne), one_mul]
    have hpart2 : (C_loop : ℝ) * α_pulse = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by
      dsimp only [α_pulse]
      calc (C_loop : ℝ) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * (C_loop : ℝ)))
          = ((C_loop : ℝ) * (C_loop : ℝ)⁻¹) * ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2) := by rw [div_eq_mul_inv, mul_inv]; ring
        _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by rw [mul_inv_cancel₀ hC_pos.ne', one_mul]
    have herr_nn : 0 ≤ pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := by
      unfold pairCopyTVErr pairVerifFieldBound; positivity
    calc (T : ℝ) * (((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ) *
          pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits)
        = ((T : ℝ) * ((18 * pairN prm.a * (2 ^ prm.hExp) ^ 3 : ℕ) : ℝ)) *
          pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := by ring
      _ ≤ (C_loop : ℝ) * pairCopyTVErr prm.a m_max t_min 1 α_pulse p_bits := mul_le_mul_of_nonneg_right hC_ge herr_nn
      _ = (C_loop : ℝ) * (B_coin * (2 : ℝ) ^ (-(p_bits : ℝ))) + (C_loop : ℝ) * α_pulse := by
          unfold pairCopyTVErr; dsimp only [B_coin]; ring
      _ ≤ (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 + (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / 2 := by linarith only [hpart1, hpart2]
      _ = (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by ring
  have hcomb := pair_branch2_combine_spec
    (P_pil := P_pil)
    (P_pil_id := P_pil_id)
    (by rw [toProtocol_costedRepeat_eq_protoRepeat, bellPilotCosted_toProtocol])
    K_lp K_lp_id post
    (L * V_J + M * T + M) (2 * V_J) (T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3)) (2 * n + 2 * M)
    (V_J * (4 * n)) (T * ((9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) * (W_u + m_max) + 4 * M₀ * p_bits + M₀))
    ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))
    (fun τp => (CostedBatchProtocol.costedRepeat_transcriptCopies_le V_J _
      (fun τb => (bellPilotCosted_copies n τb).le) τp).trans_eq (by ring))
    (fun pilotOuts => (hloop_spec pilotOuts).1)
    (fun τp => CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le V_J _
      (fun τb => (bellPilotCosted_peakQubits n τb).le.trans (by omega)) τp)
    (fun pilotOuts τv => ((hloop_spec pilotOuts).2.1 τv).trans (by omega))
    (fun τp => CostedBatchProtocol.costedRepeat_transcriptWork_le V_J _
      (fun τb => (bellPilotCosted_work n τb).le) τp)
    (fun pilotOuts => (hloop_spec pilotOuts).2.2.1)
    (fun ρ pilotOuts => ((hloop_spec pilotOuts).2.2.2 ρ).mono htv_budget)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ
    have hnat : P_run.transcriptCopies τ ≤ 2 * V_J + T * (9 * pairN prm.a * (2 ^ prm.hExp) ^ 3) :=
      costedTranscriptCopies_le_of_eq hc_eq _ hcomb.1 τ
    have hpl_ge1 : 1 ≤ paperLog (2 + (d₀ : ℝ)) := paperLog_ge_one _
    have hTν3 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (prm.H : ℝ) := by
      have hH_eq : prm.H = (2 ^ prm.hExp) ^ 2 := by rw [prm.hH_eq, ← pow_mul, mul_comm prm.hExp 2, pow_mul]; norm_num
      have hmul : T * (2 ^ prm.hExp) ^ 3 ≤ 16 * prm.J * prm.H := by
        rw [hH_eq, show (2 ^ prm.hExp) ^ 3 = prm.ν * (2 ^ prm.hExp) ^ 2 by rw [prm.hν_eq]; ring, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self (16 * prm.J) prm.ν)
      exact_mod_cast hmul
    have htot_r : (P_run.transcriptCopies τ : ℝ) ≤
        2 * (V_J : ℝ) + 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
      have h1 : (P_run.transcriptCopies τ : ℝ) ≤
          2 * (V_J : ℝ) + (T : ℝ) * (9 * (pairN prm.a : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) := by
        exact_mod_cast hnat
      linarith only [h1]
    have hVJ_fac : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      have h1 := (hpb.2.2.2.2.2.2 prm.J hJ1).2
      have hnn : 0 ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by have := pauliC1_pos; positivity
      have h2 : 2 * (V_J : ℝ) ≤ (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by
        have hrew : 2 * (8192 / pauliC1 ^ 2 * (prm.J : ℝ) * prm.a⁻¹ ^ 4) =
            (16384 / pauliC1 ^ 2) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) := by ring
        linarith only [h1, hrew]
      nlinarith only [h2, hnn, hpl_ge1]
    have hloop_r : 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3) ≤
        (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      calc 9 * (pairN prm.a : ℝ) * ((T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3)
          ≤ 9 * ((2 : ℝ) ^ 55 * pairLambda * prm.a⁻¹ ^ 4) * (16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ)))) := by
            have hT2 : (T : ℝ) * ((2 ^ prm.hExp : ℕ) : ℝ) ^ 3 ≤ 16 * (prm.J : ℝ) * (64 * paperLog (2 + (d₀ : ℝ))) :=
              hTν3.trans (mul_le_mul_of_nonneg_left prm.hH_le (by positivity))
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpb.2.2.2.2.2.1 (by norm_num)) hT2
              (by positivity) (by have := pairLambda_pos; positivity)
        _ = (144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
    have hconst_sum : (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4 ≤
        (2 : ℝ) ^ 90 * pairLambda := by
      have h1 : 16384 / pauliC1 ^ 2 = (2 : ℝ) ^ 46 := by unfold pauliC1; norm_num
      rw [h1]; nlinarith [pairLambda_ge_2_36]
    calc (P_run.transcriptCopies τ : ℝ)
        ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * prm.a⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
          linarith only [htot_r, hVJ_fac, hloop_r]
      _ ≤ (16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * ((16 : ℝ) ^ 4 * ε⁻¹ ^ 4) * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha4
            (by have := pauliC1_pos; have := pairLambda_pos; positivity)) (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
      _ = ((16384 / pauliC1 ^ 2 + 144 * 64 * (2 : ℝ) ^ 55 * pairLambda) * (16 : ℝ) ^ 4) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by ring
      _ ≤ ((2 : ℝ) ^ 90 * pairLambda) * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_sum (by positivity))
            (Nat.cast_nonneg _)) (by linarith only [hpl_ge1])
  · intro τ
    exact costedTranscriptPeakQubits_le_of_eq hc_eq (2 * n + 2 * M) hcomb.2.1 τ
  · intro τ
    exact costedTranscriptWork_le_of_eq hc_eq _ hcomb.2.2.1 τ
  · intro ρ
    exact ProtoOutTVLe.of_proto_eq (congrArg CostedBatchProtocol.toProtocol hc_eq) hi_eq (hcomb.2.2.2 ρ)

/-- **Compiled Proposition E.4 (`prop:pair-nocap`, `app_full_pair.tex:6–56`):**
    Under `SolovayKitaevSpec` ONLY, for ALL `n : ℕ` (no `4 ≤ n` restriction), `M ≥ 2`,
    `P : Fin M → PauliString n`, `ε ∈ (0, 1)`, `δ ∈ (0, 1/2)`, constructs ONE state-independent
    compiled Clifford+T `CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2` (`compiledPairMainCosted`)
    with:
    1. Worst-case deterministic copy bound `≤ constC * ε⁻¹ ^ 4 * paperLog (2 + d₀) * paperLog (M / δ)`,
    2. Peak live qubits `≤ 2 * n + 2 * M` (`0` extra ancillas beyond data + active probe register),
    3. Worst-case executed work (`transcriptWork := gates + oracleCalls + bitOps`)
       `≤ timeConst * (n + M + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg`,
    4. Discharged Born-rule simultaneous accuracy `≤ ε` with probability `≥ 1 - δ` on EVERY `ρ`. -/
theorem prop_pair_nocap_compiled (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        ∃ (P_costed : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : P_costed.Transcript,
            P_costed.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (P_costed.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C_pair, hCpair_pos, hrun⟩ := prop_pair_run
  let C_single : ℝ := max C_pair ((2 : ℝ) ^ 90 * pairLambda)
  have hCsing_pos : 0 < C_single := lt_of_lt_of_le hCpair_pos (le_max_left _ _)
  refine ⟨52 * C_single, pairPolyDeg sk, pairTimeConst sk, by positivity, pairTimeConst_pos sk, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  let singleComp := compiledPairRunCosted sk hM P ε hε0 hε1
  let prot := compiledPairMainCosted sk hM P ε δ hε0 hε1 hδ0 hδ1
  refine ⟨prot, ?_, ?_, ?_, ?_⟩
  all_goals
    have hrun_spec := hrun hM P hε0 hε1
    have hJ1 : 1 ≤ prm.J := by rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
    have hL_le_M : L ≤ M := (Finset.card_le_card (Finset.erase_subset _ _)).trans
      (by simpa using Finset.card_image_le (f := P) (s := Finset.univ))
    have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have ha_pos : 0 < prm.a := prm.ha_pos
    have ha_le8 : prm.a ≤ 1 / 8 := le_trans prm.ha_le (by linarith only [min_le_right ε (1 / 2 : ℝ)])
    have ha_inv_le : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
      have h1 : min ε (1 / 2) / 8 < prm.a := prm.ha_ge
      have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith only [hε0]) (by linarith only [hε1])
      have h := inv_anti₀ (by positivity) (show ε / 16 ≤ prm.a by linarith only [h1, hmin])
      rw [inv_div] at h; linarith only [h, show (16 : ℝ) / ε = 16 * ε⁻¹ from div_eq_mul_inv 16 ε]
    have hsingle_copies : ∀ τs : singleComp.Transcript,
        (singleComp.transcriptCopies τs : ℝ) ≤
          C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) := by
      intro τs
      by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
      · have hto : singleComp.toProtocol = pairRunProto hM P ε hε0 hε1 := by
          dsimp only [singleComp, compiledPairRunCosted, pairRunProto]
          rw [dite_eq_left hsmall, dite_eq_left hsmall, toProtocol_costedMap_eq_protoMap,
            toProtocol_costedSeq_eq_protoSeq]
          congr 1; congr 1; funext l
          rw [toProtocol_costedRepeat_eq_protoRepeat, pauliDirectStepCosted_toProtocol]
        have h1 : (singleComp.transcriptCopies τs : ℝ) ≤
            C_pair * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
          costedTranscriptCopies_real_le_of_proto_eq hto hrun_spec.1 τs
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Nat.cast_nonneg _)) (paperLog_pos _).le)
      · exact ((compiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).1 τs).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)) (paperLog_pos _).le)
  · -- (1) Copy bound along EVERY transcript `τ`
    intro τ
    have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith only [hδ1]
    have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
    have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith only [hM_r, hδ0, hδ1])).trans (logb_two_le_paperLog _)
    have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      (Real.logb_le_logb_of_le one_lt_two (by positivity)
        (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith only [hM_r, hδ0])).trans (logb_two_le_paperLog _)
    have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_r]
      have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
        calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
            ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
          _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
          _ = 2 + Real.logb 2 (M : ℝ) := by
              congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
                Real.logb_self_eq_one one_lt_two]; norm_num
          _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith only [hpLog_ge1, hlogb_M_le]
      linarith only [prm.hJ_lt, hlb]
    have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith only [h1_div_δ_ge2]))
      dsimp only [Fδ]; push_cast; linarith only [hlt, hlogb_invδ_le, hpLog_ge1]
    have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    let C_s : ℕ := Nat.floor (C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)))
    have hCs_le : (C_s : ℝ) ≤ C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) :=
      Nat.floor_le (by positivity)
    have hCs_cap : ∀ τs : singleComp.Transcript, singleComp.transcriptCopies τs ≤ C_s :=
      fun τs => Nat.le_floor (hsingle_copies τs)
    have hcop_nat : prot.transcriptCopies τ ≤ b * C_s :=
      CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _
        (CostedBatchProtocol.costedRepeat_transcriptCopies_le b singleComp hCs_cap) τ
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        have h1 : b * prm.J ≤ (Fδ / prm.J) * prm.J + 3 * prm.J := by
          calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
            _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
        have := Nat.div_mul_le_self Fδ prm.J; omega
      have hr : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by exact_mod_cast hnat
      linarith only [hr, hJ_bound, hFδ_bound]
    calc (prot.transcriptCopies τ : ℝ)
        ≤ (b : ℝ) * (C_s : ℝ) := by exact_mod_cast hcop_nat
      _ ≤ (b : ℝ) * (C_single * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg b)
      _ = (C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ (C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_le (by positivity)
      _ = 52 * C_single * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · -- (2) Peak live qubits `≤ 2 * n + 2 * M` along EVERY transcript `τ`
    intro τ
    have hsingle_peak : ∀ τs : singleComp.Transcript, singleComp.transcriptPeakQubits τs ≤ 2 * n + 2 * M := by
      intro τs
      by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
      · have hc_b1 : singleComp =
            CostedBatchProtocol.costedMap (fun res : Fin L → Fin (max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))) → Qubit =>
              fun i : Fin M => if hId : P i = pauliId n then 1
                else ((max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)) : ℕ) : ℝ)⁻¹ *
                  ∑ s', if res (labelSet.pauliLabelOrder ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1)
              (M * max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)) + M) 0
              (CostedBatchProtocol.costedSeq L fun l =>
                CostedBatchProtocol.costedRepeat (max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2)))
                  (pauliDirectStepCosted (labelSet.pauliLabelOrder.symm l).1)) := by
          dsimp only [singleComp, compiledPairRunCosted]; exact dite_eq_left hsmall
        exact costedTranscriptPeakQubits_le_of_eq hc_b1 (2 * n + 2 * M) (fun τ' =>
          (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
            (CostedBatchProtocol.costedSeq_transcriptPeakQubits_le L _ (2 * n + 2 * M) (fun l =>
              CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le _ _ (fun τ1 =>
                (pauliDirectStepCosted_peakQubits _ τ1).le.trans (by omega)))) τ').trans
            (max_le le_rfl (Nat.zero_le _))) τs
      · exact (compiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.1 τs
    exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
      (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le b singleComp hsingle_peak) τ).trans
      (max_le le_rfl (Nat.zero_le _))
  · -- (3) Executed work `≤ pairTimeConst sk * X ^ pairPolyDeg sk` along EVERY transcript `τ`
    intro τ
    let X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    have hX_ge4 : 4 ≤ X := by
      have hε_gt1 : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hpl1 : 1 ≤ paperLog (1 / δ) := paperLog_ge_one _
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp only [X]; linarith only [hM_r, hε_gt1, hpl1, hn0]
    have hX_ge1 : 1 ≤ X := by linarith only [hX_ge4]
    have hM_X : (M : ℝ) ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hn0, hεp, hplp]
    have hn_X : (n : ℝ) ≤ X := by
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hM_r, hεp, hplp]
    have hεinv_X : ε⁻¹ ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hplp : 0 < paperLog (1 / δ) := paperLog_pos _
      dsimp only [X]; linarith only [hn0, hM_r, hplp]
    have hplδ_X : paperLog (1 / δ) ≤ X := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hεp : 0 < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith only [hn0, hM_r, hεp]
    have hFδ_le_4pl : (Fδ : ℝ) ≤ 4 * paperLog (1 / δ) := by
      have h1 : 1 < 1 / δ := by rw [one_lt_div hδ0]; linarith only [hδ1]
      have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1.le)
      dsimp only [Fδ]; push_cast; linarith only [hlt, logb_two_le_paperLog (1 / δ), paperLog_ge_one (1 / δ)]
    have hb_le_6X : (b : ℝ) ≤ 6 * X := by
      have hb_nat : b ≤ Fδ + 3 := by dsimp only [b, kMed]; have := Nat.div_le_self Fδ prm.J; omega
      have hb_r : (b : ℝ) ≤ (Fδ : ℝ) + 3 := by exact_mod_cast hb_nat
      linarith only [hb_r, hFδ_le_4pl, hplδ_X, hX_ge4]
    have hd₀_le_M : d₀ ≤ M := by have := pauliCommMatrix_rank_le P; dsimp only [d₀]; omega
    have hJ_le : (prm.J : ℝ) ≤ 16 * X := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_X, hX_ge1]
      have h1 : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * X :=
        (Real.logb_le_logb_of_le one_lt_two (by positivity) h2M).trans (pair_logb_two_le_self (by linarith only [hX_ge1]))
      linarith only [prm.hJ_lt, h1]
    have h2J_poly : (2 : ℝ) ^ (8 * prm.J) ≤ (4 * X) ^ 32 := by
      have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * X := by
        have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
        linarith only [h1, hM_X, hX_ge1]
      have hlt : (8 * prm.J : ℝ) ≤ 32 * Real.logb 2 (4 * X) := by
        have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        linarith only [prm.hJ_lt, h1]
      calc (2 : ℝ) ^ (8 * prm.J)
          = (2 : ℝ) ^ ((8 * prm.J : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (32 * Real.logb 2 (4 * X)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hlt)
        _ = ((2 : ℝ) ^ (Real.logb 2 (4 * X))) ^ (32 : ℕ) := by
            rw [show (32 : ℝ) * Real.logb 2 (4 * X) = Real.logb 2 (4 * X) * ((32 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ = (4 * X) ^ 32 := by rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
    · let K_dir := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
      have hc_b1 : singleComp =
          CostedBatchProtocol.costedMap (fun res : Fin L → Fin K_dir → Qubit =>
            fun i : Fin M => if hId : P i = pauliId n then 1
              else (K_dir : ℝ)⁻¹ * ∑ s', if res (labelSet.pauliLabelOrder ⟨P i, Finset.mem_erase.mpr ⟨hId, Finset.mem_image_of_mem P (Finset.mem_univ i)⟩⟩) s' = 0 then (1 : ℝ) else -1)
            (M * K_dir + M) 0
            (CostedBatchProtocol.costedSeq L fun l =>
              CostedBatchProtocol.costedRepeat K_dir (pauliDirectStepCosted (labelSet.pauliLabelOrder.symm l).1)) := by
        dsimp only [singleComp, compiledPairRunCosted]; exact dite_eq_left hsmall
      have hsingle_w : ∀ τs : singleComp.Transcript,
          singleComp.transcriptWork τs ≤ L * (K_dir * (9 * n)) + (M * K_dir + M) := fun τs =>
        costedTranscriptWork_le_of_eq hc_b1 _ (fun τ' =>
          CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _ (fun τseq =>
            (CostedBatchProtocol.costedSeq_transcriptWork_le L _ (fun _ => K_dir * (9 * n)) (fun l =>
              CostedBatchProtocol.costedRepeat_transcriptWork_le K_dir _ (fun τ1 =>
                (pauliDirectStepCosted_work _ τ1).le)) τseq).trans_eq (by simp)) τ') τs
      have htot_nat : prot.transcriptWork τ ≤ b * (L * (K_dir * (9 * n)) + (M * K_dir + M)) + M * b * b :=
        CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
          (CostedBatchProtocol.costedRepeat_transcriptWork_le b singleComp hsingle_w) τ
      have hL_X : (L : ℝ) ≤ X := le_trans (by exact_mod_cast hL_le_M) hM_X
      have ha_inv_X : prm.a⁻¹ ≤ 16 * X := ha_inv_le.trans (by linarith only [hεinv_X])
      exact (Nat.cast_le.mpr htot_nat).trans
        (pair_branch1_work sk hX_ge4 hJ1 ha_pos ha_le8 ha_inv_X hJ_le hb_le_6X hL_X hM_X hn_X)
    · have hsingle_w := (compiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.2.1
      have htot_nat := CostedBatchProtocol.costedMap_transcriptWork_le _ (M * b * b) 0 _
        (CostedBatchProtocol.costedRepeat_transcriptWork_le b singleComp hsingle_w) τ
      exact (Nat.cast_le.mpr htot_nat).trans
        (pair_branch2_work sk prm (show 2 ≤ M₀ by dsimp only [M₀]; omega) hL_le_M hM₀_le_M hd₀_le_M
          hX_ge4 hM_X hn_X hεinv_X hb_le_6X ha_le8 ha_inv_le hJ_le h2J_poly)
  · -- (4) Discharged Born-rule simultaneous accuracy `≥ 1 - δ` for EVERY `ρ`
    intro ρ
    let truth : Fin M → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    have hsingle_tv : ProtoOutTVLe id singleComp.toProtocol (pairRunProto hM P ε hε0 hε1)
        (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) := by
      by_cases hsmall : (M₀ : ℝ) ≤ prm.a⁻¹ ^ 2
      · have hto : singleComp.toProtocol = pairRunProto hM P ε hε0 hε1 := by
          dsimp only [singleComp, compiledPairRunCosted, pairRunProto]
          rw [dite_eq_left hsmall, dite_eq_left hsmall, toProtocol_costedMap_eq_protoMap,
            toProtocol_costedSeq_eq_protoSeq]
          congr 1; congr 1; funext l
          rw [toProtocol_costedRepeat_eq_protoRepeat, pauliDirectStepCosted_toProtocol]
        rw [hto]; exact (ProtoOutTVLe.refl _ _).mono (by positivity)
      · exact (compiledPairRunCosted_branch2_spec sk hM P hε0 hε1 hsmall).2.2.2 ρ
    have hsingle_out : probEvent (singleComp.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) := by
      have htv_ev := hsingle_tv.probEvent_le (fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|)
      have hideal := hrun_spec.2 ρ
      dsimp only [id_eq] at htv_ev
      linarith only [htv_ev, hideal]
    have hamp := (pauli_median_amplification hJ1 hδ0 hδ1
      (singleComp.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ) truth hsingle_out).2.2
    have hbad_lt : probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) < δ := by
      have hprot_to : prot.toProtocol =
          protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
            (protoRepeat b singleComp.toProtocol) := by
        dsimp only [prot, compiledPairMainCosted]
        rw [toProtocol_costedMap_eq_protoMap, toProtocol_costedRepeat_eq_protoRepeat]
      rw [hprot_to,
        protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|),
        protoRepeat_probEvent_out b singleComp.toProtocol (AdaptiveBatchProtocol.iidSupply ρ)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - truth i|)]
      exact hamp
    have hcompl := probEvent_compl (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε)
    have hnot_eq : probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε) =
        probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    rw [hnot_eq] at hcompl
    linarith only [hcompl, hbad_lt]

end PropPairNoCapCompiled

end WUP.PauliTomography
