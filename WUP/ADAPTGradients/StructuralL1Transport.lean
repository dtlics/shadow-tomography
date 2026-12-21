import WUP.ADAPTGradients.StructuralL1Controller

/-! Joint statistical transport and query bounds for the finite two-stage gradient procedure. -/
namespace WUP.ADAPTGradients
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
namespace L1
lemma recycled_stage1_oracles_le {M : ℕ} (hM : 2 ≤ M)
    {A β L δ : ℝ} (hA_gt : 1 < A) (hA_eq : A = 2 * β * L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let m_bits := Nat.clog 2 (Nat.ceil (8192 * A))
    let k_med := Nat.clog 2 (Nat.ceil (4 / δ))
    (((2 * k_med + 1) * (2 + 6 * (2 ^ m_bits - 1)) : ℕ) : ℝ) ≤
      2200000 * β * L * paperLog ((M : ℝ) / δ) := by
  intro m_bits k_med
  have hA_pos : 0 < A := lt_trans zero_lt_one hA_gt
  have hmed_bd : ((2 * k_med + 1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) := by
    have h1 := two_mul_clog_ceil_four_div_le hδ0 hδ1
    have h2 : paperLog (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
      paperLog_mono (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ M by omega)) hδ0.le)
    linarith
  have h2m_le : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 16386 * A := by
    have hle : 2 ^ m_bits ≤ 2 * Nat.ceil (8192 * A) := by
      have hgt : 1 < Nat.ceil (8192 * A) := by
        have : (1 : ℝ) < 8192 * A := by linarith
        exact_mod_cast this.trans_le (Nat.le_ceil _)
      have hc_pos : 1 ≤ m_bits := Nat.clog_pos (by norm_num) hgt
      have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hgt
      rw [Nat.pred_eq_sub_one] at hlt
      have heq : 2 ^ m_bits = 2 * 2 ^ (m_bits - 1) := by rw [← pow_succ']; congr 1; omega
      dsimp only [m_bits] at heq hc_pos ⊢; omega
    have hleR : ((2 ^ m_bits : ℕ) : ℝ) ≤ 2 * (Nat.ceil (8192 * A) : ℝ) := by exact_mod_cast hle
    have hcl : (Nat.ceil (8192 * A) : ℝ) ≤ 8192 * A + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hsub : ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ ((2 ^ m_bits : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    linarith
  have hinner : (2 : ℝ) + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) ≤ 98318 * A := by linarith
  have hprod := mul_le_mul hmed_bd hinner (by positivity) (by have := (paperLog_pos ((M : ℝ) / δ)).le; positivity)
  have hlog0 : 0 ≤ paperLog ((M : ℝ) / δ) := (paperLog_pos _).le
  rw [Nat.cast_mul]
  have hr : ((2 + 6 * (2 ^ m_bits - 1) : ℕ) : ℝ) = 2 + 6 * ((2 ^ m_bits - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hr]
  rw [hA_eq] at hprod
  have hβL0 : 0 ≤ β * L := by rw [hA_eq] at hA_pos; linarith
  nlinarith only [hprod, hlog0, hβL0]

/-- Probability transport from `P.idealLaw` to `P.runLaw` via `P.tvDist_runLaw_idealLaw_le`. -/
lemma recycled_runLaw_probEvent_ge {sk : WUP.GeneralTomography.FiniteSynthSpec} {n a_H : ℕ} {Out ι : Type}
    [Fintype ι] [DecidableEq ι]
    (P : StructuralTwoStageProtocol sk n a_H Out)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (E : P.Transcript → Prop) [DecidablePred E]
    {δ : ℝ} (hδ0 : 0 < δ)
    (hideal : 1 - (δ / 2) ≤ probEvent (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) E)
    (htv : (if P.runStage1 then (((2 * P.k_med + 1) * P.m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(P.p_qft : ℝ)) else 0) ≤ δ / 8) :
    1 - δ ≤ probEvent (P.runLaw U hU U_H hU_H p_suf V_suf hV_suf) E := by
  let p := P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf
  let q := P.runLaw U hU U_H hU_H p_suf V_suf hV_suf
  have hsub : probEvent p E - probEvent q E ≤ tvDist q p := by
    have hdiff : 2 * (probEvent p E - probEvent q E) =
        ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) := by
      have hp1 : ∑ x : P.Transcript, (p x : ℝ) = 1 := p.2
      have hq1 : ∑ x : P.Transcript, (q x : ℝ) = 1 := q.2
      have hsum_all : ∑ x : P.Transcript, ((p x : ℝ) - (q x : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hp1, hq1, sub_self]
      have hsplit : ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) =
          2 * (∑ x : P.Transcript, if E x then (p x : ℝ) - (q x : ℝ) else 0) -
          ∑ x : P.Transcript, ((p x : ℝ) - (q x : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hsplit, hsum_all, sub_zero]
      congr 1
      rw [probEvent_eq_expect, probEvent_eq_expect, probExpect, probExpect, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    have hle : ∑ x : P.Transcript, (if E x then (p x : ℝ) - (q x : ℝ) else (q x : ℝ) - (p x : ℝ)) ≤
        ∑ x : P.Transcript, |(q x : ℝ) - (p x : ℝ)| := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · rw [abs_sub_comm]; exact le_abs_self _
      · exact le_abs_self _
    unfold tvDist; linarith
  have htv' := (P.tvDist_runLaw_idealLaw_le U hU U_H hU_H p_suf V_suf hV_suf).trans htv
  linarith

/-- Union bound on `P.idealLaw` (`runStage1 = true`): if Stage 1 fails with probability `≤ δ / 4`
    and Stage 2 fails with probability `≤ δ / 4` on every good Stage 1 record, then `idealLaw`
    succeeds with probability `≥ 1 - δ / 2`. -/
lemma recycled_idealLaw_probEvent_ge {sk : WUP.GeneralTomography.FiniteSynthSpec} {n a_H : ℕ} {Out ι : Type}
    [Fintype ι] [DecidableEq ι]
    (P : StructuralTwoStageProtocol sk n a_H Out) (hrun : P.runStage1 = true)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (Good : P.CalRuns → Prop) [DecidablePred Good]
    (E : P.Transcript → Prop) [DecidablePred E] {δ : ℝ}
    (hcal_fail : probEvent (qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n)))
      (fun runs => ¬ Good runs) ≤ δ / 4)
    (hstage2_succ : ∀ runs : P.CalRuns, Good runs →
      1 - δ / 4 ≤ probEvent ((P.stage2CostedOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n)))))
        (fun t => E ⟨runs, t⟩)) :
    1 - δ / 2 ≤ probEvent (P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf) E := by
  let p1 := qpeCalDist U_H hU_H P.m_bits P.k_med (unitaryMulKet U hU (zeroQubitKet n))
  let K : (runs : P.CalRuns) → ProbDistribution (P.stage2CostedOf runs).Transcript := fun runs =>
    (P.stage2CostedOf runs).transcriptLaw
      (AdaptiveBatchProtocol.iidSupply
        (ampSuffixState U_H hU_H p_suf V_suf hV_suf (P.rOf runs) (unitaryMulKet U hU (zeroQubitKet n))))
  have hid_eq : P.idealLaw U hU U_H hU_H p_suf V_suf hV_suf = probBindSigma p1 K := by
    unfold StructuralTwoStageProtocol.idealLaw; rw [hrun]; rfl
  rw [hid_eq]
  have hfail : probEvent (probBindSigma p1 K) (fun τ => ¬ E τ) ≤ δ / 2 := by
    rw [probEvent_eq_expect, probExpect, Fintype.sum_sigma]
    have hsplit : ∀ runs : P.CalRuns,
        ∑ t : (P.stage2CostedOf runs).Transcript,
          ((probBindSigma p1 K ⟨runs, t⟩ : ℝ)) * (if ¬ E ⟨runs, t⟩ then (1 : ℝ) else 0) =
        (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) := fun runs => by
      rw [probEvent_eq_expect, probExpect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      change ((p1 runs : ℝ) * (K runs t : ℝ)) * _ = _
      ring
    simp_rw [hsplit]
    have hbd : ∀ runs : P.CalRuns,
        (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤
        (p1 runs : ℝ) * (if ¬ Good runs then (1 : ℝ) else 0) + (p1 runs : ℝ) * (δ / 4) := fun runs => by
      by_cases hg : Good runs
      · rw [ite_eq_right_iff.mpr (fun hng => absurd hg hng), mul_zero, zero_add]
        have hf : probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤ δ / 4 := by
          have hcomp := probEvent_compl (K runs) (fun t => E ⟨runs, t⟩)
          linarith [hstage2_succ runs hg]
        exact mul_le_mul_of_nonneg_left hf (prob_nonneg p1 runs)
      · rw [ite_eq_left_iff.mpr (fun hng => absurd hg hng), mul_one]
        have h1 : probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩) ≤ 1 := probEvent_le_one _ _
        have h2 : 0 ≤ (p1 runs : ℝ) * (δ / 4) := by
          have h0 : 0 ≤ δ / 4 := le_trans (probEvent_nonneg _ _) hcal_fail
          exact mul_nonneg (prob_nonneg p1 runs) h0
        have h3 := mul_le_mul_of_nonneg_left h1 (prob_nonneg p1 runs)
        linarith
    have hp1_sum : ∑ runs : P.CalRuns, (p1 runs : ℝ) = 1 := p1.2
    calc ∑ runs : P.CalRuns, (p1 runs : ℝ) * probEvent (K runs) (fun t => ¬ E ⟨runs, t⟩)
        ≤ ∑ runs : P.CalRuns, ((p1 runs : ℝ) * (if ¬ Good runs then (1 : ℝ) else 0) + (p1 runs : ℝ) * (δ / 4)) :=
          Finset.sum_le_sum fun runs _ => hbd runs
      _ = probEvent p1 (fun runs => ¬ Good runs) + (∑ runs : P.CalRuns, (p1 runs : ℝ)) * (δ / 4) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, probEvent_eq_expect, probExpect]
      _ = probEvent p1 (fun runs => ¬ Good runs) + δ / 4 := by rw [hp1_sum, one_mul]
      _ ≤ δ / 4 + δ / 4 := by linarith
      _ = δ / 2 := by ring
  have hcomp := probEvent_compl (probBindSigma p1 K) E
  linarith

lemma probEvent_eq_one_of_forall {α : Type} [Fintype α]
    (p : ProbDistribution α) {E : α → Prop} [DecidablePred E]
    (hE : ∀ x, E x) : probEvent p E = 1 := by
  rw [probEvent_eq_expect, probExpect]
  have h1 : ∀ x : α, (p x : ℝ) * (if E x then (1 : ℝ) else 0) = (p x : ℝ) := fun x => by
    rw [ite_eq_left_iff.mpr (fun hx => absurd (hE x) hx), mul_one]
  simp_rw [h1]; exact p.2

lemma costedMap_transcriptCopies_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptCopies x =
      P.transcriptCopies (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptCopies P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.add_zero _)

lemma costedMap_transcriptWork_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptWork x =
      P.transcriptWork (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 + ops := by
  have h := CostedBatchProtocol.costedBind_transcriptWork P (fun a => CostedBatchProtocol.halt (f a) ops 0) x
  exact h.trans (by change P.transcriptWork _ + (0 + 0 + ops) = _; simp)

lemma costedMap_transcriptOracleCalls_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptOracleCalls x =
      P.transcriptOracleCalls (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptOracleCalls P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.add_zero _)

lemma costedMap_transcriptOut_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptOut x =
      f (P.transcriptOut (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1) :=
  CostedBatchProtocol.costedBind_transcriptOut P (fun a => CostedBatchProtocol.halt (f a) ops 0) x

lemma costedMap_transcriptPeakQubits_eq {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript) :
    (CostedBatchProtocol.costedMap f ops 0 P).transcriptPeakQubits x =
      P.transcriptPeakQubits (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 :=
  (CostedBatchProtocol.costedBind_transcriptPeakQubits P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).trans
    (Nat.max_zero _)

lemma costedMap_transcriptLaw_apply {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ)
    (S : AdaptiveBatchProtocol.BatchSupply d B) :
    ∀ (P : CostedBatchProtocol d α B) (x : (CostedBatchProtocol.costedMap f ops 0 P).Transcript),
      ((CostedBatchProtocol.costedMap f ops 0 P).transcriptLaw S x : ℝ) =
        (P.transcriptLaw S (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) x).1 : ℝ)
  | .halt _ _ _, ⟨⟩ => rfl
  | .step _ _ _ _ _ _ _ _ _ next, ⟨y, t⟩ => by
      change (_ : ℝ) * ((CostedBatchProtocol.costedMap f ops 0 (next y)).transcriptLaw S t : ℝ) =
        (_ : ℝ) * _
      rw [costedMap_transcriptLaw_apply f ops S (next y) t]

lemma costedMap_transcriptLaw_probEvent {d : Type} [Fintype d] [DecidableEq d]
    {α β : Type} {B : ℕ} (f : α → β) (ops : ℕ) (P : CostedBatchProtocol d α B)
    (S : AdaptiveBatchProtocol.BatchSupply d B) (E : P.Transcript → Prop) [DecidablePred E] :
    probEvent ((CostedBatchProtocol.costedMap f ops 0 P).transcriptLaw S)
      (fun t => E (CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0) t).1) =
    probEvent (P.transcriptLaw S) E := by
  let e := CostedBatchProtocol.costedBindTranscriptEquiv P (fun a => CostedBatchProtocol.halt (f a) ops 0)
  rw [probEvent_eq_expect, probEvent_eq_expect]
  unfold probExpect
  refine (Fintype.sum_equiv e _ (fun p => (P.transcriptLaw S p.1 : ℝ) * (if E p.1 then 1 else 0)) (fun x => ?_)).trans ?_
  · dsimp only; rw [costedMap_transcriptLaw_apply f ops S P x]
  · refine Fintype.sum_equiv
      { toFun := fun p => p.1
        invFun := fun t₀ => ⟨t₀, PUnit.unit⟩
        left_inv := fun ⟨_, ⟨⟩⟩ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl

lemma ramFoldedMedian_div_le_half (m_bits k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin (2 ^ m_bits)) :
    (wordToNat (ramFoldedMedian m_bits k_med runs).val : ℝ) / (2 : ℝ) ^ m_bits ≤ 1 / 2 := by
  have hmed_eq := (ramFoldedMedian_val m_bits k_med runs).2
  have h1 : ∀ i, circTurnDist (runs i) ≤ 1 / 2 := fun i => by
    unfold circTurnDist
    rcases le_total ((runs i).val / ((2 ^ m_bits : ℕ) : ℝ)) (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  rw [show (wordToNat (ramFoldedMedian m_bits k_med runs).val : ℝ) / (2 : ℝ) ^ m_bits =
      realMedian (fun i => circTurnDist (runs i)) from hmed_eq]
  unfold realMedian
  set L := (List.ofFn (fun i => circTurnDist (runs i))).mergeSort (· ≤ ·)
  have hlen : k_med < L.length := by
    have : L.length = 2 * k_med + 1 := by rw [List.length_mergeSort, List.length_ofFn]
    omega
  rw [List.getD_eq_getElem L 0 hlen]
  rcases List.mem_ofFn.mp ((List.mergeSort_perm _ _).subset (List.getElem_mem hlen)) with ⟨i, hi⟩
  rw [← hi]; exact h1 i

end L1
end
end WUP.ADAPTGradients
