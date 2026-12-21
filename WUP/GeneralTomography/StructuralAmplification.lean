import WUP.Foundations.VerifiedClassicalControllers

/-!
# Sequential amplification of a finite peeling procedure

Repetitions consume independent supplies and reuse the quantum workspace.
For the postprocessor we generate the dyadic midpoint coefficients by
shift-and-add, then reconstruct and insertion-sort signed fixed-point words.
-/

namespace WUP.GeneralTomography
open WUP.Foundations CostedBatchProtocol

/-- Fixed-width multiplication by a three-bit factor, retaining the low wires. -/
def smallFactor (w a : ℕ) (x : BitWord w) : BitComp (BitWord w) :=
  (shiftAddMulAux w 3 (natToWord 3 a) x).map (wordLow w 3)

lemma smallFactor_val (w a x : ℕ) (ha : a < 8) :
    (smallFactor w a (natToWord w x)).val = natToWord w (a * x) := by
  apply wordToNat_inj
  let z := (shiftAddMulAux w 3 (natToWord 3 a) (natToWord w x)).val
  have h := congrArg (fun n => n % 2 ^ w) (wordToNat_split w 3 z)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wordToNat_lt _)] at h
  change wordToNat (wordLow w 3 z) = _
  rw [← h]
  dsimp only [z]
  rw [shiftAddMulAux_spec, wordToNat_natToWord_of_lt (show a < 2 ^ 3 from ha),
    wordToNat_natToWord, wordToNat_natToWord, Nat.mul_mod_mod]

/-- Multiply a word by a small constant repeatedly. -/
def iterFactor (w a : ℕ) (x : BitWord w) : ℕ → BitComp (BitWord w)
  | 0 => BitComp.pure x
  | j + 1 => (iterFactor w a x j).bind (smallFactor w a)

lemma iterFactor_val (w a x j : ℕ) (ha : a < 8) :
    (iterFactor w a (natToWord w x) j).val = natToWord w (a ^ j * x) := by
  induction j with
  | zero => simp [iterFactor, BitComp.pure]
  | succ j ih =>
    rw [iterFactor, BitComp.bind_val, ih, smallFactor_val _ _ _ ha, pow_succ', mul_assoc]

lemma iterFactor_steps (w a j : ℕ) (x : BitWord w) :
    (iterFactor w a x j).steps ≤ j * (3 * (6 * w + 8)) := by
  induction j with
  | zero => simp [iterFactor, BitComp.pure]
  | succ j ih =>
    rw [iterFactor, BitComp.bind_steps, Nat.succ_mul]
    exact Nat.add_le_add ih (shiftAddMulAux_steps_le w 3 _ _)

def peelingCoefficient (J : ℕ) (t : Fin J) : BitComp (BitWord (2 * J)) :=
  (iterFactor (2 * J) 4 (natToWord _ 1) (J - 1 - t.val)).bind fun x =>
    iterFactor (2 * J) 3 x t.val

lemma peelingCoefficient_val (J : ℕ) (t : Fin J) :
    (peelingCoefficient J t).val = natToWord (2 * J) (peelingStepNat J t) := by
  rw [peelingCoefficient, BitComp.bind_val, iterFactor_val _ _ _ _ (by decide), mul_one,
    iterFactor_val _ _ _ _ (by decide)]
  rfl

lemma peelingCoefficient_steps (J : ℕ) (t : Fin J) :
    (peelingCoefficient J t).steps ≤ J * (3 * (6 * (2 * J) + 8)) := by
  rw [peelingCoefficient, BitComp.bind_steps]
  refine (Nat.add_le_add (iterFactor_steps _ _ _ _) (iterFactor_steps _ _ _ _)).trans ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def structuralMedian (M J k : ℕ) (runs : Fin (2*k+1) → Fin J → Fin M → Bool) :
    BitComp (Fin M → BitWord (2 * J + J + 1)) :=
  (BitComp.mapFin J (peelingCoefficient J)).bind fun coeff =>
    (BitComp.mapFin (2*k+1) fun r => bitMidpointGrid M J (2*J) (runs r) coeff).bind fun mids =>
      ctrlCoordMedian M k (2*J+J+1) mids

def structuralMedianCost (M J k : ℕ) : ℕ :=
  J * (J * (3 * (6 * (2 * J) + 8))) + 64 * M * (2*k+1)^2 * (J+1)^2

lemma structuralMedian_run (M J k : ℕ) (runs : Fin (2*k+1) → Fin J → Fin M → Bool) :
    (structuralMedian M J k runs).val = (ctrlPeelingMedian M J k runs).val ∧
    (structuralMedian M J k runs).steps ≤ structuralMedianCost M J k := by
  have h : (BitComp.mapFin J (peelingCoefficient J)).val =
      fun t => natToWord (2 * J) (peelingStepNat J t) := by
    funext t
    rw [BitComp.mapFin_val, peelingCoefficient_val]
  unfold structuralMedian structuralMedianCost
  rw [BitComp.bind_val, BitComp.bind_steps, h]
  exact ⟨rfl, Nat.add_le_add (BitComp.mapFin_steps_le J _ _ (peelingCoefficient_steps J))
    (ctrlPeelingMedian_steps_le M J k runs)⟩


noncomputable section

/-- Output decoding only labels the final signed dyadic bit strings. -/
def structuralMedianOut (M J k : ℕ) (runs : Fin (2*k+1) → Fin J → PeelingSigns M) (i : Fin M) : ℝ :=
  (intWordToInt ((structuralMedian M J k runs).val i) : ℝ) / (2 : ℝ) ^ (2 * J)

def structuralAmpIndex (M : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (4 * Real.logb 2 (1 / δ) / paperLog (M : ℝ))

def structuralAmpPost (M : ℕ) (J : ℝ) (δ : ℝ) : ℝ :=
  J * (J * (3 * (6 * (2 * J) + 8))) + 64 * M * (11 * paperLog ((M : ℝ) / δ))^2 * (J+1)^2

/-- One fixed repeated protocol, with an explicit bit program for every possible outcome. -/
def StructuralAmpResult {n M J B : ℕ} (P : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε δ C G W Q : ℝ) : Prop :=
  let k := structuralAmpIndex M δ
  let A := costedMedianAmp k P (structuralMedianCost M J k)
  A = costedMap (structuralMedianOut M J k) (structuralMedianCost M J k) 0 (costedRepeat (2*k+1) P) ∧
  (∀ runs, (structuralMedian M J k runs).steps ≤ structuralMedianCost M J k) ∧
  (∀ τ : A.Transcript, (transcriptCopies τ : ℝ) ≤ C) ∧
  (∀ τ : A.Transcript, (transcriptGates τ : ℝ) ≤ G) ∧
  (∀ τ : A.Transcript, (transcriptWork τ : ℝ) ≤ W) ∧
  (∀ τ : A.Transcript, (transcriptPeakQubits τ : ℝ) ≤ Q) ∧
  (∀ τ : A.Transcript, transcriptOracleCalls τ = 0) ∧
  ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent (A.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
    (fun τ => ∀ i : Fin M, |transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)

theorem structural_amplify {n M J B : ℕ} {ε ε' δ : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hεle : ε' ≤ ε)
    (P : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) {C G W Q : ℝ}
    (hc : ∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ C)
    (hg : ∀ τ : P.Transcript, (transcriptGates τ : ℝ) ≤ G)
    (hw : ∀ τ : P.Transcript, (transcriptWork τ : ℝ) ≤ W)
    (hq : ∀ τ : P.Transcript, (transcriptPeakQubits τ : ℝ) ≤ Q)
    (ho : ∀ τ : P.Transcript, transcriptOracleCalls τ = 0)
    (hf : ∀ ρ : MState (QubitVec n), probEvent (P.protocolLaw ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ)^2)) :
    StructuralAmpResult P O ε δ (11 * paperLog ((M : ℝ) / δ) / paperLog M * C)
      (11 * paperLog ((M : ℝ) / δ) * G)
      (11 * paperLog ((M : ℝ) / δ) * W + structuralAmpPost M J δ) Q := by
  let k := structuralAmpIndex M δ
  let post := structuralMedianCost M J k
  obtain ⟨t⟩ := costed_transcript_nonempty P
  have hC := (Nat.cast_nonneg _).trans (hc t)
  have hG := (Nat.cast_nonneg _).trans (hg t)
  have hW := (Nat.cast_nonneg _).trans (hw t)
  have hp : 0 ≤ paperLog ((M : ℝ) / δ) := zero_le_one.trans (paperLog_ge_one _)
  have hr : ((2*k+1 : ℕ) : ℝ) ≤ 11 * paperLog ((M : ℝ) / δ) / paperLog M := by
    have hzero : probEvent (ProbDistribution.constant (0 : Fin 1))
        (fun _ => ∃ i : Fin M, (1 : ℝ) < |(0 : ℝ) - 0|) = 0 := by
      unfold probEvent
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨_, hi⟩
      norm_num at hi
    exact (median_amp_runs_of_inv_sq (ε := 1) hM hδ0 hδ1 (ProbDistribution.constant (0 : Fin 1))
      (fun _ _ => 0) (fun _ => 0) (by rw [hzero]; positivity)).2
  have hr' := hr.trans (div_le_self (by positivity) (paperLog_ge_one _))
  refine ⟨?_, fun runs => (structuralMedian_run _ _ _ runs).2, ?_, ?_, ?_,
    costedMedianAmp_peakQubits_real_le k P post hq, ?_, ?_⟩
  · have heq : structuralMedianOut M J k = fun runs i => realMedian (fun r => peelingMidAt J (runs r) i) := by
      funext runs i
      rw [structuralMedianOut, (structuralMedian_run _ _ _ runs).1, ctrlPeelingMedian_eq_realMedian]
    rw [heq]
    rfl
  · exact fun τ => (costedMedianAmp_copies_real_le k P post hc τ).trans (mul_le_mul_of_nonneg_right hr hC)
  · exact fun τ => (costedMedianAmp_gates_real_le k P post hg τ).trans (mul_le_mul_of_nonneg_right hr' hG)
  · intro τ
    refine (costedMedianAmp_work_real_le k P post hw τ).trans
      (add_le_add (mul_le_mul_of_nonneg_right hr' hW) ?_)
    unfold post structuralMedianCost structuralAmpPost
    push_cast at hr' ⊢
    gcongr
  · intro τ
    have hor := costedMedianAmp_oracles_le k P post (C := 0) (fun t => (ho t).le) τ
    rw [Nat.mul_zero] at hor
    exact Nat.eq_zero_of_le_zero hor
  · intro ρ
    apply probEvent_compl_of_fail_le
    rw [costedMedianAmp_probEvent_transcriptLaw k P post ρ
      (fun v => ∃ i : Fin M, ε < |v i - ρ.exp_val (O i)|)]
    exact (probEvent_mono _ fun runs ⟨i, hi⟩ => ⟨i, lt_of_le_of_lt hεle hi⟩).trans
      (median_amp_runs_of_inv_sq hM hδ0 hδ1 (P.protocolLaw ρ) (peelingMidAt J)
        (fun i => ρ.exp_val (O i)) (hf ρ)).1

theorem StructuralAmpResult.mono {n M J B : ℕ}
    {P : CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} {ε δ C G W Q C' G' W' Q' : ℝ}
    (h : StructuralAmpResult P O ε δ C G W Q)
    (hc : C ≤ C') (hg : G ≤ G') (hw : W ≤ W') (hq : Q ≤ Q') :
    StructuralAmpResult P O ε δ C' G' W' Q' := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  exact ⟨h₁,h₂,fun τ => (h₃ τ).trans hc, fun τ => (h₄ τ).trans hg,
    fun τ => (h₅ τ).trans hw, fun τ => (h₆ τ).trans hq,h₇,h₈⟩

theorem structuralAmpPost_le {M : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    structuralAmpPost M (peelingLevels (min ε (1 / 2))) δ ≤
      structuralAmpPost M (8 * paperLog ((M : ℝ) / ε)) δ := by
  have he : 0 < min ε (1 / 2) := lt_min hε0 (by norm_num)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 2 ≤ (M : ℝ) / min ε (1 / 2) := by
    rw [le_div_iff₀ he]
    linarith [min_le_right ε (1 / 2)]
  have hJ := peelingLevels_le_four_paperLog hM he ((min_le_left _ _).trans hε1) h2
  have hl : paperLog ((M : ℝ) / min ε (1 / 2)) ≤ 2 * paperLog ((M : ℝ) / ε) := by
    have hh : (M : ℝ) / min ε (1 / 2) ≤ 2 * ((M : ℝ) / ε) := by
      rw [← mul_div_assoc, div_le_div_iff₀ he hε0]
      have ht : ε ≤ 2 * min ε (1 / 2) := by
        rcases min_choice ε (1 / 2) with e|e <;> rw [e] <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) hh
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two] at h
    have h1 := paperLog_ge_one ((M : ℝ) / ε)
    unfold paperLog at h1 ⊢
    exact max_le (by linarith) (by linarith [le_max_right (1 : ℝ) (Real.logb 2 ((M : ℝ) / ε))])
  have hj : (peelingLevels (min ε (1 / 2)) : ℝ) ≤ 8 * paperLog ((M : ℝ) / ε) := by linarith
  have hp := zero_le_one.trans (paperLog_ge_one ((M : ℝ) / ε))
  unfold structuralAmpPost
  gcongr

end
end WUP.GeneralTomography
