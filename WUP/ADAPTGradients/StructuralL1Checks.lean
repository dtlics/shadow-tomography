import WUP.ADAPTGradients.StructuralL1

/-! Exact early exit, maximal active amplification, and a nonidentity suffix. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

open scoped Classical
private lemma d5RatWord_spec {p q : ℕ} (hp0 : 0 < p) (hp : p < 2 ^ 8) (hq0 : 0 < q) (hq : q < 2 ^ 9) :
    0 < intWordToInt (d5RatWord p q).num ∧
    0 < wordToNat (d5RatWord p q).den ∧
    ratWordToReal (d5RatWord p q) = (p : ℝ) / (q : ℝ) := by
  have hpn : wordToNat (natToWord 9 p) = p := wordToNat_natToWord_of_lt (by omega)
  have hpi : intWordToInt (natToWord 9 p) = (p : ℤ) :=
    (intWordToInt_eq_nat_of_lt_half (w := 8) _ (by rw [hpn]; exact hp)).trans (by rw [hpn])
  have hqd : wordToNat (natToWord 9 q) = q := wordToNat_natToWord_of_lt hq
  refine ⟨by change 0 < intWordToInt (natToWord 9 p); rw [hpi]; omega,
    by change 0 < wordToNat (natToWord 9 q); rw [hqd]; omega, ?_⟩
  unfold ratWordToReal d5RatWord; simp only [hpi, hqd]; push_cast; rfl

def d5Loose : GradApproxOracleInput 2 1 8 := { d5ApproxInput with eps_w := d5RatWord 16 1 }

lemma d5Loose_valid : d5Loose.Valid := by
  have h := d5RatWord_spec (p := 16) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact { d5ApproxInput_valid with eps_num_pos := h.1, eps_den_pos := h.2.1 }

theorem d5_early_exit (fresh : Bool) :
    let q := procedure 0 d5Loose d5Loose_valid (by decide) fresh true d5Directions 0
    (ramCheckEarlyA (l1Finite d5Loose)).val = true ∧
    q.runStage1 = false ∧
    ∀ t : q.Transcript, q.actualOracleCalls t = 0 ∧ q.peakLiveQubits t = 0 ∧
      q.batchSize t = 0 ∧ q.output t 0 = 0 := by
  have he : d5Loose.eps = 16 := by
    change ratWordToReal (d5RatWord 16 1) = 16
    rw [(d5RatWord_spec (p := 16) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2]
    norm_num
  have ht : d5Loose.tau = 8 := by
    unfold GradApproxOracleInput.tau
    rw [he, show d5Loose.beta = 1 from d5_time, show d5Loose.T = 1 from d5_time]
    norm_num
  have hhi := (approx_upperLam_bounds d5Loose d5Loose_valid).2.1
  have ha : d5Loose.A ≤ 1 := by
    change d5Loose.upperLam / d5Loose.tau ≤ 1
    change d5Loose.upperLam ≤ Real.sqrt 2 + d5Loose.tau / 256 at hhi
    rw [ht] at *
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hf := (l1Finite_fields d5Loose d5Loose_valid).2.2.2.2.2.2.2.1
  have heq : procedure 0 d5Loose d5Loose_valid (by decide) fresh true d5Directions 0 =
      early 0 1 d5Loose true := by
    unfold procedure
    split
    · exact False.elim ((not_lt.mpr ha) ‹1 < d5Loose.A›)
    · rfl
  rw [heq]
  intro q
  refine ⟨by rw [ramCheckEarlyA_val _ (l1Finite_valid _ d5Loose_valid), hf, decide_eq_true ha], ?_⟩
  dsimp only [q, early]
  refine ⟨rfl, fun t => ⟨StructuralTwoStageProtocol.constZero_actualOracleCalls _ _ _ _ _ _ t,
    StructuralTwoStageProtocol.constZero_peakLiveQubits _ _ _ _ _ _ t, rfl, ?_⟩⟩
  rw [StructuralTwoStageProtocol.constZero_output]

lemma d5_active_range :
    56 / 5 ≤ d5ApproxInput.A ∧ d5ApproxInput.A ≤ 12 := by
  have he : d5ApproxInput.eps = 1 / 4 := by
    change ratWordToReal (d5RatWord 1 4) = 1 / 4
    rw [(d5RatWord_spec (p := 1) (q := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2]
    norm_num
  have ht : d5ApproxInput.tau = 1 / 8 := by
    unfold GradApproxOracleInput.tau
    rw [he, show d5ApproxInput.beta = 1 from d5_time, d5_time]
    norm_num
  obtain ⟨hlo,hhi,_⟩ := approx_upperLam_bounds d5ApproxInput d5ApproxInput_valid
  change Real.sqrt 2 ≤ _ at hlo
  change d5ApproxInput.upperLam ≤ Real.sqrt 2 + d5ApproxInput.tau / 256 at hhi
  unfold GradApproxOracleInput.A
  rw [ht] at hhi ⊢
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem d5_max_amplification :
    let f := l1Finite d5ApproxInput
    let m := sL1CalibBits f
    let d := natToWord (m+1) 2930
    m = 17 ∧
    (ramCheckStage1Stop f m d).val = false ∧
    wordToNat (ramLeastOddAmp m d).val = 6 ∧
    ∀ j : BitWord (m+1), (ramCheckStage1Stop f m j).val = false →
      wordToNat (ramLeastOddAmp m j).val ≤ 6 := by
  intro f m
  have hv := l1Finite_valid _ d5ApproxInput_valid
  have hA : f.A = d5ApproxInput.A := (l1Finite_fields _ d5ApproxInput_valid).2.2.2.2.2.2.2.1
  have h1 : 56 / 5 ≤ f.A := hA.symm ▸ d5_active_range.1
  have h2 : f.A ≤ 12 := hA.symm ▸ d5_active_range.2
  have hm : m = 17 := by
    have hu : m ≤ 17 := Nat.clog_le_of_le_pow (by rw [Nat.ceil_le]; norm_num; linarith)
    have hl : 16 < m := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr
      (by rw [Nat.lt_ceil]; norm_num; linarith)
    omega
  rw [hm]
  intro d
  have hd : wordToNat d = 2930 := wordToNat_natToWord_of_lt (by norm_num)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [ramCheckStage1Stop_val f hv, hd, decide_eq_false_iff_not]
    norm_num
    linarith
  · rw [(ramLeastOddAmp_val 17 d).1, hd]
    norm_num
  · intro j hj
    rw [ramCheckStage1Stop_val f hv, decide_eq_false_iff_not] at hj
    have hx : 2731 ≤ wordToNat j := by
      by_contra! h
      have h' : (wordToNat j : ℝ) ≤ 2730 := by exact_mod_cast (show wordToNat j ≤ 2730 by omega)
      apply hj
      calc
        _ ≤ 12 * (2730 / (2 : ℝ)^17) := by gcongr
        _ ≤ _ := by norm_num
    rw [(ramLeastOddAmp_val 17 j).1]
    split
    · omega
    · apply Nat.lt_succ_iff.mp; apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      omega


theorem d5_nontrivial_suffix :
    let V : Fin 2 → Matrix (QubitVec 1) (QubitVec 1) ℂ := ![1, d5HadamardU]
    let word := sStage2CopyPrepProg 1 0 6 (1 : Fin 2)
    let q := gradRealizedOracleSingleProto word 2 1 1
    V 0 ≠ V 1 ∧ (∀ i, V i ∈ Matrix.unitaryGroup (QubitVec 1) ℂ) ∧
    q.worstOracleCalls = 39 ∧ q.worstPeakQubits = 2 ∧
    sGradProgEval word d5HadamardU d5UH V =
      liftStage1Mat (gradProgEval (stage2CopyPrepProg 1 0 6 (1 : Fin 2)) d5HadamardU d5UH V) := by
  intro V word q
  have hw := sStage2CopyPrepProg_spec 1 0 6 (1 : Fin 2) d5HadamardU d5UH V
  have hq := gradRealizedOracleSingleProto_spec word 2 1 1
  refine ⟨?_, ?_, hq.2.2.1.trans hw.1, hq.1.trans stage1Qubits_R5, hw.2.2⟩
  · change (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) ≠ d5HadamardU
    intro h
    let x : QubitVec 1 := fun _ => 0
    let y : QubitVec 1 := fun _ => 1
    have hxy : x ≠ y := fun he => absurd (congrFun he 0) (by decide)
    have he := congrFun₂ h x y
    rw [Matrix.one_apply_ne hxy] at he
    norm_num [d5HadamardU, x, y, hadamard1Mat] at he
    exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne') he.symm
  · intro i
    fin_cases i
    · exact Submonoid.one_mem _
    · exact d5HadamardU_mem_unitary

end
end WUP.ADAPTGradients.L1


