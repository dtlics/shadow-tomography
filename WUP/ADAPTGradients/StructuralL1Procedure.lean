import WUP.ADAPTGradients.StructuralL1Success

/-! Fixed gradient protocol and its event. The same protocol works uniformly for all oracle contents. -/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

abbrev Proc (n a B : ℕ) :=
  StructuralTwoStageProtocol WUP.GeneralTomography.unconditionalFiniteSynthSpec n a (Fin B → ℝ)

abbrev Runs (inp : GradApproxOracleInput M B w) :=
  Fin (2 * sL1MedReps (l1Finite inp) + 1) → Fin (2 ^ sL1CalibBits (l1Finite inp))

def median (inp : GradApproxOracleInput M B w) (runs : Runs inp) : Med inp :=
  (ramFoldedMedian _ _ runs).val

def compiled (a : ℕ) (inp : GradApproxOracleInput M B w) (fresh append : Bool)
    (P : Fin M → PauliString n) (stageBits prepBits : ℕ) (family : ∀ d, Raw inp fresh P d) :
    Proc n a B where
  m_bits := sL1CalibBits (l1Finite inp)
  k_med := sL1MedReps (l1Finite inp)
  p_qft := sL1QftPrec (l1Finite inp)
  hp_qft := le_max_left _ _
  runStage1 := true
  isAppend := append
  hrunStage1_false := by simp
  stage1BitOps := stageBits
  rOf := fun runs => sL1R inp (median inp runs)
  batchOf := fun runs => (branch _ (family (median inp runs))).batch
  prepBitOpsPerCopyOf := fun _ => prepBits
  stage2CostedOf := fun runs => (branch _ (family (median inp runs))).p

def calibrationRate (inp : GradApproxOracleInput M B w) : ℝ :=
  4400000 * inp.beta * inp.L * paperLog ((M : ℝ) / inp.delta)

def Joint (q : Proc n a B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (x : ℝ) (target : Fin B → ℝ) (τ : q.Transcript) : Prop :=
  (q.actualOracleCalls τ : ℝ) ≤ calibrationRate inp + stageRate inp fresh x ∧
  (fresh = true → (q.batchSize τ : ℝ) ≤ batchRate inp x) ∧
  ∀ b, |q.output τ b - target b| ≤ inp.eps

def RankJoint (q : Proc n a B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (P : Fin M → PauliString n) (x : ℝ) (target : Fin B → ℝ) (τ : q.Transcript) : Prop :=
  (q.actualOracleCalls τ : ℝ) ≤ calibrationRate inp + stageRankRate inp fresh P x ∧
  (fresh = true → (q.batchSize τ : ℝ) ≤ batchRate inp x) ∧
  ∀ b, |q.output τ b - target b| ≤ inp.eps

def JointFor (q : Proc n a B) (inp : GradApproxOracleInput M B w) (fresh : Bool)
    (P : Fin M → PauliString n) (sharp : Bool) (x : ℝ) (target : Fin B → ℝ) (τ : q.Transcript) : Prop :=
  (q.actualOracleCalls τ : ℝ) ≤ calibrationRate inp + stageRateFor inp fresh P sharp x ∧
  (fresh = true → (q.batchSize τ : ℝ) ≤ batchRate inp x) ∧
  ∀ b, |q.output τ b - target b| ≤ inp.eps

lemma stage1_bound (hM : 2 ≤ M) (hv : inp.Valid) (ha : 1 < inp.A) :
    let m := sL1CalibBits (l1Finite inp)
    let k := sL1MedReps (l1Finite inp)
    (((2*k + 1) * (2 + 6 * (2^m - 1)) : ℕ) : ℝ) ≤ calibrationRate inp := by
  obtain ⟨_,_,_,_,_,hδ,_,hA,_⟩ := l1Finite_fields inp hv
  dsimp only [sL1CalibBits, sL1MedReps]
  rw [hA, hδ]
  have h := recycled_stage1_oracles_le hM (β := 1) (L := inp.A/2) ha (by ring)
    hv.delta_pos hv.delta_lt_half
  refine h.trans ?_
  unfold calibrationRate
  have hlog := paperLog_ge_one ((M : ℝ) / inp.delta)
  exact mul_le_mul_of_nonneg_right
    (by linarith only [(approx_A_le_four_beta_L inp hv ha).2]) (by linarith)

lemma precision {u : GradFiniteInput M B w} (hV : u.Valid) :
    let m_bits := sL1CalibBits u
    let k_med := sL1MedReps u
    let p_qft := sL1QftPrec u
    (((2 * k_med + 1) * m_bits : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_qft : ℝ)) ≤ u.delta / 8 := by
  intro m_bits k_med p_qft
  have hce : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / u.delta ≤ (2 : ℝ) ^ p_qft := by
    have h1 : Nat.ceil (8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) / u.delta) ≤ 2 ^ p_qft :=
      (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p_qft := by positivity
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ h2p]
  have hmul : 8 * (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) ≤ u.delta * (2 : ℝ) ^ p_qft := by
    have := (div_le_iff₀ hV.delta_pos).mp hce; linarith only [this]
  have hcast : (((2 * k_med + 1) * m_bits + 1 : ℕ) : ℝ) = (((2 * k_med + 1) * m_bits : ℕ) : ℝ) + 1 := by push_cast; ring
  linarith only [hmul, hcast]

open scoped Classical in
lemma compiled_jointFor (sharp : Bool) (a : ℕ) (hM : 2 ≤ M) (hv : inp.Valid) (ha : 1 < inp.A)
    (fresh append : Bool) (stageBits prepBits : ℕ) (family : ∀ d, Raw inp fresh P d)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ) :
    let q := compiled a inp fresh append P stageBits prepBits family
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let Δ := residual H ψ
    Transfer inp P Δ (fun r => ampSuffixState U_H hBE.1 p V hV r ψ) target →
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (JointFor q inp fresh P sharp (max 1 (Δ * inp.T / inp.eps)) target) := by
  intro q ψ Δ ht
  let t := Real.arcsin (Δ / inp.lam) / Real.pi
  let Good : Runs inp → Prop := fun runs =>
    |uMed inp (median inp runs) - t| ≤ 1 / (1024 * inp.A)
  have hΔ : Δ ≤ inp.lam := (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1
  obtain ⟨_,_,_,_,_,hδ,_,hA,_⟩ := l1Finite_fields inp hv
  have hvf := l1Finite_valid inp hv
  have haf : 1 < (l1Finite inp).A := by rwa [hA]
  have hp := grover_qpe_calibration H hv.lam_pos haf hvf.delta_pos U_H hBE ψ
  have hfail : probEvent (qpeCalDist U_H hBE.1 q.m_bits q.k_med ψ) (fun runs => ¬ Good runs)
      ≤ inp.delta / 4 := by
    rw [← hδ]
    refine (probEvent_mono _ fun runs hng => ?_).trans hp.2.1
    have hmed_eq := (ramFoldedMedian_val q.m_bits q.k_med runs).2
    change ¬ |(wordToNat (ramFoldedMedian q.m_bits q.k_med runs).val : ℝ) /
      (2 : ℝ) ^ q.m_bits - t| ≤ 1 / (1024 * inp.A) at hng
    rw [hmed_eq, ← hA] at hng
    exact lt_of_not_ge hng
  have hpq := precision hvf
  refine recycled_runLaw_probEvent_ge q U hU U_H hBE.1 p V hV _ hv.delta_pos ?_ (by rw [← hδ]; exact hpq)
  refine recycled_idealLaw_probEvent_ge q rfl U hU U_H hBE.1 p V hV Good _ hfail ?_
  intro runs hg
  let d := median inp runs
  have hsucc := successFor sharp hv ha (vecNorm_nonneg _) hΔ ht d (family d)
    (ramFoldedMedian_div_le_half q.m_bits q.k_med runs) hg
  have hz := (resources hv d (family d)).2
  unfold Branch.SuccessFor at hsucc
  refine hsucc.trans (probEvent_mono _ fun t h => ?_)
  refine ⟨?_, h.2⟩
  have h0 : (q.stage2CostedOf runs).transcriptOracleCalls t = 0 := (hz t).1
  have hs : (q.stage1OracleCalls : ℝ) ≤ calibrationRate inp := stage1_bound hM hv ha
  have hprep : q.prepOraclesPerCopyOf runs ≤ 6 * sL1R inp d + 3 := by
    unfold StructuralTwoStageProtocol.prepOraclesPerCopyOf
    change (if append then 6 * sL1R inp d + 2 else 6 * sL1R inp d + 3) ≤ _
    split <;> omega
  change ((q.stage1OracleCalls + q.prepOraclesPerCopyOf runs * (q.stage2CostedOf runs).transcriptCopies t +
    (q.stage2CostedOf runs).transcriptOracleCalls t : ℕ) : ℝ) ≤ _
  rw [h0, add_zero, Nat.cast_add]
  exact add_le_add hs (le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hprep)) h.1)

open scoped Classical in
lemma compiled_joint (a : ℕ) (hM : 2 ≤ M) (hv : inp.Valid) (ha : 1 < inp.A)
    (fresh append : Bool) (stageBits prepBits : ℕ) (family : ∀ d, Raw inp fresh P d)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : HermitianMat (QubitVec n) ℂ)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ) (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (p : ProbDistribution ι)
    (V : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (target : Fin B → ℝ) :
    let q := compiled a inp fresh append P stageBits prepBits family
    let ψ := unitaryMulKet U hU (zeroQubitKet n)
    let Δ := residual H ψ
    Transfer inp P Δ (fun r => ampSuffixState U_H hBE.1 p V hV r ψ) target →
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1 p V hV)
      (Joint q inp fresh (max 1 (Δ * inp.T / inp.eps)) target) :=
  compiled_jointFor false a hM hv ha fresh append stageBits prepBits family H U hU U_H hBE p V hV target

end
end WUP.ADAPTGradients.L1
