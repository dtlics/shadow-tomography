import WUP.ADAPTGradients.StructuralL1
import WUP.ADAPTGradients.StructuralL1UniformExecution

/-! L.1 with explicit tomography provenance and calibration path costs. -/
namespace WUP.ADAPTGradients.L1

noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w}

/-- The selected procedure either returns zero, or reads a finite tomography
    output from the selected family and runs the tied output controller. -/
def UsesController (q : Proc n a B) (inp : GradApproxOracleInput M B w)
    (fresh : Bool) (P : Fin M → PauliString n) : Prop :=
  ∀ runs : q.CalRuns,
    (q.batchOf runs = 0 ∧ HEq (q.stage2CostedOf runs) (halted n B).p) ∨
    ∃ (d : Med inp) (R : Raw inp fresh P d),
      ¬ stop inp d = true ∧ q.rOf runs = sL1R inp d ∧ q.batchOf runs = R.B ∧
      HEq (q.stage2CostedOf runs) (active d R).p ∧
      ∃ (ops : ℕ) (Q : CostedBatchProtocol (QubitVec (n+1)) (Fin M → ℝ) R.B),
        RawOrigin fresh P (stageY inp d) inp.delta R.D ops Q ∧
        R.p = CostedBatchProtocol.costedMap (fun v j => signedNum R.D (v j)) ops 0 Q

lemma procedure_usesController (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (bits : ℕ) :
    UsesController (procedure a inp hv hM fresh append P bits) inp fresh P := by
  unfold procedure
  split
  · rename_i ha
    intro runs
    let d := median inp runs
    let R := rawFamily inp hv ha fresh P hM d
    by_cases hs : stop inp d = true
    · left
      change (branch d R).batch = 0 ∧ HEq (branch d R).p (halted n B).p
      rw [show branch d R = halted n B from ite_eq_left hs]
      exact ⟨rfl,HEq.rfl⟩
    · right
      refine ⟨d,R,hs,rfl,?_,?_,R.origin⟩
      · change (branch d R).batch = R.B
        rw [show branch d R = active d R from ite_eq_right hs]
        rfl
      · change HEq (branch d R).p (active d R).p
        rw [show branch d R = active d R from ite_eq_right hs]
  · intro runs
    exact Or.inl ⟨rfl,HEq.rfl⟩

def UniformExecution (q : Proc n a B) (inp : GradApproxOracleInput M B w)
    (fresh : Bool) (P : Fin M → PauliString n) (bits : ℕ) : Prop :=
  UsesController q inp fresh P ∧ Worst q inp fresh bits ∧
    (∀ (s : Fin q.m_bits) (hist : QubitVec s.val),
      WUP.PauliTomography.FiniteSynthOperands q.p_qft
        (feedbackPhaseDyadicMat s.val hist (finiteEntryBits 1 q.p_qft))) ∧
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med), executionWork inp q τ h ≤ q.actualWork τ

theorem procedure_uniformExecution (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (bits : ℕ) :
    UniformExecution (procedure a inp hv hM fresh append P bits) inp fresh P bits :=
  ⟨procedure_usesController a hv hM fresh append P bits, procedure_worst a hv hM fresh append P bits,
    (fun s hist => feedback_operands s.val _ (procedure a inp hv hM fresh append P bits).hp_qft hist),
    fun τ h => (executionWork_le a hv hM fresh append P bits τ h).1⟩

/-- Continuous evolution. Each fresh copy uses its own independently sampled suffix. -/
theorem cor_adapt_uccsd_uniform_continuous
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ inp.kappa)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let Q := fun j => pauliHerm (P j)
    let V := unitaryEvol H₀ inp.T * U
    let hV : V ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      Submonoid.mul_mem _ (unitaryEvol_unitary H₀ inp.T) hU
    let ψ := unitaryMulKet V hV (zeroQubitKet n)
    let x := max 1 (residual H ψ * inp.T / inp.eps)
    let target := contTiedTarget H H₀ Q inp.betaMat inp.T (MState.pure ψ)
    let m := contGridBits (l1Finite inp)
    let bits := sramDyadicTimeGridBitOps m
    (∀ b : Fin B,
      let K : ℝ → HermitianMat (QubitVec n) ℂ := fun θ => H₀ + (θ / 2 : ℝ) •
        (∑ j : Fin M, inp.betaMat b j • Q j)
      let Vθ := fun θ => unitaryEvol (K θ) inp.T * U
      let hVθ : ∀ θ, Vθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
        fun _ => Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU
      HasDerivAt (fun θ => (unitaryConjState (Vθ θ) (hVθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
        (target b) 0) ∧
    (bits : ℝ) ≤ 256 * (64 * sL1Base n a inp)^2 ∧
    ∀ fresh : Bool,
      let q := procedure a inp hv hM fresh false P bits
      UniformExecution q inp fresh P bits ∧
      1 - inp.delta ≤ probEvent (q.runLaw V hV U_H hBE.1
        (finUniformDist (2^m) (Nat.two_pow_pos m)) (contGridSuffix H₀ inp.T m)
        (contGridSuffix_unitary H₀ inp.T m)) (RankJoint q inp fresh P x target) := by
  intro Q V hV ψ x target m bits
  refine ⟨contTiedTarget_hasDerivAt H H₀ Q inp.betaMat inp.T U hU,
    l1GridBits_le n a inp hv, ?_⟩
  intro fresh q
  refine ⟨procedure_uniformExecution a hv hM fresh false P bits,
    procedure_rankJoint a hv hM fresh false P bits H V hV U_H hBE _ _ _ target (by simp) ?_⟩
  exact grid_transfer inp hv hM P H U_H hBE H₀ ψ m
    (l1Finite_cont_tied_grid_bias_le inp hv H H₀ hH₀ Q (fun j => pauli_bound _) ψ
      (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1)

def UniformAppendGuarantee (a : ℕ)
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) : Prop :=
  let Q := fun j => pauliHerm (P j)
  let ψ := unitaryMulKet U hU (zeroQubitKet n)
  let x := max 1 (residual H ψ * inp.T / inp.eps)
  let target := appendTiedTarget H Q inp.betaMat (MState.pure ψ)
  (∀ b : Fin B,
    let Qb := ∑ j : Fin M, inp.betaMat b j • Q j
    let Vθ := fun θ : ℝ => unitaryEvol Qb (θ / 2) * U
    let hVθ : ∀ θ, Vθ θ ∈ Matrix.unitaryGroup (QubitVec n) ℂ :=
      fun _ => Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU
    HasDerivAt (fun θ => (unitaryConjState (Vθ θ) (hVθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
      (target b) 0) ∧
  ∀ fresh : Bool,
    let q := procedure a inp hv hM fresh true P 0
    UniformExecution q inp fresh P 0 ∧
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1
      (finUniformDist (2^0) (Nat.two_pow_pos 0)) (contGridSuffix 0 inp.T 0)
      (contGridSuffix_unitary 0 inp.T 0)) (RankJoint q inp fresh P x target)

/-- Appending a tied Pauli gate uses no suffix query. -/
theorem cor_adapt_uccsd_uniform_append
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hT : inp.T = 1) : UniformAppendGuarantee a inp hv hM P H U_H hBE U hU := by
  let Q := fun j => pauliHerm (P j)
  let ψ := unitaryMulKet U hU (zeroQubitKet n)
  let target := appendTiedTarget H Q inp.betaMat (MState.pure ψ)
  refine ⟨appendTiedTarget_hasDerivAt H Q inp.betaMat U hU, ?_⟩
  intro fresh q
  have happ : true = true → ∀ i, contGridSuffix (0 : HermitianMat (QubitVec n) ℂ) inp.T 0 i = 1 := by
    intro _ i; unfold contGridSuffix unitaryEvol; simp
  refine ⟨procedure_uniformExecution a hv hM fresh true P 0, procedure_rankJoint a hv hM fresh true P 0 H U hU U_H hBE
    (finUniformDist (2^0) (Nat.two_pow_pos 0)) _ (contGridSuffix_unitary 0 inp.T 0) target happ ?_⟩
  have heq : target = contTiedTarget H 0 Q inp.betaMat inp.T (MState.pure ψ) := by
    funext b
    rw [hT, contTiedTarget_zeroH0_oneT_eq_appendTiedTarget]
  rw [heq]
  refine grid_transfer inp hv hM P H U_H hBE 0 ψ 0 ?_
  intro b
  rw [hT, contTiedTarget_zeroH0_oneT_eq_appendTiedTarget, contGridTiedTarget_zeroH0_oneT_zeroGrid,
    sub_self, abs_zero]
  exact div_nonneg hv.eps_pos.le (by norm_num)


theorem execution_polynomial_work (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ)
    (hbits : (prepBits : ℝ) ≤ 256 * (64 * sL1Base n a inp)^2)
    (C : ℝ) (d : ℕ) (hC : 0 < C)
    (hops : ∀ p : ℕ, (inp.oracleBitOps p : ℝ) ≤ C * ((w + p + 1 : ℕ) : ℝ)^d) :
    let q := procedure a inp hv hM fresh append P prepBits
    let S := 64 * sL1Base n a inp
    ∀ (τ : q.Transcript) (h : Histories q.m_bits q.k_med), (executionWork inp q τ h : ℝ) ≤
      l1AllConst * (257 * S^2) ^ l1AllDeg + 2*C * S^(d+2) := by
  intro q S τ h
  exact (Nat.cast_le.mpr (executionWork_le a hv hM fresh append P prepBits τ h).1).trans
    (polynomial_work a hv hM fresh append P prepBits hbits C d hC hops τ)

end
end WUP.ADAPTGradients.L1
