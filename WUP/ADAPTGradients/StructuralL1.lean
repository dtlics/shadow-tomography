import WUP.ADAPTGradients.StructuralL1Bound

/-!
# L.1. Signed Pauli derivatives at small residual variance

The procedure is fixed by public inputs before the preparation and Hamiltonian oracles are
supplied. Both schedules include the actual tomography oracle count. The branch with
`fresh = false` has batch at most two and peak width at most `2*(n+1)+a`.
`Worst` charges every transcript including failed calibrations. `Joint` combines the
residual-dependent query and fresh batch bounds with simultaneous tied accuracy.
-/
namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w} {P : Fin M → PauliString n}
  {fresh : Bool}

open scoped Classical

lemma grid_transfer
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (H₀ : HermitianMat (QubitVec n) ℂ) (ψ : Ket (QubitVec n)) (m : ℕ)
    (hbias : ∀ b, |contTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T (MState.pure ψ) b -
      contGridTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T m (MState.pure ψ) b| ≤ inp.eps / 8) :
    Transfer inp P (residual H ψ)
      (fun r => ampSuffixState U_H hBE.1 (finUniformDist (2 ^ m) (Nat.two_pow_pos m))
        (contGridSuffix H₀ inp.T m) (contGridSuffix_unitary H₀ inp.T m) r ψ)
      (contTiedTarget H H₀ (fun j => pauliHerm (P j)) inp.betaMat inp.T (MState.pure ψ)) := by
  let Q := fun j => pauliHerm (P j)
  have hQ : ∀ j, ‖(Q j).mat‖ ≤ 1 := fun j => pauli_bound _
  have hΔ : residual H ψ ≤ inp.lam := (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1
  have hh := approx_early_and_stop_err_le inp hv H H₀ Q hQ ψ hΔ
  refine ⟨fun ha b => (hh b).1 ha, fun u ha hu hg b => (hh b).2 u ha hu hg, ?_⟩
  intro r y f raw out hpos hsin hlo hhi hy hypos hsc hraw hpost b
  have hgrid := signal_error (m_grid := m) inp hv H H₀ ψ U_H hBE Q hQ hpos hsin hlo hypos hsc raw hraw
  exact approx_stage2_tied_err_le (by omega : 1 ≤ M) inp hv H H₀ Q hQ ψ
    (by linarith only [hlo, hv.tau_pos]) hhi hy hypos b hsc hgrid (hbias b) (hpost b)

lemma grid_sampler (m : ℕ) (st : SRamState 2 1 (max 1 m)) :
    sramOutDistWith m (sramDyadicTimeGridProg m) st
      (fun s => (⟨(s.regs ⟨0, by decide⟩).val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m))) =
    finUniformDist (2 ^ m) (Nat.two_pow_pos m) := by
  rw [(sramDyadicTimeGridProg_spec m).2.2 st]
  simp [ramUnifFinDist, finUniformDist, one_div]

/-- Continuous evolution. Each fresh copy uses its own independently sampled suffix. -/
theorem cor_adapt_uccsd_structural_continuous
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
        fun θ => Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU
      HasDerivAt (fun θ => (unitaryConjState (Vθ θ) (hVθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
        (target b) 0) ∧
    (bits : ℝ) ≤ 256 * (64 * sL1Base n a inp)^2 ∧
    ∀ fresh : Bool,
      let q := procedure a inp hv hM fresh false P bits
      Worst q inp fresh bits ∧
      1 - inp.delta ≤ probEvent (q.runLaw V hV U_H hBE.1
        (finUniformDist (2^m) (Nat.two_pow_pos m)) (contGridSuffix H₀ inp.T m)
        (contGridSuffix_unitary H₀ inp.T m)) (Joint q inp fresh x target) := by
  intro Q V hV ψ x target m bits
  refine ⟨contTiedTarget_hasDerivAt H H₀ Q inp.betaMat inp.T U hU,
    l1GridBits_le n a inp hv, ?_⟩
  intro fresh q
  refine ⟨procedure_worst a hv hM fresh false P bits,
    procedure_joint a hv hM fresh false P bits H V hV U_H hBE _ _ _ target (by simp) ?_⟩
  exact grid_transfer inp hv hM P H U_H hBE H₀ ψ m
    (l1Finite_cont_tied_grid_bias_le inp hv H H₀ hH₀ Q (fun j => pauli_bound _) ψ
      (grover_residual_aa_identity H hv.lam_pos U_H hBE ψ).2.1.2.2.1)

def AppendGuarantee (a : ℕ)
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
      fun θ => Submonoid.mul_mem _ (unitaryEvol_unitary _ _) hU
    HasDerivAt (fun θ => (unitaryConjState (Vθ θ) (hVθ θ) (MState.pure (zeroQubitKet n))).exp_val H)
      (target b) 0) ∧
  ∀ fresh : Bool,
    let q := procedure a inp hv hM fresh true P 0
    Worst q inp fresh 0 ∧
    1 - inp.delta ≤ probEvent (q.runLaw U hU U_H hBE.1
      (finUniformDist (2^0) (Nat.two_pow_pos 0)) (contGridSuffix 0 inp.T 0)
      (contGridSuffix_unitary 0 inp.T 0)) (Joint q inp fresh x target)

/-- Appending a tied Pauli gate uses no suffix query. -/
theorem cor_adapt_uccsd_structural_append
    (inp : GradApproxOracleInput M B w) (hv : inp.Valid) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((inp.lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hT : inp.T = 1) : AppendGuarantee a inp hv hM P H U_H hBE U hU := by
  let Q := fun j => pauliHerm (P j)
  let ψ := unitaryMulKet U hU (zeroQubitKet n)
  let target := appendTiedTarget H Q inp.betaMat (MState.pure ψ)
  refine ⟨appendTiedTarget_hasDerivAt H Q inp.betaMat U hU, ?_⟩
  intro fresh q
  have happ : true = true → ∀ i, contGridSuffix (0 : HermitianMat (QubitVec n) ℂ) inp.T 0 i = 1 := by
    intro _ i; unfold contGridSuffix unitaryEvol; simp
  refine ⟨procedure_worst a hv hM fresh true P 0, procedure_joint a hv hM fresh true P 0 H U hU U_H hBE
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


def d5Directions : Fin 2 → PauliString 1 := ![fun _ => Pauli1.Y, fun _ => Pauli1.Z]

lemma d5_time : d5ApproxInput.T = 1 := by
  change ratWordToReal (d5RatWord 1 1) = 1
  have hn : wordToNat (natToWord 9 1) = 1 := wordToNat_natToWord_of_lt (by norm_num)
  have hi : intWordToInt (natToWord 9 1) = 1 :=
    (intWordToInt_eq_nat_of_lt_half (w := 8) _ (by rw [hn]; norm_num)).trans (by rw [hn]; rfl)
  simp [ratWordToReal, d5RatWord, hn, hi]

lemma d5_encoding : IsBlockEncoding d5UH (((d5ApproxInput.lam⁻¹ : ℝ) : ℂ) • d5Ham.mat) 1 0 := by
  have h : (((d5ApproxInput.lam⁻¹ : ℝ) : ℂ) • d5Ham.mat) = ((Real.sqrt 2)⁻¹ : ℝ) • d5Ham.mat := by
    ext i j
    simp [d5ApproxInput, Complex.real_smul]
  rw [h]; exact d5UH_blockEncoding

theorem diagnostic_D5_structural :
    (∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.lam) ∧
    (∀ q : ℚ, (q : ℝ) ≠ d5ApproxInput.betaMat 0 0) ∧
    appendTiedTarget d5Ham (fun j => pauliHerm (d5Directions j))
      d5ApproxInput.betaMat (MState.pure (unitaryMulKet d5HadamardU d5HadamardU_mem_unitary
        (zeroQubitKet 1))) 0 = -1 ∧
    AppendGuarantee 0 d5ApproxInput d5ApproxInput_valid (by decide) d5Directions
      d5Ham d5UH d5_encoding d5HadamardU d5HadamardU_mem_unitary := by
  obtain ⟨ha,hb,_,_,_,_,_,_,hval,_⟩ := diagnostic_D5_irrational_sqrt2_witness
  refine ⟨ha,hb,?_,cor_adapt_uccsd_structural_append _ d5ApproxInput_valid (by decide) _
    _ _ d5_encoding _ d5HadamardU_mem_unitary d5_time⟩
  have hQ : (fun j => pauliHerm (d5Directions j)) = d5Q := by
    funext j; fin_cases j <;> rfl
  rw [hQ,d5HadamardU_mul_zero]
  rw [d5_time,contTiedTarget_zeroH0_oneT_eq_appendTiedTarget] at hval
  exact hval

end
end WUP.ADAPTGradients.L1

namespace WUP.ADAPTGradients.L1
noncomputable section
open BigOperators Matrix WUP.Foundations
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

variable {n M B w a : ℕ} {inp : GradApproxOracleInput M B w}

/-- Explicit polynomial work, uniform in the calibration record and the state. -/
theorem polynomial_work (a : ℕ) (hv : inp.Valid) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (prepBits : ℕ)
    (hbits : (prepBits : ℝ) ≤ 256 * (64 * sL1Base n a inp)^2)
    (C : ℝ) (d : ℕ) (hC : 0 < C)
    (hops : ∀ p : ℕ, (inp.oracleBitOps p : ℝ) ≤ C * ((w + p + 1 : ℕ) : ℝ)^d) :
    let q := procedure a inp hv hM fresh append P prepBits
    let S := 64 * sL1Base n a inp
    ∀ τ : q.Transcript, (q.actualWork τ : ℝ) ≤
      l1AllConst * (257 * S^2) ^ l1AllDeg + 2*C * S^(d+2) := by
  intro q S τ
  have hw := (procedure_worst a hv hM fresh append P prepBits τ).2.2
  have hs : 4 ≤ S := (sL1Base_spec n a inp hv).1
  have hc := l1AllConst_ge_one
  have hsum : S + (prepBits : ℝ) ≤ 257 * S^2 := by
    change (prepBits : ℝ) ≤ 256 * S^2 at hbits
    nlinarith
  refine hw.trans (add_le_add ?_ (sL1OracleBits_le n a inp hv C d hC hops))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) (zero_le_one.trans hc)

end
end WUP.ADAPTGradients.L1
