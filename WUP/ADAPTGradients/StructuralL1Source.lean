import WUP.ADAPTGradients.StructuralL1Magnitude
import WUP.ADAPTGradients.StructuralL1Generated

/-! # L.1 on executed real coefficient inputs with uniform generation costs -/
noncomputable section
namespace WUP.ADAPTGradients.L1Oracle
open BigOperators Matrix WUP.Foundations WUP.ADAPTGradients.L1
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- The input evaluator is independent of all instance parameters. -/
def pauliPlan : GenerationPlan := Classical.choice generationPlan_exists

namespace Sources
variable {n M B w a : ℕ} (s : Sources M B w)
  {lam : ℝ} {rows : Fin B → Fin M → ℝ}

theorem cor_adapt_uccsd_generated_continuous
    (h : s.Represents lam rows) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (H₀ : HermitianMat (QubitVec n) ℂ) (hH₀ : ‖H₀.mat‖ ≤ (s.input lam rows).kappa)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ) :
    let inp := s.input lam rows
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
      let q := procedure a inp (s.valid h) hM fresh false P bits
      s.Generated pauliPlan lam rows fresh P q bits ∧
      1 - inp.delta ≤ probEvent (q.runLaw V hV U_H hBE.1
        (finUniformDist (2^m) (Nat.two_pow_pos m)) (contGridSuffix H₀ inp.T m)
        (contGridSuffix_unitary H₀ inp.T m)) (RankJoint q inp fresh P x target) := by
  have hc := cor_adapt_uccsd_uniform_continuous (s.input lam rows) (s.valid h)
    hM P H U_H hBE H₀ hH₀ U hU
  intro i Q V hV ψ x target m bits
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro fresh q
  exact ⟨s.generated pauliPlan a h hM fresh false P bits hc.2.1, (hc.2.2 fresh).2⟩

theorem cor_adapt_uccsd_generated_append (h : s.Represents lam rows) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hT : (s.input lam rows).T = 1) :
    let i := s.input lam rows
    UniformAppendGuarantee a i (s.valid h) hM P H U_H hBE U hU ∧
      ∀ fresh : Bool, s.Generated pauliPlan lam rows fresh P (procedure a i (s.valid h) hM fresh true P 0) 0 :=
  ⟨cor_adapt_uccsd_uniform_append _ (s.valid h) hM P H U_H hBE U hU hT,
    fun fresh => s.generated pauliPlan a h hM fresh true P 0 (by simp; positivity)⟩

end Sources

private theorem quarter : ratWordToReal (d5RatWord 1 4) = 1/4 := by
  have hn : wordToNat (natToWord 9 1) = 1 := wordToNat_natToWord_of_lt (by norm_num)
  have hd : wordToNat (natToWord 9 4) = 4 := wordToNat_natToWord_of_lt (by norm_num)
  have hi : intWordToInt (natToWord 9 1) = 1 :=
    (intWordToInt_eq_nat_of_lt_half (w := 8) _ (by rw [hn]; norm_num)).trans (by rw [hn]; rfl)
  simp [ratWordToReal, d5RatWord, hd, hi]

/-- The finite tapes for √2 and its reciprocal are executed. For either
    tomography branch the output lies in [-5/4,-3/4] with probability ≥ 3/4. -/
theorem diagnostic_D5_generated :
    (∀ q : ℚ, (q : ℝ) ≠ d5Input.lam) ∧
    (∀ q : ℚ, (q : ℝ) ≠ d5Input.betaMat 0 0) ∧
    appendTiedTarget d5Ham (fun j => pauliHerm (d5Directions j))
      d5Input.betaMat (MState.pure (unitaryMulKet d5HadamardU d5HadamardU_mem_unitary
        (zeroQubitKet 1))) 0 = -1 ∧
    UniformAppendGuarantee 0 d5Input d5_valid (by decide) d5Directions
      d5Ham d5UH d5_encoding d5HadamardU d5HadamardU_mem_unitary ∧
    ∀ fresh : Bool,
      let q := procedure 0 d5Input d5_valid (by decide) fresh true d5Directions 0
      d5.Generated pauliPlan d5Input.lam d5Input.betaMat fresh d5Directions q 0 ∧
      (∀ τ : q.Transcript, ∃ z : Fin 1 → ℤ, ∀ b,
        q.output τ b = (z b : ℝ) / 2 ^ (2 * tiedPostOutPrec d5Input)) ∧
      3/4 ≤ probEvent (q.runLaw d5HadamardU d5HadamardU_mem_unitary d5UH d5_encoding.1
        (finUniformDist (2^0) (Nat.two_pow_pos 0)) (contGridSuffix 0 d5Input.T 0)
        (contGridSuffix_unitary 0 d5Input.T 0))
        (fun τ => |q.output τ 0 + 1| ≤ 1/4) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := diagnostic_D5_executed
  obtain ⟨ha,hg⟩ := d5.cor_adapt_uccsd_generated_append d5_represents (by decide) d5Directions
    d5Ham d5UH d5_encoding d5HadamardU d5HadamardU_mem_unitary d5_time
  refine ⟨h₁,h₂,h₃,ha,?_⟩
  intro fresh q
  have hδ : d5Input.delta = 1/4 := quarter
  have he : d5Input.eps = 1/4 := quarter
  refine ⟨hg fresh, (ha.2 fresh).1.1.dyadic, le_trans (show (3:ℝ)/4 ≤ 1 - d5Input.delta by rw [hδ]; norm_num) ?_⟩
  refine (ha.2 fresh).2.trans (probEvent_mono _ fun τ hτ => ?_)
  have ht : |q.output τ 0 - appendTiedTarget d5Ham (fun j => pauliHerm (d5Directions j))
      d5Input.betaMat (MState.pure (unitaryMulKet d5HadamardU d5HadamardU_mem_unitary
        (zeroQubitKet 1))) 0| ≤ d5Input.eps := hτ.2.2 0
  rw [h₃,sub_neg_eq_add,he] at ht
  exact ht

end WUP.ADAPTGradients.L1Oracle
