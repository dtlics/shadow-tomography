import WUP.ADAPTGradients.StructuralL1Oracle
import WUP.ADAPTGradients.StructuralL1

/-! # Executed coefficient sources for L.1

The same public source bundle fixes both dyadic data and the price in the procedure.
The bound below includes actual program execution on every transcript, including
early return. Numerical accuracy is expressed for the original real coefficients. -/

namespace WUP.ADAPTGradients.L1Oracle
noncomputable section
open BigOperators Matrix WUP.Foundations WUP.ADAPTGradients.L1
open scoped Classical ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

namespace Sources
variable {n M B w a : ℕ} (s : Sources M B w)
  {lam : ℝ} {rows : Fin B → Fin M → ℝ}

def execution (lam : ℝ) (rows : Fin B → Fin M → ℝ) : ℕ :=
  let i := s.input lam rows
  s.actualCost (approxInputLamPrec i) s.lambdaCode +
    (∑ b, ∑ j, s.actualCost (approxInputBetaPrec i) (s.rowCode b j))

def Charged (lam : ℝ) (rows : Fin B → Fin M → ℝ) (q : Proc n a B) : Prop :=
  let S := 64 * sL1Base n a (s.input lam rows)
  ∀ τ : q.Transcript, s.execution lam rows ≤ q.actualBitOps τ ∧
    (q.actualWork τ : ℝ) ≤ l1AllConst * (257 * S^2) ^ l1AllDeg +
      2 * (((s.maxSize + 3) * 64 : ℕ) : ℝ) * S^(s.degree+2)

theorem charged (a : ℕ) (h : s.Represents lam rows) (hM : 2 ≤ M)
    (fresh append : Bool) (P : Fin M → PauliString n) (bits : ℕ)
    (hb : (bits : ℝ) ≤ 256 * (64 * sL1Base n a (s.input lam rows))^2) :
    s.Charged lam rows (procedure a (s.input lam rows) (s.valid h) hM fresh append P bits) := by
  let i := s.input lam rows
  let q := procedure a i (s.valid h) hM fresh append P bits
  have he : q.stage1BitOps = sL1Stage1Bits i := by
    unfold q procedure
    split <;> rfl
  intro τ
  refine ⟨?_, polynomial_work a (s.valid h) hM fresh append P bits hb
    (((s.maxSize + 3) * 64 : ℕ) : ℝ) s.degree (by positivity) s.price_poly τ⟩
  have h₁ : s.execution lam rows ≤ sL1OracleBits i := s.execution_le lam rows
  have h₂ : sL1OracleBits i ≤ q.stage1BitOps := by
    rw [he]
    exact Nat.le_add_left _ _
  exact (h₁.trans h₂).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem continuous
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
      s.Charged lam rows q ∧ Worst q inp fresh bits ∧
      1 - inp.delta ≤ probEvent (q.runLaw V hV U_H hBE.1
        (finUniformDist (2^m) (Nat.two_pow_pos m)) (contGridSuffix H₀ inp.T m)
        (contGridSuffix_unitary H₀ inp.T m)) (Joint q inp fresh x target) := by
  have hc := cor_adapt_uccsd_structural_continuous (s.input lam rows) (s.valid h)
    hM P H U_H hBE H₀ hH₀ U hU
  intro i Q V hV ψ x target m bits
  refine ⟨hc.1, hc.2.1, ?_⟩
  intro fresh q
  exact ⟨s.charged a h hM fresh false P bits hc.2.1, hc.2.2 fresh⟩

theorem append (h : s.Represents lam rows) (hM : 2 ≤ M) (P : Fin M → PauliString n)
    (H : HermitianMat (QubitVec n) ℂ)
    (U_H : Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hBE : IsBlockEncoding U_H (((lam⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (U : Matrix (QubitVec n) (QubitVec n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (hT : (s.input lam rows).T = 1) :
    let i := s.input lam rows
    AppendGuarantee a i (s.valid h) hM P H U_H hBE U hU ∧
      ∀ fresh : Bool, s.Charged lam rows (procedure a i (s.valid h) hM fresh true P 0) :=
  ⟨cor_adapt_uccsd_structural_append _ (s.valid h) hM P H U_H hBE U hU hT,
    fun fresh => s.charged a h hM fresh true P 0 (by simp; positivity)⟩

end Sources

theorem diagnostic_D5_executed :
    (∀ q : ℚ, (q : ℝ) ≠ d5Input.lam) ∧
    (∀ q : ℚ, (q : ℝ) ≠ d5Input.betaMat 0 0) ∧
    appendTiedTarget d5Ham (fun j => pauliHerm (d5Directions j))
      d5Input.betaMat (MState.pure (unitaryMulKet d5HadamardU d5HadamardU_mem_unitary
        (zeroQubitKet 1))) 0 = -1 ∧
    AppendGuarantee 0 d5Input d5_valid (by decide) d5Directions
      d5Ham d5UH d5_encoding d5HadamardU d5HadamardU_mem_unitary ∧
    ∀ fresh : Bool, d5.Charged d5Input.lam d5Input.betaMat
      (procedure 0 d5Input d5_valid (by decide) fresh true d5Directions 0) := by
  obtain ⟨h1, h2, h3, _⟩ := diagnostic_D5_structural
  exact ⟨h1, h2, h3, d5.append d5_represents (by decide) d5Directions
    d5Ham d5UH d5_encoding d5HadamardU d5HadamardU_mem_unitary d5_time⟩

end
end WUP.ADAPTGradients.L1Oracle
