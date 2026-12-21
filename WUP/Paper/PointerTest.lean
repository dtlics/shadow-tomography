import WUP.GeneralTomography.CompiledSubroutines

/-! One enlarged copy in Appendix G. The Z after the controlled operation
makes the positive Hadamard outcome flag ONE, as required by acceptCount. -/
noncomputable section
namespace WUP.NoisyAverages
open Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

variable {a n S d : ℕ}

def testWires (d : ℕ) : Fin d ↪ Fin (d+1) := ⟨Fin.succ, Fin.succ_injective d⟩

lemma testDisjoint (i : Fin d) : (0 : Fin (d+1)) ≠ testWires d i :=
  (Fin.succ_ne_zero i).symm

def flagBasis (d : ℕ) : Qubit × QubitVec d ≃ QubitVec (d+1) where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0, fun i => y i.succ)
  left_inv x := by simp
  right_inv y := by funext i; cases i using Fin.cases <;> simp

@[simp] lemma flag_zero (b : Qubit) (x : QubitVec d) : flagBasis d (b,x) 0 = b := by
  simp [flagBasis]
@[simp] lemma flag_succ (b : Qubit) (x : QubitVec d) (i : Fin d) :
    flagBasis d (b,x) i.succ = x i := by simp [flagBasis]

private lemma updateFlag (b c : Qubit) (x : QubitVec d) :
    Function.update (flagBasis d (b,x)) 0 c = flagBasis d (c,x) := by
  funext i
  cases i using Fin.cases <;> simp [Fin.succ_ne_zero]

private lemma tailGate (b c : Qubit) (x y : QubitVec d) :
    liftSingleQubitGate 0 hadamard1Mat (flagBasis d (b,x)) (flagBasis d (c,y)) =
      if x = y then hadamard1Mat b c else 0 := by
  have h : (∀ j : Fin (d+1), j ≠ 0 → flagBasis d (b,x) j = flagBasis d (c,y) j) ↔ x = y := by
    constructor
    · intro he
      funext i
      simpa using he i.succ (Fin.succ_ne_zero i)
    · rintro rfl j hj
      cases j using Fin.cases <;> simp_all
  simp [liftSingleQubitGate, h]

private lemma tailControl (U : Matrix (QubitVec d) (QubitVec d) ℂ) (b c : Qubit)
    (x y : QubitVec d) :
    ctrlEmbeddedMat 0 (testWires d) U (flagBasis d (b,x)) (flagBasis d (c,y)) =
      if b = c then (if b = 1 then U x y else (1 : Matrix _ _ ℂ) x y) else 0 := by
  have h : ∀ j : Fin (d+1), j ∉ Set.range (testWires d) →
      flagBasis d (1,x) j = flagBasis d (1,y) j := by
    intro j hj
    cases j using Fin.cases with
    | zero => simp
    | succ i => exact (hj ⟨i,rfl⟩).elim
  have he (z : QubitVec d) : (fun i => flagBasis d (1,z) (testWires d i)) = z :=
    funext fun i => flag_succ 1 z i
  simp only [Set.mem_range, not_exists] at h
  fin_cases b <;> fin_cases c <;>
    simp [ctrlEmbeddedMat, Matrix.one_apply, liftSubsetMat, he]
  exact fun j hj hn => (hn (h j hj)).elim

def initialH (d : ℕ) : List (CliffordTGate (d+1)) := [.H 0]
def finalH (d : ℕ) := initialH d ++ pauliZWord 0

def pointerTest (C : LocalGateCircuitDesc a n S) :=
  evalCliffordTWord (finalH (a+n)) *
    (ctrlEmbeddedMat 0 (testWires (a+n)) (evalLocalCircuitFlat C) *
      evalCliffordTWord (initialH (a+n)))

lemma pointerTest_unitary (C : LocalGateCircuitDesc a n S) :
    pointerTest C ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem (evalCliffordTWord_mem_unitary _) (mul_mem
    (ctrlEmbeddedMat_mem_unitary _ _ testDisjoint (evalLocalCircuitFlat_mem_unitary C))
    (evalCliffordTWord_mem_unitary _))

lemma pointerTest_accept (C : LocalGateCircuitDesc a n S) (x y : QubitVec (a+n)) :
    pointerTest C (flagBasis _ (1,x)) (flagBasis _ (0,y)) =
      ((1 : Matrix _ _ ℂ) x y + evalLocalCircuitFlat C x y) / 2 := by
  have hH : evalCliffordTWord (initialH (a+n)) = liftSingleQubitGate 0 hadamard1Mat := by
    simp [initialH, evalCliffordTWord, evalCliffordTGate]
  have hc (b : Qubit) :
      (ctrlEmbeddedMat 0 (testWires (a+n)) (evalLocalCircuitFlat C) *
        liftSingleQubitGate (0 : Fin (a+n+1)) hadamard1Mat) (flagBasis _ (b,x)) (flagBasis _ (0,y)) =
        (if b = 1 then evalLocalCircuitFlat C x y else (1 : Matrix _ _ ℂ) x y) *
          hadamard1Mat b 0 := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (flagBasis (a+n)), Fintype.sum_prod_type]
    simp [tailControl, tailGate, ite_mul, mul_ite]
  rw [pointerTest, finalH, evalCliffordTWord_append, hH, evalCliffordTWord_pauliZ,
    Matrix.mul_assoc, liftSingleQubitGate_mul_left, updateFlag, updateFlag,
    Matrix.diagonal_mul, Matrix.diagonal_mul, hc, hc]
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [hadamard1Mat]
  field_simp
  ring_nf
  all_goals simp [hs]

def flagProjection (d : ℕ) : Matrix (QubitVec (d+1)) (QubitVec (d+1)) ℂ :=
  Matrix.diagonal fun z => if z 0 = 1 then 1 else 0

def testProjector (C : LocalGateCircuitDesc a n S) :=
  (pointerTest C)ᴴ * (flagProjection (a+n) * pointerTest C)

lemma testProjector_spec (C : LocalGateCircuitDesc a n S) :
    (testProjector C)ᴴ = testProjector C ∧
    testProjector C * testProjector C = testProjector C := by
  have hu : pointerTest C * (pointerTest C)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (pointerTest_unitary C)
  have hh : (flagProjection (a+n))ᴴ = flagProjection (a+n) := by
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hg : i 0 = 1 <;> simp [flagProjection, hg]
    · simp [flagProjection, h, Ne.symm h]
  have hp : flagProjection (a+n) * flagProjection (a+n) = flagProjection (a+n) := by
    ext i j
    rw [flagProjection, Matrix.diagonal_mul]
    by_cases hg : i 0 = 1 <;> simp [Matrix.diagonal_apply, hg]
  unfold testProjector
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hh,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (pointerTest C), hu,
      Matrix.one_mul, ← Matrix.mul_assoc (flagProjection (a+n)), hp]

def cleanInput (a n : ℕ) (x : QubitVec n) :=
  flagBasis (a+n) (0, splitAddEquiv a n (0,x))

lemma pointerTest_effect (C : LocalGateCircuitDesc a n S)
    (O : HermitianMat (QubitVec n) ℂ) (hO : zeroBlock (evalLocalCircuit C) = O.mat) :
    (testProjector C).submatrix (cleanInput a n) (cleanInput a n) =
      (2 : ℂ)⁻¹ • (1 + O.mat) := by
  let U := evalLocalCircuitFlat C
  let B := (2 : ℂ)⁻¹ • (1 + U)
  have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (evalLocalCircuitFlat_mem_unitary C)
  have hb : Bᴴ * B = (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • ((1 + Uᴴ) * (1 + U))) := by
    unfold B
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hu] at hb
  have he (x y : QubitVec n) :
      U (splitAddEquiv a n (0,x)) (splitAddEquiv a n (0,y)) = O.mat x y :=
    congrFun (congrFun hO x) y
  have ha (x y : QubitVec (a+n)) :
      pointerTest C (flagBasis _ (1,x)) (flagBasis _ (0,y)) = B x y := by
    rw [pointerTest_accept]
    simp [B, U, div_eq_mul_inv, mul_comm]
    ring
  ext x y
  let i := splitAddEquiv a n (0,x)
  let j := splitAddEquiv a n (0,y)
  have hk : testProjector C (cleanInput a n x) (cleanInput a n y) = (Bᴴ * B) i j := by
    rw [testProjector, Matrix.mul_apply, ← Equiv.sum_comp (flagBasis (a+n)), Fintype.sum_prod_type]
    simp [flagProjection, Matrix.diagonal_mul, cleanInput,
      Matrix.conjTranspose_apply, ha, i, j]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Matrix.submatrix_apply, hk, hb]
  have hstar : star (O.mat y x) = O.mat x y := congrFun (congrFun O.H x) y
  simp only [i, j, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.conjTranspose_apply, he, hstar]
  simp [Matrix.one_apply]
  split_ifs <;> ring

theorem pointerTest_mean (C : LocalGateCircuitDesc a n S)
    (O : HermitianMat (QubitVec n) ℂ) (hO : zeroBlock (evalLocalCircuit C) = O.mat)
    (ρ : MState (QubitVec n)) :
    (ρ.m * (testProjector C).submatrix (cleanInput a n) (cleanInput a n)).trace.re =
      (1 + (ρ.m * O.mat).trace.re) / 2 := by
  rw [pointerTest_effect C O hO, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_add]
  simp [Complex.mul_re]
  ring

def compiledPointerTest (fsk : FiniteSynthSpec) (p : ℕ) (C : LocalGateCircuitDesc a n S) :=
  finalH (a+n) ++ (compiledCtrlCircuitWord fsk p 0 (testWires (a+n)) testDisjoint C ++
    initialH (a+n))

theorem compiledPointerTest_spec (fsk : FiniteSynthSpec) (p : ℕ) (hp : 1 ≤ p)
    (C : LocalGateCircuitDesc a n S) :
    a + 1 ≤ S + 1 ∧
    (compiledPointerTest fsk p C).length ≤ S * ctrlLocalGateCount fsk p + 6 ∧
    compiledCtrlCircuitSteps fsk p C ≤ S * ctrlLocalBitOps fsk p ∧
    ∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) •
      evalCliffordTWord (compiledPointerTest fsk p C) - pointerTest C‖ ≤
        (S : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨hl, hs, φ, he⟩ := evalCliffordTWord_compiledCtrlCircuit fsk p hp 0
    (testWires (a+n)) testDisjoint C
  refine ⟨Nat.add_le_add_right C.haS _, ?_, hs, φ, ?_⟩
  · simp only [compiledPointerTest, List.length_append, finalH, pauliZWord_length,
      show (initialH (a+n)).length = 1 from rfl]
    omega
  let w := compiledCtrlCircuitWord fsk p 0 (testWires (a+n)) testDisjoint C
  let V := ctrlEmbeddedMat 0 (testWires (a+n)) (evalLocalCircuitFlat C)
  have hv := ctrlEmbeddedMat_mem_unitary 0 (testWires (a+n)) testDisjoint
    (evalLocalCircuitFlat_mem_unitary C)
  have h₁ := phase_word_mul_sub_le w (initialH (a+n)) φ 0 (U₁ := V)
    (evalCliffordTWord_mem_unitary (initialH (a+n)))
  have h₂ := phase_word_mul_sub_le (finalH (a+n)) (w ++ initialH (a+n)) 0 φ
    (U₁ := evalCliffordTWord (finalH (a+n))) (mul_mem hv (evalCliffordTWord_mem_unitary
      (initialH (a+n))))
  simp at h₁ h₂
  exact h₂.trans (h₁.trans he)

end WUP.NoisyAverages
