import WUP.Foundations.SKTraceComplex

/-! Trace the four entry operations for conjugate transpose and the entry permutation for X. -/
namespace WUP.Foundations.SKTrace

open Matrix

def tMat2ConjTransposeC (B : ℕ) (M : Matrix Qubit Qubit FPC) :
    Calc (Matrix Qubit Qubit FPC) :=
  (tcConjC B (M 0 0)).bind fun m00 =>
  (tcConjC B (M 1 0)).bind fun m01 =>
  (tcConjC B (M 0 1)).bind fun m10 =>
  (tcConjC B (M 1 1)).bind fun m11 =>
  Calc.tick 4 (Calc.pure !![m00, m01; m10, m11])

@[simp] theorem tMat2ConjTransposeC_raw (B : ℕ) (M : Matrix Qubit Qubit FPC) :
    (tMat2ConjTransposeC B M).raw = fpMat2ConjTransposeC B M := by
  simp only [tMat2ConjTransposeC, fpMat2ConjTransposeC, Calc.bind_raw,
    tcConjC_raw, Calc.tick_raw, Calc.pure_raw]

def kMat2ConjTranspose : ℕ := 4 * kcConj + 10

theorem kMat2ConjTranspose_pos : 0 < kMat2ConjTranspose := by
  unfold kMat2ConjTranspose
  omega

theorem tMat2ConjTransposeC_bound {B w : ℕ} {M : Matrix Qubit Qubit FPC}
    (hw : B < w) (hm : MFit w M) :
    (tMat2ConjTransposeC B M).price ≤ kMat2ConjTranspose * w ∧
      MFit (kMat2ConjTranspose * w) (fpMat2ConjTransposeC B M).val := by
  have h i j := tcConjC_bound hw (hm i j)
  constructor
  · simp only [tMat2ConjTransposeC, Calc.bind_price, Calc.tick_price, Calc.pure_price,
      kMat2ConjTranspose, Nat.add_mul, Nat.mul_assoc]
    have := (h 0 0).1
    have := (h 1 0).1
    have := (h 0 1).1
    have := (h 1 1).1
    omega
  · apply MFit.mono (a := kcConj * w) _ (Nat.mul_le_mul_right w (by
      unfold kMat2ConjTranspose
      omega))
    intro i j
    fin_cases i <;> fin_cases j
    · exact (h 0 0).2
    · exact (h 1 0).2
    · exact (h 0 1).2
    · exact (h 1 1).2

def tMat2ConjXC (B : ℕ) (M : Matrix Qubit Qubit FPC) : Calc (Matrix Qubit Qubit FPC) :=
  Calc.atom (fpMat2ConjXC B M) 4

@[simp] theorem tMat2ConjXC_raw (B : ℕ) (M : Matrix Qubit Qubit FPC) :
    (tMat2ConjXC B M).raw = fpMat2ConjXC B M := rfl

def kMat2ConjX : ℕ := 5
theorem kMat2ConjX_pos : 0 < kMat2ConjX := by decide

theorem tMat2ConjXC_bound {B w : ℕ} {M : Matrix Qubit Qubit FPC}
    (hw : B < w) (hm : MFit w M) :
    (tMat2ConjXC B M).price ≤ kMat2ConjX * w ∧
      MFit (kMat2ConjX * w) (fpMat2ConjXC B M).val := by
  constructor
  · simp only [tMat2ConjXC, Calc.atom_price, kMat2ConjX]
    omega
  · apply MFit.mono (a := w) _ (by unfold kMat2ConjX; omega)
    intro i j
    fin_cases i <;> fin_cases j
    · exact hm 1 1
    · exact hm 1 0
    · exact hm 0 1
    · exact hm 0 0

end WUP.Foundations.SKTrace
