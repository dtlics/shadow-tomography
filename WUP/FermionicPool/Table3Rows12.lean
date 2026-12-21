import WUP.FermionicPool.Table3Rows12Core
import WUP.FermionicPool.Table3Structural

namespace WUP.FermionicPool

open WUP.Foundations

/-- Forget the decoder implementation while keeping the same compiled transcript
and absorbing the final RAM charge into an explicit polynomial. -/
theorem Rows12List.protocol {n B : ℕ} {isOcc : Fin n → Bool}
    {H : FermionicObjective n} {ε δ copies : ℝ}
    (h : Rows12List pureShotLibrary B isOcc H ε δ copies) :
    ∃ P : CostedBatchProtocol (QubitVec n) (Rows12Answer isOcc) B,
      Rows12Spec P copies
        (rows12Work n (Fintype.card H.ι) (H.lambdaH / ε) (paperLog (1 / δ)) +
          normalizedArgmaxWork n (H.lambdaH / ε)) δ (Rows12Good H ε) := by
  obtain ⟨b, g, hb, _, N, S, ht, hc, hq, ho, hw, hp⟩ := h
  exact ⟨(Table3Schedule.schedMap g b S).toPureCliffordRealized
      (Table3Schedule.dyadicPrecisionBits n (Fintype.card H.ι) N δ),
    ht, hc, hq, ho, fun τ => (hw τ).trans (add_le_add le_rfl hb), hp⟩

/-- Table 3 row 1. Pure-Clifford sampling and normalized signed decoding on
one transcript, alongside the dedicated selection algorithm. -/
theorem table3_row1_structural_compiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12List pureShotLibrary 1 isOcc H ε δ
      ((1024 * 10 ^ 9) * (n : ℝ) ^ 2 * L ^ 2 * paperLog ((2 + s) / δ)) ∧
    Rows12Selection 1 isOcc H ε δ
      ((4 * 10 ^ 14) * (n : ℝ) ^ 2 * L ^ 2 * paperLog (1 / δ)) :=
  table3_row1_structural_compiled_with pureShotLibrary hn hne H hlam hε hL hd hd'

/-- Table 3 row 2. Pure-Clifford sampling and normalized signed decoding on
one transcript, alongside the dedicated selection algorithm. -/
theorem table3_row2_structural_compiled {n : ℕ} (hn : 2 ≤ n) {isOcc : Fin n → Bool}
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (hd : 0 < δ) (hd' : δ < 1) :
    let L := H.lambdaH / ε
    let s := min (n : ℝ) L
    Rows12List pureShotLibrary 2 isOcc H ε δ
      ((1024 * (3 * 10 ^ 8)) * s ^ 2 * L ^ 2 * paperLog ((n : ℝ) / δ)) ∧
    Rows12Selection 2 isOcc H ε δ
      ((4 * 10 ^ 15) * s ^ 2 * L ^ 2 * paperLog (((n : ℝ) / s) / δ)) :=
  table3_row2_structural_compiled_with pureShotLibrary hn hne H hlam hε hL hd hd'

end WUP.FermionicPool

