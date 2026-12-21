import WUP.Foundations.SKTraceComplex

/-! # Trace of the diagonal phase extraction in finite Givens elimination -/

namespace WUP.Foundations.SKTrace

open Matrix

def tNormUnitC (B : ℕ) (z_hat : FPC) : Calc FPC :=
  (tcNormSqC B z_hat).bind fun nsq =>
  (tSqrtC B nsq).bind fun r =>
  tcDivRealC B z_hat r

@[simp] theorem tNormUnitC_raw (B : ℕ) (z_hat : FPC) :
    (tNormUnitC B z_hat).raw = fpNormUnitC B z_hat := by
  simp only [tNormUnitC, fpNormUnitC, Calc.bind_raw, tcNormSqC_raw, tSqrtC_raw, tcDivRealC_raw]

def kNormUnit : ℕ := 5 * kcNormSq + kcDivReal * (4 * kcNormSq) + 2

theorem kNormUnit_pos : 0 < kNormUnit := by unfold kNormUnit; omega

theorem tNormUnitC_bound {B w : ℕ} {z_hat : FPC} (hw : B < w) (hz : CFit w z_hat) :
    (tNormUnitC B z_hat).price ≤ kNormUnit * w ∧
    CFit (kNormUnit * w) (fpNormUnitC B z_hat).val := by
  obtain ⟨hn, hn'⟩ := tcNormSqC_bound hw hz
  have h1 : w ≤ kcNormSq * w := Nat.le_mul_of_pos_left w kcNormSq_pos
  obtain ⟨hr, hr'⟩ := tSqrtC_bound (hw.trans_le h1) hn'
  have h2 : w ≤ 4 * (kcNormSq * w) := by omega
  obtain ⟨hd, hd'⟩ := tcDivRealC_bound (hw.trans_le h2) (hz.mono h2) hr'
  constructor
  · simp only [tNormUnitC, Calc.bind_price, tcNormSqC_raw, tSqrtC_raw, kNormUnit,
      Nat.add_mul, Nat.mul_assoc]
    omega
  · simp only [fpNormUnitC, SynthComp.bind_val]
    apply hd'.mono
    simp only [kNormUnit, Nat.add_mul, Nat.mul_assoc]
    omega

/-- At step k, allow a full matrix traversal for lookup, N list cells for copying
the prefix (of length k < N), and B bits for constructing the fixed-point one. -/
def tDiagDecompAuxC {N : ℕ} (hN : 2 ≤ N) (B : ℕ) (D_hat : Matrix (Fin N) (Fin N) FPC) :
    (k : ℕ) → k ≤ N → Calc (List (FPTwoLevel N))
  | 0, _ => Calc.pure []
  | k + 1, hk =>
      (tDiagDecompAuxC hN B D_hat k (Nat.le_of_succ_le hk)).bind fun rest =>
      (tNormUnitC B (D_hat ⟨k, hk⟩ ⟨k, hk⟩)).bind fun u_k =>
      let tl : FPTwoLevel N :=
        if hk0 : k = 0 then
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp at hv; omega,
            !![u_k, fpcZero; fpcZero, fpcOne B]⟩
        else
          ⟨⟨0, by omega⟩, ⟨k, hk⟩, fun h => hk0 (congrArg Fin.val h).symm,
            !![fpcOne B, fpcZero; fpcZero, u_k]⟩
      Calc.tick (N * N + N + B) (Calc.pure (rest ++ [tl]))

@[simp] theorem tDiagDecompAuxC_raw {N : ℕ} (hN : 2 ≤ N) (B : ℕ)
    (D_hat : Matrix (Fin N) (Fin N) FPC) (k : ℕ) (hk : k ≤ N) :
    (tDiagDecompAuxC hN B D_hat k hk).raw = fpDiagDecompAuxC hN B D_hat k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [tDiagDecompAuxC, fpDiagDecompAuxC, Calc.bind_raw, Calc.tick_raw,
      Calc.pure_raw, ih, tNormUnitC_raw]

def kDiagDecompAux (N k : ℕ) : ℕ := k * (N * N + N + kNormUnit + 6) + 1

theorem kDiagDecompAux_pos (N k : ℕ) : 0 < kDiagDecompAux N k := Nat.succ_pos _

theorem tDiagDecompAuxC_bound {N B w k : ℕ} {D_hat : Matrix (Fin N) (Fin N) FPC}
    (hN : 2 ≤ N) (hk : k ≤ N) (hw : B < w) (hD : MFit w D_hat) :
    (tDiagDecompAuxC hN B D_hat k hk).price ≤ kDiagDecompAux N k * w ∧
    ∀ g ∈ (fpDiagDecompAuxC hN B D_hat k hk).val, TFit (kDiagDecompAux N k * w) g := by
  induction k with
  | zero =>
    simp only [tDiagDecompAuxC, fpDiagDecompAuxC, Calc.pure_price, SynthComp.pure_val,
      List.not_mem_nil, false_implies, implies_true, and_true, kDiagDecompAux, zero_mul,
      zero_add, one_mul]
    omega
  | succ k ih =>
    obtain ⟨hp, hf⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hn, hu⟩ := tNormUnitC_bound hw (hD ⟨k, hk⟩ ⟨k, hk⟩)
    have heq : kDiagDecompAux N (k+1) * w =
        kDiagDecompAux N k * w + (N * N + N) * w + kNormUnit * w + 6 * w := by
      unfold kDiagDecompAux
      ring
    constructor
    · simp only [tDiagDecompAuxC, Calc.bind_price, Calc.tick_price, Calc.pure_price]
      have := Nat.le_mul_of_pos_right (N * N + N) (show 0 < w by omega)
      omega
    · intro g hg
      simp only [fpDiagDecompAuxC, SynthComp.bind_val, SynthComp.pure_val,
        List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact (hf g hg).mono (by omega)
      have hunit := hu.mono (show kNormUnit * w ≤ kDiagDecompAux N (k+1) * w by omega)
      have hone := CFit.one (show B < kDiagDecompAux N (k+1) * w by omega)
      split <;> intro i j <;> fin_cases i <;> fin_cases j <;>
        first | exact hunit | exact hone | exact CFit.zero _

end WUP.Foundations.SKTrace
