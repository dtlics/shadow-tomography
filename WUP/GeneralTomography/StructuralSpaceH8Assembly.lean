import WUP.GeneralTomography.StructuralSpaceH8Rates
import WUP.GeneralTomography.StructuralResetLowering
import WUP.GeneralTomography.CompiledEffectsPeeling

/-! # Assembly of H.8 and specialization to binary bins -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

/-- Uniform one-pass bounds before amplification. -/
def StructuralSpaceOneBounds (C : ℝ) (d : ℕ) : Prop :=
  ∀ {n M a S k_q : ℕ} {ε : ℝ},
    1 ≤ n → 1 ≤ M → a ≤ S → 1 ≤ S →
    0 < ε → ε ≤ 1 → 2 ≤ (M : ℝ) / ε →
    1 ≤ k_q → 2 ^ k_q ≤ max 2 M →
    ∀ (O : Fin M → HermitianMat (QubitVec n) ℂ), (∀ i, ‖(O i).mat‖ ≤ 1) →
    ∀ (circs : Fin M → LocalGateCircuitDesc a n S),
    (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * S / ε
    ∃ (B : ℕ) (T : ResetFreshTree n B (Fin J → PeelingSigns M)),
      (B : ℝ) ≤ spaceBatchRate M q ε ∧
      T.BoundsR (spaceCopyRate M q ε) (C * P^d) (C * spaceWidthRate n M S q ε) (C * P^d) ∧
      ∀ ρ : MState (QubitVec n), probEvent (T.law ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ)^2)

/-- A single realized reset program is used on each repetition. The program's
output is a block of signed decisions on wires, with no numerical decoding
until the fixed-point postprocessor at the end. -/
def StructuralFreshResult {n M : ℕ} (S : ℕ) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (ε δ C : ℝ) (d : ℕ) (batch copies width : ℝ) : Prop :=
  let η := min ε (1/2)
  let J := peelingLevels η
  let L := C * (((n : ℝ) + 1) * M * S / η)^d
  let D := ⌊L⌋₊
  ∃ (B : ℕ) (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D)),
    (B : ℝ) ≤ batch ∧
    StructuralAmpResult (peelingRun M J D P) O ε δ copies
      (11 * paperLog ((M : ℝ)/δ) * L)
      (11 * paperLog ((M : ℝ)/δ) * (L + peelingDispatchCost M J L) +
        structuralAmpPost M (8 * paperLog ((M : ℝ)/ε)) δ) width

def StructuralSpaceBounds (C : ℝ) (d : ℕ) : Prop :=
  ∀ {n M a S k_q : ℕ} {ε δ : ℝ},
    1 ≤ n → 1 ≤ M → a ≤ S → 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    1 ≤ k_q → 2 ^ k_q ≤ max 2 M →
    ∀ (O : Fin M → HermitianMat (QubitVec n) ℂ), (∀ i, ‖(O i).mat‖ ≤ 1) →
    ∀ (circs : Fin M → LocalGateCircuitDesc a n S),
    (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
    let q : ℕ := 2 ^ k_q
    StructuralFreshResult S O ε δ C d (4 * spaceBatchRate M q ε)
      (spaceAmplifiedCopies M q ε δ) (C * (4 * spaceWidthRate n M S q ε))

lemma structural_eps_min {M : ℕ} {ε : ℝ} (hM : 1 ≤ M) (he : 0 < ε) :
    0 < min ε (1/2) ∧ min ε (1/2) ≤ 1 ∧ 2 ≤ (M : ℝ) / min ε (1/2) := by
  have h : 0 < min ε (1/2) := lt_min he (by norm_num)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨h, (min_le_right _ _).trans (by norm_num), (le_div_iff₀ h).mpr
    (by linarith [min_le_right ε (1/2)])⟩

theorem structural_space_amplified {C : ℝ} {d : ℕ}
    (hC : 1 ≤ C) (one : StructuralSpaceOneBounds C d) : StructuralSpaceBounds C d := by
  intro n M a S k ε δ hn hM haS hS he he1 hd hd1 hk hk' O hO circs hz
  obtain ⟨he',he1',h2⟩ := structural_eps_min hM he
  obtain ⟨B,T,hb,ht,hf⟩ := one hn hM haS hS he' he1' h2 hk hk' O hO circs hz
  obtain ⟨P,hP⟩ := amplify_peeling_run hM hd hd1 (min_le_left ε (1/2)) T ht O hf
  obtain ⟨hbatch,hcopies,hwidth⟩ := spaceRates_clamped (n := n) (M := M) (S := S) (δ := δ) hk he he1
  exact ⟨B,P,hb.trans hbatch,hP.mono hcopies le_rfl
    (add_le_add le_rfl (structuralAmpPost_le hM he he1))
    (mul_le_mul_of_nonneg_left hwidth (zero_le_one.trans hC))⟩

theorem structural_space_binary {C : ℝ} {d : ℕ} (space : StructuralSpaceBounds C d)
    {n M a S : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (circs : Fin M → LocalGateCircuitDesc a n S)
    (hz : ∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) :
    StructuralFreshResult S O ε δ C d
      (4 * spaceBatchCoeff * paperLog M ^ 2 / ε ^ 2)
      (176 * spaceCopyCoeff * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2)
      (C * (4 * ((S : ℝ) + (n : ℝ) * paperLog M ^ 2 / ε ^ 2))) := by
  obtain ⟨hb,hc,hq⟩ := spaceRates_binary n M S ε δ
  rw [← hb, ← hc, ← hq]
  exact space hn hM haS hS he he1 hd hd1 (k_q := 1) le_rfl
    (by rw [pow_one]; exact le_max_left _ _) O hO circs hz

end WUP.GeneralTomography
