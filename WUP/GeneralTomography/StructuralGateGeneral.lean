import WUP.GeneralTomography.StructuralGatePoly
import WUP.GeneralTomography.StructuralMain2Finite

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000


/-- Theorem 2 for a fixed finite input evaluator and description polynomial.
All levels use the same finite-response algorithm in both branches. The
input charge includes every machine clock and answer table. The upper bound
allows rebuilding even the reusable samplers on every repetition. -/
theorem thm_main_general_source (D : InputModel) :
    ∃ (C : ℝ) (d A b : ℕ), 1 ≤ C ∧
    ∀ {n M : ℕ} {a : Fin M → ℕ} {S : ℕ} {ε δ : ℝ} (hn : 1 ≤ n) (hM : 1 ≤ M),
      1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c E (min ε (1/2)) →
      (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
      let η := min ε (1/2)
      let R := h3Size M n S η
      let H := 11 * paperLog ((M : ℝ) / δ)
      let post := structuralAmpPost M (8 * paperLog ((M : ℝ) / ε)) δ
      let L := C * (((n : ℝ) + 1) * M * S / η)^d
      let G := retainedRunCost unconditionalFiniteSynthSpec n M S η
      let W := main2WorkPoly unconditionalFiniteSynthSpec C d n M S (1 / ε) (paperLog (1 / δ))
      let F := fun i => (E i).padToBudget
      Main2FiniteResult hn hM F O ε δ C d ∧
      (∀ j (s : SpaceFiniteLevel (ε:=η) F O 1 j),
        IsFiniteSampler j s → IsSourceSampler D.machine (fun i => (c i).pad) j s) ∧
      h3TotalCap R + D.work c 1 η ≤ A*(R+1)^b ∧
      ∀ s : FiniteH3Samplers F O η, (∀ j, IsFiniteSamplerWithZ j (s j)) →
      let cache := (∑ j : Fin (peelingLevels η), (levelCacheCost F 1 j +
        peelingStages M 1 (peelingLevels η - 1 - j.val) *
          finiteAccTotal M (2^(s j).base.q_D) 1 j.val (peelingLevels η - 1 - j.val)
            ((finiteAccR M n S η)^2)))
      (H * G + post + H * ((h3GenerationWork s + D.work c 1 η : ℕ) : ℝ) ≤
        W + H * ((A*(R+1)^b : ℕ) : ℝ)) ∧
      ∀ g : ℝ, g ≤ L →
        H * (L + peelingDispatchCost M (peelingLevels η) L) + post +
          H * (16 * g + ((cache + D.work c 1 η : ℕ) : ℝ)) ≤
        W + H * (16 * L + ((A*(R+1)^b : ℕ) : ℝ)) := by
  obtain ⟨C,d,hC,hmain⟩ := thm_main_general_finite_varying_ancillas
  have hp : Poly h3TotalCap := h3TotalCap_poly
  obtain ⟨A,b,hpoly⟩ := hp.add D.cap_poly
  refine ⟨C,d,A,b,hC,?_⟩
  intro n M a S ε δ hn hM hS he he1 hd hd1 c E O h hz η R H post L G W F
  have hm := hmain hn hM hS he he1 hd hd1 E O hz
  obtain ⟨hη,hη1,hme⟩ := structural_eps_min hM he
  have hw := h.work_le hM hS hη hη1 hme (k_q:=1) le_rfl (by omega) hz
  have hw' : h3TotalCap R + D.work c 1 η ≤ A*(R+1)^b :=
    (Nat.add_le_add_left hw (h3TotalCap R)).trans (hpoly R)
  have hcast (g : ℕ) (hg : g ≤ h3GenerationCap R) :
      ((g + D.work c 1 η : ℕ) : ℝ) ≤ ((A*(R+1)^b : ℕ) : ℝ) :=
    Nat.cast_le.mpr ((Nat.add_le_add_right (show g ≤ h3TotalCap R from hg.trans (Nat.le_add_left _ _)) _).trans hw')
  refine ⟨hm,fun _ _ hs => h.samplers hs,hw',?_⟩
  intro s hs cache
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (zero_le_one.trans (paperLog_ge_one _))
  have hg := h3GenerationWork_le hM le_rfl hS hη hη1 hme (InputModel.norm_of_zero hz)
    (fun i => (zeroBlock_padToBudget _).trans (hz i)) s hs
  have hc : cache ≤ h3GenerationWork s := by
    apply Finset.sum_le_sum
    intro j _
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact ⟨add_le_add hm.2.2.1.1 (mul_le_mul_of_nonneg_left (hcast _ hg) hH),
    fun g hgl => add_le_add hm.2.2.1.2 (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hgl (by norm_num)) (hcast _ (hc.trans hg))) hH)⟩

end WUP.GeneralTomography
