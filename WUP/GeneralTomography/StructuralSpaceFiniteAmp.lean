import WUP.GeneralTomography.StructuralSpaceFiniteRun
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations
open scoped Matrix.Norms.L2Operator

def FiniteSpaceResult (cert : SpaceStageProperty) {n M a S k_q : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hk : 1 ≤ k_q)
    (circs : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (ε δ C : ℝ) (d : ℕ) (batch copies width : ℝ) : Prop :=
  let η := min ε (1/2)
  let J := peelingLevels η
  let L := C * (((n : ℝ) + 1) * M * S / η)^d
  let D := ⌊L⌋₊
  ∃ (B : ℕ) (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D)),
    (B : ℝ) ≤ batch ∧
    (∃ T : ResetFreshTree n B (Fin J → PeelingSigns M),
      (∃ G, G ≤ L ∧ SpaceFiniteTrace cert (ε:=η) hn hM hk circs O T G) ∧
      T.BoundsR (spaceCopyRate M (2^k_q) η) L (C * spaceWidthRate n M S (2^k_q) η) L ∧
      ∀ ρ, ∀ E : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred E],
        probEvent ((peelingRun M J D P).protocolLaw ρ) E = probEvent (T.law ρ) E) ∧
    StructuralAmpResult (peelingRun M J D P) O ε δ copies
      (11 * paperLog ((M : ℝ)/δ) * L)
      (11 * paperLog ((M : ℝ)/δ) * (L + peelingDispatchCost M J L) +
        structuralAmpPost M (8 * paperLog ((M : ℝ)/ε)) δ) width

def FiniteSpaceBounds (cert : SpaceStageProperty) (C : ℝ) (d : ℕ) : Prop :=
  ∀ {n M a S k_q : ℕ} {ε δ : ℝ},
    ∀ (hn : 1 ≤ n) (hM : 1 ≤ M), a ≤ S → 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ (hk : 1 ≤ k_q), 2 ^ k_q ≤ max 2 M →
    ∀ (O : Fin M → HermitianMat (QubitVec n) ℂ), (∀ i, ‖(O i).mat‖ ≤ 1) →
    ∀ (circs : Fin M → LocalGateCircuitDesc a n S),
    (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
    let q : ℕ := 2 ^ k_q
    FiniteSpaceResult cert hn hM hk circs O ε δ C d (4 * spaceBatchRate M q ε)
      (spaceAmplifiedCopies M q ε δ) (C * (4 * spaceWidthRate n M S q ε))

theorem amplify_recorded_peeling_run {n M J B : ℕ} {ε ε' δ C L Q : ℝ}
    (hM : 1 ≤ M) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hεle : ε' ≤ ε)
    (T : ResetFreshTree n B (Fin J → PeelingSigns M))
    (hT : T.BoundsR C L Q L)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hf : ∀ ρ : MState (QubitVec n), probEvent (T.law ρ)
      (fun traj => ∃ i : Fin M, ε' < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ)^2)) :
    let D := ⌊L⌋₊
    ∃ P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D),
      (∀ ρ, ∀ E : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred E],
        probEvent ((peelingRun M J D P).protocolLaw ρ) E = probEvent (T.law ρ) E) ∧
      StructuralAmpResult (peelingRun M J D P) O ε δ (11 * paperLog ((M : ℝ)/δ) / paperLog M * C)
        (11 * paperLog ((M : ℝ)/δ) * L)
        (11 * paperLog ((M : ℝ)/δ) * (L + peelingDispatchCost M J L) + structuralAmpPost M J δ) Q := by
  intro D
  obtain ⟨P,hc,hg,hq,hb,hlaw⟩ := lower_peeling_run T hT
  obtain ⟨hc',hg',hw',hq',ho⟩ := peelingRun_bounds (M := M) (J := J) (D := D) P
  refine ⟨P,hlaw,structural_amplify hM hδ0 hδ1 hεle _ O
    (fun τ => (Nat.cast_le.mpr (hc' τ)).trans hc)
    (fun τ => (Nat.cast_le.mpr (hg' τ)).trans hg) ?_
    (fun τ => (Nat.cast_le.mpr (hq' τ)).trans hq) ho ?_⟩
  · intro τ
    refine (Nat.cast_le.mpr (hw' τ)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hg hb
  · intro ρ
    rw [hlaw]
    exact hf ρ

theorem finite_space_amplified {cert : SpaceStageProperty} {C : ℝ} {d : ℕ}
    (hC : 1 ≤ C) (one : SpaceFiniteOne cert C d) : FiniteSpaceBounds cert C d := by
  intro n M a S k ε δ hn hM haS hS he he1 hd hd1 hk hk' O hO circs hz
  obtain ⟨he',he1',h2⟩ := structural_eps_min hM he
  obtain ⟨B,T,htree,hb,ht,hf⟩ := one hn hM haS hS he' he1' h2 hk hk' O hO circs hz
  obtain ⟨P,hlaw,hP⟩ := amplify_recorded_peeling_run hM hd hd1 (min_le_left ε (1/2)) T ht O hf
  obtain ⟨hbatch,hcopies,hwidth⟩ := spaceRates_clamped (n := n) (M := M) (S := S) (δ := δ) hk he he1
  exact ⟨B,P,hb.trans hbatch,⟨T,htree,ht,hlaw⟩,hP.mono hcopies le_rfl
    (add_le_add le_rfl (structuralAmpPost_le hM he he1))
    (mul_le_mul_of_nonneg_left hwidth (zero_le_one.trans hC))⟩


theorem FiniteSpaceBounds.structural {cert : SpaceStageProperty} {C : ℝ} {d : ℕ}
    (h : FiniteSpaceBounds cert C d) : StructuralSpaceBounds C d := by
  intro n M a S k ε δ hn hM haS hS he he1 hd hd1 hk hk' O hO circs hz
  obtain ⟨B,P,hb,_,hP⟩ := h hn hM haS hS he he1 hd hd1 hk hk' O hO circs hz
  exact ⟨B,P,hb,hP⟩

theorem finite_space_of_plan (cert : SpaceStageProperty) (plan : SpaceStagePlan cert) :
    ∃ C d, 1 ≤ C ∧ FiniteSpaceBounds cert C d := by
  obtain ⟨C,d,hC,h⟩ := spaceFiniteOne_of_plan cert plan
  exact ⟨C,d,hC,finite_space_amplified hC h⟩

end WUP.GeneralTomography

