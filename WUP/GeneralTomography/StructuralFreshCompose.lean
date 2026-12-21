import WUP.GeneralTomography.StructuralFreshH5Bind
import WUP.GeneralTomography.StructuralFreshH5Ideal

/-! # Peeling with physical stages -/

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix Matrix.Norms.L2Operator
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

theorem freshTree_compose {n M a S k_q B : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (S_of : (j : Fin (peelingLevels ε)) →
      RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (c g d : Fin (peelingLevels ε) → ℝ) (Q : ℝ) (hQ : 0 ≤ Q) :
    let J := peelingLevels ε
    let q := 2 ^ k_q
    let L := fun j : Fin J => peelingStages M k_q (J - 1 - j.val)
    have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
    let K := fun (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (L j)) (σ : PeelingSigns M) =>
      freshIdealStageLaw hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_of j).V_real (S_of j).hV_u (S_of j).z
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ
    (∀ j hist k σ, ∃ t : FreshTree n B (PeelingSigns M),
      t.BoundsR (c j) (g j) Q (d j) ∧ ∀ ρ, tvDist (t.law ρ) (K j hist k σ ρ) ≤ stageTVBudget M k_q ε j) →
    ∃ t : FreshTree n B (Fin J → PeelingSigns M),
      t.BoundsR (∑ j, (L j : ℝ) * c j) (∑ j, (L j : ℝ) * g j) Q (∑ j, (L j : ℝ) * d j) ∧
      ∀ ρ, tvDist (t.law ρ) (freshIdealProcessOfRealized hM hkq O fsk C S_of ρ) ≤
        1 / (20 * (M : ℝ) ^ 2) := by
  intro J q L hq2 K hs
  choose stage hb htv using hs
  let lvl := fun (j : Fin J) (hist : Fin j.val → PeelingSigns M) =>
    FreshTree.iterStage (fun _ => true) (L j) (stage j hist)
  refine ⟨FreshTree.iterLevels J lvl, ?_, ?_⟩
  · refine FreshTree.BoundsR.iterLevels J lvl (fun j => (L j : ℝ) * c j)
      (fun j => (L j : ℝ) * g j) (fun j => (L j : ℝ) * d j) hQ ?_
    intro j hist
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      FreshTree.BoundsR.iterStage (fun _ => true) (L j) (stage j hist)
        (fun _ => c j) (fun _ => g j) (fun _ => d j) hQ (hb j hist)
  · intro ρ
    refine (FreshTree.tvLe_iterLevels J lvl
      (fun j hist ω => markovChainLaw (fun _ => true) (L j) (fun k σ => K j hist k σ ω))
      (fun j => (L j : ℝ) * stageTVBudget M k_q ε j) ?_ ρ).trans
      (sum_stageTVBudget_le hM hkq hkq_le)
    intro j hist ω
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      FreshTree.tvLe_iterStage (fun _ => true) (L j) (stage j hist) (K j hist)
        (fun _ => stageTVBudget M k_q ε j) (htv j hist) ω

end WUP.GeneralTomography
