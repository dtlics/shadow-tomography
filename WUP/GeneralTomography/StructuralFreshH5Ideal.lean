import WUP.GeneralTomography.SharpFreshH5
import WUP.GeneralTomography.IndexedCoherentEffect

/-! # The ideal fresh law for the actual evaluated finite samplers -/

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix Matrix.Norms.L2Operator
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

def freshIdealProcessOfRealized {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (S_of : (j : Fin (peelingLevels ε)) →
      RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) : ProbDistribution (Fin (peelingLevels ε) → PeelingSigns M) :=
  let J := peelingLevels ε
  let q := 2 ^ k_q
  have hq2 : 2 ≤ q := Nat.le_self_pow (by omega) 2
  pathLaw J (fun j hist => markovChainLaw (fun _ => true)
    (peelingStages M k_q (J - 1 - j.val)) (fun k σ =>
      freshIdealStageLaw hM q (peelingX M (J - 1 - j.val)) hq2
        (peelingX_ge_bounds M (J - 1 - j.val)).2.2
        (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
        (S_of j).V_real (S_of j).hV_u (S_of j).z
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ ρ))

private lemma realizedFreshIdealStageLaw_contract {n M L K D : ℕ} {w : ℝ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hw0 : 0 < w) (hw2 : w ≤ 2) (q X : ℕ) (hq2 : 2 ≤ q) (hX256 : 256 ≤ X) (hXM : M ≤ X)
    (hK_bd : 256 * Real.logb 2 (q : ℝ) ≤ (K : ℝ) * (w / (4 * ((L : ℝ) + 1))) ^ 2)
    (ρ : MState (QubitVec n)) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup _ ℂ)
    (z : Fin D → ℝ)
    (hcp : ∀ i : Fin M, ∃ π : ProbDistribution (Fin D × (Fin K → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (K : ℝ)) < |z p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (hΔ : Δ = w / (4 * ((L : ℝ) + 1))) (k : ℕ) (σ : PeelingSigns M) :
    let p_read : Fin M → ProbDistribution (Fin D) := fun i => (samplerPOVM (V i) (hV i)).measure (ρ ⊗ᴹ^ K)
    probExpect (freshIdealStageLaw hM q X hq2 hXM (by omega) V hV z p_mid Δ k σ ρ)
      (fun σ' => stagePotential p_read z p_mid Δ (k + 1) (signsToReal σ')) ≤
      stagePotential p_read z p_mid Δ k (signsToReal σ) / (q : ℝ) + 66 * (M : ℝ) / (X : ℝ) := by
  subst hΔ
  intro p_read
  unfold freshIdealStageLaw AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  dsimp only
  rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
    (h := fun s => stagePotential p_read z p_mid (w / (4 * ((L : ℝ) + 1))) (k + 1) (signsToReal s))]
  exact (mistake_contraction_step_fresh hM hw0 hw2 hq2 hX256 hXM hK_bd
    ρ O hO p_read z hcp p_mid k σ _
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).1)
    (fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one _ _ _ _ _) i).2)
    (fun i => compiledEffect_exp_val_eq_stageAlarmProb V hV _ _ _ _ _ _ i) _).2

/-- Exact ideal failure bound `≤ 1 / (10 M²)` for the public named `freshIdealProcessOfRealized`. -/
theorem thm_freshIdealProcessOfRealized_fail_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (hε0 : 0 < ε) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (S_of : (j : Fin (peelingLevels ε)) →
      RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (ρ : MState (QubitVec n)) :
    probEvent (freshIdealProcessOfRealized hM hkq O fsk C S_of ρ)
      (fun traj => ∃ i : Fin M, ε < |peelingMidAt (peelingLevels ε) traj i - ρ.exp_val (O i)|) ≤
      1 / (10 * (M : ℝ) ^ 2) := by
  unfold freshIdealProcessOfRealized
  have hq2 : 2 ≤ 2 ^ k_q := Nat.le_self_pow (by omega) 2
  let p_read : (j : Fin (peelingLevels ε)) → Fin M → ProbDistribution (Fin (2 ^ (S_of j).q_D)) := fun j i =>
    (samplerPOVM ((S_of j).V_real i) ((S_of j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (peelingLevels ε - 1 - j.val))
  refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
    ρ O hO (fun j => Fin (2 ^ (S_of j).q_D)) p_read (fun j => (S_of j).z)
    (fun j => (S_of j).hcouple ρ)
    (fun j hist k σ => freshIdealStageLaw hM (2 ^ k_q) (peelingX M (peelingLevels ε - 1 - j.val)) hq2
      (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (peelingLevels ε - 1 - j.val)).2.1; omega)
      (S_of j).V_real (S_of j).hV_u (S_of j).z
      (peelingMidAt j.val hist) (peelingDelta M k_q j.val (peelingLevels ε - 1 - j.val)) k.val σ ρ) ?_
  intro j hist k σ
  let l := peelingLevels ε - 1 - j.val
  have hw := peelingLevels_width_bounds hε0 j.isLt
  have hX_bd := peelingX_ge_bounds M l
  have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hK_bd' : 256 * Real.logb 2 ((2 ^ k_q : ℕ) : ℝ) ≤
      (peelingK M k_q j.val l : ℝ) * (peelingWidth j.val / (4 * ((peelingStages M k_q l : ℝ) + 1))) ^ 2 := by
    simpa only [peelingDelta] using hK_bd.2.1
  exact realizedFreshIdealStageLaw_contract (L := peelingStages M k_q l) hM hw.2.1 hw.2.2
    (2 ^ k_q) (peelingX M l) hq2 hX_bd.2.1 hX_bd.2.2 hK_bd' ρ O hO (S_of j).V_real (S_of j).hV_u (S_of j).z
    ((S_of j).hcouple ρ) (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) rfl k.val σ

end WUP.GeneralTomography
