import WUP.GeneralTomography.StructuralSpaceH8Widths
import WUP.GeneralTomography.StructuralSpaceH8PilotBounds
import WUP.GeneralTomography.StructuralSpaceFeedback
import WUP.GeneralTomography.StructuralSpacePilot
import WUP.GeneralTomography.StructuralSpacePeel
import WUP.GeneralTomography.StructuralSpaceShotBounds

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

def SpaceShotSpec (fsk : FiniteSynthSpec) : Prop :=
    ∃ D : ℕ, ∀ {n M k_q X K B a_C a_E q_M : ℕ} [NeZero M]
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X) (hKB : K ≤ B)
    (j_t : Fin X) (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1)
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + K*n)))
    (w_E : List (CliffordTGate (a_E + (q_M + K*n))))
    (C : HermitianMat (Fin K → QubitVec n) ℂ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hUC : (zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C))).IsHermitian)
    (hUE :
      let eAD := (Equiv.prodCongr (qubitVecEquivFin q_M).symm (batchFlatEquiv K n)).trans (splitAddEquiv q_M (K*n))
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + K*n)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0)
    (QEQ R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hQEQ : ∀ i, (QEQ i).mat = (hermPow C j_t.val).mat * (E i).mat * (hermPow C j_t.val).mat)
    (hR_eq : ∀ i, R' i = (1 / 2 : ℝ) • QEQ i)
    (hD_eq : ∀ i, D' i = (1 / 4 : ℝ) • QEQ i)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (step_k : Fin ((mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M (2 ^ k_q) X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1))
    (yp : Fin step_k.val → Fin M → ℝ)
    (hyp : ∀ j i, |yp j i| ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * (X : ℝ) ^ 3)
    (R : ℝ),
    let q : ℕ := 2 ^ k_q
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    let S := hashedFeedbackSpec (W := W) hM
      (by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; omega) hX R' D' hD_ge
    let Lk := hashedStepSlots n K M q X W step_k.val
    let kk := hashedStepBins n K M q X W step_k.val
    ‖zeroBlock (reindexMat (pilotDataLayout a_C K n) (evalCliffordTWord w_C)) - C.mat‖ ≤
      slotCostDelta n K M q X W (ξ_stage/2) →
    1024 ≤ R → fsk.constC ≤ R → (M : ℝ) ≤ R → (q : ℝ) ≤ R → (X : ℝ) ≤ R →
    2 / ξ_stage ≤ R → (Lk : ℝ) ≤ R → (kk : ℝ) ≤ R → (w_C.length : ℝ) ≤ R →
    (w_E.length : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R → (K : ℝ)*n ≤ R →
    (hashedPCell n K M q X W ξ_stage : ℝ) ≤ R →
    ∃ T : ResetFreshTree n B (S.ShotVal step_k.val),
      T.BoundsR K (R^D) ((K:ℝ)*n + 4*kk + 100*((a_C:ℝ) + q_M + counterBits (2*j_t.val+1) +
        paperLog (max 2 ((M:ℝ)*X*q/((ξ_stage/2)/4))))) (R^D) ∧
      ∀ ρ, tvDist (T.law ρ) ((S.oneShotProto step_k yp).protocolLaw (ρ ⊗ᴹ^ K)) ≤
        ξ_stage / (hashedBTotal n K M q X W : ℝ)

theorem spaceStageOfShot (fsk : FiniteSynthSpec) (hshot : SpaceShotSpec fsk) :
    ∃ D : ℕ, ∀ {n M a S k_q B : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M:ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (j : Fin (peelingLevels ε))
    (r : FreshLevelSampler (ε:=ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M) (R : ℝ),
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    let K := peelingK M k_q j.val l
    let q : ℕ := 2^k_q
    let ξ := stageTVBudget M k_q ε j
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    K ≤ B → (2:ℝ)^200 ≤ R → fsk.constC ≤ R → (M:ℝ) ≤ R → (q:ℝ) ≤ R → (X:ℝ) ≤ R →
    1/ξ ≤ R → (n:ℝ) ≤ R → (K:ℝ) ≤ R → (a_C:ℝ) ≤ R →
    (2:ℝ)^r.base.q_M ≤ R →
    ((2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
      (108 * (r.base.q_M + r.base.q_D) + 96) : ℕ) : ℝ) ≤ R → ξ < 1 →
    ∃ T : ResetFreshTree n B (PeelingSigns M),
      T.BoundsR (spaceRunStageCopies M k_q j.val l) (R^D)
        (spaceH8WidthCoeff * spaceWidthRate n M S q ε) (R^D) ∧
      ∀ ρ, tvDist (T.law ρ) (spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
        (spaceTreeX_ge M l) r.base.V_real r.base.hV_u r.base.z p_mid Δ k σ ρ) ≤ ξ := by
  obtain ⟨d,hslot⟩ := hshot
  obtain ⟨e,hpil⟩ := pilotCost_bounds fsk
  let u := 100+e
  let v := 100+u*d
  refine ⟨max e v + 1, ?_⟩
  intro n M a S k_q B ε hn hM hS hε0 hε1 hMeps2 hkq hkq_le C O hO j r p_mid Δ k σ R
    l X K q ξ a_C hKB hR hf hMR hqR hXR hiR hnR hKR haR hqMR hIR hξ1
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
  have hX : 2^12*M^3 ≤ X := spaceTreeX_ge M l
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by norm_num)
  let : NeZero M := ⟨by omega⟩
  let : NeZero X := ⟨by omega⟩
  have hq : 2 ≤ q := Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hkq
  have hξ : 0 < ξ := stageTVBudget_pos hM hkq hkq_le j
  have hR4 : 4096 ≤ R := by linarith only [hR]
  have hR1 : 1 ≤ R := by linarith only [hR4]
  have hR' : R ≤ R^u := le_self_pow₀ hR1 (by unfold u; omega)
  have hu := pow_le_pow_right₀ hR1 (show 100 ≤ u by unfold u; omega)
  let Y := spaceH8WidthCoeff * spaceWidthRate n M S q ε
  have hwidth := spaceH8Widths hn hM hS hε0 hε1 hMeps2 hkq hkq_le hO j r
  have hY : 0 ≤ Y := (Nat.cast_nonneg _).trans hwidth.1
  let acc := stageAccTable r.base.z p_mid Δ k σ
  have hacc : ∀ i y, acc i y ≤ 2^0 := stageAccTable_le_one _ _ _ _ _
  let E := fun i => compiledEffect (b:=0) r.base.V_real r.base.hV_u acc i
  have hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds _ _ _ hacc i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds _ _ _ hacc i).2
  let P := ((M : ℝ)⁻¹) • ∑ i, E i
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hP0 : 0 ≤ P := by
    dsimp only [P]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hP1 : P ≤ 1 := by
    dsimp only [P]; rw [HermitianMat.le_iff]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) =
          (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMposR.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMposR.le)
  have getPilot := fun (W : ℝ) => hpil (W:=W) (I:=r.base.w_idx.length)
    (q_M:=r.base.q_M) (q_D:=r.base.q_D) hM hkq hX hξ hR4 hf hMR hqR hXR hiR hnR hKR haR hqMR hIR
  obtain ⟨p,c,hp,hc,_,_,hcost⟩ := getPilot 0
  obtain ⟨w,hL,_,hz⟩ := exists_pilotLCU r hM p hp acc hacc
  obtain ⟨T,hT,hTtv⟩ := exists_pilotTree hKB hX1 k_q fsk c hc w P hP0 hP1 hz
  obtain ⟨hG,hD,hTV⟩ := hcost _ hL
  rw [Nat.cast_mul] at hG hD
  have hTb := hT.mono le_rfl hG hwidth.1 hD
  obtain ⟨w_E,hLE,hUEreal⟩ := exists_pilotE r acc hacc
  let A := hashedCHash * (q:ℝ)^2 * ((Nat.clog 2 (X^2):ℝ)+1)^3
  let R' := fun (t : Fin X) i => filteredEffect (hermPow (1-P) t.val) (E i)
  let D' := fun (t : Fin X) i => (1/2:ℝ) • R' t i
  let U_E := effectBlockEnc r.base.V_real acc true
  let U_Ec := effectBlockEnc r.base.V_real acc false
  have hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary r.base.V_real r.base.hV_u acc true i
  have hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary r.base.V_real r.base.hV_u acc false i
  have hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat := fun i => effectBlockEnc_true_zeroBlock r.base.V_real r.base.hV_u acc hacc i
  have hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat := fun i => effectBlockEnc_false_zeroBlock r.base.V_real r.base.hV_u acc hacc i
  have hDge : ∀ t i, R' t i ^ 2 ≤ D' t i := fun t =>
    (filteredEffect_bounds_of_blockEnc (t := t.val) hM E hE0 hE1 U_E U_Ec hUE hUEc hUE_zb hUEc_zb).2
  let W := fun (t : Fin X) => (M:ℝ) / ((t.val+1:ℕ):ℝ)
  let F := fun t => hashedFeedbackSpec (W:=W t) hM hq hX (R' t) (D' t) (hDge t)
  let law := fun t (ρ : MState (QubitVec n)) =>
    (protoMapOut (nextPeelingSigns σ) ((F t).estProto (hashedUStar n K M q X (W t)))).protocolLaw (ρ ⊗ᴹ^ K)
  have hfb : ∀ t, ∃ U : ResetFreshTree n B (PeelingSigns M),
      U.BoundsR (A*K) (R^v) Y (R^v) ∧ ∀ ρ, tvDist (U.law ρ) (law t ρ) ≤ ξ/2 := by
    intro t
    let N := hashedBTotal n K M q X (W t)
    have hW0 : 0 ≤ W t := by unfold W; positivity
    have hWM : W t ≤ M := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ t.val + 1 by omega))
    have hs := shotSize_bounds hn hK hM hkq hX hW0 hWM hξ hξ1 hR hMR hqR hXR hiR hnR hKR
    have htot := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W t) hM hq hX
    have hnpos : 0 < (N:ℝ) := by exact_mod_cast htot.1
    obtain ⟨p',_,hp',_,hδ,hG',_⟩ := getPilot (W t)
    obtain ⟨w_C,hLC,hUC,herr⟩ := exists_pilotLCU r hM p' hp' acc hacc
    let Q := hermPow (1-P) t.val
    let QEQ := fun i => conjHerm Q (E i)
    have hR_eq : ∀ i, R' t i = (1/2:ℝ) • QEQ i := fun _ => by apply Subtype.ext; rfl
    have hD_eq : ∀ i, D' t i = (1/4:ℝ) • QEQ i := by
      intro i
      dsimp only [D']
      rw [hR_eq, smul_smul]; norm_num
    have hLC' := (Nat.cast_le (α:=ℝ) |>.mpr hLC).trans hG'
    have hLE' := (Nat.cast_le (α:=ℝ) |>.mpr hLE).trans hIR
    have he := pow_le_pow_right₀ hR1 (show e ≤ u by unfold u; omega)
    have hfb' := resetTree_feedback (F t) (hashedUStar n K M q X (W t))
      (fun _ _ _ => false) (fun _ _ _ _ h => absurd h (by decide)) (nextPeelingSigns σ)
      (Nat.cast_nonneg K) (show 0 ≤ (R^u)^d by positivity) hY (show 0 ≤ (R^u)^d by positivity)
      (fun _ => (ξ/2)/(N:ℝ)) (fun _ => by positivity) (R:=B)
      (fun step h _ => by
        obtain ⟨hcR,hkn,hprec,hLR,hkR,_⟩ := hs step.val
        rw [Nat.cast_mul] at hkn
        obtain ⟨U,hU,hUTV⟩ := hslot hM hkq hX hKB t (ξ/2) (by positivity) (by linarith only [hξ1])
          r.hqM_le (a_E := r.base.w_anc + r.base.q_D + effExtraWidth (r.base.q_M + r.base.q_D) 0)
          (a_C := a_C) (by unfold a_C lcuAncWidth; omega) w_C w_E (1-P)
          (sub_nonneg.mpr hP1) (sub_le_self _ hP0) E hE0 hE1 hUC hUEreal QEQ (R' t) (D' t)
          (fun _ => rfl) hR_eq hD_eq (hDge t) step
          ((F t).yPastOfPrefix (Nat.le_of_lt step.isLt) h)
          (fun j i => hashedStepReadout_abs_le (n:=n) (K:=K) (W:=W t) hM hq hX hW0 hWM
            (R' t) (D' t) (hDge t) ⟨j.val, lt_trans j.isLt step.isLt⟩ _ i) (R^u)
          (herr.trans hδ) ((show (1024:ℝ) ≤ R by linarith only [hR4]).trans hR') (hf.trans hR')
          (hMR.trans hR') (hqR.trans hR') (hXR.trans hR') (hprec.trans hu) (hLR.trans hu) (hkR.trans hu)
          (hLC'.trans he) (hLE'.trans hR') (haR.trans hR') (hqMR.trans hR') (hkn.trans hu) (hcR.trans hu)
        exact ⟨U,hU.mono le_rfl le_rfl (hwidth.2 t (W t) step.val) le_rfl,hUTV⟩)
    obtain ⟨U,hU,hUTV⟩ := hfb'
    let hp := mkHashedParams n K M q X (W t)
    have hsum : (∑ i : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1), (F t).B_nat i.val) = N := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (F t).B_nat k)]
      exact hashed_sum_B_nat_eq (n:=n) (K:=K) (W:=W t) hM hq hX (R' t) (D' t) (hDge t)
    have hsum' : (∑ i : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1), ((F t).B_nat i.val:ℝ)) = (N:ℝ) := by
      exact_mod_cast hsum
    have hg : (N:ℝ)*(R^u)^d ≤ R^v := by
      unfold v
      rw [pow_add R 100 (u*d), pow_mul R u d]
      exact mul_le_mul_of_nonneg_right (hs 0).2.2.2.2.2 (by positivity)
    have hna : (N:ℝ) ≤ A := htot.2.1
    rw [hsum] at hU
    refine ⟨U,hU.mono (mul_le_mul_of_nonneg_right hna (by positivity)) hg le_rfl hg, fun ρ => ?_⟩
    refine (hUTV ρ).trans_eq ?_
    have hab : ∀ {β : Type} [Fintype β] (μ : ProbDistribution β)
        (inst : DecidablePred (fun _ : β => false = true)),
        @probEvent β _ μ (fun _ => false = true) inst = 0 := fun _ _ => by unfold probEvent; simp
    rw [hab, zero_add, ← Finset.sum_mul, hsum']
    field_simp
  let cont := fun t => (hfb t).choose
  have hbound := hTb.bind (f:=cont) (fun t => (hfb t).choose_spec.1)
  have hsum : R^e + R^v ≤ R^(max e v+1) := by
    rw [pow_succ]
    have he := pow_le_pow_right₀ hR1 (le_max_left e v)
    have hv := pow_le_pow_right₀ hR1 (le_max_right e v)
    nlinarith only [he,hv,hR4,show 0 ≤ R ^ max e v by positivity]
  refine ⟨T.bind cont,hbound.mono ?_ hsum le_rfl hsum, fun ρ => ?_⟩
  · unfold spaceRunStageCopies A X K q
    push_cast
    exact le_of_eq (by ring)
  · rw [ResetFreshTree.law_bind]
    unfold spaceTreeIdealK probeSpaceBlockStageProto
    change tvDist _ (AdaptiveBatchProtocol.outputLaw (protoBind _ _)
      (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K))) ≤ ξ
    erw [outputLaw_protoBind]
    refine (tvDist_probBind_snd_le (fun t => (hfb t).choose_spec.2 ρ)).trans ?_
    exact (add_le_add ((hTtv ρ).trans hTV) le_rfl).trans_eq (add_halves ξ)

end WUP.GeneralTomography

