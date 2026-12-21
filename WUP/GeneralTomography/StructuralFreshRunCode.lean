import WUP.GeneralTomography.StructuralFreshReport
import WUP.GeneralTomography.StructuralFreshH5
import WUP.GeneralTomography.StructuralFreshPacked
import WUP.GeneralTomography.StructuralFiniteSamplerSpec

/-! # Composition retaining the stage report programs -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

section
variable {n B M K q X : ℕ} {σ : PeelingSigns M} {t : FreshTree n B (PeelingSigns M)}
    {C G Q D C' G' Q' D' : ℝ}

lemma ReportsFrom.bounds (ht : ReportsFrom K q X σ t C G Q D) : t.BoundsR C G Q D := by
  obtain ⟨_,U,hU,heq,_⟩ := ht
  rw [heq]
  exact hU.map _

lemma ReportsFrom.mono (ht : ReportsFrom K q X σ t C G Q D)
    (hc : C ≤ C') (hg : G ≤ G') (hq : Q ≤ Q') (hd : D ≤ D') :
    ReportsFrom K q X σ t C' G' Q' D' := by
  obtain ⟨tests,U,hU,heq⟩ := ht
  exact ⟨tests,U,hU.mono hc hg hq hd,heq⟩

end

def ReportsThrough {n B M : ℕ} {ε : ℝ}
    (T : FreshTree n B (Fin (peelingLevels ε) → PeelingSigns M))
    (C G Q D : ℝ) (key : ℕ) : Prop :=
  let J := peelingLevels ε
  let L := fun j : Fin J => peelingStages M key (J - 1 - j.val)
  ∃ (stage : (j : Fin J) → (Fin j.val → PeelingSigns M) → Fin (L j) → PeelingSigns M →
      FreshTree n B (PeelingSigns M)) (c g d : Fin J → ℝ),
    T = FreshTree.iterLevels J (fun j hist => FreshTree.iterStage (fun _ => true) (L j) (stage j hist)) ∧
    (∑ j, (L j : ℝ) * c j) ≤ C ∧
    (∑ j, (L j : ℝ) * g j) ≤ G ∧
    (∑ j, (L j : ℝ) * d j) ≤ D ∧
    ∀ j hist k σ,
      let l := J - 1 - j.val
      ReportsFrom (peelingK M key j.val l) (2 ^ key) (peelingX M l) σ
        (stage j hist k σ) (c j) (g j) Q (d j)

lemma ReportsThrough.mono {n B M : ℕ} {ε : ℝ} {key : ℕ}
    {T : FreshTree n B (Fin (peelingLevels ε) → PeelingSigns M)}
    {C G Q D C' G' D' : ℝ}
    (ht : ReportsThrough (ε := ε) T C G Q D key)
    (hc : C ≤ C') (hg : G ≤ G') (hd : D ≤ D') :
    ReportsThrough (ε := ε) T C' G' Q D' key := by
  obtain ⟨s,c,g,d,h,x,y,z,w⟩ := ht
  exact ⟨s,c,g,d,h,x.trans hc,y.trans hg,z.trans hd,w⟩


theorem freshReportingStage {n M a S k_q j l B : ℕ} {ε : ℝ}
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : FreshLevelSampler (ε := ε) fsk C O k_q j l)
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hK : peelingK M k_q j l ≤ B)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (ξ_stage : ℝ) (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let K := peelingK M k_q j l
    let η : ℝ := 1 / (64 * (q : ℝ))
    let fp := WUP.FeedbackInfo.freshParams (X : ℝ) η 1 true
    let B_tot := (fp.g + 1) * fp.s * fp.B
    let L_tot := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let b := s.base
    let A := b.w_anc + b.q_D + effExtraWidth (b.q_M + b.q_D) 0
    let H := 2 * b.w_idx.length + 2 * b.q_M + 2 ^ b.q_M * 2 ^ b.q_D * (108 * (b.q_M + b.q_D) + 96)
    (B_tot : ℝ) ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 ∧
    (A : ℝ) ≤ 75 * ((S : ℝ) + 452 * paperLog ((M : ℝ) / ε)) ∧
    ∃ (P : ℕ) (L : ℝ) (t : FreshTree n B (PeelingSigns M)),
      let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
      (P : ℝ) ≤ 2048 * L_tot ∧ 1 ≤ L ∧ L ≤ 2 ^ 140 * L_tot ∧
      ReportsFrom K q X σ t ((B_tot : ℝ)*K)
        (B_tot*(freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A))) Q
        (B_tot*(Q + (M : ℝ) * (fp.kX + 1 + fp.aStar + fp.g))) ∧
      ∀ ρ, tvDist (t.law ρ)
        (freshIdealStageLaw hM q X hq2 hXM hX2 b.V_real b.hV_u b.z p_mid Δ k σ ρ) ≤ ξ_stage := by
  intro K η fp B_tot L_tot b A H
  let V := b.V_real
  let hV := b.hV_u
  let z := b.z
  let E := fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds V hV
    (stageAccTable z p_mid Δ k σ) (stageAccTable_le_one z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i =>
    mkQuantumTestOfRD ((1 / 2 : ℝ) • E i) ((1 / 4 : ℝ) • E i) (hop i).2.2.2
  constructor
  · have hR_norm : ∀ i, ‖(tests i).R.mat‖ ≤ 1 / 2 := fun i => by
      rw [(mkQuantumTestOfRD_R_D _ _ (hop i).2.2.2).1]; exact (hop i).2.2.1
    have hω₀ : MState (Fin K → QubitVec n) := MState.pure (Ket.basis (fun _ _ => 0))
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hthm := (WUP.FeedbackInfo.thm_l2_engine_fresh_single_probe (X := (X : ℝ)) tests hR_norm hω₀
      0 (fun τ => Finset.sum_nonneg fun i _ => QuantumTest.testVar_nonneg (tests i) τ)
      (by exact_mod_cast hXM) (by exact_mod_cast hX2)
      (by positivity : (0 : ℝ) < 1 / (64 * (q : ℝ)))
      (by rw [div_le_one (by linarith)]; linarith) zero_lt_one le_rfl).1
    refine hthm.trans ?_
    have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
      rw [one_mul, one_div, inv_inv]
    rw [hinv]
    have hfac : 0 ≤ (64 * (q : ℝ)) ^ 2 * (paperLog (X : ℝ)) ^ 3 := by
      have := paperLog_ge_one (X : ℝ); positivity
    have hC : WUP.FeedbackInfo.freshEngineCopyConst ≤ freshL2EngineSpec_of_feedbackInfo.C_fresh :=
      le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hC hfac
    simpa [mul_assoc, paperLog] using hmul
  have hc := s.hcoh_effect 0 0 (by omega) (stageAccTable z p_mid Δ k σ)
    (stageAccTable_le_one z p_mid Δ k σ) true
  refine ⟨?_, ?_⟩
  · simpa only [Nat.cast_zero, mul_zero, add_zero] using hc.2.1
  obtain ⟨P,hP,hP',hfield,hL,hL',hpow⟩ := freshStage_field_budget hM hq2 hX2 hξ hξ1
  let T := fp.g * fp.s
  let N_ab := (T + 1) * max 1 ⌈1 / (20 * (M : ℝ) ^ 2 * ξ_stage)⌉₊
  let c_μ := 2 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1)
  let C_ab := max 256 (4 * c_μ ^ 2)
  let L_ab := paperLog ((M * N_ab : ℕ) : ℝ)
  let L := 64 * Real.sqrt (WUP.FeedbackInfo.freshEngineLambda + 1) * Real.sqrt (C_ab * L_ab) + 9
  let G := freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) * ((H : ℝ) + M + A)
  let Q := (K : ℝ) * n + M + 2000 * ((A : ℝ) + P)
  have hG : 0 ≤ G := by
    have := freshShotGateConst_pos fsk
    have : 1 ≤ L := hL
    dsimp only [G]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨t,hb,htv⟩ := structuralReportingStage hM q X hq2 hXM hX2 V hV z p_mid Δ k σ
    ξ_stage hξ hξ1 G Q Q hG hQ hQ (B := B) (by
      intro i h hab
      let spec := freshFeedbackSpec tests (X : ℝ) η 1
      let past := spec.yPastOfPrefix (Nat.le_of_lt i.isLt) h
      let pred := WUP.InfoGain.pathPred (WUP.InfoGain.rotp fp.r fp.g 1)
        (fun r a' => if hr : r.val < i.val then past ⟨r.val,hr⟩ a' else 0) i
      have hu := freshStepU_mul_sqrtB_le hq2 hX2 i
      have hf := freshFeedback_preabort_field_le hM hq2 hX2 tests hξ i h hab
      have hen : ∀ a', ‖(E a').mat‖ ≤ 1 := fun a' => by
        have hh : ‖((1 / 2 : ℝ) • E a').mat‖ ≤ 1 / 2 := (hop a').2.2.1
        rw [HermitianMat.mat_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hh
        linarith only [hh]
      obtain ⟨_,_,_,hs,hB,_,_,_,_,_,_⟩ := freshParams_peeling_bounds hq2 hX2
      have ht : 0 < B_tot := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hs) hB
      have hx : ξ_stage / (2 * (B_tot : ℝ)) ≤ 1 := by
        have ht' : (1 : ℝ) ≤ B_tot := by exact_mod_cast ht
        rw [div_le_one (by positivity)]
        linarith only [hξ1, ht']
      obtain ⟨tr,hb',htv'⟩ := freshTree_shot fsk hM s.hqM_le b.hqM_eq hK
        b.e_s s.e_coh_wire s.hAlign s.addrEmb b.yEmb b.w_idx
        (padAccTable M s.hqM_le (stageAccTable z p_mid Δ k σ)) E hen tests
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).1)
        (fun r => (mkQuantumTestOfRD_R_D _ _ (hop r).2.2.2).2)
        hc.2.2 hu.1 (decide (i.val = 0)) pred hP hu.2.1 hfield hL hf.1
        (by positivity) hx hpow (by simp only [decide_eq_true_eq]; exact hf.2)
      refine ⟨tr,hb',?_⟩
      intro ρ
      have ht' := htv' ρ
      simp only [decide_eq_true_eq] at ht'
      exact ht')
  exact ⟨P,L,t,hP',hL,hL',hb,htv⟩

theorem freshReportingCompose {n M a S k_q B : ℕ} {ε : ℝ}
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
      ReportsFrom (peelingK M k_q j.val (J-1-j.val)) q (peelingX M (J-1-j.val)) σ t (c j) (g j) Q (d j) ∧ ∀ ρ, tvDist (t.law ρ) (K j hist k σ ρ) ≤ stageTVBudget M k_q ε j) →
    ∃ t : FreshTree n B (Fin J → PeelingSigns M),
      ReportsThrough (ε := ε) t (∑ j, (L j : ℝ) * c j) (∑ j, (L j : ℝ) * g j) Q (∑ j, (L j : ℝ) * d j) k_q ∧
      t.BoundsR (∑ j, (L j : ℝ) * c j) (∑ j, (L j : ℝ) * g j) Q (∑ j, (L j : ℝ) * d j) ∧
      ∀ ρ, tvDist (t.law ρ) (freshIdealProcessOfRealized hM hkq O fsk C S_of ρ) ≤
        1 / (20 * (M : ℝ) ^ 2) := by
  intro J q L hq2 K hs
  choose stage hb htv using hs
  let lvl := fun (j : Fin J) (hist : Fin j.val → PeelingSigns M) =>
    FreshTree.iterStage (fun _ => true) (L j) (stage j hist)
  refine ⟨FreshTree.iterLevels J lvl, ⟨stage,c,g,d,rfl,le_rfl,le_rfl,le_rfl,hb⟩, ?_, ?_⟩
  · refine FreshTree.BoundsR.iterLevels J lvl (fun j => (L j : ℝ) * c j)
      (fun j => (L j : ℝ) * g j) (fun j => (L j : ℝ) * d j) hQ ?_
    intro j hist
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      FreshTree.BoundsR.iterStage (fun _ => true) (L j) (stage j hist)
        (fun _ => c j) (fun _ => g j) (fun _ => d j) hQ (fun k σ => (hb j hist k σ).bounds)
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
