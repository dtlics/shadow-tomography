import WUP.GeneralTomography.StructuralFiniteAccTotal
import WUP.GeneralTomography.StructuralSynthesisBudget
import WUP.GeneralTomography.StructuralSpaceRecord
import WUP.GeneralTomography.StructuralSpaceStage

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open SynthesisWork WUP.PauliTomography
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

abbrev SpaceFiniteLevel {n M a S : ℕ} {ε : ℝ}
    (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (k_q : ℕ) (j : Fin (peelingLevels ε)) :=
  FreshLevelSampler (ε:=ε) unconditionalFiniteSynthSpec C O k_q j.val (peelingLevels ε-1-j.val)

abbrev SpaceStageProperty :=
  ∀ {n M a S k_q B : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (j : Fin (peelingLevels ε)),
    SpaceFiniteLevel (ε:=ε) C O k_q j → (Fin j.val → PeelingSigns M) →
    Fin (peelingStages M k_q (peelingLevels ε-1-j.val)) → PeelingSigns M →
    ResetFreshTree n B (PeelingSigns M) → ℝ → Prop

def SpaceFiniteTable {n M a S k_q : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (j : Fin (peelingLevels ε))
    (s : SpaceFiniteLevel (ε:=ε) C O k_q j) : Prop :=
  IsFiniteSamplerWithZ j s ∧ LevelCacheReady M n S k_q j ∧
  finiteAccTotal M (2^s.base.q_D) k_q j.val (peelingLevels ε - 1 - j.val)
    ((finiteAccR M n S ε)^2) ≤ (finiteAccR M n S ε)^17 ∧
  ∀ (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (peelingLevels ε-1-j.val)))
      (σ : PeelingSigns M) (i : Fin M) (y : Fin (2^s.base.q_D)),
    let l := peelingLevels ε - 1 - j.val
    let B := (j.val+1)*M+1
    let W := finiteAccWidth M j.val ((finiteAccR M n S ε)^2)
    let R := 64*(j.val+1)
    let prog := (finiteAccExpr M k_q j.val l k.val i y).store R B W ((j.val+1)*M)
    sramMaxCoins prog = 0 ∧ sramWorstBitOps prog ≤ finiteAccCost j.val B W ∧
    ∀ (st : SRamState (R+1) B W) (cs : ℕ → Bool),
      AccRAM.input hist σ (fun t => (st.readMemNat t).val) →
      ∀ t, t < B → ((sramFinalState prog cs st).readMemNat t).val =
        if t = (j.val+1)*M then
          stageAccTable s.base.z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i y
        else (st.readMemNat t).val

def SpaceFiniteTrace (cert : SpaceStageProperty) {n M a S k_q B : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hkq : 1 ≤ k_q)
    (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (T : ResetFreshTree n B (Fin (peelingLevels ε) → PeelingSigns M)) (G : ℝ) : Prop :=
  let J := peelingLevels ε
  ∃ (r : (j : Fin J) → SpaceFiniteLevel (ε:=ε) C O k_q j) (st : SpaceStageTree n M k_q J B),
    (∑ j : Fin J, levelCacheCost C k_q j) ≤ J * budget (budgetArg M n S ε) ∧
    (∀ j, SpaceFiniteTable j (r j)) ∧ T = spaceLevelTree (k_q:=k_q) st ∧
    ∃ stageWork : ℝ, stageWork ≤ G ∧
      (∑ j : Fin J, (peelingStages M k_q (J - 1 - j.val) : ℝ) * stageWork) ≤ G ∧
    ∀ j hist k σ, cert j (r j) hist k σ (st j hist k σ) stageWork ∧
      ∀ ρ, tvDist ((st j hist k σ).law ρ) (spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
        (spaceTreeX_ge M (J-1-j.val)) (r j).base.V_real (r j).base.hV_u (r j).base.z
        (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J-1-j.val)) k.val σ ρ) ≤
          stageTVBudget M k_q ε j

def SpaceStagePlan (cert : SpaceStageProperty) : Prop :=
    let fsk := unconditionalFiniteSynthSpec
    ∃ D : ℕ, ∀ {n M a S k_q B : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M:ℝ)/ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2^k_q ≤ max 2 M)
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (j : Fin (peelingLevels ε))
    (r : FreshLevelSampler (ε:=ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val))
    (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (peelingLevels ε-1-j.val))) (σ : PeelingSigns M) (R : ℝ),
    let l := peelingLevels ε - 1 - j.val
    let X := peelingX M l
    let K := peelingK M k_q j.val l
    let q : ℕ := 2^k_q
    let ξ := stageTVBudget M k_q ε j
    let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
    IsFiniteSamplerWithZ j r → K ≤ B → (2:ℝ)^200 ≤ R → fsk.constC ≤ R → (M:ℝ) ≤ R → (q:ℝ) ≤ R → (X:ℝ) ≤ R →
    1/ξ ≤ R → (n:ℝ) ≤ R → (K:ℝ) ≤ R → (a_C:ℝ) ≤ R →
    (2:ℝ)^r.base.q_M ≤ R →
    ((2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
      (108 * (r.base.q_M + r.base.q_D) + 96) : ℕ) : ℝ) ≤ R → ξ < 1 →
    ∃ T : ResetFreshTree n B (PeelingSigns M),
      cert j r hist k σ T (R^D) ∧ T.BoundsR (spaceRunStageCopies M k_q j.val l) (R^D)
        ((2 * spaceH8WidthCoeff) * spaceWidthRate n M S q ε) (R^D) ∧
      ∀ ρ, tvDist (T.law ρ) (spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hkq
        (spaceTreeX_ge M l) r.base.V_real r.base.hV_u r.base.z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ ρ) ≤ ξ

def SpaceFiniteOne (cert : SpaceStageProperty) (C : ℝ) (d : ℕ) : Prop :=
  ∀ {n M a S k_q : ℕ} {ε : ℝ},
    ∀ (hn : 1 ≤ n) (hM : 1 ≤ M), a ≤ S → 1 ≤ S →
    0 < ε → ε ≤ 1 → 2 ≤ (M : ℝ) / ε →
    ∀ (hkq : 1 ≤ k_q), 2 ^ k_q ≤ max 2 M →
    ∀ (O : Fin M → HermitianMat (QubitVec n) ℂ), (∀ i, ‖(O i).mat‖ ≤ 1) →
    ∀ (circs : Fin M → LocalGateCircuitDesc a n S),
    (∀ i, zeroBlock (evalLocalCircuit (circs i)) = (O i).mat) →
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * S / ε
    ∃ (B : ℕ) (T : ResetFreshTree n B (Fin J → PeelingSigns M)),
      (∃ G : ℝ, G ≤ C * P^d ∧ SpaceFiniteTrace cert (ε:=ε) hn hM hkq circs O T G) ∧
      (B : ℝ) ≤ spaceBatchRate M q ε ∧
      T.BoundsR (spaceCopyRate M q ε) (C * P^d) (C * spaceWidthRate n M S q ε) (C * P^d) ∧
      ∀ ρ : MState (QubitVec n), probEvent (T.law ρ)
        (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤ 1 / (5 * (M : ℝ)^2)

theorem spaceFiniteOne_of_plan (cert : SpaceStageProperty) (plan : SpaceStagePlan cert) :
    ∃ C d, 1 ≤ C ∧ SpaceFiniteOne cert C d := by
  let fsk := unconditionalFiniteSynthSpec
  obtain ⟨d,hstage⟩ := plan
  let D := spaceDeg fsk * d
  let A := spaceBase fsk
  let C := max 1 (max (2 * spaceH8WidthCoeff) (144 * A^D))
  have ha : 1 ≤ A := by have := spaceBase_big fsk; unfold A; linarith
  refine ⟨C,D+2,le_max_left _ _,?_⟩
  intro n M a S k_q ε hn hM haS hS hε0 hε1 hMeps2 hkq hkq_le O hO circs hzb J q P
  let hs := exists_finite_sampler_with_z hM haS hS hε0 hε1 hMeps2 hkq hkq_le circs O hO hzb
  let r := fun j : Fin J => (hs j).choose
  have hlog : 0 < Real.logb 2 (q:ℝ) := by
    dsimp only [q]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact_mod_cast (show 0 < k_q by omega)
  have hw : 0 ≤ spaceWidthRate n M S q ε := by unfold spaceWidthRate; positivity
  have hcoeff : 0 ≤ (2 * spaceH8WidthCoeff) :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) ((paperLog_ge_one _).trans' zero_le_one))
  have hcount := spaceRunCount n D hM hS hε0 hε1 hMeps2 hkq hkq_le ha
  have hwork := hcount.trans (mul_le_mul_of_nonneg_right
    (show 144 * A^D ≤ C from (le_max_right _ _).trans (le_max_right _ _))
    (show 0 ≤ P^(D+2) by positivity))
  obtain ⟨B,T,hrec,hB,hT,hfail⟩ := spaceRun_record hn hM hS hε0 hε1 hMeps2 hkq hkq_le O hO
    (fun j => QubitVec (r j).base.w_anc) (fun j => 2^(r j).base.q_D)
    (fun j => (r j).base.V_real) (fun j => (r j).base.hV_u) (fun j => (r j).base.z)
    (fun j => (r j).base.hcouple) ((A*P)^D) ((2 * spaceH8WidthCoeff) * spaceWidthRate n M S q ε)
    (C * P^(D+2)) (mul_nonneg hcoeff hw) hwork
    (fun _ j hist k σ T => cert j (r j) hist k σ T ((A*P)^D)) (fun B j hKB hist k σ => by
      obtain ⟨hR,hf,hMR,hqR,hXR,hiR,hnR,hKR,haR,hqMR,hIR,hξ1⟩ :=
        spaceEnvelope hM hS hε0 hε1 hMeps2 hkq hkq_le j (r j)
      simp only [D, pow_mul]
      exact hstage hn hM hS hε0 hε1 hMeps2 hkq hkq_le hO j (r j)
        hist k σ ((A*P)^spaceDeg fsk) (hs j).choose_spec hKB hR hf hMR hqR hXR hiR hnR hKR haR hqMR hIR hξ1)
  obtain ⟨st,heq,htrace⟩ := hrec
  have hGL : (A*P)^D ≤ C*P^(D+2) := by
    have hP : 1 ≤ P := by
      have := (space_meps (n:=n) hM hS hε0 hε1).1
      exact (show (1:ℝ) ≤ 2 by norm_num).trans (hMeps2.trans this)
    rw [mul_pow]
    exact mul_le_mul (show A^D ≤ C from
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 144)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
      (pow_le_pow_right₀ hP (by omega)) (by positivity) (zero_le_one.trans (le_max_left _ _))
  exact ⟨B,T,⟨_,le_rfl,r,st,
    sum_levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le circs O hO hzb,
    fun j => ⟨(hs j).choose_spec,(levelCache_le hM haS hS hε0 hε1 hMeps2 hkq hkq_le circs O hO hzb j).2,
      (hs j).choose_spec.total_le hM hS hε0 hε1 hMeps2 hkq hkq_le,
      (hs j).choose_spec.stageAccTable_run hM hS hε0 hε1 hMeps2 hkq hkq_le⟩,heq,_,hGL,hwork,htrace⟩,hB,hT.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (show (2 * spaceH8WidthCoeff) ≤ C from (le_max_left _ _).trans (le_max_right _ _)) hw) le_rfl,hfail⟩


end WUP.GeneralTomography
