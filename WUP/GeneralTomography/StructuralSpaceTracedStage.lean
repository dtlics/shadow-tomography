import WUP.GeneralTomography.StructuralSpaceFinite
import WUP.GeneralTomography.StructuralSpaceTraced
import WUP.GeneralTomography.StructuralSynthesisTracedFresh

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement FeedbackWords WUP.FeedbackInfo
open scoped Matrix.Norms.L2Operator ComplexOrder
open SpaceSign SynthesisWork SKTrace
open FreshExpr (FullHistory batch extract codeSize)
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 512

def SpaceControlRuns (c : ℕ) : Prop :=
  ∀ o : PilotOp, Certified 2 c (o.input c) ∧
    RotationRun c (o.entries (finiteEntryBits 2 c))

lemma spaceControlRuns {c : ℕ} (hc : 1 ≤ c) : SpaceControlRuns c :=
  fun o => ⟨(o.request hc).1, (o.request hc).2.1⟩

/-- The layout is fixed for each step independently of the tape. Each shot
uses the integer outputs of the finite online calculation on that tape. -/
def tracedSpaceShot (gen : IntegerSlotCompiler) (precision : ℕ → ℝ → ℕ)
    {n M q X K B a_C a_E q_M : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2^12*M^3 ≤ X) (j_t : Fin X)
    (den : ℕ) (ξ_stage G Y H : ℝ) (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + K*n))) (w_E : List (CliffordTGate (a_E + (q_M + K*n))))
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R' i ^ 2 ≤ D' i) :=
  let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
  let v := cap M q X
  let prec := precision v ξ_stage
  fun (step_k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1))
    (p_sel p_ctrl p_g : ℕ)
    (h : DepPrefix S.StepOut step_k.val) (T : ResetFreshTree n B (S.ShotVal step_k.val)) =>
    let Lk := hashedStepSlots n K M q X W step_k.val
    let hp := mkHashedParams n K M q X W
    let a := publicLayout hp.r hp.g hp.s step_k.val v prec S.B_nat S.N_cnt S.M_cell
    let y := online step_k.val M v prec (fun j => S.B_nat j.val) (fun j => S.N_cnt j.val)
      a (tape S v h)
    let yp := S.yPastOfPrefix step_k.isLt.le h
    (y.steps:ℝ) ≤ G ∧
    (∀ i, |(intWordToInt (y.val i):ℝ) / 2^frac v prec - weight S step_k yp i| ≤ 1 / 2^prec) ∧
        let l := publicLam hp.r (publicExp hp.g hp.s step_k.val) Lk (frac v prec)
        let P := integerSlotPOVM gen Lk j_t.val p_sel p_ctrl p_g
          (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4))
          (hashedPCoin n K M q X W ((ξ_stage/4)/4)) hqM haEC
          (hashedStepBins_pos n K M q X W step_k.val) w_C w_E (fun i => intWordToInt (y.val i))
          l (2^frac v prec)
        (∀ ρ, T.law ρ = finiteCellLaw S step_k.val (slotUnflatten (batchFlatEquiv K n) P)
          (hashedPCell n K M q X W ξ_stage) (ρ ⊗ᴹ^ K)) ∧
        let synth := integerSlotWork j_t.val a_C q_M w_C.length w_E.length p_sel p_ctrl p_g
          (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4))
          (fun i => intWordToInt (y.val i)) l (frac v prec)
        let w := fun i => intWordToInt (y.val i)
        let r := hashedRSlot M q X
        let m := hashedMSlot n K M q X W ((ξ_stage/4)/4)
        let f := frac v prec
        PrepRuns p_sel (finiteSlotMass q_M w l) ∧
        SpaceControlRuns p_ctrl ∧
        PrepRuns p_g (taylorPrepWeight m (∑ i, ((w i).natAbs + l)) (2 * 2^f * r)) ∧
        ∃ depth : ℝ, depth + y.steps +
          (Lk:ℝ)*(synth + slotExtra p_sel p_ctrl p_g r m q_M w l f : ℕ) +
          PublicSchedule.precisionWork M q X den q_M a_C j_t.val w_C.length w_E.length ≤ H ∧
        T.BoundsR K G Y depth

def tracedSpaceFeedback (gen : IntegerSlotCompiler) (precision : ℕ → ℝ → ℕ)
    {n M q X K B a_C a_E q_M : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2^12*M^3 ≤ X) (j_t : Fin X)
    (den : ℕ) (ξ_stage G Y pilot H : ℝ) (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + K*n))) (w_E : List (CliffordTGate (a_E + (q_M + K*n))))
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD : ∀ i, R' i ^ 2 ≤ D' i)
    (σ : PeelingSigns M) (U : ResetFreshTree n B (PeelingSigns M)) : Prop :=
  let S := hashedFeedbackSpec (W:=W) hM hq hX R' D' hD
  let T := (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1
  let b := SpaceSign.slots n K M q X W
  let p := mkHashedParams n K M q X W
  let L := reportCost p.r p.g p.s p.B M b
  let m := frame p.g p.s p.B M
  let prog := batch (M+L) m L (fun i => report S i b) M
  (sramMaxCoins prog = 0 ∧ (sramWorstBitOps prog : ℝ) ≤ G ∧
    codeSize prog ≤ M * (7*L+1) + 1 ∧
    ∀ (h : FullHistory S) (σ' : PeelingSigns M),
      (∃ st : SRamState (M+L+1) m L, ReportsInput S h σ' st) ∧
      ∀ (st : SRamState (M+L+1) m L), ReportsInput S h σ' st → ∀ cs,
        extract (M:=M) (L:=L) (execSRam prog cs st).1 =
          nextPeelingSigns σ' (S.hHat (hashedUStar n K M q X W) h)) ∧
  (∀ h : FreshExpr.FullHistory S, sramMaxCoins (SpaceSign.terminal S b σ h) = 0 ∧
    (sramWorstBitOps (SpaceSign.terminal S b σ h) : ℝ) ≤ G) ∧
  let ps := PublicSchedule.publicPrecisions M q X den q_M a_C j_t.val w_C.length w_E.length
  let v := cap M q X
  let fp := frac v (precision v ξ_stage)
  ∃ g : ℝ, 0 ≤ g ∧ (hashedBTotal n K M q X W:ℝ)*g ≤ G ∧
  ∃ charge : ℝ, g ≤ charge ∧ pilot + (hashedBTotal n K M q X W:ℝ)*charge ≤ H ∧
  ∃ A : ∀ i, DepPrefix S.StepOut i → ResetFreshTree n B (S.ShotVal i),
    (∀ i : Fin T, (generationWork i.val M v fp:ℝ) ≤ g ∧ ∀ h,
      tracedSpaceShot gen precision (W:=W) hM hq hX j_t den ξ_stage g Y charge hqM haEC w_C w_E R' D' hD
        i ps.1 ps.2 ps.1 h (A i.val h)) ∧
    ∀ ρ, U.law ρ = probMap (SpaceSign.run S b σ) (depPathLaw
      (fun i h => probProdPi (fun _ : Fin (S.B_nat i) => (A i h).law ρ)) T)

def tracedController (A d : ℕ) : SpaceStageProperty :=
  fun {n M a S k_q B ε C O} j r hist step σ T H =>
  ∃ G : ℝ, 0 ≤ G ∧ H = G * (A * (G+1)^d) ∧ G ≤ H ∧
  let l := peelingLevels ε - 1 - j.val
  let X := peelingX M l
  let K := peelingK M k_q j.val l
  let q : ℕ := 2^k_q
  let ξ := stageTVBudget M k_q ε j
  let acc := stageAccTable r.base.z (peelingMidAt j.val hist)
    (peelingDelta M k_q j.val l) step.val σ
  let E := fun i => compiledEffect (b:=0) r.base.V_real r.base.hV_u acc i
  let P := ((M:ℝ)⁻¹) • ∑ i, E i
  let R' := fun (t : Fin X) i => filteredEffect (hermPow (1-P) t.val) (E i)
  let D' := fun (t : Fin X) i => (1/2:ℝ) • R' t i
  let den := PublicSchedule.stageDen M k_q (peelingLevels ε) j.val
  let a_C := lcuAncWidth r.base.w_anc r.base.q_M r.base.q_D 0
  let I := 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
    (108 * (r.base.q_M + r.base.q_D) + 96)
  let rad := spacePilotRadius unconditionalFiniteSynthSpec M q X den n K a_C r.base.q_M I
  let p := pilotPrepPrec rad
  let c := pilotCtrlPrec rad unconditionalFiniteSynthSpec.polyDeg
  let pilot := ((finitePilotCacheWork M r.base.q_M p c + pilotExtra M r.base.q_M p c : ℕ) : ℝ)
  PrepRuns p (finitePilotWeights M r.base.q_M) ∧ SpaceControlRuns c ∧
  ∃ (hM : 1 ≤ M) (hq : 2 ≤ q) (hKB : K ≤ B) (hX : 1 ≤ X)
    (cont : Fin X → ResetFreshTree n B (PeelingSigns M)),
    (∀ p d : ℕ, 0 < p → 0 < d → ε = (p:ℝ)/d → PublicSchedule.levels p d = peelingLevels ε) ∧
    PublicSchedule.batchSize M k_q j.val l = K ∧
    (∃ z : ℝ, z^2048 ≤ G ∧ PilotOrderReady X k_q hX z) ∧
    (p:ℝ) ≤ G ∧ (c:ℝ) ≤ G ∧ (finitePilotCacheWork M r.base.q_M p c:ℝ) ≤ G ∧
    T = (finitePilotTree hKB hX k_q c (finitePilotLCUWord r p acc)).bind cont ∧
    ∀ t, ∃ (hD : ∀ i, R' t i ^ 2 ≤ D' t i),
      PublicSchedule.ShotData hM hq (spaceTreeX_ge M l) t (R' t) (D' t) hD (ξ/2) den ∧
      tracedSpaceFeedback finiteCompiledSlotCleanSimWord dynamicPrec (W:=(M:ℝ)/((t.val+1:ℕ):ℝ))
        hM hq (spaceTreeX_ge M l) t den (ξ/2) G (2 * (spaceH8WidthCoeff * spaceWidthRate n M S q ε)) pilot H r.hqM_le
        (by unfold lcuAncWidth; omega) (finitePilotLCUWord r p acc) (finitePilotEWord r acc)
        (R' t) (D' t) hD σ (cont t)

private lemma traceAggregate {A d B e N : ℕ} {G g P : ℝ}
    (hg : 0 ≤ g) (ht : (N:ℝ)*g ≤ G) (hp : P ≤ G + G * (A * (G+1)^d)) :
    P + (N:ℝ)*(g + g*(B*(g+1)^e)) ≤ G * (((A+B+2:ℕ):ℝ)*(G+1)^(d+e)) := by
  have hG : 0 ≤ G := (mul_nonneg (Nat.cast_nonneg _) hg).trans ht
  have h1 : 1 ≤ G+1 := le_add_of_nonneg_left hG
  have hu : (N:ℝ)*(g + g*(B*(g+1)^e)) ≤ G + G*(B*(G+1)^e) := by
    by_cases hn : N = 0
    · rw [hn,Nat.cast_zero,zero_mul]
      positivity
    have hx : g ≤ G := (le_mul_of_one_le_left hg
      (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans ht
    rw [mul_add, ← mul_assoc]
    exact add_le_add ht (mul_le_mul ht (by gcongr) (by positivity) hG)
  refine (add_le_add hp hu).trans ?_
  have ha := pow_le_pow_right₀ h1 (Nat.le_add_right d e)
  have hb := pow_le_pow_right₀ h1 (Nat.le_add_left e d)
  have hc := one_le_pow₀ h1 (n:=d+e)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ G*A by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ G*B by positivity),
    mul_le_mul_of_nonneg_left hc hG]

theorem lift_spaceController : ∃ A d : ℕ, ∀ {n M a S k_q B : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (j : Fin (peelingLevels ε)) (r : SpaceFiniteLevel (ε:=ε) C O k_q j) hist k σ
    (T : ResetFreshTree n B (PeelingSigns M)) (G : ℝ),
    spaceController finiteCompiledSlotCleanSimWord dynamicPrec j r hist k σ T G →
    0 ≤ G ∧ tracedController A d j r hist k σ T (G * (A * (G+1)^d)) := by
  obtain ⟨A,d,hp⟩ := pilotTrace_budget
  obtain ⟨B,e,hs⟩ := slotTrace_budget
  refine ⟨A+B+2,d+e,?_⟩
  intro n M a S k_q width ε C O j r hist k σ T G hh
  obtain ⟨hm,hq,hkb,hx,cont,hlev,hbatch,horder,hprep,hctrl,hcache,ht,hcont⟩ := hh
  have hg : 0 ≤ G := (Nat.cast_nonneg _).trans hprep
  have hscale : G ≤ G * (((A+B+2:ℕ):ℝ)*(G+1)^(d+e)) :=
    le_mul_of_one_le_right hg (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast (show 1 ≤ A+B+2 by omega))
      (one_le_pow₀ (le_add_of_nonneg_left hg)))
  refine ⟨hg,G,hg,rfl,hscale,prepRuns _ (le_max_left _ _),spaceControlRuns (le_max_left _ _),
    hm,hq,hkb,hx,cont,hlev,hbatch,horder,hprep,hctrl,hcache,ht,?_⟩
  intro t
  obtain ⟨hd,hdata,hrep,hterm,g,hg0,htot,U,hU,hlaw⟩ := hcont t
  refine ⟨hd,hdata,hrep,hterm,g,hg0,htot,g + g*(B*(g+1)^e),
    le_add_of_nonneg_right (by positivity),traceAggregate hg0 htot (hp _ _ _ _ _ hcache),
    U,?_,hlaw⟩
  intro i
  refine ⟨(hU i).1,?_⟩
  intro h
  obtain ⟨hy,hw,hl,depth,hcharge,hbounds⟩ := (hU i).2 h
  exact ⟨hy,hw,hl,prepRuns _ (Nat.succ_pos _),spaceControlRuns (Nat.succ_pos _),
    prepRuns _ (Nat.succ_pos _),depth,hs _ _ _ _ _ hbounds.depth hcharge,hbounds⟩

end WUP.GeneralTomography
