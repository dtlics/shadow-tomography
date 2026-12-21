import WUP.GeneralTomography.StructuralSpaceTracedMainCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork FeedbackWords
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def SpaceTraceUpgrade (cert : ℕ → ℕ → SpaceStageProperty) (U v : ℕ) : Prop :=
  ∀ {n M a S k_q B : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ} (j : Fin (peelingLevels ε))
    (r : SpaceFiniteLevel (ε:=ε) C O k_q j) hist k σ (T : ResetFreshTree n B (PeelingSigns M)) (G : ℝ),
    spaceController finiteCompiledSlotCleanSimWord dynamicPrec j r hist k σ T G →
    0 ≤ G ∧ cert U v j r hist k σ T (G * (U * (G+1)^v))

def SpaceResultWithTrace (cert : ℕ → ℕ → SpaceStageProperty)
    (model : InputModel) {n M S k_q : ℕ} {a : Fin M → ℕ}
    (c : (i : Fin M) → SourceCircuit (a i) n S)
    (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hk : 1 ≤ k_q)
    (ε δ C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ) : Prop :=
  let η := min ε (1/2)
  let J := peelingLevels η
  let X := ((n:ℝ)+1)*M*S/η
  let L := C * X^d
  let D := ⌊L⌋₊
  let q := 2^k_q
  let F := fun i => (E i).padToBudget
  ∃ (B : ℕ) (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D))
    (s : (j : Fin J) → SpaceFiniteLevel (ε:=η) F O k_q j)
    (st : SpaceStageTree n M k_q J B) (H : ℝ),
    let T := spaceLevelTree (k_q:=k_q) st
    let run := peelingRun M J D P
    let gen := 16 * (∑ j : Fin J, (peelingStages M k_q (J-1-j.val):ℝ)*H) +
      ((sourceFreshTables s + model.work c k_q η : ℕ) : ℝ) + (spaceCacheExtra F k_q η:ℝ)
    (B:ℝ) ≤ 4 * spaceBatchRate M q ε ∧
    T.BoundsR (spaceCopyRate M q η) L (C * spaceWidthRate n M S q η) L ∧
    (∀ ρ, ∀ Z : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred Z],
      probEvent (run.protocolLaw ρ) Z = probEvent (T.law ρ) Z) ∧
    (∀ j, SpaceFiniteTable j (s j) ∧ IsSourceSampler model.machine (fun i => (c i).pad) j (s j) ∧
      LevelRuns F k_q j ∧ ∀ hist k σ,
        cert U v j (s j) hist k σ (st j hist k σ) H ∧
        ∀ ρ, tvDist ((st j hist k σ).law ρ) (spaceTreeIdealK hn hM (Nat.one_le_pow _ _ (by norm_num)) hk
          (spaceTreeX_ge M (J-1-j.val)) (s j).base.V_real (s j).base.hV_u (s j).base.z
          (peelingMidAt j.val hist) (peelingDelta M k_q j.val (J-1-j.val)) k.val σ ρ) ≤
            stageTVBudget M k_q η j) ∧
    0 ≤ H ∧ gen ≤ spaceTracedGeneration U v V w (A * X^b) ∧
    StructuralAmpResult run O ε δ (spaceAmplifiedCopies M q ε δ)
      (11 * paperLog ((M : ℝ)/δ) * L)
      (11 * paperLog ((M : ℝ)/δ) * (L + peelingDispatchCost M J L) +
        structuralAmpPost M (8 * paperLog ((M : ℝ)/ε)) δ) (C * (4 * spaceWidthRate n M S q ε)) ∧
    let k := structuralAmpIndex M δ
    let amp := costedMedianAmp k run (structuralMedianCost M J k)
    ∀ τ : amp.Transcript, (transcriptWork τ:ℝ) + ((2*k+1:ℕ):ℝ) * gen ≤
      spaceTracedPoly C d A b U v V w n M S (1/ε) (paperLog (1/δ))

theorem source_space_with_trace (cert : ℕ → ℕ → SpaceStageProperty)
    (liftStage : ∃ U v, SpaceTraceUpgrade cert U v) (model : InputModel) :
    ∃ (C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ), 1 ≤ C ∧ 1 ≤ A ∧
    ∀ {n M S k_q : ℕ} {a : Fin M → ℕ} {ε δ : ℝ},
    ∀ (hn : 1 ≤ n) (hM : 1 ≤ M), 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ (hk : 1 ≤ k_q), 2 ^ k_q ≤ max 2 M →
    ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
      (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ),
    model.Supplies c E (min ε (1/2)) →
    (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
    SpaceResultWithTrace cert model c E O hn hM hk ε δ C d A b U v V w := by
  obtain ⟨C,d,A,b,hC,hA,h⟩ := thm_source_space_H8 model
  obtain ⟨U,v,hup⟩ := liftStage
  obtain ⟨V,w,hcache⟩ := spaceCacheExtra_le
  refine ⟨C,d,A,b,U,v,V,w,hC,hA,?_⟩
  intro n M S k_q a ε δ hn hM hS he he1 hd hd1 hk hk' c E O hsrc hz
  obtain ⟨hfin,hsource,hcost⟩ := h hn hM hS he he1 hd hd1 hk hk' c E O hsrc hz
  obtain ⟨B,P,hB,⟨T,⟨G,hG,htrace⟩,hb,hlaw⟩,hamp⟩ := hfin
  obtain ⟨s,st,_,htab,rfl,z,hzG,hsum,hstage⟩ := htrace
  let η := min ε (1/2)
  let J := peelingLevels η
  let X := ((n:ℝ)+1)*M*S/η
  let L := C * X^d
  let t := A * X^b
  let F := fun i => (E i).padToBudget
  let N := sourceFreshTables s + model.work c k_q η
  let count := fun j : Fin J => peelingStages M k_q (J-1-j.val)
  let H := max 0 z * (U * (max 0 z+1)^v)
  have hη : 0 < η := lt_min he (by norm_num)
  have hL : 0 ≤ L := by have : 0 ≤ C := by linarith
                        unfold L X; positivity
  have htot : 16 * L + (N:ℝ) ≤ t := hcost s htab L le_rfl
  have hnT : (N:ℝ) ≤ t := by linarith only [hL, htot]
  have hlt : L ≤ t := by linarith only [hL, htot, Nat.cast_nonneg (α:=ℝ) N]
  have ht := hL.trans hlt
  have ht' : (sourceFreshTables s:ℝ) ≤ t :=
    ((Nat.cast_le (α:=ℝ)).mpr (Nat.le_add_right _ _)).trans hnT
  obtain ⟨hH,hHsum⟩ := scaleStageWork (U:=U) (v:=v) count ht
    (hzG.trans (hG.trans hlt)) (hsum.trans (hG.trans hlt))
  have hgen : 16 * (∑ j, (count j:ℝ)*H) + (N:ℝ) + (spaceCacheExtra F k_q η:ℝ) ≤
      spaceTracedGeneration U v V w t :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHsum (by norm_num)) hnT) (hcache s t ht')
  refine ⟨B,P,s,st,H,hB,hb,hlaw,?_,hH,hgen,hamp,?_⟩
  · intro j
    refine ⟨htab j,hsource j _ (htab j),levelRuns _ _ _,?_⟩
    intro hist k σ
    obtain ⟨hc,htv⟩ := hstage j hist k σ
    obtain ⟨hnn,hu⟩ := hup j _ hist k σ _ z hc
    unfold H
    rw [max_eq_right hnn]
    exact ⟨hu,htv⟩
  · intro k amp τ
    have hh : 0 ≤ H := hH
    exact spaceTracedPoly_bound hM he he1 hd hd1 hC hA (by positivity) hgen
      (hamp.2.2.2.2.1 τ)

end WUP.GeneralTomography
