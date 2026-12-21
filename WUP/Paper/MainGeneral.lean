import WUP.GeneralTomography.TracedMainGeneral

/-!
# Polynomial-time shadow tomography

`main_general` states Theorem 2 for the two amplified protocols. The two trace
predicates identify the protocols and the cost of generating their circuits.
The underlying `thm_main_general_traced` also records the intermediate error
budgets, gate bounds and median postprocessing certificates.
-/

namespace WUP.Paper
open WUP.Foundations WUP.BlockEncoding WUP.GeneralTomography WUP.WeakMeasurement
open CostedBatchProtocol SynthesisWork RetainedReplay FeedbackWords
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

section
variable (D : InputModel) {n M S B : ℕ} {a : Fin M → ℕ}
    (c : (i : Fin M) → SourceCircuit (a i) n S)
    (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (ε δ : ℝ)

/-- Retained batches. Each run pays for sampling tables, adaptive stage
construction and evaluation of the input gates. -/
def RetainedTrace (P : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B) (gen : ℝ) : Prop :=
  let η := min ε (1/2)
  let F := fun i => (E i).padToBudget
  let k := structuralAmpIndex M δ
  ∃ (s : FiniteH3Samplers F O η) (st : H3Stages n M B η),
    P = costedMedianAmp k (h3Protocol (ε:=η) st) (structuralMedianCost M (peelingLevels η) k) ∧
    gen = (((2*k+1) * (h3GenerationWork s + extraWork s + D.work c 1 η) : ℕ) : ℝ) ∧
    ∀ j, IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
      IsFiniteSamplerWithZ j (s j) ∧ LevelCacheReady M n S 1 j ∧ LevelRuns F 1 j ∧
      H3AcceptanceReady j (s j) ∧
      ∀ hist t σ, H3PhysicalStage σ (st j hist t σ) ∧
        FiniteH3At j (s j) hist t.val σ (st j hist t σ) ∧
        TracedAt (factor (h3Size M n S η)) j (s j) hist t.val σ (st j hist t σ)

/-- Fresh batches. The reset program has the same output law as the traced
stage tree. The alphabet has one bit, so its size is two. -/
def FreshTrace (U v : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B)
    (gen : ℝ) : Prop :=
  let η := min ε (1/2)
  let J := peelingLevels η
  let F := fun i => (E i).padToBudget
  let k := structuralAmpIndex M δ
  ∃ (L : ℕ) (Q : RealizedResetProtocol n B 1 L (peelingRegWidth M J L))
    (s : (j : Fin J) → SpaceFiniteLevel (ε:=η) F O 1 j)
    (st : SpaceStageTree n M 1 J B) (H : ℝ),
    let run := peelingRun M J L Q
    P = costedMedianAmp k run (structuralMedianCost M J k) ∧
    0 ≤ H ∧
    gen = ((2*k+1:ℕ):ℝ) * (16 * (∑ j : Fin J, (peelingStages M 1 (J-1-j.val):ℝ)*H) +
      ((sourceFreshTables s + D.work c 1 η : ℕ) : ℝ) + (spaceCacheExtra F 1 η:ℝ)) ∧
    (∀ ρ, ∀ Z : (Fin J → PeelingSigns M) → Prop, ∀ [DecidablePred Z],
      probEvent (run.protocolLaw ρ) Z = probEvent ((spaceLevelTree (k_q:=1) st).law ρ) Z) ∧
    ∀ j, SpaceFiniteTable j (s j) ∧ IsSourceSampler D.machine (fun i => (c i).pad) j (s j) ∧
      LevelRuns F 1 j ∧ ∀ hist t σ, tracedController U v j (s j) hist t σ (st j hist t σ) H

end

/-- Theorem 2. Both protocols estimate all observables simultaneously on
every input state. The bounds on copies, live qubits and work hold on every
transcript. Work includes circuit generation for every repetition. All
polynomial parameters are fixed before choosing the instance. -/
theorem main_general (D : InputModel) :
    ∃ (R r : ℕ) (C : ℝ) (d : ℕ) (A : ℝ) (b U v V w : ℕ), 1 ≤ C ∧ 1 ≤ A ∧
    ∀ {n M S : ℕ} {a : Fin M → ℕ} {ε δ : ℝ},
      1 ≤ n → 1 ≤ M → 1 ≤ S → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
      ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
        (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
        (O : Fin M → HermitianMat (QubitVec n) ℂ),
      D.Supplies c E (min ε (1/2)) →
      (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
      let L := paperLog M
      let H := paperLog ((M : ℝ) / δ)
      (∃ (B : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B) (gen : ℝ),
        RetainedTrace D c E O ε δ P gen ∧
        (B : ℝ) ≤ 4 * retainedBatchCoeff * L^4 / ε^2 ∧
        (∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ 44 * retainedCopyCoeff * L^4 * H / ε^2) ∧
        (∀ τ : P.Transcript, (transcriptPeakQubits τ : ℝ) ≤
          2^89 * ((n : ℝ) * L^4 / ε^2) + 2^181 * ((S : ℝ) + M + paperLog (M / min ε (1/2)))) ∧
        (∀ τ : P.Transcript, transcriptOracleCalls τ = 0) ∧
        (∀ τ : P.Transcript, (transcriptWork τ : ℝ) + gen ≤
          retainedTracedPoly R r n M S (1/ε) (paperLog (1/δ))) ∧
        ∀ ρ, 1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) ∧
      (∃ (B : ℕ) (P : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B) (gen : ℝ),
        FreshTrace D c E O ε δ U v P gen ∧
        (B : ℝ) ≤ 4 * spaceBatchCoeff * L^2 / ε^2 ∧
        (∀ τ : P.Transcript, (transcriptCopies τ : ℝ) ≤ 176 * spaceCopyCoeff * L^5 * H / ε^2) ∧
        (∀ τ : P.Transcript, (transcriptPeakQubits τ : ℝ) ≤ 4 * C * (S + (n : ℝ) * L^2 / ε^2)) ∧
        (∀ τ : P.Transcript, transcriptOracleCalls τ = 0) ∧
        (∀ τ : P.Transcript, (transcriptWork τ : ℝ) + gen ≤
          spaceTracedPoly C d A b U v V w n M S (1/ε) (paperLog (1/δ))) ∧
        ∀ ρ, 1 - δ ≤ probEvent (P.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (O i)| ≤ ε)) := by
  obtain ⟨R,r,C,d,A,b,U,v,V,w,hC,hA,h⟩ := thm_main_general_traced D
  refine ⟨R,r,C,d,A,b,U,v,V,w,hC,hA,?_⟩
  intro n M S a ε δ hn hM hS he he' hd hd' c E O hs hz L H
  obtain ⟨retained,fresh⟩ := h hn hM hS he he' hd hd' c E O hs hz
  let η := min ε (1/2)
  let J := peelingLevels η
  let k := structuralAmpIndex M δ
  constructor
  · obtain ⟨B,x,y,P,⟨_,_,s,st,hP,hst,_,work⟩,hb,hx,hy,amp⟩ := retained
    obtain ⟨_,_,copies,_,_,peak,oracle,acc⟩ := amp
    refine ⟨B,costedMedianAmp k P (structuralMedianCost M J k),_,
      ⟨s,st,congrArg (fun p => costedMedianAmp k p (structuralMedianCost M J k)) hP,rfl,hst⟩,
      hb,copies,?_,oracle,work,acc⟩
    intro τ
    exact (peak τ).trans ((Nat.cast_add x y).le.trans (add_le_add hx hy))
  · obtain ⟨B,Q,s,st,z,hb,_,law,hst,hz',_,amp,work⟩ := fresh
    obtain ⟨_,_,copies,_,_,peak,oracle,acc⟩ := amp
    refine ⟨B,costedMedianAmp k (peelingRun M J _ Q) (structuralMedianCost M J k),_,
      ⟨_,Q,s,st,z,rfl,hz',rfl,law,?_⟩,?_,?_,?_,oracle,work,acc⟩
    · intro j
      obtain ⟨ht,hs',hl,htr⟩ := hst j
      exact ⟨ht,hs',hl,fun hist t σ => (htr hist t σ).1⟩
    · refine hb.trans (le_of_eq ?_)
      simp only [spaceBatchRate, pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]
      unfold L
      ring
    · intro τ
      refine (copies τ).trans (le_of_eq ?_)
      simp only [spaceAmplifiedCopies, pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two,
        one_pow, mul_one]
      unfold L H
      ring
    · intro τ
      refine (peak τ).trans (le_of_eq ?_)
      simp only [spaceWidthRate, pow_one, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, mul_one]
      unfold L
      ring

end WUP.Paper
