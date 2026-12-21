import WUP.PauliTomography.StructuralMain1Bridge
import WUP.PauliTomography.UniformRetryRoutes
import WUP.PauliTomography.UniformTransition
import WUP.PauliTomography.UniformSignTyped

/-! # Retry tree with explicit RAM control of activity and transition flags -/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations WUP.WeakMeasurement

def restrictChecked {n M : ℕ} (st : DetRetryTreeState n M) (missed : Finset (Fin M)) :
    DetRetryTreeState n M :=
  letI := checkIncluded missed st.active
  if h : missed ⊆ st.active then st.restrict missed h
  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
         assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := st.zPrevRat }

lemma restrictChecked_eq {n M : ℕ} (st : DetRetryTreeState n M) (missed : Finset (Fin M)) :
    restrictChecked st missed =
      if h : missed ⊆ st.active then st.restrict missed h
      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := st.zPrevRat } := by
  unfold restrictChecked
  rw [checkIncluded_eq]

def flagUpdate {n M : ℕ} (S : Finset (Fin M)) (out : DetTransitionAttemptOut n S.card) :
    DetTransitionAttemptOut n S.card :=
  { out with passed := selectFlags S out.passed }

lemma flagUpdate_eq {n M : ℕ} (S : Finset (Fin M)) (out : DetTransitionAttemptOut n S.card) :
    flagUpdate S out = out := by
  unfold flagUpdate
  rw [selectFlags_eq]

def routeFlags {n M : ℕ} {β : Type*} (S : Finset (Fin M))
    (k : DetTransitionAttemptOut n S.card → β) : DetTransitionAttemptOut n S.card → β :=
  fun raw => k (flagUpdate S raw)

lemma routeFlags_eq {n M : ℕ} {β : Type*} (S : Finset (Fin M))
    (k : DetTransitionAttemptOut n S.card → β) : routeFlags S k = k := by
  funext raw; unfold routeFlags; rw [flagUpdate_eq]

noncomputable def quarter {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (qIdx : ℕ) (qFin : Bool) (qE : ℕ) (curSt : DetRetryTreeState n m₀) :
    AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2 :=
  if 0 < runActive curSt.active then
    protoBind (sub qIdx qFin qE curSt) fun o₁ =>
      let missSt := restrictChecked curSt o₁.missed
      protoMap (fun o₂ =>
        { passedState := o₁.passedState.merge o₂.passedState
          missed := o₂.missed
          voteSign := fun i => runMerge (o₁.voteSign i) (o₂.voteSign i) })
        (sub qIdx qFin qE missSt)
  else
    .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                             assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := curSt.zPrevRat }
            missed := ∅, voteSign := fun _ => none }

theorem quarter_eq {n m₀ : ℕ}
    (sub : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2) :
    quarter sub = detRetryTreeQuarter sub := by
  funext idx f e st
  by_cases h : st.active.Nonempty <;>
    simp only [quarter, runMerge_eq, runActive_eq, Finset.card_pos, restrictChecked_eq, detRetryTreeQuarter,h,↓reduceIte]
  rfl

noncomputable def retry (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) :
    (r idx : ℕ) → (isFinal : Bool) → (E_end : ℕ) → DetRetryTreeState n m₀ →
      AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2
  | 0, idx, isFinal, E_end, dst =>
      let ν := 2 ^ R
      let H := ν ^ 2
      let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
      let tExp_cur := pauliScheduleStrengthExp H m₀ aExp idx
      let tExp_next := pauliScheduleStrengthExp H m₀ aExp (idx + 1)
      letI := checkActive dst.active
      if hne : dst.active.Nonempty then
        if hwf : (∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp_cur) ∧
            (∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k) ∧
            (∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
              (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
              hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂) then
          have hm_act : 1 ≤ dst.active.card := Finset.Nonempty.card_pos hne
          let eA := dst.active.pauliActiveOrder
          let dbun := dst.toBundle P_pos tExp_cur k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
          let p_act_rat : Fin dst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
          let z_act_rat : Fin dst.active.card → RatPair := fun q => dst.zPrevRat (eA.symm q).1
          protoBind (UniformKernel.transition synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits) (routeFlags dst.active fun out =>
            let passedSet : Finset (Fin m₀) :=
              dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := dst.active \ passedSet
            let nextSt : DetRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨dst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrevRat := fun i => if hi : i ∈ dst.active then out.zNewRat (eA ⟨i, hi⟩) else dst.zPrevRat i }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome dst.active.card out.outCircuit.k) =>
                let voteFn := fun i => runScatter dst.active out.passed (fun q => UniformPilot.runSign (out.zNewRat q) reads q) i
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (protoRepeat V_ν (UniformKernel.readout synth out.outCircuit R_trot p_sk p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none })
        else
          .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                                   assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
                  missed := dst.active, voteSign := fun _ => none }
      else
        .halt { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
                                 assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := dst.zPrevRat }
                missed := ∅, voteSign := fun _ => none }
  | r + 1, idx, isFinal, E_end, dst =>
      let qLen := 4 ^ r
      let kScale := 2 ^ (r + 1)
      let Q := quarter (retry synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r)
      protoBind (Q idx false kScale dst) fun o0 =>
      protoBind (Q (idx + qLen) false kScale o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * qLen) false kScale o1.passedState) fun o2 =>
      protoMap (fun o3 =>
        { passedState := o3.passedState
          missed := runUnion (runUnion (runUnion o0.missed o1.missed) o2.missed) o3.missed
          voteSign := o3.voteSign })
        (Q (idx + 3 * qLen) isFinal E_end o2.passedState)

set_option maxHeartbeats 1600000 in
theorem retry_eq (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) (r : ℕ) :
    retry synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r =
    detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r := by
  induction r with
  | zero =>
    funext idx f e st
    rw [retry,detRetryTreeSubProto]
    simp only [routeFlags_eq,runScatter_eq,UniformKernel.readout_eq,routed,passed,UniformKernel.transition_eq,UniformPilot.runSign_eq]
    rfl
  | succ r ih =>
    funext idx f e st
    rw [retry,detRetryTreeSubProto,ih,quarter_eq]
    simp only [runUnion_eq]

def routeStart {n m V : ℕ} {β : Type*} (P : Fin m → PauliString n)
    (p : Fin m → RatPair) (outs : Fin V → Fin n → Qubit × Qubit)
    (k : (Fin m → RatPair × Bool) → β) :=
  k (fun i => UniformKernel.update (P i) (p i) outs)

lemma routeStart_eq {n m V : ℕ} {β : Type*} (P : Fin m → PauliString n)
    (p : Fin m → RatPair) (outs : Fin V → Fin n → Qubit × Qubit)
    (k : (Fin m → RatPair × Bool) → β) (hv : 0 < V) :
    routeStart P p outs k = k (fun i => (bellTallyRat hv (P i) outs,
      ((p i).mul ⟨1,2,by decide⟩).leCheck (bellTallyRat hv (P i) outs).abs)) := by
  simp only [routeStart, UniformKernel.update_eq _ _ _ hv]

noncomputable def roundRAM (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2 :=
  let ν := 2 ^ R
  let H := ν ^ 2
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let C₀ := detColdStartCircuit P_pos H aExp k hk
  let V_ν := pauliV a ν
  protoBind (protoRepeat V_ν (UniformKernel.compare synth C₀ R_trot p_sk p_bits)) fun bellOuts =>
    routeStart P_pos p_pos_rat bellOuts fun results =>
    let z₀_rat : Fin m₀ → RatPair := fun i => (results i).1
    let passed₀ : Finset (Fin m₀) :=
      Finset.univ.filter fun i => (results i).2 = true
    let missed₀ : Finset (Fin m₀) := Finset.univ \ passed₀
    let initSt : DetRetryTreeState n m₀ :=
      { active := passed₀
        groups := [⟨m₀, C₀⟩]
        hgrp_pos := fun g => by fin_cases g; exact hm₀
        assign := fun i _ => ⟨⟨0, by simp⟩, i⟩
        zPrevRat := z₀_rat }
    protoMap (fun o => { o with missed := runUnion missed₀ o.missed })
      (retry synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits R 0 true ν initSt)

theorem roundRAM_eq (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k)
    (p_pos_rat : Fin m₀ → RatPair) (R_trot p_sk p_bits : ℕ) :
    roundRAM synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits =
    detPauliRoundProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits := by
  have hv : 0 < pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) := le_max_left 1 _
  simp only [roundRAM,detPauliRoundProto,retry_eq,UniformKernel.compare_eq,
    routeStart_eq _ _ _ _ hv,runUnion_eq]

end WUP.PauliTomography.UniformRetry
