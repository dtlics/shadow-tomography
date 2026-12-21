import WUP.PauliTomography.UniformPairInvariantTree
import WUP.PauliTomography.UniformPairFeedback

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.GeneralTomography WUP.InfoGain WUP.WeakMeasurement
open WUP.FeedbackInfo AdaptiveBatchProtocol
noncomputable section
set_option maxHeartbeats 1500000

variable {n : ℕ}

lemma built (U : ℕ) : Built U := by
  intro n m G a uExp hr db p z h hm ht hu hR hB hp hz
  obtain ⟨htr,hc,hf⟩ := build_fits a uExp hr db p z h hm ht hu hR hB hp hz
  exact ⟨⟨hu,hR,htr⟩,⟨hu,hR,hc,hf⟩⟩

lemma cold_fits {m₀ H aExp U : ℕ} (P : Fin m₀ → PauliString n) (hU : 2 ≤ U)
    (hinit : pauliStartStrengthExp H m₀ aExp ≤ U) :
    VerifFits U (detPairColdStartCircuit P H aExp) := by
  have hf : Fits U (RatPair.ofNat 0) := by
    change 0 < 2^fieldBits U ∧ 1 < 2^fieldBits U
    have h := fieldBits_ge U
    have h' : fieldBits U < 2^fieldBits U := Nat.lt_two_pow_self
    omega
  exact ⟨hinit,hU,fun _ => hf,fun _ _ => hf⟩

theorem retry_audit (synth : UniformFiniteSynth1)
    {m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair) (rt sk bits : ℕ)
    (r idx : ℕ) (fin : Bool) (E : ℕ) (st : DetPairRetryState n m₀) (U : ℕ)
    (hM : m₀ ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hb : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) m₀ aExp j ≤ U)
    (hv : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) ≤ U)
    (hp : ∀ i, Small U (p i))
    (hdepth : r ≤ R) (hE : E ≤ 2^R) (hs : Invariant U st) (hG : st.groups.length ≤ U) :
    Certified synth rt sk bits U (detPairRetrySubProto synth P R aExp ha hm p rt sk bits r idx fin E st) (8^r) (2^r) :=
  retry_of_built (built U) synth P R aExp ha hm p rt sk bits hM hν hr hb ht hv hp r idx fin E st
    hdepth hE ⟨hs,hG⟩

theorem retry_invariant (synth : UniformFiniteSynth1)
    {m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair) (rt sk bits : ℕ)
    (r idx : ℕ) (fin : Bool) (E : ℕ) (st : DetPairRetryState n m₀) (U : ℕ)
    (hM : m₀ ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hb : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) m₀ aExp j ≤ U)
    (hv : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) ≤ U)
    (hp : ∀ i, Small U (p i))
    (hdepth : r ≤ R) (hE : E ≤ 2^R) (hs : Invariant U st) (hG : st.groups.length ≤ U) :
    ∀ τ : (detPairRetrySubProto synth P R aExp ha hm p rt sk bits r idx fin E st).Transcript,
      Invariant U (transcriptOut τ).passedState :=
  fun τ => ((retry_audit synth P R aExp ha hm p rt sk bits r idx fin E st U hM hν hr hb ht hv hp hdepth hE hs hG).2 τ).1

theorem round_audit (synth : UniformFiniteSynth1)
    {m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair) (rt sk bits : ℕ)
    (U : ℕ) (hU : 2 ≤ U)
    (hM : m₀ ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hb : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) m₀ aExp j ≤ U)
    (hv : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) ≤ U)
    (hp : ∀ i, Small U (p i))
    (hinit : pauliStartStrengthExp ((2^R)^2) m₀ aExp ≤ U)
    (bellOuts : Fin (pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R)) → Fin n → Qubit × Qubit) :
    let z₀ := fun i => bellTallyRat (V := pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R)) (le_max_left 1 _) (P i) bellOuts
    let active := Finset.univ.filter fun i => detPairInitialPass (p i) (z₀ i) = true
    let st : DetPairRetryState n m₀ :=
      ⟨active, [⟨m₀,detPairColdStartCircuit P ((2^R)^2) aExp⟩], fun i _ => ⟨⟨0,by simp⟩, i⟩, z₀⟩
    Invariant U st ∧
    Certified synth rt sk bits U (detPairRetrySubProto synth P R aExp ha hm p rt sk bits R 0 true (2^R) st) (8^R) (2^R) := by
  intro z₀ active st
  have hs : Invariant U st := by
    refine ⟨fun i => bell_small (le_max_left 1 _) (P i) bellOuts hv, ?_⟩
    intro g
    fin_cases g
    exact ⟨hM,cold_fits P hU hinit⟩
  exact ⟨hs,retry_audit synth P R aExp ha hm p rt sk bits R 0 true (2^R) st U hM hν hr hb ht hv hp
    le_rfl le_rfl hs (show 1 ≤ U by omega)⟩

theorem round_invariant (synth : UniformFiniteSynth1)
    {m₀ : ℕ} (P : Fin m₀ → PauliString n)
    (R aExp : ℕ) (ha : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm : 1 ≤ m₀) (p : Fin m₀ → RatPair) (rt sk bits : ℕ)
    (U : ℕ) (hU : 2 ≤ U)
    (hM : m₀ ≤ U) (hν : 2^R ≤ U)
    (hr : pauliR ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (hb : pairB ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ U)
    (ht : ∀ j, pauliScheduleStrengthExp ((2^R)^2) m₀ aExp j ≤ U)
    (hv : pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R) ≤ U)
    (hp : ∀ i, Small U (p i))
    (hinit : pauliStartStrengthExp ((2^R)^2) m₀ aExp ≤ U) :
    ∀ τ : (detPairRoundProto synth P R aExp ha hm p rt sk bits).Transcript,
      Invariant U (transcriptOut τ).passedState := by
  unfold detPairRoundProto
  intro τ
  obtain ⟨τ₁,τ₂,he⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τ₃,he'⟩ := protoMap_transcriptOut_exists _ _ τ₂
  rw [he,he']
  exact ((round_audit synth P R aExp ha hm p rt sk bits U hU hM hν hr hb ht hv hp hinit
    (transcriptOut τ₁)).2.2 τ₃).1

end
end WUP.PauliTomography.UniformPair
