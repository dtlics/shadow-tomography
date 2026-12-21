import WUP.PauliTomography.UniformPairMove
import WUP.PauliTomography.UniformPairInvariant
import WUP.PauliTomography.UniformPulseProgram

/-! A certificate for movement along the actual retry recursion. At
depth zero it accounts for constructing the bundle. At positive depth
it charges all four quarters and both subcalls even on early exits. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.GeneralTomography WUP.InfoGain WUP.WeakMeasurement
open WUP.FeedbackInfo AdaptiveBatchProtocol
noncomputable section
set_option maxHeartbeats 2000000

variable {n m U : ℕ}

def missedState (s : DetPairRetryState n m) (missed : Finset (Fin m)) : DetPairRetryState n m :=
  if h : missed ⊆ s.active then s.restrict missed h
  else ⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), s.zPrev⟩

lemma missedSized (s : DetPairRetryState n m) (hs : Sized U U s) (missed : Finset (Fin m)) :
    Sized U U (missedState s missed) := by
  unfold missedState
  split
  · exact ⟨⟨hs.1.1, hs.1.2⟩, hs.2⟩
  · exact ⟨⟨hs.1.1, fun g => Fin.elim0 g⟩, Nat.zero_le _⟩

inductive Moves (U : ℕ) {n m : ℕ} :
    AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2 → ℕ → Prop
  | leaf (P : Fin m → PauliString n) (R a : ℕ) (ha : (2:ℝ)^(-(a:ℤ)) ≤ 1/8)
      (hm : 1 ≤ m) (p : Fin m → RatPair) (rt sk b idx : ℕ) (fin : Bool)
      (E : ℕ) (s : DetPairRetryState n m) (cost : baseWork s + pointerWork U ≤ moveBudget U) :
      Moves U (detPairRetrySubProto pulseSK P R a ha hm p rt sk b 0 idx fin E s) (moveBudget U)
  | branch (P : Fin m → PauliString n) (R a : ℕ) (ha : (2:ℝ)^(-(a:ℤ)) ≤ 1/8)
      (hm : 1 ≤ m) (p : Fin m → RatPair) (rt sk b idx : ℕ) (fin : Bool)
      (E r C : ℕ) (st : DetPairRetryState n m)
      (initial : Sized U U st) (endE : E ≤ 2^R) (scale : 2^(r+1) ≤ 2^R)
      (children : ∀ i f e s, e ≤ 2^R → Sized U U s →
        Moves U (detPairRetrySubProto pulseSK P R a ha hm p rt sk b r i f e s) C)
      (quarters : ∀ i f e s, e ≤ 2^R → Sized U U s →
        let sub := detPairRetrySubProto pulseSK P R a ha hm p rt sk b r
        (∀ τ : (detPairRetryQuarter sub i f e s).Transcript,
          Sized U U (transcriptOut τ).passedState) ∧
        ∀ τ : (sub i f e s).Transcript,
          let o := transcriptOut τ
          Sized U U (missedState s o.missed) ∧
          ∀ σ : (sub i f e (missedState s o.missed)).Transcript,
            restrictWork s o.missed + mergeWork o.passedState (transcriptOut σ).passedState + pointerWork U ≤
              moveBudget U) :
      Moves U (detPairRetrySubProto pulseSK P R a ha hm p rt sk b (r+1) idx fin E st)
        (4*(2*C+moveBudget U))
  | mono {P C D} (h : Moves U P C) (hcost : C ≤ D) : Moves U P D

theorem retry_moves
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
    (hdepth : r ≤ R) (hE : E ≤ 2^R) (hs : Invariant U st) (hG : st.groups.length ≤ U) (hn : n ≤ U) :
    Moves U (detPairRetrySubProto pulseSK P R aExp ha hm p rt sk bits r idx fin E st)
      (3*8^r*moveBudget U) := by
  suffices Moves U (detPairRetrySubProto pulseSK P R aExp ha hm p rt sk bits r idx fin E st)
      ((3*8^r-2)*moveBudget U) from
    this.mono (Nat.mul_le_mul_right _ (Nat.sub_le ..))
  induction r generalizing idx fin E st with
  | zero =>
    rw [pow_zero, show (3*1-2:ℕ) = 1 by decide, one_mul]
    exact .leaf _ _ _ _ _ _ _ _ _ _ _ _ _ (baseWork_room hn hM ⟨hs,hG⟩)
  | succ r ih =>
    have hk := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hdepth
    have hl : 2*2^r ≤ U := by rw [← pow_succ']; exact hk.trans hν
    have cert := fun i f e s (he : e ≤ 2^R) (hh : Sized U U s) =>
      retry_audit pulseSK P R aExp ha hm p rt sk bits r i f e s U hM hν hr hb ht hv hp
        (by omega) he hh.1 hh.2
    refine Moves.mono (.branch P R aExp ha hm p rt sk bits idx fin E r
      ((3*8^r-2)*moveBudget U) st ⟨hs,hG⟩ hE hk
      (fun i f e s he hh => ih i f e s (by omega) he hh.1 hh.2) ?_) ?_
    · intro i f e s he hh sub
      refine ⟨fun τ => ?_, fun τ => ?_⟩
      · have hq := (quarter_cert sub i f e (8^r) (2^r) (fun t => cert i f e t he) s hh).2 τ
        exact ⟨hq.1,hq.2.trans hl⟩
      · intro o
        have hx := missedSized s hh o.missed
        refine ⟨hx,fun σ => ?_⟩
        have h₁ := (cert i f e s he hh).2 τ
        have h₂ := (cert i f e _ he hx).2 σ
        exact quarterWork_room hn hM hh ⟨h₁.1,by have := h₁.2; omega⟩
          ⟨h₂.1,by have := h₂.2; omega⟩ o.missed
    · rw [← Nat.mul_assoc 2, ← Nat.succ_mul, ← Nat.mul_assoc 4]
      apply Nat.mul_le_mul_right
      rw [pow_succ]
      have : 0 < (8:ℕ)^r := by positivity
      omega

theorem round_moves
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
    (hn : n ≤ U) (bellOuts : Fin (pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R)) → Fin n → Qubit × Qubit) :
    let z₀ := fun i => bellTallyRat (V := pauliV ((2 : ℝ) ^ (-(aExp : ℤ))) (2^R)) (le_max_left 1 _) (P i) bellOuts
    let active := Finset.univ.filter fun i => detPairInitialPass (p i) (z₀ i) = true
    let st : DetPairRetryState n m₀ :=
      ⟨active, [⟨m₀,detPairColdStartCircuit P ((2^R)^2) aExp⟩], fun i _ => ⟨⟨0,by simp⟩, i⟩, z₀⟩
    Moves U (detPairRetrySubProto pulseSK P R aExp ha hm p rt sk bits R 0 true (2^R) st) (3*8^R*moveBudget U) := by
  intro z₀ active st
  have hs : Invariant U st := by
    refine ⟨fun i => bell_small (le_max_left 1 _) (P i) bellOuts hv, ?_⟩
    intro g
    fin_cases g
    exact ⟨hM,cold_fits P hU hinit⟩
  exact retry_moves P R aExp ha hm p rt sk bits R 0 true (2^R) st U hM hν hr hb ht hv hp
    le_rfl le_rfl hs (show 1 ≤ U by omega) hn

end
end WUP.PauliTomography.UniformPair
