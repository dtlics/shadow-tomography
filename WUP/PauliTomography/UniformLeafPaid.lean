import WUP.PauliTomography.UniformStageBounds

/-! A leaf of the executed retry kernel pays for saved records, the new
transition, its Bell update, and the optional final batch on the new record. -/
noncomputable section
namespace WUP.PauliTomography.UniformPublic
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement UniformKernel AdaptiveBatchProtocol
open UniformGroups
set_option maxHeartbeats 2000000
variable {U M idx E : ℕ} {d : Schedule.Public} {P : Fin M → PauliString d.n}
  {s : DetRetryTreeState d.n M}

def LeafPaid (h : Schedule.Dispatch U d) (hs : UniformGroups.Ready U d P idx s)
    (p : Fin M → RatPair) (E : ℕ) : Prop :=
  (∀ g : Fin s.groups.length, let C := (s.groups.get g).2
    ∃ hk : C.k = 2^Nat.clog 2 C.k, ∀ (x : ReadoutTape C d.bits)
      (o : Fin C.L → QubitVec (4*C.k)) (y : ReplayTape C d.bits),
      readoutWork C d.R d.sk (childWidth U) hk x o +
        replayWork C d.R d.sk (childWidth U) y + extractionBudget U ≤ childBudget U) ∧
  (s.active.Nonempty →
    let db := bundle P d.h d.a d.k h.hkpos s idx hs.valid
    let u := strength d.h M d.a (idx+1)
    let x := fun i => p (s.active.pauliActiveOrder.symm i).1
    let z := fun i => s.zPrevRat (s.active.pauliActiveOrder.symm i).1
    ∀ τ : (transition uniformFiniteSynth1_of_finiteSK d.a u E db x z d.R d.sk d.bits).Transcript,
      let o := transcriptOut τ
      let C := o.outCircuit
      Stored U d.bits s.active.card C ∧ (∀ i, PulseFits U (o.zNewRat i)) ∧
      ∀ _reads : Fin (pauliV (Dy d.a) (2^d.h)) → Fin C.L → SlotOutcome s.active.card C.k,
        groupWork U s + pathCharge U d.a u E (childBudget U) db +
          UniformRetry.finalOps C d.R d.sk d.bits (childWidth U)
            (pauliV (Dy d.a) (2^d.h)) (pauliV (Dy d.a) E) ≤ stageBudget U)

theorem leaf_paid (h : Schedule.Dispatch U d) (hM : M ≤ d.m)
    (hs : UniformGroups.Ready U d P idx s) (hE : E ≤ 2^d.h)
    (p : Fin M → RatPair) (hp : ∀ i, PulseFits U (p i)) : LeafPaid h hs p E := by
  refine ⟨record_work h hM hs, ?_⟩
  intro hn db u x z
  have t := transition_work h hM hs hE p hp
  dsimp only at t
  rw [transition_eq] at t ⊢
  intro τ o C
  obtain ⟨hc,hz⟩ := closed h hM uniformFiniteSynth1_of_finiteSK P hp idx E s hs hn hE τ
  refine ⟨hc,hz,?_⟩
  intro reads
  obtain ⟨_,ys,he,_⟩ := transition_saved_record uniformFiniteSynth1_of_finiteSK d.a u E db x z
    d.R d.sk d.bits τ
  have hk : C.k = d.k := congrArg (fun v => v.k) he
  have hm : s.active.card ≤ M := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  exact (Nat.add_le_add_left
    (final_work h (hm.trans hM) C hc hk x hE ys reads db.P_pos) _).trans (t τ)

end WUP.PauliTomography.UniformPublic
