import WUP.PauliTomography.UniformTransitionWork
import WUP.PauliTomography.UniformKernelWork

/-! Uniform widths of the exact fields and Bell comparison records saved by
a single Main 1 transition. The statements quantify over every transcript. -/

namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.GeneralTomography WUP.WeakMeasurement
open AdaptiveBatchProtocol

set_option maxHeartbeats 2000000

variable {U n m G a u t : ℕ}

lemma bellTallyRat_fits {V : ℕ} (hV : 0 < V) (P : PauliString n)
    (outs : Fin V → Fin n → Qubit × Qubit) (hu : V + 2 ≤ U) :
    PulseFits U (bellTallyRat hV P outs) := by
  have ht : |bellTallyInt P outs| ≤ (V : ℤ) := by
    calc
      _ ≤ ∑ j, |bellPauliSignInt P (outs j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin V, (1 : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h : |(bellPauliSignInt P (outs j) : ℝ)| ≤ 1 := by
          rw [bellPauliSignInt_cast]
          exact abs_le.mpr (bellPauliSign_bounds _ _)
        exact_mod_cast h
      _ = _ := by simp
  have h : (bellTallyInt P outs).natAbs ≤ V := by
    exact_mod_cast (show ((bellTallyInt P outs).natAbs : ℤ) ≤ V by
      rw [Int.natCast_natAbs]; exact ht)

  have hd : 4 * V < 2^U := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
    rw [pow_add, Nat.mul_comm (2 ^ V)]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)
  exact ⟨lt_of_le_of_lt (h.trans (by omega)) hd, hd⟩

theorem pauliTwoLamRat_child_fits (hu : u ≤ U) (ht : 4^t ≤ U) :
    PulseFits (childWidth U) (pauliTwoLamRat u t) := by
  have htt : t ≤ U := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) t).trans ht)
  exact lambda_fits (by have := childWidth_ge U; omega)

/-- The saved circuit and the next estimates come from the prefix and Bell
record of this transcript, including branches of zero probability. -/
theorem transition_saved_record (synth : UniformFiniteSynth1) (a u E : ℕ)
    (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ)
    (τ : Transcript (detOneTransitionProto synth a u E db p z R q b)) :
    let o := transcriptOut τ
    ∃ (pref : Prefix a u db (lengthOfPath a))
      (ys : Fin (pauliV (Dy a) E) → Fin n → Qubit × Qubit),
      o.outCircuit = detOneTransitionBuildCircuit a u db p z pref ∧
      ∀ i, o.zNewRat i = bellTallyRat (le_max_left 1 _) (db.P_pos i) ys := by
  dsimp only
  obtain ⟨τh, τb, hEq⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τbell, hEqb⟩ := protoMap_transcriptOut_exists _ _ τb
  erw [hEq, hEqb]
  exact ⟨transcriptOut τh, transcriptOut τbell, rfl, fun _ => rfl⟩

theorem transition_zNewRat_fits (synth : UniformFiniteSynth1) (a u E : ℕ)
    (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ)
    (hV : pauliV (Dy a) E + 2 ≤ U)
    (τ : Transcript (detOneTransitionProto synth a u E db p z R q b)) :
    ∀ i, PulseFits U ((transcriptOut τ).zNewRat i) := by
  obtain ⟨_, ys, _, he⟩ := transition_saved_record synth a u E db p z R q b τ
  intro i
  rw [he i]
  exact bellTallyRat_fits _ _ _ hV

theorem savedField_fits (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db (lengthOfPath a))
    (hr : pauliR (Dy a) ≤ U) (hb : pauliB (Dy a) ≤ U) (hv : db.tExp ≤ U) (hu : u ≤ U)
    (ho : ∀ g, (db.circ g).L ≤ U) (ht : 4^newSlots db u ≤ U)
    (hp : ∀ i, PulseFits U (p i)) (hz : ∀ i, PulseFits U (z i)) :
    ∀ j i, PulseFits (childWidth U)
      ((detOneTransitionBuildCircuit a u db p z pref).fieldCoeffsRat j i) := by
  rw [← save_eq]
  intro j i
  have hj : j.val < 256 * pauliR (Dy a) := j.isLt
  have hj' : j.val + 1 ≤ lengthOfPath a := by
    unfold lengthOfPath
    rw [rotStep_one_eq]
    omega
  exact value_fits db p z pref i ⟨j.val+1,by omega⟩ hj' hr hb hv hu (ho (db.grp i)) ht (hp i) (hz i)

theorem transition_field_fits (synth : UniformFiniteSynth1) (a u E : ℕ)
    (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ)
    (hr : pauliR (Dy a) ≤ U) (hb : pauliB (Dy a) ≤ U) (hv : db.tExp ≤ U) (hu : u ≤ U)
    (ho : ∀ g, (db.circ g).L ≤ U) (ht : 4^newSlots db u ≤ U)
    (hp : ∀ i, PulseFits U (p i)) (hz : ∀ i, PulseFits U (z i))
    (τ : Transcript (detOneTransitionProto synth a u E db p z R q b)) :
    ∀ j i, PulseFits (childWidth U) ((transcriptOut τ).outCircuit.fieldCoeffsRat j i) := by
  obtain ⟨pref, _, he, _⟩ := transition_saved_record synth a u E db p z R q b τ
  rw [he]
  exact savedField_fits db p z pref hr hb hv hu ho ht hp hz

theorem transition_saved_fits (synth : UniformFiniteSynth1) (a u E : ℕ)
    (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ)
    (hr : pauliR (Dy a) ≤ U) (hb : pauliB (Dy a) ≤ U) (hv : db.tExp ≤ U) (hu : u ≤ U)
    (ho : ∀ g, (db.circ g).L ≤ U) (ht : 4^newSlots db u ≤ U)
    (hp : ∀ i, PulseFits U (p i)) (hz : ∀ i, PulseFits U (z i))
    (hV : pauliV (Dy a) E + 2 ≤ U) (hbits : b ≤ U)
    (τ : Transcript (detOneTransitionProto synth a u E db p z R q b)) :
    let o := transcriptOut τ
    SavedFits o.outCircuit b (childWidth U) ∧ ∀ i, PulseFits U (o.zNewRat i) := by
  intro o
  refine ⟨?_, transition_zNewRat_fits synth a u E db p z R q b hV τ⟩
  obtain ⟨pref, _, he, _⟩ := transition_saved_record synth a u E db p z R q b τ
  change o.outCircuit = _ at he
  rw [he]
  exact ⟨savedField_fits db p z pref hr hb hv hu ho ht hp hz,
    pauliTwoLamRat_child_fits hu ht, by have := childWidth_ge U; omega⟩

end WUP.PauliTomography.UniformKernel
