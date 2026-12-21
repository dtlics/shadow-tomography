import WUP.PauliTomography.UniformTransitionField
import WUP.PauliTomography.UniformTransitionBell
import WUP.PauliTomography.UniformKernel

/-! Assemble a dependent training path, save the resulting fields and
evaluate the fresh comparison record. The prefix queries do not depend
on whether the circuit is live or being saved. -/
set_option maxHeartbeats 2500000

noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo WUP.GeneralTomography

variable {n m G : ℕ}

def step (synth : UniformFiniteSynth1) (a u : ℕ) (db : DetSavedGroupBundle n m G)
    (p z : Fin m → RatPair) (R q b : ℕ) :=
  if hpow : db.k = 2^Nat.clog 2 db.k then
    ExtraCoin.transitionStep synth a u db hpow R q b (fun j pref i => value a u db p z pref i j)
  else detOneTransitionStepProto synth a u db p z R q b

theorem step_eq (synth : UniformFiniteSynth1) (a u : ℕ) (db : DetSavedGroupBundle n m G)
    (p z : Fin m → RatPair) (R q b : ℕ) :
    step synth a u db p z R q b = detOneTransitionStepProto synth a u db p z R q b := by
  unfold step
  split
  · rename_i hpow
    refine ExtraCoin.transitionStep_eq synth a u db hpow p z R q b _ ?_
    intro j pref i hj
    exact value_eq a u db p z pref i ⟨j,hj⟩ le_rfl
  · rfl

abbrev lengthOfPath (a : ℕ) := 1*rotStep (pauliR (Dy a)) 1 + 1

def save (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db (lengthOfPath a)) : DetPauliSavedCircuit n m where
  P_pos := db.P_pos
  uExp := u
  slotExp := newSlots db u
  k := db.k
  hk := db.hk
  isCold := false
  rRot := pauliR (Dy a)
  hrRot := le_max_left 1 _
  fieldCoeffsRat := fun j i => value a u db p z pref i (j.val+1)

theorem save_eq (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db (lengthOfPath a)) :
    save a u db p z pref = detOneTransitionBuildCircuit a u db p z pref := by
  unfold save detOneTransitionBuildCircuit
  dsimp only
  congr 1
  funext j i
  have hj : j.val < 256 * pauliR (Dy a) := by simpa using j.isLt
  have hj' : j.val + 1 ≤ lengthOfPath a := by
    unfold lengthOfPath
    rw [rotStep_one_eq]
    omega
  exact value_eq a u db p z pref i ⟨j.val+1,by omega⟩ hj'

def transition (synth : UniformFiniteSynth1)
    (a u E : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (DetTransitionAttemptOut n m) 2 :=
  protoBind (depPathBatchProto (oneTransitionStepV (Dy a) (Dy u) db.toIdeal)
    (step synth a u db p z R q b) (lengthOfPath a)) fun pref =>
    let C := save a u db p z pref
    protoMap (fun ys : Fin (pauliV (Dy a) E) → Fin n → Qubit × Qubit =>
      let results := fun i => update (db.P_pos i) (p i) ys
      { outCircuit := C
        zNewRat := fun i => (results i).1
        passed := fun i => (results i).2 })
      (protoRepeat (pauliV (Dy a) E) (compare synth C R q b))

theorem transition_eq (synth : UniformFiniteSynth1)
    (a u E : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair) (R q b : ℕ) :
    transition synth a u E db p z R q b =
      detOneTransitionProto synth a u E db p z R q b := by
  dsimp only [transition, detOneTransitionProto]
  rw [step_eq]
  congr 1
  funext pref
  rw [save_eq, compare_eq]
  have hv : 0 < pauliV (Dy a) E := le_max_left 1 _
  simp only [update_eq _ _ _ hv]

end WUP.PauliTomography.UniformKernel

