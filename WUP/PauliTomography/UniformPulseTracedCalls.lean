import WUP.PauliTomography.UniformPulseTraced
import WUP.PauliTomography.UniformKernelWork
import WUP.PauliTomography.UniformPairPulseBounds

noncomputable section
namespace WUP.PauliTomography.PulseTrace
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement
variable {n m b k w R p U : ℕ}
set_option maxHeartbeats 2000000

/-- A reservation indexed by the original cost, plus the extra bit traces
it can discharge. These rules permit arbitrary branching and repetition. -/
def Paid (a x : ℕ) := a + x ≤ charge a

theorem zero (a : ℕ) : Paid a 0 := by simpa [Paid] using base a

theorem prepay {a x : ℕ} (b : ℕ) (h : Paid a x) : Paid (b+a) x := by
  unfold Paid
  rw [add_assoc]
  exact (Nat.add_le_add (base b) h).trans (add _ _)

theorem suffix {a x : ℕ} (b : ℕ) (h : Paid a x) : Paid (a+b) x := by
  rw [Nat.add_comm]; exact prepay _ h

theorem combine {ι : Type*} (t : Finset ι) {f g : ι → ℕ}
    (h : ∀ i, Paid (f i) (g i)) : Paid (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  unfold Paid
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum (fun i _ => h i)).trans (sum t f)

theorem reserve {a x c : ℕ} (ha : a ≤ c) (h : Paid a x) : Paid c x := by
  simpa only [Nat.sub_add_cancel ha] using prepay (c-a) h

section
open UniformKernel

def replayExtra (C : DetPauliSavedCircuit n m) (R p : ℕ) (x : ReplayTape C b) :=
  let t := cut C x.slot
  let c := C.fieldCoeffsRat (pick C x.mixBits)
  ∑ i : Fin C.L, if i ≤ t then
    surcharge (PulseTerm.branch C.P_pos c (pauliTwoLamRat C.uExp C.slotExp) (signsOf (x.sign i))
      (if i = t then midpointRat b (valOf x.mid) else RatPair.ofNat 1)) R p
    else 0

theorem replay_paid (C : DetPauliSavedCircuit n m) (x : ReplayTape C b)
    (hR : 1 ≤ R) (hp : 1 ≤ p) (h : SavedFits C b w) :
    Paid (compareCost C R p b w) (replayExtra C R p x) := by
  refine reserve (replayWork_le C R p x hR hp h) ?_
  unfold replayWork replayExtra
  dsimp only
  refine suffix _ (prepay _ (combine _ ?_))
  intro i
  split
  · exact prepay _ (pulse_le _ _ hp)
  · exact zero _

def readoutExtra (C : DetPauliSavedCircuit n m) (R p : ℕ)
    (hk : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C b) :=
  let c := C.fieldCoeffsRat (pick C x.mixBits)
  ∑ i, surcharge (PulseTerm.slot C.P_pos c C.P_pos (pauliTwoLamRat C.uExp C.slotExp)
    ((x.slot i).bins hk) (x.slot i).wires) R p

theorem readout_paid (C : DetPauliSavedCircuit n m)
    (hk : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C b) (o : Fin C.L → QubitVec (4*C.k))
    (hR : 1 ≤ R) (hp : 1 ≤ p) (h : SavedFits C b w) :
    Paid (readoutCost C R p b w) (readoutExtra C R p hk x) := by
  refine reserve (readoutWork_le C R p hk x o hR hp h) ?_
  unfold readoutWork readoutExtra
  dsimp only
  exact prepay _ (combine _ (fun _ => pulse_le _ _ hp))

theorem physical_word (Q : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (bins : Fin m → Fin (4*k)) (g : QubitVec m) :
    detSlotBinMeasWord n k ++ reindexCliffordTWord (dataFirstSlotPerm n k)
      (word (PulseTerm.slot Q c Q lam bins g) R p) ++ ancillaHWord n (4*k) (4*k) le_rfl =
      detPhysicalSlotWord pulseSK Q c Q lam R p bins g := by
  rw [word_eq]
  exact PulseTerm.physical_eq _ _ _ _ _ _ _ _

theorem branch_word (P : Fin m → PauliString n) (c : Fin m → RatPair)
    (lam : RatPair) (z : QubitVec m) (t : RatPair) :
    word (PulseTerm.branch P c lam z t) R p = detBranchWord pulseSK P c lam z t R p :=
  (word_eq _ _ _).trans (PulseTerm.branch_eq ..)
end

open UniformPair

theorem train_word (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) :
    word (trainTerms P u c) R p =
      detPauliPulseWord pulseSK (pairTrainPulsePauli P) (detPairTrainCoeff u c) R p :=
  (word_eq _ _ _).trans (trainWord_eq ..)

theorem verif_word (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) :
    word (verifTerms P u c) R p =
      detPauliPulseWord pulseSK (singleVerifPulsePauli P) (detPairVerifCoeff u c) R p :=
  (word_eq _ _ _).trans (verifWord_eq ..)

theorem train_paid (C : DetPairTrainCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cHat j i)) (j : Fin C.L_mix) :
    Paid (pulseBudget U) (surcharge (trainTerms C.P_pos C.uExp (C.cHat j)) R p) :=
  reserve (trainReadoutWork_le C hn hm hu hr hR hRU hp hpU hb hc j)
    (prepay _ (pulse_le _ _ hp))

theorem verif_paid (C : DetPairVerifCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cF j i)) (j : Fin C.L_mix) :
    Paid (pulseBudget U) (surcharge (verifTerms C.P_pos C.uExp (C.cF j)) R p) :=
  reserve (verifReadoutWork_le C hn hm hu hr hR hRU hp hpU hb hc j)
    (prepay _ (pulse_le _ _ hp))

theorem bell_paid (C : DetPairVerifCircuit n m)
    (hn : n ≤ U) (hm : m ≤ U) (hu : C.uExp ≤ U) (hr : C.rRot ≤ U)
    (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 1 ≤ p) (hpU : p ≤ U)
    (hb : b ≤ U) (hc : ∀ j i, PulseFits U (C.cF j i)) (j : Fin C.L_mix)
    (z : Fin (2^m)) (q : Fin (2^b)) :
    Paid (pulseBudget U) (surcharge (PulseTerm.branch C.P_pos (C.cF j) (RatPair.ofPow2Neg C.uExp)
      ((PairDraw.qubitCode m).symm z) (midpointRat b q)) R p) :=
  reserve (bellCompareWork_le C hn hm hu hr hR hRU hp hpU hb hc j z q)
    (prepay _ (pulse_le _ _ hp))

end WUP.PauliTomography.PulseTrace

