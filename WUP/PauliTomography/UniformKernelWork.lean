import WUP.PauliTomography.UniformKernelBounds
import WUP.PauliTomography.UniformPulseWord

/-! # Finite execution paths of readout and comparison kernels

The input array contains the Pauli labels and the saved field for each
mixture component. Tape lengths are dimensions of the input types.
Costs count one actual path, with fresh coin words for each slot and row.
-/

noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement
variable {n m b k w : ℕ}

def readoutCost (C : DetPauliSavedCircuit n m) (R q b w : ℕ) :=
  slotBudget n m C.k C.L C.rRot b w (pulseWordBudget (4*C.k+n) (m+m) R q w)

def compareCost (C : DetPauliSavedCircuit n m) (R q b w : ℕ) :=
  replayBudget n m C.L C.rRot C.slotExp b w (pulseWordBudget n m R q w)

theorem cost_poly :
    ∃ A d : ℕ, ∀ U : ℕ, ∀ {n m : ℕ} (C : DetPauliSavedCircuit n m) (R q b w : ℕ),
    n ≤ U → m ≤ U → C.rRot ≤ U → C.slotExp ≤ U → C.k ≤ U → C.L ≤ U →
    R ≤ U → q ≤ U → b ≤ U → w ≤ U →
    readoutCost C R q b w + compareCost C R q b w ≤ A*(U+1)^d := by
  obtain ⟨a,d,h⟩ := pulseWordBudget_poly
  obtain ⟨A,e,he⟩ := ceiling_poly a d
  refine ⟨A,e,?_⟩
  intro U n m C R q b w hn hm hr ht hk hL hR hq hb hw
  exact (ceilingCost_le hn hm hk hL hr ht hb hw
    ((pulseWordBudget_mono (q := 4*C.k+n) (s := m+m) (R := R) (p := q) (w := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h (5*U)))
    ((pulseWordBudget_mono (q := n) (s := m) (R := R) (p := q) (w := w)
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans (h (5*U)))).trans (he U)

def valOf (u : BitWord b) : Fin (2^b) :=
  let st := blank 2 0 b
  let t := sramFinalState (sramUnifDyadicDraw b 0 1) (sramCoinStream st.coinIdx b u) st
  ⟨(t.regs 0).val % 2^b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩

lemma valOf_law (b : ℕ) :
    probMap valOf (ramUnifBitWordDist b) = draw b := rfl

def tapeWork (u : BitWord b) :=
  let P := sramUnifDyadicDraw (R := 2) (M_mem := 0) (W := b) b 0 1
  sramBitOps P (sramCoinStream 0 b u) (blank 2 0 b) + 2*sramWordWidth b + NatExpr.syntaxNodes P

lemma tapeWork_le (u : BitWord b) : tapeWork u ≤ tapeCost b :=
  tape_work b (sramCoinStream 0 b u) (blank 2 0 b)

def pick (C : DetPauliSavedCircuit n m) (u : BitWord b) : Fin C.nMix :=
  if h : C.isCold then
    have he : C.nMix = 1 := by simp [DetPauliSavedCircuit.nMix,h]
    Fin.cast he.symm (0 : Fin 1)
  else
    have he : C.nMix = 256*C.rRot := by simp [DetPauliSavedCircuit.nMix,h]
    let st : ExtraCoin.MixState C b := blank _ _ _
    Fin.cast he.symm (UniformMixture.result C.rRot C.hrRot
      (sramFinalState (UniformMixture.machine C.rRot b) (sramCoinStream st.coinIdx b u) st))

def mixWork (C : DetPauliSavedCircuit n m) (u : BitWord b) :=
  let P := UniformMixture.machine C.rRot b
  sramBitOps P (sramCoinStream 0 b u) (blank _ _ _) +
    (8 + (256*C.rRot+1))*UniformMixture.width C.rRot b + NatExpr.syntaxNodes P

lemma mixWork_le (C : DetPauliSavedCircuit n m) (u : BitWord b) :
    mixWork C u ≤ mixCost C.rRot b :=
  mix_work C b (sramCoinStream 0 b u) (blank _ _ _)

lemma pick_law (C : DetPauliSavedCircuit n m) (b : ℕ) (f : Fin C.nMix → ℝ) :
    probExpect (mix C b) f =
      probExpect (ramUnifBitWordDist b) (fun u => f (pick C u)) := by
  unfold mix ExtraCoin.weights pick
  split_ifs
  · rw [probExpect_map, probExpect_const]
    simp [probExpect, ProbDistribution.constant]
  · rw [probExpect_map, sramOutDistWith, probExpect_map]

structure SavedFits (C : DetPauliSavedCircuit n m) (b w : ℕ) : Prop where
  field : ∀ j i, PulseFits w (C.fieldCoeffsRat j i)
  strength : PulseFits w (pauliTwoLamRat C.uExp C.slotExp)
  midpoint : b+2 ≤ w

/-- Sign tape delivered in wire order. The target enumeration is eliminated
before the branch compiler is evaluated. -/
def signsOf (u : BitWord m) := (qubitCode m).symm (valOf u)

lemma signsOf_eq (u : BitWord m) :
    signsOf u = (Fintype.equivFin (QubitVec m)).symm (signLabel m (valOf u)) := by
  simp [signsOf,signLabel]

lemma signsOf_law (m : ℕ) (f : QubitVec m → ℝ) :
    probExpect (signs m) (fun i => f ((Fintype.equivFin (QubitVec m)).symm i)) =
    probExpect (ramUnifBitWordDist m) (fun u => f (signsOf u)) := by
  rw [signs, ← valOf_law, probExpect_map, probExpect_map]
  simp_rw [signsOf_eq]

structure ReplayTape (C : DetPauliSavedCircuit n m) (b : ℕ) where
  mixBits : BitWord b
  slot : BitWord (2*C.slotExp)
  sign : Fin C.L → BitWord m
  mid : BitWord b

def cut (C : DetPauliSavedCircuit n m) (u : BitWord (2*C.slotExp)) : Fin C.L :=
  Fin.cast (show 2^(2*C.slotExp) = C.L by rw [pow_mul]; rfl) (valOf u)

lemma cut_law (C : DetPauliSavedCircuit n m) (f : Fin C.L → ℝ) :
    probExpect (grid (2*C.slotExp) (show 2^(2*C.slotExp) = C.L by rw [pow_mul]; rfl)) f =
      probExpect (ramUnifBitWordDist (2*C.slotExp)) (fun u => f (cut C u)) := by
  rw [grid,← valOf_law,probExpect_map,probExpect_map]
  rfl

def replayWork (C : DetPauliSavedCircuit n m) (R q w : ℕ) (x : ReplayTape C b) :=
  let t := cut C x.slot
  let c := C.fieldCoeffsRat (pick C x.mixBits)
  let step := fun i : Fin C.L =>
    if i ≤ t then
      tapeWork (x.sign i) + 2*m +
        detBranchWordWork C.P_pos c (pauliTwoLamRat C.uExp C.slotExp) (signsOf (x.sign i))
          (if i = t then midpointRat b (valOf x.mid) else RatPair.ofNat 1) R q
    else 0
  m*(2*n) + C.nMix*m*(2*w+1) + 32*(w+1)^2 + mixWork C x.mixBits + tapeWork x.slot +
    tapeWork x.mid + (∑ i, step i) + 32*(n+b+2)^2

theorem replayWork_le (C : DetPauliSavedCircuit n m) (R q : ℕ)
    (x : ReplayTape C b) (hR : 1 ≤ R) (hq : 1 ≤ q) (h : SavedFits C b w) :
    replayWork C R q w x ≤ compareCost C R q b w := by
  let G := pulseWordBudget n m R q w
  unfold replayWork compareCost replayBudget
  dsimp only
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ?_ (mixWork_le C _)) (tapeWork_le _)) (tapeWork_le _)) ?_) le_rfl
  · unfold inputCost
    have hn : C.nMix ≤ 256*C.rRot+1 := by unfold DetPauliSavedCircuit.nMix; split <;> omega
    exact Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)) _) _
  · rw [show C.L * (tapeCost m + 2*m + G) = ∑ _i : Fin C.L, (tapeCost m + 2*m + G) by
          simp [G]]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · refine Nat.add_le_add (Nat.add_le_add_right (tapeWork_le _) _)
        (detBranchWordWork_le _ _ _ _ _ _ _ hR hq (h.field _) h.strength ?_)
      split
      · exact midpoint_fits _ h.midpoint
      · exact full_fits h.midpoint
    · exact Nat.zero_le _

structure SlotTape (m k b : ℕ) where
  hash : Fin m → BitWord (ExtraCoin.bits k)
  sign : Fin m → BitWord 1
  extra : Fin m → BitWord (b+1)

namespace SlotTape
open ExtraCoin

def bins (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k) (i : Fin m) :=
  readHash hk (sramFinalState (ExtraCoin.hash k b)
    (sramCoinStream 0 (bits k) (x.hash i)) (blank _ _ _))

def wires (x : SlotTape m k b) (i : Fin m) :=
  readSign (sramFinalState (ExtraCoin.sign k b)
    (sramCoinStream 0 1 (x.sign i)) (blank _ _ _))

def received (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k)
    (o : QubitVec (4*k)) (i : Fin m) : State k b :=
  receive (blank _ _ _) (x.bins hk i) o

def outcome (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k)
    (o : QubitVec (4*k)) : SlotOutcome m k :=
  (x.bins hk,x.wires,o,fun i => readBit (sramFinalState (source k b)
    (sramCoinStream 0 (b+1) (x.extra i)) (x.received hk o i)))

def synthesize (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair) (R q : ℕ) :=
  PulseTerm.physical (k := k) (n := n) (PulseTerm.slot P c P lam (x.bins hk) x.wires) R q

theorem synthesize_eq (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair) (R q : ℕ) :
    x.synthesize hk P c lam R q = detPhysicalSlotWord pulseSK P c P lam R q (x.bins hk) x.wires :=
  PulseTerm.physical_eq _ _ _ _ _ _ _ _

def sourceWork (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k) (o : QubitVec (4*k)) :=
  ∑ i : Fin m, (sramBitOps (ExtraCoin.hash k b) (sramCoinStream 0 (bits k) (x.hash i)) (blank _ _ _) +
    sramBitOps (ExtraCoin.sign k b) (sramCoinStream 0 1 (x.sign i)) (blank _ _ _) +
    sramBitOps (source k b) (sramCoinStream 0 (b+1) (x.extra i)) (x.received hk o i) +
    sramWorstBitOps (rawSign k b))

theorem sourceWork_le (x : SlotTape m k b) (hk : k = 2^Nat.clog 2 k) (o : QubitVec (4*k)) :
    x.sourceWork hk o ≤ m*(24*width k b ^ 2 + work k b + 20*width k b) := by
  unfold sourceWork
  refine (Finset.sum_le_sum (g := fun _ => 24*width k b ^ 2 + work k b + 20*width k b)
    (fun i _ => ?_)).trans_eq (by simp)
  exact Nat.add_le_add (Nat.add_le_add
    ((Nat.add_le_add (sramBitOps_le_worst _ _ _) (sramBitOps_le_worst _ _ _)).trans
      (hash_sign_cost k b).1) ((sramBitOps_le_worst _ _ _).trans (work_source k b)))
    (rawSign_cost k b).1

end SlotTape

structure ReadoutTape (C : DetPauliSavedCircuit n m) (b : ℕ) where
  mixBits : BitWord b
  slot : Fin C.L → SlotTape m C.k b

def readoutWork (C : DetPauliSavedCircuit n m) (R q w : ℕ)
    (hk : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C b) (o : Fin C.L → QubitVec (4*C.k)) :=
  let c := C.fieldCoeffsRat (pick C x.mixBits)
  inputCost n m C.rRot w + mixWork C x.mixBits +
    ((∑ i, (x.slot i).sourceWork hk (o i)) +
      C.L*m*((12+4*C.k)*ExtraCoin.width C.k b) + 128*(C.k+1)) +
    ∑ i, detPhysicalSlotWordWork C.P_pos c C.P_pos (pauliTwoLamRat C.uExp C.slotExp)
      R q ((x.slot i).bins hk) (x.slot i).wires

theorem readoutWork_le (C : DetPauliSavedCircuit n m) (R q : ℕ)
    (hk : C.k = 2^Nat.clog 2 C.k) (x : ReadoutTape C b) (o : Fin C.L → QubitVec (4*C.k))
    (hR : 1 ≤ R) (hq : 1 ≤ q) (h : SavedFits C b w) :
    readoutWork C R q w hk x o ≤ readoutCost C R q b w := by
  unfold readoutWork readoutCost slotBudget
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (mixWork_le C _)) ?_) ?_
  · refine Nat.add_le_add (Nat.add_le_add ?_ le_rfl) le_rfl
    exact (Finset.sum_le_sum (fun i _ => (x.slot i).sourceWork_le hk (o i))).trans_eq
      (by simp [ExtraCoin.bitBudget,mul_assoc])
  · exact (Finset.sum_le_sum (fun i _ =>
      detPhysicalSlotWordWork_le C.P_pos _ C.P_pos _ R q ((x.slot i).bins hk)
        (x.slot i).wires hR hq (h.field _) h.strength)).trans_eq (by simp)

end WUP.PauliTomography.UniformKernel
