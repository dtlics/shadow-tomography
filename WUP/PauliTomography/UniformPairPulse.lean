import WUP.PauliTomography.UniformPairTerms
import WUP.PauliTomography.UniformPairMixture
import WUP.PauliTomography.UniformPairDraw

/-! Exact finite controllers for paired readout, saved verification and Bell comparison.
    The two mixtures use different cumulative tables. A cold field needs no draw. -/
noncomputable section
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement WUP.InfoGain
open scoped Matrix HermitianMat Kronecker
variable {n m : ℕ}

def trainMix (C : DetPairTrainCircuit n m) (b : ℕ) : ProbDistribution (Fin C.L_mix) :=
  sramOutDistWith b (UniformMixture.machine C.rRot b) (PairDraw.blank _ _ _)
    (UniformMixture.result C.rRot C.hrRot)

theorem trainMix_eq (C : DetPairTrainCircuit n m) (b : ℕ) :
    trainMix C b = C.detWeights b :=
  (UniformMixture.machine_cert C.hrRot b).2.2.2 _

def verifMix (C : DetPairVerifCircuit n m) (b : ℕ) : ProbDistribution (Fin C.L_mix) :=
  if h : C.isCold then
    have he : C.L_mix = 1 := by simp [DetPairVerifCircuit.L_mix,h]
    probMap (Fin.cast he.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have he : C.L_mix = 256*C.rRot := by simp [DetPairVerifCircuit.L_mix,h]
    probMap (Fin.cast he.symm)
      (sramOutDistWith b (UniformPairMixture.machine C.rRot b) (PairDraw.blank _ _ _)
        (UniformPairMixture.result C.rRot C.hrRot))

theorem verifMix_eq (C : DetPairVerifCircuit n m) (b : ℕ) :
    verifMix C b = C.detWeights b := by
  unfold verifMix DetPairVerifCircuit.detWeights
  split_ifs
  · rfl
  · rw [(UniformPairMixture.machine_cert C.hrRot b).2.2.2]

def trainReadout (C : DetPairTrainCircuit n m) (R p b : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  protoBind (protoConstRand C.hL_pos (trainMix C b)) fun j =>
    twoCopyStep (trainPOVM C.P_pos C.uExp (C.cHat j) R p)

theorem trainReadout_eq (C : DetPairTrainCircuit n m) (R p b : ℕ) :
    trainReadout C R p b = C.detPairTrainReadoutProto pulseSK R p b := by
  unfold trainReadout DetPairTrainCircuit.detPairTrainReadoutProto
  simp_rw [trainMix_eq, trainPOVM_eq]

def verifReadout (C : DetPairVerifCircuit n m) (R p b : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  protoBind (protoConstRand C.hL_pos (verifMix C b)) fun j =>
    singleCopyStep (verifPOVM C.P_pos C.uExp (C.cF j) R p)

theorem verifReadout_eq (C : DetPairVerifCircuit n m) (R p b : ℕ) :
    verifReadout C R p b = C.detPairVerifReadoutProto pulseSK R p b := by
  unfold verifReadout DetPairVerifCircuit.detPairVerifReadoutProto
  simp_rw [verifMix_eq, verifPOVM_eq]

/-- Decode the sign bits directly from a sampled unsigned integer. -/
def bellBranch (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (R p b : ℕ) (z : Fin (2^m)) (q : Fin (2^b)) :=
  PulseTerm.pulse (PulseTerm.branch P c (RatPair.ofPow2Neg u)
    ((PairDraw.qubitCode m).symm z) (midpointRat b q)) R p

theorem bellBranch_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair)
    (R p b : ℕ) (z : Fin (Fintype.card (QubitVec m))) (q : Fin (2^b)) :
    bellBranch P u c R p b ((PairDraw.signLabel m).symm z) q =
      detBranchWord pulseSK P c (RatPair.ofPow2Neg u)
        ((Fintype.equivFin (QubitVec m)).symm z) (midpointRat b q) R p := by
  rw [bellBranch, PulseTerm.branch_eq]
  simp [PairDraw.signLabel]

def replay (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p b : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  protoBind (protoConstRand (Fintype.card_pos (α := QubitVec m)) (PairDraw.draw (PairDraw.signLabel m))) fun i =>
    protoBind (protoConstRand (Nat.two_pow_pos b) (PairDraw.draw (d := b) (Equiv.refl _))) fun q =>
      let w := bellBranch P u c R p b ((PairDraw.signLabel m).symm i) q
      twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord w ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
        (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w) (Submonoid.one_mem _))
        (bellPOVM n))

theorem replay_eq (P : Fin m → PauliString n) (u : ℕ) (c : Fin m → RatPair) (R p b : ℕ) :
    replay P u c R p b =
      detLeftSlotReplayProto pulseSK P c (RatPair.ofPow2Neg u) R p b 0 [] := by
  let : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, Fintype.card_pos⟩⟩
  let : Nonempty (Fin (2^b)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  dsimp only [replay, detLeftSlotReplayProto]
  simp_rw [PairDraw.draw_eq, bellBranch_eq, List.append_nil]

def bellCompare (C : DetPairVerifCircuit n m) (R p b : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  protoBind (protoConstRand C.hL_pos (verifMix C b)) fun j =>
    replay C.P_pos C.uExp (C.cF j) R p b

theorem bellCompare_eq (C : DetPairVerifCircuit n m) (R p b : ℕ) :
    bellCompare C R p b = C.detPairBellCompareProto pulseSK R p b := by
  unfold bellCompare DetPairVerifCircuit.detPairBellCompareProto
  simp_rw [verifMix_eq, replay_eq]

end WUP.PauliTomography.UniformPair

