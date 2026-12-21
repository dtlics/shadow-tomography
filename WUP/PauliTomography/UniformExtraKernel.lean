import WUP.PauliTomography.UniformExtraCoin
import WUP.PauliTomography.UniformMixture
import WUP.PauliTomography.UniformNatCompiler

/-! # Readout law of the finite hash, sign and counter controllers

Each position has an independent tape. Hash and sign are drawn before the
physical reset step. The counter-dependent extra coins are drawn afterwards.
The state supplied to each call may depend on earlier measurements.
-/

noncomputable section
namespace WUP.PauliTomography.ExtraCoin
open WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography WUP.InfoGain
open scoped Matrix HermitianMat
variable {k p n m L : ℕ}

def receive (s : State k p) (bin : Fin (4*k)) (o : QubitVec (4*k)) : State k p :=
  { s.setReg 8 (sramWrap _ bin.val) with mem := fun i => sramWrap _ (o i).val }

lemma receive_spec (s : State k p) (bin : Fin (4*k)) (o : QubitVec (4*k)) :
    val (receive s bin o) 8 = bin.val ∧ ∀ i, ((receive s bin o).mem i).val = (o i).val := by
  have := small k p
  have := bound_ge k
  constructor
  · change (sramWrap (width k p) bin.val).val = _
    exact sramWrap_val_of_lt (by omega)
  · intro i
    have h : (o i).val < 2 := (o i).isLt
    exact sramWrap_val_of_lt (by omega)

def joint (hpow : k = 2^Nat.clog 2 k) (hist : Fin m → State k p) (x : SlotOutcome m k) : ℝ :=
  (∏ i, (sramOutDistWith (bits k) (hash k p) (hist i) (readHash hpow) (x.1 i) : ℝ)) *
  (∏ i, (sramOutDistWith 1 (sign k p) (hist i) readSign (x.2.1 i) : ℝ)) *
  (∏ i, (sramOutDistWith (p+1) (source k p)
    (receive (hist i) (x.1 i) x.2.2.1) readBit (x.2.2.2 i) : ℝ))

lemma joint_eq (hpow : k = 2^Nat.clog 2 k) (hist : Fin m → State k p) (x : SlotOutcome m k) :
    joint hpow hist x = ((4*k : ℝ)^m)⁻¹ * ((2:ℝ)^m)⁻¹ *
      compiledExtraCoinProb k x.1 x.2.2.1 p x.2.2.2 := by
  unfold joint compiledExtraCoinProb
  simp_rw [hash_law, sign_law, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨hb,hm⟩ := receive_spec (hist i) (x.1 i) x.2.2.1
  rw [source_law _ _ _ hb hm, detExtraCoinProb1_eq_compiled]

def physicalTrajectory (synth : UniformFiniteSynth1)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ) :
    (L : ℕ) → (Fin L → SlotOutcome m k) → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0, _ => 1
  | l+1, x =>
    let a := x (Fin.last l)
    compResetAncillaKraus n (4*k)
      (evalCliffordTWord (detPhysicalSlotWord synth P cF P lam R q a.1 a.2.1)) a.2.2.1 *
        physicalTrajectory synth P cF lam R q l (Fin.init x)

lemma trajectory_eq (synth : UniformFiniteSynth1)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ) (x : Fin L → SlotOutcome m k) :
    physicalTrajectory synth P cF lam R q L x =
      wordTrajKraus (detSlotWord synth P cF P lam R q) L x := by
  induction L with
  | zero => rfl
  | succ l ih =>
    rw [physicalTrajectory,wordTrajKraus]
    rw [detPhysicalSlotKraus_eq_generalSlotKraus, ih]

def effect (synth : UniformFiniteSynth1) (hpow : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → State k p) (x : Fin L → SlotOutcome m k) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  let K := physicalTrajectory synth P cF lam R q L x
  ((∏ t, joint hpow (hist t) (x t) : ℝ) : ℂ) • (Kᴴ*K)

theorem effect_eq (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → State k p) (x : Fin L → SlotOutcome m k) :
    effect synth hpow P cF lam R q hist x =
      ((detMultiSlotPOVM synth hk P cF P lam R q p L).mats x).mat := by
  unfold effect
  simp_rw [trajectory_eq, joint_eq]
  rfl

def uniformPOVM (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → State k p) :
    POVM (Fin L → SlotOutcome m k) (QubitVec n) :=
  let M := detMultiSlotPOVM synth hk P cF P lam R q p L
  let A := effect synth hpow P cF lam R q hist
  have ha : ∀ x, A x = (M.mats x).mat := effect_eq synth hk hpow P cF lam R q hist
  let H : (Fin L → SlotOutcome m k) → HermitianMat (QubitVec n) ℂ :=
    fun x => ⟨A x, by rw [ha]; exact (M.mats x).property⟩
  have hh : H = M.mats := funext fun x => Subtype.ext (ha x)
  { mats := H
    nonneg := by rw [hh]; exact M.nonneg
    normalized := by rw [hh]; exact M.normalized }

theorem uniformPOVM_eq (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (P : Fin m → PauliString n) (cF : Fin m → RatPair)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → State k p) :
    uniformPOVM synth hk hpow P cF lam R q hist =
      detMultiSlotPOVM synth hk P cF P lam R q p L := by
  have hext {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
      {A B : POVM Y d} (h : ∀ x, (A.mats x).mat = (B.mats x).mat) : A = B := by
    cases A; cases B; congr; funext x; exact Subtype.ext (h x)
  exact hext (effect_eq synth hk hpow P cF lam R q hist)

open UniformMixture in
abbrev MixState (C : DetPauliSavedCircuit n m) (p : ℕ) :=
  SRamState 8 (256*C.rRot + 1) (UniformMixture.width C.rRot p)

def weights (C : DetPauliSavedCircuit n m) (st : MixState C p) : ProbDistribution (Fin C.nMix) :=
  if h : C.isCold then
    have he : C.nMix = 1 := by simp [DetPauliSavedCircuit.nMix,h]
    probMap (Fin.cast he.symm) (ProbDistribution.constant (0 : Fin 1))
  else
    have he : C.nMix = 256*C.rRot := by simp [DetPauliSavedCircuit.nMix,h]
    probMap (Fin.cast he.symm)
      (sramOutDistWith p (UniformMixture.machine C.rRot p) st (UniformMixture.result C.rRot C.hrRot))

lemma weights_eq (C : DetPauliSavedCircuit n m) (st : MixState C p) :
    weights C st = C.detWeights p := by
  unfold weights DetPauliSavedCircuit.detWeights
  split_ifs
  · rfl
  · rw [(UniformMixture.machine_cert C.hrRot p).2.2.2 st]

def readout (synth : UniformFiniteSynth1) (C : DetPauliSavedCircuit n m)
    (hpow : C.k = 2^Nat.clog 2 C.k) (R q : ℕ)
    (st : MixState C p) (hist : Fin C.nMix → Fin C.L → Fin m → State C.k p) :
    AdaptiveBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  let : Nonempty (Fin (4*C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  protoBind (protoConstRand C.hnMix (weights C st)) fun j =>
    singleCopyStep (uniformPOVM synth C.hk hpow C.P_pos (C.fieldCoeffsRat j)
      (pauliTwoLamRat C.uExp C.slotExp) R q (hist j))

theorem readout_eq (synth : UniformFiniteSynth1) (C : DetPauliSavedCircuit n m)
    (hpow : C.k = 2^Nat.clog 2 C.k) (R q : ℕ)
    (st : MixState C p) (hist : Fin C.nMix → Fin C.L → Fin m → State C.k p) :
    readout synth C hpow R q st hist = C.detReadoutProto synth R q p := by
  unfold readout DetPauliSavedCircuit.detReadoutProto
  simp_rw [weights_eq, uniformPOVM_eq]

open AdaptiveBatchProtocol in
theorem adaptive_readout_law {H Y : Type} [Fintype Y] [DecidableEq Y]
    (synth : UniformFiniteSynth1) (R q p : ℕ) (M : H → ℕ)
    (C : ∀ h, DetPauliSavedCircuit n (M h))
    (hpow : ∀ h, (C h).k = 2^Nat.clog 2 (C h).k)
    (st : ∀ h, MixState (C h) p)
    (hist : ∀ h, Fin (C h).nMix → Fin (C h).L → Fin (M h) → State (C h).k p)
    (pre : AdaptiveBatchProtocol (QubitVec n) H 2)
    (post : ∀ h, (Fin (C h).L → SlotOutcome (M h) (C h).k) → AdaptiveBatchProtocol (QubitVec n) Y 2)
    (supply : BatchSupply (QubitVec n) 2) :
    outputLaw (protoBind pre fun h =>
      protoBind (readout synth (C h) (hpow h) R q (st h) (hist h)) (post h)) supply =
    outputLaw (protoBind pre fun h =>
      protoBind ((C h).detReadoutProto synth R q p) (post h)) supply := by
  simp_rw [readout_eq]

def bitBudget (L m k p : ℕ) :=
  L * m * (24 * width k p ^ 2 + work k p + 20 * width k p)

theorem bitBudget_le (s : Fin L → Fin m → State k p) (cs : Fin L → Fin m → ℕ → Bool) :
    (∑ t, ∑ i, (sramBitOps (hash k p) (cs t i) (s t i) +
      sramBitOps (sign k p) (cs t i) (s t i) +
      sramBitOps (source k p) (cs t i) (s t i) +
      sramBitOps (rawSign k p) (cs t i) (s t i))) ≤ bitBudget L m k p := by
  let B := 24 * width k p ^ 2 + work k p + 20 * width k p
  have he : bitBudget L m k p = ∑ _t : Fin L, ∑ _i : Fin m, B := by
    simp [bitBudget,B,mul_assoc]
  rw [he]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => ?_
  have h (a : Code k p) := sramBitOps_le_worst a (cs t i) (s t i)
  exact Nat.add_le_add (Nat.add_le_add
    ((Nat.add_le_add (h _) (h _)).trans (hash_sign_cost k p).1)
    ((h _).trans (work_source k p))) ((h _).trans (rawSign_cost k p).1)



open NatExpr in
theorem syntax_bound (k p : ℕ) :
    syntaxNodes (hash k p) + syntaxNodes (sign k p) + syntaxNodes (source k p) +
      syntaxNodes (rawSign k p) ≤ 128*(k+1) := by
  have hc (t : ℕ) : syntaxNodes (count k p t) ≤ 1+6*t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [count]
      split_ifs <;> simp only [SRamProg.seqList, syntaxNodes] <;> omega
  have hr (t : ℕ) : syntaxNodes (recurrence k p t) ≤ 3+20*t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      simp only [recurrence,advance,SRamProg.seqList,syntaxNodes]
      omega
  have := hc (4*k)
  have := hr ((k+1)/6)
  simp only [source, hash, sign, rawSign, table, chooseFraction, fraction, half, sampler,
    sramUnifDyadicDraw, SRamProg.seqList, syntaxNodes]
  omega

/-- Translate the sign convention of the Pauli register to the positive-sign
flag used in transition rows. -/
def rawFlag (k p : ℕ) : Code k p :=
  .seq (rawSign k p) (.seq (.instr (.loadConst 11 (sramWrap _ 0))) (.instr (.cmpEq 10 10 11)))

theorem rawFlag_spec (s : State k p) (coins : ℕ → Bool) (x : SlotOutcome m k) (i : Fin m)
    (hb : val s 8 = (x.1 i).val) (hg : val s 9 = (x.2.1 i).val)
    (hx : val s 10 = (x.2.2.2 i).val) (hm : ∀ j, (s.mem j).val = (x.2.2.1 j).val) :
    val (sramFinalState (rawFlag k p) coins s) 10 =
      (WUP.FeedbackInfo.boolToQubit.symm (slotSignBit x i)).toNat := by
  let t := sramFinalState (rawSign k p) coins s
  have he : val t 10 = (slotSignBit x i).val := rawSign_spec s coins x i hb hg hx hm
  have h := small k p
  have := bound_ge k
  rw [rawFlag]
  change (sramWrap (width k p) (if val t 10 = (sramWrap (width k p) 0).val then 1 else 0)).val = _
  rw [he,sramWrap_val_of_lt (show 0 < 2^width k p by omega), sramWrap_val_of_lt (by split <;> omega)]
  generalize slotSignBit x i = q
  fin_cases q <;> decide


