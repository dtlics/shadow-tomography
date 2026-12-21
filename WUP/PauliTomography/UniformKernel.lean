import WUP.PauliTomography.UniformExtraKernel

/-! # Finite controllers for reset slots, saved readout and Bell replay

The number of field terms can differ from the number of positions. Each slot
uses a fresh measurement record and one extra-coin source per position.
Bell replay draws a slot index, a vector of independent signs for each pulse
and one midpoint. The enumeration in the target protocol is used only for
renaming outcomes. It cancels before pulse generation.
-/

noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography WUP.InfoGain WUP.FeedbackInfo
open scoped Matrix HermitianMat Kronecker
variable {n m k p L s : ℕ}

def blank (R M W : ℕ) : SRamState R M W := sramInitState R M W (fun _ => sramWrap W 0)

def physicalTrajectory (synth : UniformFiniteSynth1)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ) :
    (L : ℕ) → (Fin L → SlotOutcome m k) → Matrix (QubitVec n) (QubitVec n) ℂ
  | 0, _ => 1
  | l+1, x =>
    let a := x (Fin.last l)
    compResetAncillaKraus n (4*k)
      (evalCliffordTWord (detPhysicalSlotWord synth Q cF P lam R q a.1 a.2.1)) a.2.2.1 *
        physicalTrajectory synth Q cF P lam R q l (Fin.init x)

lemma trajectory_eq (synth : UniformFiniteSynth1)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ) (x : Fin L → SlotOutcome m k) :
    physicalTrajectory synth Q cF P lam R q L x =
      wordTrajKraus (detSlotWord synth Q cF P lam R q) L x := by
  induction L with
  | zero => rfl
  | succ l ih =>
    rw [physicalTrajectory,wordTrajKraus]
    rw [detPhysicalSlotKraus_eq_generalSlotKraus, ih]

def effect (synth : UniformFiniteSynth1) (hpow : k = 2^Nat.clog 2 k)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → ExtraCoin.State k p) (x : Fin L → SlotOutcome m k) :
    Matrix (QubitVec n) (QubitVec n) ℂ :=
  let K := physicalTrajectory synth Q cF P lam R q L x
  ((∏ t, ExtraCoin.joint hpow (hist t) (x t) : ℝ) : ℂ) • (Kᴴ*K)

theorem effect_eq (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → ExtraCoin.State k p) (x : Fin L → SlotOutcome m k) :
    effect synth hpow Q cF P lam R q hist x =
      ((detMultiSlotPOVM synth hk Q cF P lam R q p L).mats x).mat := by
  unfold effect
  simp_rw [trajectory_eq, ExtraCoin.joint_eq]
  rfl

def uniformPOVM (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → ExtraCoin.State k p) :
    POVM (Fin L → SlotOutcome m k) (QubitVec n) :=
  let M := detMultiSlotPOVM synth hk Q cF P lam R q p L
  let A := effect synth hpow Q cF P lam R q hist
  have ha : ∀ x, A x = (M.mats x).mat := effect_eq synth hk hpow Q cF P lam R q hist
  let H : (Fin L → SlotOutcome m k) → HermitianMat (QubitVec n) ℂ :=
    fun x => ⟨A x, by rw [ha]; exact (M.mats x).property⟩
  have hh : H = M.mats := funext fun x => Subtype.ext (ha x)
  { mats := H
    nonneg := by rw [hh]; exact M.nonneg
    normalized := by rw [hh]; exact M.normalized }

theorem uniformPOVM_eq (synth : UniformFiniteSynth1) (hk : 1 ≤ k) (hpow : k = 2^Nat.clog 2 k)
    (Q : Fin s → PauliString n) (cF : Fin s → RatPair) (P : Fin m → PauliString n)
    (lam : RatPair) (R q : ℕ)
    (hist : Fin L → Fin m → ExtraCoin.State k p) :
    uniformPOVM synth hk hpow Q cF P lam R q hist =
      detMultiSlotPOVM synth hk Q cF P lam R q p L := by
  have hext {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
      {A B : POVM Y d} (h : ∀ x, (A.mats x).mat = (B.mats x).mat) : A = B := by
    cases A; cases B; congr; funext x; exact Subtype.ext (h x)
  exact hext (effect_eq synth hk hpow Q cF P lam R q hist)

noncomputable def multi (synth : UniformFiniteSynth1) {n m k s_F : ℕ} (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk p_bits L : ℕ) :
    POVM (Fin L → SlotOutcome m k) (QubitVec n) :=
  if hpow : k = 2^Nat.clog 2 k then
    uniformPOVM (p := p_bits) synth hk hpow Q_F c_F P_pos lam R_trot p_sk
      (fun _ _ => blank _ _ _)
  else detMultiSlotPOVM synth hk Q_F c_F P_pos lam R_trot p_sk p_bits L

theorem multi_eq (synth : UniformFiniteSynth1) {n m k s_F : ℕ} (hk : 1 ≤ k)
    (Q_F : Fin s_F → PauliString n) (c_F : Fin s_F → RatPair)
    (P_pos : Fin m → PauliString n) (lam : RatPair) (R_trot p_sk p_bits L : ℕ) :
    multi synth hk Q_F c_F P_pos lam R_trot p_sk p_bits L =
      detMultiSlotPOVM synth hk Q_F c_F P_pos lam R_trot p_sk p_bits L := by
  unfold multi
  split
  · exact uniformPOVM_eq _ _ _ _ _ _ _ _ _ _
  · rfl

def mix (C : DetPauliSavedCircuit n m) (b : ℕ) :=
  ExtraCoin.weights (p := b) C (blank _ _ _)

lemma mix_eq (C : DetPauliSavedCircuit n m) (b : ℕ) : mix C b = C.detWeights b :=
  ExtraCoin.weights_eq C _

noncomputable def readout (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin C.L → SlotOutcome m C.k) 2 :=
  let : Nonempty (Fin (4 * C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
  protoBind (protoConstRand C.hnMix (mix C p_bits)) fun j =>
    singleCopyStep (multi synth C.hk C.P_pos (C.fieldCoeffsRat j) C.P_pos
      (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits C.L)

theorem readout_eq (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    readout synth C R_trot p_sk p_bits = C.detReadoutProto synth R_trot p_sk p_bits := by
  unfold readout DetPauliSavedCircuit.detReadoutProto
  simp_rw [mix_eq,multi_eq]

def draw (d : ℕ) : ProbDistribution (Fin (2^d)) :=
  sramOutDistWith d (sramUnifDyadicDraw d 0 1) (blank 2 0 d)
    (fun t => ⟨(t.regs 0).val % 2 ^ d, Nat.mod_lt _ (Nat.two_pow_pos d)⟩)

lemma draw_eq (d : ℕ) : draw d = ramUnifFinDist (2^d) (Nat.two_pow_pos _) :=
  sramUnifDyadicDraw_dist le_rfl (show (0 : Fin 2) ≠ 1 by decide) (blank 2 0 d)

def grid {N : ℕ} (d : ℕ) (h : 2^d = N) : ProbDistribution (Fin N) :=
  probMap (Fin.cast h) (draw d)

lemma grid_eq {N : ℕ} [Nonempty (Fin N)] (d : ℕ) (h : 2^d = N) :
    grid d h = unifProb (α := Fin N) := by
  subst N
  ext i
  rw [grid, draw_eq, probMap_apply]
  rw [show Finset.univ.filter (fun x => Fin.cast (rfl : 2^d = 2^d) x = i) = {i} by ext; simp, Finset.sum_singleton]
  change (1 : ℝ) / ((2^d : ℕ) : ℝ) = _
  simp [unifProb]; rfl

def qubitCode (m : ℕ) : QubitVec m ≃ Fin (2^m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) WUP.FeedbackInfo.boolToQubit.symm).trans (bitWordFinEquiv m)

def signLabel (m : ℕ) : Fin (2^m) ≃ Fin (Fintype.card (QubitVec m)) :=
  (qubitCode m).symm.trans (Fintype.equivFin (QubitVec m))

def signs (m : ℕ) := probMap (signLabel m) (draw m)

lemma signs_eq (m : ℕ) [Nonempty (Fin (Fintype.card (QubitVec m)))] :
    signs m = unifProb (α := Fin (Fintype.card (QubitVec m))) := by
  ext i
  rw [signs, draw_eq, probMap_apply]
  rw [show Finset.univ.filter (fun x => signLabel m x = i) = {(signLabel m).symm i} by
        ext; simp [Equiv.eq_symm_apply], Finset.sum_singleton]
  change (1 : ℝ) / ((2^m : ℕ) : ℝ) = _
  simp [unifProb, QubitVec, Qubit]; rfl

def branch (synth : UniformFiniteSynth1) (P : Fin m → PauliString n)
    (c : Fin m → RatPair) (lam : RatPair) (u : Fin (2^m)) (τ : RatPair) (R q : ℕ) :=
  detBranchWord synth P c lam ((qubitCode m).symm u) τ R q

lemma branch_eq (synth : UniformFiniteSynth1) (P : Fin m → PauliString n)
    (c : Fin m → RatPair) (lam : RatPair) (i : Fin (Fintype.card (QubitVec m)))
    (τ : RatPair) (R q : ℕ) :
    branch synth P c lam ((signLabel m).symm i) τ R q =
    detBranchWord synth P c lam ((Fintype.equivFin (QubitVec m)).symm i) τ R q := by
  simp [branch, signLabel]

noncomputable def replay (synth : UniformFiniteSynth1) {n m : ℕ}
    (P_pos : Fin m → PauliString n) (c_F : Fin m → RatPair) (lam : RatPair)
    (R_trot p_sk p_bits : ℕ) :
    (t : ℕ) → List (CliffordTGate n) → AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2
  | 0, w_acc =>
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
      protoBind (protoConstRand hcardZ (signs m)) fun iz =>
        let z := (signLabel m).symm iz
        protoBind (protoConstRand hNq (grid p_bits rfl)) fun q =>
          let w_tot := branch synth P_pos c_F lam z (midpointRat p_bits q) R_trot p_sk ++ w_acc
          twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord w_tot ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w_tot) (Submonoid.one_mem _))
            (bellPOVM n))
  | t + 1, w_acc =>
      have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
      have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
      protoBind (protoConstRand hcardZ (signs m)) fun iz =>
        let z := (signLabel m).symm iz
        let w_step := branch synth P_pos c_F lam z (RatPair.ofNat 1) R_trot p_sk
        replay synth P_pos c_F lam R_trot p_sk p_bits t (w_step ++ w_acc)


lemma replay_eq (synth : UniformFiniteSynth1) (P : Fin m → PauliString n)
    (c : Fin m → RatPair) (lam : RatPair) (R q b t : ℕ) (w : List (CliffordTGate n)) :
    replay synth P c lam R q b t w = detLeftSlotReplayProto synth P c lam R q b t w := by
  let : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, Fintype.card_pos⟩⟩
  let : Nonempty (Fin (2^b)) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  induction t generalizing w with
  | zero =>
    dsimp only [replay, detLeftSlotReplayProto]
    simp_rw [signs_eq,grid_eq,branch_eq]
  | succ t ih =>
    dsimp only [replay, detLeftSlotReplayProto]
    simp_rw [signs_eq,branch_eq,ih]

noncomputable def compare (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  let : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  protoBind (protoConstRand C.hnMix (mix C p_bits)) fun j =>
    protoBind (protoConstRand C.hL (grid (2*C.slotExp) (by rw [pow_mul]; rfl))) fun t =>
      replay synth C.P_pos (C.fieldCoeffsRat j)
        (pauliTwoLamRat C.uExp C.slotExp) R_trot p_sk p_bits t.val []

theorem compare_eq (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPauliSavedCircuit n m) (R_trot p_sk p_bits : ℕ) :
    compare synth C R_trot p_sk p_bits = C.detBellCompareProto synth R_trot p_sk p_bits := by
  let : Nonempty (Fin C.L) := ⟨⟨0, C.hL⟩⟩
  unfold compare DetPauliSavedCircuit.detBellCompareProto
  simp_rw [mix_eq, grid_eq, replay_eq]

end WUP.PauliTomography.UniformKernel

