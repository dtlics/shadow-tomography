import WUP.PauliTomography.UniformKernelWork

/-! # Compiling a replay from finite coin words

Only the prefix ending at the selected slot is consumed. A pulse word acts
from right to left, so new implementations are prepended to the accumulated
gate list. The Bell basis change acts after all replay pulses.
-/
noncomputable section
namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.GeneralTomography WUP.FeedbackInfo WUP.WeakMeasurement
open scoped Matrix HermitianMat Kronecker
variable {n m b w : ℕ}
abbrev BellResult (n : ℕ) := Fin n → Qubit × Qubit

def expect {α : Type} (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (f : α → ℝ) (P : AdaptiveBatchProtocol (QubitVec n) α 2) :=
  probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
    (fun t => f (AdaptiveBatchProtocol.transcriptOut t))

lemma expect_coin {α : Type} {d : ℕ} (hd : 0 < d) (μ : ProbDistribution (Fin d))
    (K : Fin d → AdaptiveBatchProtocol (QubitVec n) α 2)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2) (f : α → ℝ) :
    expect sup f (protoBind (protoConstRand hd μ) K) =
      probExpect μ (fun i => expect sup f (K i)) := by
  unfold expect
  rw [protoBind_probExpect_out]
  let g := fun i => expect sup f (K i)
  change probExpect (AdaptiveBatchProtocol.transcriptLaw (protoConstRand hd μ) sup)
    (fun t => g (AdaptiveBatchProtocol.transcriptOut t)) = probExpect μ g
  rw [← probExpect_map AdaptiveBatchProtocol.transcriptOut]
  exact congrArg (fun p => probExpect p g) (protoConstRand_outputLaw hd μ sup)

theorem readout_expect (C : DetPauliSavedCircuit n m) (R q b : ℕ)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (f : (Fin C.L → SlotOutcome m C.k) → ℝ) :
    let : Nonempty (Fin (4*C.k)) := ⟨⟨0, by have := C.hk; omega⟩⟩
    expect sup f (readout pulseSK C R q b) =
      probExpect (ramUnifBitWordDist b) (fun u =>
        expect sup f (singleCopyStep (multi pulseSK C.hk C.P_pos
          (C.fieldCoeffsRat (pick C u)) C.P_pos (pauliTwoLamRat C.uExp C.slotExp) R q b C.L))) := by
  rw [readout,expect_coin,pick_law]

def finish (v : List (CliffordTGate n)) :
    AdaptiveBatchProtocol (QubitVec n) (BellResult n) 2 :=
  twoCopyStep (unitaryPullbackPOVM (evalCliffordTWord v ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
    (kronecker_mem_unitary (evalCliffordTWord_mem_unitary v) (Submonoid.one_mem _))
    (bellPOVM n))

def emitBranch (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair)
    (R q : ℕ) (u : BitWord m) (t : RatPair) :=
  PulseTerm.pulse (PulseTerm.branch P c lam (signsOf u) t) R q

lemma emitBranch_eq (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair)
    (R q : ℕ) (u : BitWord m) (t : RatPair) :
    branch pulseSK P c lam ((signLabel m).symm (signLabel m (valOf u))) t R q =
      emitBranch P c lam R q u t := by
  rw [Equiv.symm_apply_apply,emitBranch,PulseTerm.branch_eq]; rfl

def runPrefix (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair)
    (R q : ℕ) (mid : BitWord b) : (t : ℕ) → (Fin (t+1) → BitWord m) →
      List (CliffordTGate n) → List (CliffordTGate n)
  | 0, u, acc => emitBranch P c lam R q (u 0) (midpointRat b (valOf mid)) ++ acc
  | t+1, u, acc =>
    runPrefix P c lam R q mid t (Fin.tail u) (emitBranch P c lam R q (u 0) (RatPair.ofNat 1) ++ acc)

def rows (m : ℕ) : (d : ℕ) → ((Fin d → BitWord m) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d+1, f => probExpect (ramUnifBitWordDist m) fun u =>
      rows m d fun rest => f (Fin.cons u rest)

theorem replay_expect (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair)
    (R q b t : ℕ) (acc : List (CliffordTGate n))
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2) (f : BellResult n → ℝ) :
    expect sup f (replay pulseSK P c lam R q b t acc) =
      rows m (t+1) (fun u => probExpect (ramUnifBitWordDist b) fun mid =>
        expect sup f (finish (runPrefix P c lam R q mid t u acc))) := by
  induction t generalizing acc with
  | zero =>
    rw [replay,expect_coin,signs,← valOf_law,probExpect_map,probExpect_map,rows]
    refine congrArg (probExpect _) (funext fun u => ?_)
    dsimp only
    rw [expect_coin,grid,← valOf_law,probExpect_map,probExpect_map,rows]
    simp only [runPrefix,Fin.cons_zero,Fin.cast_refl,emitBranch_eq]
    rfl
  | succ t ih =>
    rw [replay,expect_coin,signs,← valOf_law,probExpect_map,probExpect_map,rows]
    refine congrArg (probExpect _) (funext fun u => ?_)
    dsimp only
    rw [emitBranch_eq,ih]
    simp only [runPrefix,Fin.cons_zero,Fin.tail_cons]

def ReplayTape.compile {C : DetPauliSavedCircuit n m} (x : ReplayTape C b) (R q : ℕ) :=
  let t := cut C x.slot
  runPrefix C.P_pos (C.fieldCoeffsRat (pick C x.mixBits)) (pauliTwoLamRat C.uExp C.slotExp)
    R q x.mid t.val (fun i => x.sign (Fin.castLE t.isLt i)) []

def fill {L d : ℕ} (u : Fin d → BitWord m) (i : Fin L) : BitWord m :=
  if h : i.val < d then u ⟨i.val,h⟩ else fun _ => false

lemma fill_prefix {L d : ℕ} (h : d ≤ L) (u : Fin d → BitWord m) :
    (fun i => fill u (Fin.castLE h i)) = u := by
  funext i
  simp [fill,i.isLt]

def replayAverage (C : DetPauliSavedCircuit n m) (b : ℕ) (f : ReplayTape C b → ℝ) :=
  probExpect (ramUnifBitWordDist b) fun choose =>
    probExpect (ramUnifBitWordDist (2*C.slotExp)) fun slot =>
      rows m ((cut C slot).val+1) fun u =>
        probExpect (ramUnifBitWordDist b) fun mid => f ⟨choose,slot,fill u,mid⟩

theorem compare_expect (C : DetPauliSavedCircuit n m) (R q b : ℕ)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2) (f : BellResult n → ℝ) :
    expect sup f (compare pulseSK C R q b) =
      replayAverage C b (fun x => expect sup f (finish (x.compile R q))) := by
  unfold compare replayAverage
  rw [expect_coin,pick_law]
  refine congrArg (probExpect _) (funext fun u => ?_)
  rw [expect_coin,cut_law]
  refine congrArg (probExpect _) (funext fun v => ?_)
  rw [replay_expect]
  simp only [ReplayTape.compile, fill_prefix]



theorem finish_cert (v : List (CliffordTGate n)) :
    ResetTreeCert (finish v) 2 (v.length+2*n) (2*n) (2*n+2*n) := by
  apply twoCopyStep_resetTreeCert _ (detBellPullback_resetCert v) (bits := 2*n)
  simp only [Qubit, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_mul]
  norm_num

lemma runPrefix_length (P : Fin m → PauliString n) (c : Fin m → RatPair) (lam : RatPair)
    (R q : ℕ) (mid : BitWord b) (t : ℕ) (u : Fin (t+1) → BitWord m)
    (acc : List (CliffordTGate n)) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    (runPrefix P c lam R q mid t u acc).length ≤
      acc.length + (t+1)*(R*m*(8*n+pulseSK.gateCount q)) := by
  have h (s : BitWord m) (a : RatPair) :
      (emitBranch P c lam R q s a).length ≤ R*m*(8*n+pulseSK.gateCount q) := by
    rw [emitBranch, PulseTerm.branch_eq]
    exact detPauliPulseWord_length_le pulseSK P _ R q hR hq
  induction t generalizing acc with
  | zero =>
    rw [runPrefix,List.length_append]
    have := h (u 0) (midpointRat b (valOf mid))
    omega
  | succ t ih =>
    rw [runPrefix]
    refine (ih _ _).trans ?_
    rw [List.length_append,add_mul (t+1),one_mul]
    have := h (u 0) (RatPair.ofNat 1)
    omega

theorem compiled_replay_cert (C : DetPauliSavedCircuit n m) (R q : ℕ) (x : ReplayTape C b)
    (hR : 1 ≤ R) (hq : 1 ≤ q) (h : SavedFits C b w) :
    replayWork C R q w x ≤ compareCost C R q b w ∧
    ResetTreeCert (finish (x.compile R q)) 2 (C.L*(R*m*(8*n+pulseSK.gateCount q))+2*n)
      (2*n) (2*n+2*n) := by
  refine ⟨replayWork_le C R q x hR hq h,(finish_cert _).mono le_rfl ?_ le_rfl le_rfl⟩
  apply Nat.add_le_add_right
  unfold ReplayTape.compile
  dsimp only
  refine (runPrefix_length _ _ _ _ _ _ _ _ _ hR hq).trans ?_
  rw [List.length_nil, zero_add]
  exact Nat.mul_le_mul_right _ (cut C x.slot).isLt

end WUP.PauliTomography.UniformKernel
