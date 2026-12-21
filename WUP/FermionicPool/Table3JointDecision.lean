import WUP.FermionicPool.Table3BitController
import WUP.FermionicPool.Table3ScoreBits

/-! # Finite terminal controller for the full-list schedules
Given the acquired sign records and dyadic objective data, the loaded program produces
the signed list and the winning index. The reported charge includes the Boolean
preparation circuit and the actual RAM path.
-/
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n N B : ℕ} {isOcc : Fin n → Bool}

def jointDecisionWork (n L copies : ℝ) : ℝ :=
  let D := n*n + (n*n)*(n*n)
  scorePrepareWork (42*D) (8*L+1+8+42*D) (2*copies) L + 7*normalizedArgmaxWork n L

def jointInput (H : FermionicObjective n) (ε : ℝ) (mode : Bool) (W : ℕ) {M : ℕ}
    (layout : Fin M → Option (PreloadWord n)) (s : Rows12Scores N n) :=
  let Q := scoreBits N (H.lambdaH / ε)
  scoreInit W Q layout (scoreOracle Q H mode) s

def jointOutput (H : FermionicObjective n) (ε : ℝ) {C W : ℕ}
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (st : SRamState 15 (42*C) W) : Rows12Answer isOcc :=
  ((fun c => H.lambdaH * ((signedArgmaxOut st (e.symm c) : ℝ) /
    (4 * 2^normBits (H.lambdaH/ε)))), e ⟨(st.regs 0).val % C, Nat.mod_lt _ hC⟩)

def jointRun (H : FermionicObjective n) (ε : ℝ) (mode : Bool) {C W : ℕ}
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n))
    (p : SRamProg 15 (42*C) W)
    (P : CostedBatchProtocol (QubitVec n) (Rows12Scores N n) B) :=
  finishDecision (appendBitComputation P (jointInput H ε mode W layout))
    p id (jointOutput H ε e hC)

theorem jointRun_exact (H : FermionicObjective n) (ε : ℝ) (mode : Bool) {C W : ℕ}
    (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n))
    (p : SRamProg 15 (42*C) W) (hp : sramMaxCoins p = 0)
    (P : CostedBatchProtocol (QubitVec n) (Rows12Scores N n) B)
    (τ : (jointRun H ε mode e hC layout p P).Transcript) :
    ∃ t : P.Transcript,
      let input := jointInput H ε mode W layout (transcriptOut t)
      let st := sramFinalState p (fun _ => false) input.val
      transcriptOut τ = jointOutput H ε e hC st ∧
      transcriptCopies τ = transcriptCopies t ∧
      transcriptGates τ = transcriptGates t ∧
      transcriptOracleCalls τ = transcriptOracleCalls t ∧
      transcriptPeakQubits τ = transcriptPeakQubits t ∧
      transcriptBitOps τ = transcriptBitOps t + input.steps + sramBitOps p (fun _ => false) input.val ∧
      transcriptWork τ = transcriptWork t + input.steps + sramBitOps p (fun _ => false) input.val := by
  obtain ⟨u,ho,hc,hg,hq,hw,hbit,ht⟩ := finishDecision_resources
    (appendBitComputation P (jointInput H ε mode W layout)) p hp id (jointOutput H ε e hC) τ
  obtain ⟨t,ho',hc',hg',hq',hw',hbit',ht'⟩ := appendBitComputation_resources P _ u
  refine ⟨t,?_, hc.trans hc', hg.trans hg', hq.trans hq', hw.trans hw', ?_, ?_⟩
  · exact ho.trans (by rw [ho']; rfl)
  · exact hbit.trans (by rw [hbit', ho']; rfl)
  · exact ht.trans (by rw [ht', ho']; rfl)

def empiricalGood (H : FermionicObjective n) (ε : ℝ) (mode : Bool)
    (ρ : MState (QubitVec n)) (s : Rows12Scores N n) : Prop :=
  ∀ T : PreloadWord n, |scoreEstimate H mode s T -
    gradVal H.mat ρ (majoranaWordHerm n T.val)| ≤ ε / 16

def JointDecision (H : FermionicObjective n) (ε δ copies work : ℝ) (mode : Bool)
    (P : CostedBatchProtocol (QubitVec n) (Rows12Scores N n) B) (isOcc : Fin n → Bool) : Prop :=
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let W := normWidth C (H.lambdaH / ε)
  ∃ (e : Fin C ≃ ExcitationCandidate n isOcc) (hC : 0 < C)
    (layout : Fin (42*C) → Option (PreloadWord n)) (p : SRamProg 15 (42*C) W),
    IsPackedWordList layout ∧ sramMaxCoins p = 0 ∧
    Rows12Spec (jointRun H ε mode e hC layout p P)
      copies (work + jointDecisionWork n (H.lambdaH / ε) copies) δ (Rows12Good H ε)
private lemma cardCandidates_le (n : ℕ) (isOcc : Fin n → Bool) :
    Fintype.card (ExcitationCandidate n isOcc) ≤ n*n + (n*n)*(n*n) := by
  classical
  rw [Fintype.card_congr ExcitationCandidate.equivSubtype, Fintype.card_sum]
  have h (α : Type) [Fintype α] (p : α → Prop) [Fintype (Subtype p)] :
      Fintype.card (Subtype p) ≤ Fintype.card α :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine Nat.add_le_add ((h _ _).trans ?_) ((h _ _).trans ?_) <;>
    simp only [Fintype.card_prod, Fintype.card_fin, le_refl]


theorem jointDecision_exists (hn : 2 ≤ n)
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH) {ε δ copies work : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ H.lambdaH / ε) (mode : Bool)
    (P : CostedBatchProtocol (QubitVec n) (Rows12Scores (2*N) n) B)
    (hN : (N : ℝ) ≤ copies)
    (hP : Rows12Spec P copies work δ (empiricalGood H ε mode)) :
    JointDecision H ε δ copies work mode P isOcc := by
  let L := H.lambdaH / ε
  let C := Fintype.card (ExcitationCandidate n isOcc)
  let W := normWidth C L
  let D := (n : ℝ)*n + ((n : ℝ)*n)*(n*n : ℝ)
  let b₀ := scorePrepareWork (42*D) (8*L+1+8+42*D) (2*copies) L
  have hC : 0 < C := Fintype.card_pos_iff.mpr ⟨hne.choose⟩
  obtain ⟨b,g,hb,hg,hgood⟩ := normalizedArgmax_exists hn hne H hlam hε hL
  obtain ⟨b',hb',hg'⟩ := hg.preload_poly hL hb
  obtain ⟨e,layout,p,hl,hp,_,_,_,_,_,hw,hr⟩ := hg'
  refine ⟨e,hC,layout,p,hl,hp,?_⟩
  let f := fun s : Rows12Scores (2*N) n => jointInput H ε mode W layout s
  have hload : ∀ s, ((f s).steps : ℝ) ≤ b₀ := by
    intro s
    have hD : (C : ℝ) ≤ D := by unfold C D; exact_mod_cast cardCandidates_le n isOcc
    have hbits : (normBits L : ℝ) ≤ 8*L+1 :=
      (Nat.cast_le.mpr ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        Nat.lt_two_pow_self.le)).trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*L)).le
    let Q := scoreBits (2*N) L
    refine (Nat.cast_le.mpr (scoreInit_steps W Q layout (scoreOracle Q H mode) s)).trans ?_
    refine (scoreInitCost_le (42*C) W (2*N) hL).trans ?_
    refine scorePrepareWork_mono (by positivity) (by positivity) (by positivity) (by positivity)
      ?_ ?_ ?_ le_rfl
    · push_cast; gcongr
    · unfold W normWidth; push_cast; gcongr
    · push_cast; gcongr
  let E' := fun ρ (st : SRamState 15 (42*C) W) =>
    ∃ s : Rows12Scores (2*N) n, empiricalGood H ε mode ρ s ∧ st = (f s).val
  have hP' := hP.compute f hload (F := E') (fun _ s hs => ⟨s,hs,rfl⟩)
  have hwp : (sramWorstBitOps p : ℝ) ≤ 7 * normalizedArgmaxWork n L :=
    (Nat.cast_le.mpr (show sramWorstBitOps p ≤ b' from hw)).trans hb'
  unfold jointDecisionWork
  dsimp only
  rw [← add_assoc work]
  refine hP'.finish p hp id (jointOutput H ε e hC) hwp ?_
  rintro ρ _ ⟨s,hs,rfl⟩
  let w := quantizedEstimate H ε mode s
  have hw' : Rows12WordsGood H ε ρ w := by
    intro T hT
    have h1 := quantizedEstimate_err H hlam hε hL mode s ⟨T,hT⟩
    have h2 := hs ⟨T,hT⟩
    refine (abs_sub_le (w T) (scoreEstimate H mode s ⟨T,hT⟩) _).trans
      ((add_le_add h1 h2).trans ?_)
    linarith
  have hx : (f s).val = signedRecordInit W layout (normInput H ε w) :=
    scoreInit_val H hlam hε hL mode s W layout
  obtain ⟨hidx,heq⟩ := (hr w).2
  have he : jointOutput H ε e hC (sramFinalState p (fun _ => false) (id (f s).val)) = g w := by
    rw [id_eq, hx, heq]
    unfold jointOutput
    exact Prod.ext rfl (congrArg e (Fin.ext (Nat.mod_eq_of_lt hidx)))
  rw [he]
  exact hgood w ρ hw'

end
end WUP.FermionicPool
