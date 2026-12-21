import WUP.GeneralTomography.StructuralAmplification
import WUP.Foundations.StructuralResetCost
import WUP.Foundations.StructuralResetTrees

/-! # Reading a peeling trajectory from a reset program

We store all J*M output bits, in level-major order, in one register. The
word width also suffices to address the scratch memory used by dispatch.
Reading the result uses wire projections only.
-/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations CostedBatchProtocol

def peelingRegWidth (M J D : ℕ) := J*M + (D+1)

def peelingPack (M J D : ℕ) (x : Fin J → PeelingSigns M) : Fin (2^peelingRegWidth M J D) :=
  bitWordFinEquiv _ (wordConcat (J*M) (D+1)
    (fun t => x ((finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm t).1 ((finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm t).2) (fun _ => false))

def peelingRead (M J D : ℕ) (s : SRamState 1 D (peelingRegWidth M J D)) :
    Fin J → PeelingSigns M :=
  fun j i => wordLow (J*M) (D+1) ((bitWordFinEquiv _).symm (s.regs 0)) (finProdFinEquiv (j,i))

def peelingWrite {n B : ℕ} (M J D : ℕ) (x : Fin J → PeelingSigns M) :
    RealizedResetProtocol n B 1 D (peelingRegWidth M J D) :=
  .runSRam (.instr (.loadConst 0 (peelingPack M J D x))) .halt

lemma peelingWrite_spec {n B : ℕ} (M J D : ℕ) (x : Fin J → PeelingSigns M) :
    let P := peelingWrite (n := n) (B := B) M J D x
    P.worstCopies = 0 ∧ P.worstGates = 0 ∧ P.worstPeakQubits = 0 ∧
    P.worstBitOps ≤ sramAluCost (peelingRegWidth M J D) ∧
    ∀ s, ∃ z, P.toAdaptive s = .halt z ∧ peelingRead M J D z = id x ∧
      ∀ j : ℕ, D ≤ j → j < D → z.readMemNat j = s.readMemNat j := by
  refine ⟨rfl,rfl,rfl,le_rfl,fun s => ⟨s.setReg 0 (peelingPack M J D x), ?_, ?_,
    fun _ h h' => (not_lt_of_ge h h').elim⟩⟩
  · rfl
  · funext j i
    have hlow (w k : ℕ) (x : BitWord w) (y : BitWord k) :
        wordLow w k (wordConcat w k x y) = x := by
      funext b
      simp [wordLow, wordConcat]
    simp only [peelingRead, peelingPack, peelingRegWidth, SRamState.setReg,
      Function.update_self, id_eq]
    let f : BitWord (J*M) := fun t =>
      x ((finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm t).1
        ((finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm t).2
    let w := wordConcat (J*M) (D+1) f (fun _ => false)
    have hw := (bitWordFinEquiv (J*M+(D+1))).symm_apply_apply w
    change wordLow (J*M) (D+1) ((bitWordFinEquiv _).symm (bitWordFinEquiv _ w))
      (finProdFinEquiv (j,i)) = x j i
    rw [hw]
    unfold w
    rw [hlow]
    unfold f
    rw [(finProdFinEquiv : Fin J × Fin M ≃ Fin (J*M)).symm_apply_apply]

def peelingInit (M J D : ℕ) : SRamState 1 D (peelingRegWidth M J D) :=
  ⟨fun _ => sramWrap _ 0, fun _ => sramWrap _ 0, 0⟩

def peelingRun {n B : ℕ} (M J D : ℕ)
    (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D)) :
    CostedBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B :=
  costedMap (peelingRead M J D) 0 0 (P.toCosted (peelingInit M J D))

lemma peelingRun_event {n B M J D : ℕ}
    (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D))
    (T : ResetFreshTree n B (Fin J → PeelingSigns M))
    (h : ∀ s ρ f, probExpect ((P.toAdaptive s).transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => f (peelingRead M J D (AdaptiveBatchProtocol.transcriptOut τ))) = T.expect ρ (f ∘ id))
    (ρ : MState (QubitVec n)) (E : (Fin J → PeelingSigns M) → Prop) [DecidablePred E] :
    probEvent ((peelingRun M J D P).protocolLaw ρ) E = probEvent (T.law ρ) E := by
  rw [probEvent_eq_expect,probEvent_eq_expect,T.probExpect_law]
  unfold protocolLaw AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
  rw [probExpect_map]
  exact (costedMap_probExpect_out (peelingRead M J D) 0 0 (P.toCosted (peelingInit M J D))
    (AdaptiveBatchProtocol.iidSupply ρ) (fun x => if E x then 1 else 0)).trans
    (h _ ρ (fun x => if E x then 1 else 0))

lemma peelingRun_bounds {n B M J D : ℕ}
    (P : RealizedResetProtocol n B 1 D (peelingRegWidth M J D)) :
    let A := peelingRun M J D P
    (∀ τ : A.Transcript, transcriptCopies τ ≤ P.worstCopies) ∧
    (∀ τ : A.Transcript, transcriptGates τ ≤ P.worstGates) ∧
    (∀ τ : A.Transcript, transcriptWork τ ≤ P.worstGates + P.worstBitOps) ∧
    (∀ τ : A.Transcript, transcriptPeakQubits τ ≤ P.worstPeakQubits) ∧
    (∀ τ : A.Transcript, transcriptOracleCalls τ = 0) := by
  let s := peelingInit M J D
  refine ⟨costedMap_transcriptCopies_le _ 0 0 _ (P.toCosted_transcriptCopies_le s),
    costedMap_transcriptGates_le _ 0 0 _ (P.toCosted_transcriptGates_le s), ?_, ?_, ?_⟩
  · apply costedMap_transcriptWork_le (C := P.worstGates + P.worstBitOps)
    intro τ
    rw [transcriptWork, P.toCosted_transcriptOracleCalls_eq_zero s, Nat.add_zero]
    exact Nat.add_le_add (P.toCosted_transcriptGates_le s τ) (P.toCosted_transcriptBitOps_le s τ)
  · intro τ
    exact (costedMap_transcriptPeakQubits_le _ 0 0 _ (P.toCosted_transcriptPeakQubits_le s) τ).trans
      (max_le le_rfl (Nat.zero_le _))
  · intro τ
    exact Nat.eq_zero_of_le_zero (costedMap_transcriptOracleCalls_le _ 0 0 _
      (fun t => (P.toCosted_transcriptOracleCalls_eq_zero s t).le) τ)

end WUP.GeneralTomography
