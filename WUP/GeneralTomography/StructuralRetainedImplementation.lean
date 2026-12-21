import WUP.GeneralTomography.StructuralRetainedProtocol
import WUP.GeneralTomography.StructuralRetainedCompactOverhead
import WUP.GeneralTomography.StructuralRetainedCrossing
import WUP.GeneralTomography.StructuralRetainedCounts
import WUP.GeneralTomography.StructuralRetainedPost

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol

namespace WUP.GeneralTomography
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


open KeepSeed

/-- Input ports of the dynamic sign update. The previous stage's sign bits
are stored immediately after the raw bank measurement. -/
def h3PostState {M P w : ℕ} (W : ℕ) (σ : PeelingSigns M)
    (num den : BitWord w) (b : BankBits M P) : SRamState 16 (M+P+M) W where
  regs i := sramWrap W (if i = 9 then wordToNat num else if i = 10 then wordToNat den else 0)
  mem i := sramWrap W (if h : i.val < M+P then (b ⟨i.val,h⟩).toNat
    else (σ ⟨i.val - (M+P), by omega⟩).toNat)
  coinIdx := 0

lemma h3PostState_ports {M P w W : ℕ} (σ : PeelingSigns M)
    (num den : BitWord w) (b : BankBits M P) (hW : 2*w+17 ≤ W) :
    let s := h3PostState W σ num den b
    (s.regs 9).val = wordToNat num ∧ (s.regs 10).val = wordToNat den ∧
    (∀ i : Fin (M+P), (s.readMemNat i.val).val = (b i).toNat) ∧
    (∀ i : Fin M, (s.readMemNat (M+P+i.val)).val = (σ i).toNat) := by
  intro s
  have hp : 2^w ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbit : ∀ x : Bool, (sramWrap W x.toNat).val = x.toNat := by
    intro x
    apply sramWrap_val_of_lt
    have hx : W < 2^W := Nat.lt_two_pow_self
    cases x <;> simp; omega
  refine ⟨?_,?_,?_,?_⟩
  · exact sramWrap_val_of_lt ((wordToNat_lt num).trans_le hp)
  · exact sramWrap_val_of_lt ((wordToNat_lt den).trans_le hp)
  · intro i
    have hi : i.val < M+P+M := by omega
    simp only [SRamState.readMemNat, dite_eq_left (show 0 < M+P+M by omega), s, h3PostState,
      Nat.mod_eq_of_lt hi, dite_eq_left i.isLt, Fin.eta]
    exact hbit _
  · intro i
    have hi : M+P+i.val < M+P+M := by omega
    simp only [SRamState.readMemNat, dite_eq_left (show 0 < M+P+M by omega), s, h3PostState,
      Nat.mod_eq_of_lt hi, dite_eq_right (show ¬ M+P+i.val < M+P by omega), Nat.add_sub_cancel_left, Fin.eta]
    exact hbit _


/-- Seed and readout programs, with dispatch charged even if there is no crossing. -/
structure H3RamSpec (M P N T p w W : ℕ) (σ : PeelingSigns M) (b_star : ℝ) : Prop where
  seedCost : sramWorstBitOps (sramKeepSeedCompact T p 32768 W) ≤ h3CompactDispatch T p W
  seedNodes : syntaxNodes (sramKeepSeedCompact T p 32768 W) = 11 + 43*T
  seedCoins : sramMaxCoins (sramKeepSeedCompact T p 32768 W) = T*p
  seed : ∀ (s : SRamState 16 T W) (c : Fin (2^(T*p))),
    readTripleT (sramFinalState (sramKeepSeedCompact T p 32768 W)
      (sramCoinStream s.coinIdx (T*p) ((gridWordEquiv T p).symm c)) s) =
    match keepCrossing T b_star (gridVec T p c) with
    | none => (0,0,0)
    | some j => (j.val+1, keepBetaNum T p (gridTupleEquiv T p c) (j.val+1) j.isLt,
        keepBetaDen T p (j.val+1))
  noCross : nextPeelingSigns σ (fun _ => 0) = σ
  postCost : sramWorstBitOps (sramKeepPostDynamic M P N W) ≤ h3Post M P W
  postNodes : syntaxNodes (sramKeepPostDynamic M P N W) = 37 + 30*(M+P) + 16*M
  postCoins : sramMaxCoins (sramKeepPostDynamic M P N W) = 0
  betaFits : 12*T + 2*T*(p+1)+1 ≤ w
  post : ∀ (num den : BitWord w) (b : BankBits M P) (i : Fin M),
    let s := h3PostState W σ num den b
    ((sramFinalState (sramKeepPostDynamic M P N W) (fun _ => false) s).readMemNat
      (M+P+i.val)).val = ((ramKeepPeelingUpdate M w σ num den
        (fun j => natToWord w (keepBankDecode M P N b j).val)).val i).toNat

lemma h3RamSpec {M P N T p w W : ℕ} (σ : PeelingSigns M) {b_star : ℝ}
    (hb : b_star = 32768) (hw : 17 ≤ w) (hn : N < 2^w)
    (h : M+P+M+M+N+2 < 2^W) (hc : 12*T + 2*T*(p+1)+17 ≤ W) (hp : p ≤ W) (hW : 2*w+17 ≤ W) (hβ : 12*T + 2*T*(p+1)+1 ≤ w) :
    H3RamSpec M P N T p w W σ b_star := by
  refine ⟨?_, sramKeepSeedCompact_nodes T p 32768 W, (sramKeepSeedCompact_cost T p 32768 W).2, ?_, ?_,
    sramKeepPostDynamic_worst M P N W, sramKeepPostDynamic_nodes M P N W, sramKeepPostDynamic_coins M P N W,
    hβ, ?_⟩
  · exact (sramKeepSeedCompact_cost T p 32768 W).1
  · intro s c
    rw [hb]
    have hu := sramKeepSeedCompact_spec 32768 s c hc hp le_rfl
    simp only [Nat.cast_ofNat] at hu
    rw [hu]
    cases keepCrossing T 32768 (gridVec T p c) <;> rfl
  · funext i
    norm_num [nextPeelingSigns]
  · intro num den b i
    obtain ⟨ha,hd,hb',hs⟩ := h3PostState_ports σ num den b hW
    exact sramKeepPostDynamic_spec num den σ b (h3PostState W σ num den b) hw hn h hW ha hd hb' hs i

/-- Each seed branch is run on two banks, with actual Clifford+T words
and a reset certificate for the same count POVM. -/
def H3BankSpec {M P N T B h K n : ℕ} (p_bits m a G : ℕ)
    (Λ : Fin (2 ^ (T * p_bits)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n)) : Prop :=
      (∀ c j, ResetCert
        ((Equiv.piCongrRight fun _ => retainedFlatEquiv K n).trans (retainedFlatEquiv (B*h) (K*n)))
        (Λ c j) (T * G)
        (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))
        (T * (h7AncCount m a + (M+P)) + (B*h*(K*n) + (M+P)))) ∧
      (∀ c (j : Fin T), ∃ (words : Fin (j.val + 1) →
          List (CliffordTGate (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))
          (phase : Fin (j.val + 1) → ℝ),
        (∀ i, (words i).length ≤ G) ∧
        Λ c j = pullbackPOVM_equiv (retainedDomEquiv B h (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
            (cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
              (retainedSimEval (retainedDataEquiv (retainedBatchEquiv B h K n) M P) words phase)
              (retainedSimEval_unitary _ _ _) (compBankReadoutPOVM M P N))))

def h3ResetWork (m a M P B h K n T : ℕ) :=
  (T + 1) * (h7AncCount m a + 2*(M+P) + B*h*(K*n))

lemma h3ResetWork_ge (m a M P B h K n T : ℕ) :
    T * (h7AncCount m a + (M+P)) + (B*h*(K*n) + (M+P)) ≤
      h3ResetWork m a M P B h K n T := by
  unfold h3ResetWork
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)

/-- Constructor for a single instantiated stage. No arbitrary costs, oracles,
or data-dependent black-box measurements are constructors of this predicate. -/
inductive H3PhysicalStage {n M R : ℕ} (σ : PeelingSigns M) :
    CostedBatchProtocol (QubitVec n) (PeelingSigns M) R → Prop where
  | run (T p N w B h K P W m a G : ℕ) (b_star : ℝ)
      (Λ : Fin (2 ^ (T * p)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n))
      (hB : B*h*K ≤ R)
      (ram : H3RamSpec M P N T p w W σ b_star)
      (banks : H3BankSpec (P := P) (B := B) (h := h) p m a G Λ) :
      H3PhysicalStage σ (costedLiftBlock K hB
        (structuralRetainedStageCore T p N w B h b_star σ Λ (T*G)
          (h3CompactDispatch T p W + h3ResetWork m a M P B h K n T)
          (h3Post M P W) (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))

/-- The entire adaptive protocol is the finite iteration of the certified
stages. A history indexes a branch of the nonuniform control tree. -/
def StructuralRetainedRun {n M B : ℕ} {ε : ℝ}
    (P : CostedBatchProtocol (QubitVec n) (Fin (peelingLevels ε) → PeelingSigns M) B) : Prop :=
  ∃ stages : H3Stages n M B ε, P = h3Protocol (ε := ε) stages ∧
    ∀ j hist k σ, H3PhysicalStage σ (stages j hist k σ)

end
end WUP.GeneralTomography

