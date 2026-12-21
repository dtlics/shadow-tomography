import WUP.GeneralTomography.StructuralRetainedMeasure
import WUP.GeneralTomography.StructuralRetainedError

open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped BigOperators Matrix Kronecker
namespace WUP.GeneralTomography
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def retainedPulse {M T : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (B P N : ℕ) (Rbar : Fin M → HermitianMat R ℂ) (b_star : ℝ)
    (p_bits : ℕ) (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)) :=
  let β := if ha : i.val < T then
    keepBetaRaw T (gridVec T p_bits c) (⟨i.val, ha⟩ : Fin T).castSucc else 0
  let t := if ha : i.val < T then keepEffTime T b_star (gridVec T p_bits c) ⟨i.val, ha⟩ else 0
  unitaryEvol (twoBankPulseH B (P := P) (N := N) Rbar (decide (0 < i.val)) β) t

private lemma retainedInit_law {B h M P : ℕ} {R Y : Type}
    [Fintype R] [DecidableEq R] [Fintype Y]
    (Λ : POVM Y ((Fin B → Fin h → R) × BankBits M P)) (ω : MState R) :
    (pullbackPOVM_equiv (retainedDomEquiv B h R)
      (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) Λ)).measure
      (ω ⊗ᴹ^ (B*h)) =
    Λ.measure (productMState (productMState ω h) B ⊗ᴹ MState.pure (zeroBankKet M P)) := by
  rw [pullbackPOVM_equiv_measure _ _ _ (productMState (productMState ω h) B)
    (fun x y => tensorPow_block_entry ω B h x y)]
  have hid : ∀ ρ : MState ((Fin B → Fin h → R) × BankBits M P),
      mstateConj 1 (one_mem _) ρ = ρ := by
    intro ρ
    apply MState.ext_m
    rw [mstateConj_m, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  ext y
  rw [ancillaUnitaryPullbackPOVM_measure, hid]

theorem retainedCounts_cert {n K M B h T : ℕ} (P N : ℕ)
    (Rbar : Fin M → HermitianMat (Fin h → Fin K → QubitVec n) ℂ)
    (b_star : ℝ) (p_bits : ℕ) (fsk : FiniteSynthSpec) (p r m a G : ℕ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (δ ξ : ℝ) (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ)
    (hbudget : retainedSimErr p r m δ ≤ ξ / (6 * (T : ℝ)))
    (henc : ∀ (c : Fin (2 ^ (T * p_bits))) (j : Fin T) (i : Fin (j.val + 1)),
      retainedPulse B P N Rbar b_star p_bits c j i = 1 ∨
      RetainedSimInput (retainedDataEquiv (retainedBatchEquiv B h K n) M P)
        (retainedPulse B P N Rbar b_star p_bits c j i) m a r G δ) :
    ∃ Λ : Fin (2 ^ (T * p_bits)) → Fin T →
        POVM (Fin M → Fin (N + 1)) (Fin (B * h) → Fin K → QubitVec n),
      (∀ c j, ResetCert
        ((Equiv.piCongrRight fun _ => retainedFlatEquiv K n).trans (retainedFlatEquiv (B*h) (K*n)))
        (Λ c j) (T * retainedSimGates fsk p r m a G)
        (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))
        (T * (h7AncCount m a + (M+P)) + (B*h*(K*n) + (M+P)))) ∧
      (∀ c (j : Fin T), ∃ (words : Fin (j.val + 1) →
          List (CliffordTGate (h7Total m a (B*h*(K*n) + ((M+P)+(M+P))))))
          (phase : Fin (j.val + 1) → ℝ),
        (∀ i, (words i).length ≤ retainedSimGates fsk p r m a G) ∧
        Λ c j = pullbackPOVM_equiv (retainedDomEquiv B h (Fin K → QubitVec n))
          (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P)
            (cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
              (retainedSimEval (retainedDataEquiv (retainedBatchEquiv B h K n) M P) words phase)
              (retainedSimEval_unitary _ _ _) (compBankReadoutPOVM M P N)))) ∧
      ∀ (ω : MState (Fin K → QubitVec n)) c j,
        tvDist ((Λ c j).measure (ω ⊗ᴹ^ (B*h)))
          (structuralIdealCountLaw P N Rbar b_star
            (productMState (productMState ω h) B) p_bits c j) ≤ ξ / 6 := by
  let e := retainedDataEquiv (retainedBatchEquiv B h K n) M P
  let F := retainedDomEquiv B h (Fin K → QubitVec n)
  let E := (Equiv.piCongrRight fun _ : Fin (B*h) => retainedFlatEquiv K n).trans
    (retainedFlatEquiv (B*h) (K*n))
  choose words phase hlen herr using fun c (j : Fin T) =>
    retainedSimSeq_tvDist_le (Y := Fin M → Fin (N+1)) e (zeroBankKet M P)
      (retainedPulse B P N Rbar b_star p_bits c j) (fun _ => unitaryEvol_unitary _ _)
      fsk p r m a G hp hr δ (ξ / (6 * (T : ℝ))) hδ (by positivity) hbudget (henc c j)
  let L := fun c (j : Fin T) =>
    cleanTwoBankSeqPOVM (zeroBankKet M P) (j.val + 1)
      (retainedSimEval e (words c j) (phase c j)) (retainedSimEval_unitary _ _ _)
      (compBankReadoutPOVM M P N)
  refine ⟨fun c j => pullbackPOVM_equiv F
    (ancillaUnitaryPullbackPOVM 1 (one_mem _) (zeroBankKet M P) (L c j)), ?_,
    fun c j => ⟨words c j, phase c j, hlen c j, rfl⟩, ?_⟩
  · intro c j
    exact ResetEffects.mono (retainedMeasure_cert M P N F E (words c j) (phase c j) (hlen c j))
      (Nat.mul_le_mul_right _ j.isLt) le_rfl
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ j.isLt) _)
  · intro ω c j
    dsimp only [F]
    rw [retainedInit_law]
    refine (herr c j (compBankReadoutPOVM M P N)
      (productMState (productMState ω h) B ⊗ᴹ MState.pure (zeroBankKet M P))).trans ?_
    have ht : 0 < (T : ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
    calc
      _ ≤ (T : ℝ) * (ξ / (6 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt) (by positivity)
      _ = ξ / 6 := by field_simp

end
end WUP.GeneralTomography
