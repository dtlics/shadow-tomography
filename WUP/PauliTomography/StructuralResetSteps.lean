import WUP.Foundations.StructuralResetLift
import WUP.PauliTomography.StructuralResetLift
import WUP.PauliTomography.ExactRealizationCore

/-! Lifting single-copy and Bell-register measurements to fresh reset trees. -/

noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations

variable {n G Q D bits : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]

theorem singleCopyStep_resetTreeCert (M : POVM Y (QubitVec n))
    (h : ResetCert (Equiv.refl _) M G Q D) (hb : Fintype.card Y ≤ 2^bits) :
    ResetTreeCert (singleCopyStep M) 1 G Q (bits+D) := by
  have p := (h.reindex (fin1Equiv _)).castWidth (one_mul n).symm
  refine batch_resetTreeCert (B := 2) (k := 1) (by decide)
    (pullbackPOVM_equiv (fin1Equiv _) M) _ (batchFlat_wires _ ?_) p hb
  intro v i j
  fin_cases i
  apply congrArg v
  apply Fin.ext
  change j.val = 0 * n + j.val
  simp

theorem twoCopyStep_resetTreeCert (M : POVM Y (QubitVec n × QubitVec n))
    (h : ResetCert (bellRegEquiv n) M G Q D) (hb : Fintype.card Y ≤ 2^bits) :
    ResetTreeCert (twoCopyStep M) 2 G Q (bits+D) := by
  have p := (h.reindex (fin2Equiv _)).castWidth (two_mul n).symm
  refine batch_resetTreeCert (B := 2) (k := 2) le_rfl
    (pullbackPOVM_equiv (fin2Equiv _) M) _ (batchFlat_wires _ ?_) p hb
  intro v i j
  fin_cases i
  · apply congrArg v
    apply Fin.ext
    change j.val = 0 * n + j.val
    simp
  · apply congrArg v
    apply Fin.ext
    change n + j.val = 1 * n + j.val
    simp

end WUP.PauliTomography
end
