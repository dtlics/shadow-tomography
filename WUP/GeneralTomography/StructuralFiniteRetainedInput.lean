import WUP.GeneralTomography.StructuralFiniteRetainedBE
import WUP.GeneralTomography.StructuralRetainedCost

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 1000000

variable {D : Type} {d : ℕ}

/-- Positive rational duration encoded using a negative block and the negative
Taylor simulation convention. The control word retains its synthesis witness. -/
def FiniteRetainedSimInput [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d)
    (U : Matrix D D ℂ) (m a r G : ℕ) (δ : ℝ) (num den p B : ℕ) : Prop :=
  ∃ (w : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (A : HermitianMat (QubitVec d) ℂ),
    0 < num ∧ 0 < den ∧ |(-(num:ℝ) / den) / (r : ℝ)| ≤ 1 / 2 ∧
    U_A ∈ Matrix.unitaryGroup (QubitVec (a + d)) ℂ ∧
    zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) = A.mat ∧
    GeneratedCtrl p B G δ
      (ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U_A) w ∧
    reindexMat e (unitaryEvol A (-(num:ℝ) / den)) = U

theorem finiteSimInput_of_encoding [Fintype D] [DecidableEq D] (e : D ≃ QubitVec d)
    (H : HermitianMat D ℂ) (α t : ℝ) (m a r G : ℕ) (δ : ℝ)
    (num den p B : ℕ) (hnum : 0 < num) (hden : 0 < den) (ht : t * α = (num : ℝ) / den)
    (hα : 0 < α) (hr : 1 ≤ r) (hrt : 2 * |t * α| ≤ r)
    (U_A : Matrix (QubitVec (a + d)) (QubitVec (a + d)) ℂ)
    (hU : U_A ∈ Matrix.unitaryGroup _ ℂ)
    (hA : zeroBlock (fun p q : QubitVec a × QubitVec d =>
      U_A (splitAddEquiv a d p) (splitAddEquiv a d q)) =
      (-(α : ℂ)⁻¹) • reindexMat e.symm H.mat)
    (hw : FiniteRetainedCtrl p B G δ U_A) :
    FiniteRetainedSimInput e (unitaryEvol H t) m a r G δ num den p B := by
  let A : HermitianMat (QubitVec d) ℂ :=
    ⟨reindexMat e.symm ((-α)⁻¹ • H).mat, by
      show (reindexMat e.symm _)ᴴ = _
      rw [← reindexMat_conjTranspose]
      exact congrArg (reindexMat e.symm) ((-α)⁻¹ • H).H⟩
  obtain ⟨w, hg⟩ := hw.word _ _ (h6En_ne_shData (h7QLen m) m a d)
  refine ⟨w, U_A, A, hnum, hden, ?_, hU, ?_, hg, ?_⟩
  · have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [neg_div, ← ht, abs_div, abs_neg, abs_of_pos hr', div_le_iff₀ hr']
    linarith
  · rw [hA]
    ext x y
    simp [A, HermitianMat.mat_smul, reindexMat, Complex.real_smul]
  · have hconj : unitaryEvol A (t * (-α)) =
        reindexMat e.symm (unitaryEvol ((-α)⁻¹ • H) (t * (-α))) := by
      ext x y
      exact WUP.FeedbackInfo.unitaryEvol_reindex e.symm A ((-α)⁻¹ • H) (fun _ _ => rfl) _ x y
    rw [neg_div, ← ht, ← mul_neg, hconj, unitaryEvol_scale_eq H (neg_ne_zero.mpr hα.ne')]
    ext x y
    simp [reindexMat]

end WUP.GeneralTomography
