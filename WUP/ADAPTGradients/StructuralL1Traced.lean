import WUP.ADAPTGradients.StructuralAnglePath
import WUP.Foundations.SKTraceBudget

/-! Bit accounting for the actual recycled feedback rounds, including arbitrary
inconsistent histories. The same proof applies to the PATH pilot and to L.1. -/
namespace WUP.ADAPTGradients.L1
open WUP.Foundations WUP.GeneralTomography WUP.PauliTomography L1Calibration SKTrace
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {n M a B w m k p : ℕ}

def feedbackInput (p s : ℕ) (h : QubitVec s) : FiniteEntryMat 1 (finiteEntryBits 1 p) :=
  feedbackPhaseDyadicMat s h (finiteEntryBits 1 p)

def FeedbackCertified (p : ℕ) : Prop :=
  ∀ (s : ℕ) (h : QubitVec s),
    Certified 1 p (feedbackInput p s h) ∧
    (tFiniteSynthComp 1 p (feedbackInput p s h)).raw.val =
      sCompiledPhase1Word unconditionalFiniteSynthSpec s h p

theorem feedbackCertified (hp : 1 ≤ p) : FeedbackCertified p := by
  intro s h
  refine ⟨certify_of_approx (V := vec1OfMat (phase1Mat (recycledFeedbackAngle s h)))
    hp (vec1OfMat_mem_unitary (phase1Mat_mem_unitary _)) ?_, ?_⟩
  · intro x y
    rw [decodeFiniteMat_eq_decodeDyadicMat]
    exact feedbackPhaseDyadicMat_approx s h _ x y
  · rw [tFiniteSynthComp_raw]
    rfl

private lemma precision_paid (U : FiniteEntryMat 1 (finiteEntryBits 1 p)) :
    p ≤ finiteSynthWork p U := by
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < skSramOverhead))
  simp only [finiteSynthSteps, finiteSynthComp, dite_true, le_refl, SynthComp.bind_steps,
    fpRescaleMatC_steps]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 32 * (2 ^ 1) ^ 2))
  unfold finiteWorkBits finiteBarencoCutBits
  omega

def feedbackBits (run : Bool) (p : ℕ) (h : Histories m k) :=
  if run then ∑ i, ∑ j : Fin m, tracedBits 1 p (feedbackInput p j.val (h i j)) else 0

def feedbackOld (run : Bool) (p : ℕ) (h : Histories m k) :=
  if run then ∑ i, ∑ j : Fin m, finiteSynthWork p (feedbackInput p j.val (h i j)) else 0

def feedbackRate (t : ℝ) :=
  t + ((bitCap_poly 1).choose : ℝ) * (t+1)^(bitCap_poly 1).choose_spec.choose * t

theorem feedback_upgrade (run : Bool) (hp : 1 ≤ p) (h : Histories m k)
    {work : ℕ} {t : ℝ} (hw : ((work + feedbackOld run p h : ℕ) : ℝ) ≤ t) :
    ((work + feedbackOld run p h + feedbackBits run p h : ℕ) : ℝ) ≤ feedbackRate t := by
  let A := (bitCap_poly 1).choose
  let d := (bitCap_poly 1).choose_spec.choose
  let W := feedbackOld run p h
  have hb : feedbackBits run p h ≤ A * (W+1)^d * W := by
    change _ ≤ A * (W+1)^d * feedbackOld run p h
    unfold feedbackBits feedbackOld
    split
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := precision_paid (feedbackInput p j.val (h i j))
      have hw' : p ≤ W := by
        unfold W feedbackOld
        rw [if_pos ‹run = true›]
        refine hj'.trans ?_
        exact (Finset.single_le_sum (f := fun l : Fin m =>
          finiteSynthWork p (feedbackInput p l.val (h i l))) (fun _ _ => Nat.zero_le _) hj).trans
          (Finset.single_le_sum (f := fun r => ∑ l : Fin m,
            finiteSynthWork p (feedbackInput p l.val (h r l))) (fun _ _ => Nat.zero_le _) hi)
      exact ((feedbackCertified hp j.val (h i j)).1.charged.trans
        ((bitCap_poly 1).choose_spec.choose_spec p)).trans
          ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ hw') d)).trans
            (Nat.le_mul_of_pos_right _ (hp.trans hj')))
    · exact Nat.zero_le _
  have ht : (W : ℝ) ≤ t := (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans hw
  have ht0 := (Nat.cast_nonneg W (α := ℝ)).trans ht
  rw [Nat.cast_add]
  refine add_le_add hw ((Nat.cast_le.mpr hb).trans ?_)
  push_cast
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_left ht _) d) (Nat.cast_nonneg _))
    ht (Nat.cast_nonneg _) (by positivity)

end
end WUP.ADAPTGradients.L1
