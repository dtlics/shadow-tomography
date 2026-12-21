import WUP.GeneralTomography.StructuralSynthesisWork
import WUP.GeneralTomography.StructuralRetainedCounter

namespace WUP.GeneralTomography
open WUP.Foundations Matrix

inductive RetainedPhase where
  | one | neg | i | negI

noncomputable def RetainedPhase.val : RetainedPhase → ℂ
  | .one => 1
  | .neg => -1
  | .i => Complex.I
  | .negI => -Complex.I

@[simp] lemma RetainedPhase.norm_val (z : RetainedPhase) : ‖z.val‖ = 1 := by
  cases z <;> simp [RetainedPhase.val]

def RetainedPhase.act (z : RetainedPhase) (p : ℤ × ℤ) : ℤ × ℤ :=
  match z with
  | .one => p
  | .neg => (-p.1,-p.2)
  | .i => (-p.2,p.1)
  | .negI => (p.2,-p.1)

lemma RetainedPhase.decode (z : RetainedPhase) (b : ℕ) (p : ℤ × ℤ) :
    decodeDyadicEntry b (z.act p) = decodeDyadicEntry b p * z.val := by
  cases z <;> apply Complex.ext <;>
    simp [decodeDyadicEntry, RetainedPhase.act, RetainedPhase.val] <;> ring

/-- Transpose the positive-angle real rotation, then apply a finite phase per column. -/
def retainedOutEntry (u v : ℕ) (z₀ z₁ : RetainedPhase) (b : ℕ) : DyadicMat 1 :=
  fun x y => (if y 0 = 1 then z₀ else z₁).act (rySqrtRatioEntryMat b v u y x)

def retainedXEntry (b : ℕ) : DyadicMat 1 :=
  fun x y => if x 0 = y 0 then (0,0) else ((2 ^ b : ℕ),0)

def retainedScaledRotEntry (Q m b : ℕ) : DyadicMat 2 :=
  ctrl1DyadicMat b (fun x y => rySqrtRatioEntryMat b (Q^2 - m) m y x)

noncomputable section
def retainedRatio (u v : ℕ) : ℝ := (u:ℝ) / ((u+v:ℕ):ℝ)

lemma retainedRatio_compl (u v : ℕ) (h : 0 < u+v) :
    1 - retainedRatio u v = retainedRatio v u := by
  unfold retainedRatio
  rw [Nat.add_comm v u]
  have hp : (0:ℝ) < ((u+v:ℕ):ℝ) := by exact_mod_cast h
  field_simp
  push_cast
  ring

lemma retainedRatio_bounds (u v : ℕ) : 0 ≤ retainedRatio u v ∧ retainedRatio u v ≤ 1 := by
  unfold retainedRatio
  constructor
  · positivity
  · by_cases h : 0 < u+v
    · apply (div_le_one (show (0:ℝ) < ((u+v:ℕ):ℝ) by exact_mod_cast h)).mpr
      exact_mod_cast Nat.le_add_right u v
    · simp [show u = 0 by omega]

lemma retainedInEntry_error (u v : ℕ) (h : 0 < u+v) (b : ℕ) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (rySqrtRatioEntryMat b u v) x y -
      mat1OfQubit (realRot2 (Real.sqrt (retainedRatio u v))
        (Real.sqrt (1-retainedRatio u v))) x y‖ ≤ (2:ℝ)^(-(b:ℝ)) := by
  rw [retainedRatio_compl u v h]
  unfold retainedRatio
  rw [Nat.add_comm v u]
  exact SynthesisWork.ratio_error b u v h x y

lemma retainedTranspose_entry (c s : ℝ) (x y : QubitVec 1) :
    mat1OfQubit (realRot2 c (-s)) x y = mat1OfQubit (realRot2 c s) y x := by
  unfold mat1OfQubit
  generalize x 0 = i
  generalize y 0 = j
  fin_cases i <;> fin_cases j <;> simp [realRot2]

lemma retainedOutEntry_error (u v : ℕ) (h : 0 < u+v) (z₀ z₁ : RetainedPhase)
    (b : ℕ) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (retainedOutEntry u v z₀ z₁ b) x y -
      mat1OfQubit (retainedOutRot (retainedRatio u v) z₀.val z₁.val) x y‖ ≤
      (2:ℝ)^(-(b:ℝ)) := by
  have ht := retainedTranspose_entry (Real.sqrt (1-retainedRatio u v))
    (Real.sqrt (retainedRatio u v)) x y
  have he := retainedInEntry_error v u (by omega) b y x
  rw [retainedRatio_compl v u (by omega), ← retainedRatio_compl u v h] at he
  simp only [decodeDyadicMat, retainedOutEntry, RetainedPhase.decode,
    mat1OfQubit, retainedOutRot, Matrix.mul_diagonal]
  unfold mat1OfQubit at ht
  rw [ht, ← apply_ite RetainedPhase.val, ← sub_mul, norm_mul, RetainedPhase.norm_val, mul_one]
  exact he

lemma retainedXEntry_error (b : ℕ) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (retainedXEntry b) x y - mat1OfQubit pauliX1Mat x y‖ ≤
      (2:ℝ)^(-(b:ℝ)) := by
  have hd : decodeDyadicEntry b ((2^b:ℤ),0) = 1 := by
    simp [decodeDyadicEntry, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  unfold decodeDyadicMat retainedXEntry mat1OfQubit
  generalize x 0 = i
  generalize y 0 = j
  fin_cases i <;> fin_cases j <;> simp [hd,pauliX1Mat,show decodeDyadicEntry b (0,0) = 0 by
    simp [decodeDyadicEntry]]

end
end WUP.GeneralTomography


