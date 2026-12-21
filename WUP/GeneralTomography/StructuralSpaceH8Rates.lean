import WUP.GeneralTomography.StructuralMain2Core

/-! The quantitative amplification step in H.8. -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

def spaceBatchCoeff : ℝ := 18504 * 40 ^ 2 * 18 ^ 2
def spaceCopyCoeff : ℝ := (2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * hashedCHash

def spaceBatchRate (M q : ℕ) (ε : ℝ) : ℝ :=
  spaceBatchCoeff * paperLog M ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))

def spaceCopyRate (M q : ℕ) (ε : ℝ) : ℝ :=
  spaceCopyCoeff * (q : ℝ) ^ 2 * paperLog M ^ 6 / (ε ^ 2 * Real.logb 2 (q : ℝ) ^ 2)

def spaceWidthRate (n M S q : ℕ) (ε : ℝ) : ℝ :=
  (S : ℝ) + (n : ℝ) * paperLog M ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ))

def spaceAmplifiedCopies (M q : ℕ) (ε δ : ℝ) : ℝ :=
  44 * spaceCopyCoeff * (q : ℝ) ^ 2 * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) /
    (ε ^ 2 * Real.logb 2 (q : ℝ) ^ 2)

lemma spaceRates_clamped {n M S k : ℕ} {ε δ : ℝ}
    (hk : 1 ≤ k) (he : 0 < ε) (he1 : ε ≤ 1) :
    let q := 2^k
    let η := min ε (1/2)
    spaceBatchRate M q η ≤ 4 * spaceBatchRate M q ε ∧
    11 * paperLog ((M : ℝ) / δ) / paperLog M * spaceCopyRate M q η ≤
      spaceAmplifiedCopies M q ε δ ∧
    spaceWidthRate n M S q η ≤ 4 * spaceWidthRate n M S q ε := by
  intro q η
  have l : 0 < Real.logb 2 (q : ℝ) := by
    dsimp only [q]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact Nat.cast_pos.mpr hk
  have hp : 0 < paperLog M := zero_lt_one.trans_le (paperLog_ge_one _)
  have hd : 0 < paperLog ((M : ℝ) / δ) := zero_lt_one.trans_le (paperLog_ge_one _)
  have hb : 0 ≤ spaceBatchCoeff := by unfold spaceBatchCoeff; positivity
  have hc : 0 ≤ spaceCopyCoeff := by
    unfold spaceCopyCoeff
    have := zero_le_one.trans hashedCHash_ge1
    positivity
  refine ⟨?_,?_,?_⟩
  · unfold spaceBatchRate
    rw [← div_div, ← div_div]
    refine (div_le_div_of_nonneg_right (structural_clamp_sq he he1 (by positivity)) l.le).trans ?_
    exact le_of_eq (by ring)
  · unfold spaceCopyRate spaceAmplifiedCopies
    rw [← div_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (structural_clamp_sq he he1 (by positivity)) (sq_nonneg _)) (by positivity)).trans ?_
    exact le_of_eq (by field_simp; ring)
  · unfold spaceWidthRate
    rw [← div_div, ← div_div]
    refine (add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (structural_clamp_sq he he1 (by positivity)) l.le)).trans ?_
    rw [mul_add]
    exact add_le_add (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]) (le_of_eq (by ring))

lemma spaceRates_binary (n M S : ℕ) (ε δ : ℝ) :
    4 * spaceBatchRate M 2 ε = 4 * spaceBatchCoeff * paperLog M ^ 2 / ε ^ 2 ∧
    spaceAmplifiedCopies M 2 ε δ =
      176 * spaceCopyCoeff * paperLog M ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2 ∧
    spaceWidthRate n M S 2 ε = (S : ℝ) + (n : ℝ) * paperLog M ^ 2 / ε ^ 2 := by
  simp only [spaceBatchRate, spaceAmplifiedCopies, spaceWidthRate, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two, one_pow, mul_one, and_true]
  exact ⟨by ring, by ring⟩

end WUP.GeneralTomography
