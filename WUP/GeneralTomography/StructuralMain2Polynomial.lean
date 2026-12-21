import WUP.GeneralTomography.StructuralMain2Core
import WUP.GeneralTomography.StructuralResetLowering

/-! # Explicit polynomial majorants for both branches of Theorem 2 -/
noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

/-- Polynomial in n, M, S, inverse accuracy and the confidence logarithm.
The synthesis constants, C and d are fixed before the input. -/
def main2WorkPoly (fsk : FiniteSynthSpec) (C : ℝ) (d : ℕ) (n M S x y : ℝ) : ℝ :=
  let z := 2 * x
  let J := 8 * (M*x)
  let H := 11 * (M+y)
  let L := C * ((n+1)*M*S*z)^d
  let G := (2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg) *
    (M^2*S*z + M*n*z^2) * (2 + M*(n+1)*S*z)^(fsk.polyDeg+54)
  let post := J * (J * (3 * (6 * (2 * J) + 8))) + 64 * M * H^2 * (J+1)^2
  H * (G + (L + (4+10*L) * (J*M + (L+1)))) + post

theorem main2WorkPoly_joint {M n S d : ℕ} {ε δ C : ℝ}
    (fsk : FiniteSynthSpec) (hM : 1 ≤ M) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : 0 < δ) (hC : 1 ≤ C) :
    let η := min ε (1/2)
    let H := 11 * paperLog ((M : ℝ) / δ)
    let post := structuralAmpPost M (8 * paperLog ((M : ℝ) / ε)) δ
    let L := C * (((n : ℝ) + 1) * M * S / η)^d
    let G := retainedRunCost fsk n M S η
    let W := main2WorkPoly fsk C d n M S (1 / ε) (paperLog (1 / δ))
    H * G + post ≤ W ∧ H * (L + peelingDispatchCost M (peelingLevels η) L) + post ≤ W := by
  intro η H post L G W
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := lt_min he (by norm_num)
  have hclamp : 1/η ≤ 2 * (1/ε) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hη he]
    unfold η
    rcases min_choice ε (1/2) with e|e <;> rw [e] <;> linarith
  have hconf : paperLog ((M : ℝ) / δ) ≤ M + paperLog (1 / δ) := by
    have hlog := paperLog_le_self_of_ge_one hm
    have hdlog := paperLog_ge_one (1/δ)
    unfold paperLog at hlog hdlog ⊢
    rw [Real.logb_div (by positivity) hd.ne', Real.logb_div (by norm_num) hd.ne', Real.logb_one]
    refine max_le (by linarith [show 1 ≤ max (1 : ℝ) (0 - Real.logb 2 δ) from le_max_left _ _]) ?_
    linarith [(le_max_right (1 : ℝ) (Real.logb 2 M)).trans hlog,
      le_max_right (1 : ℝ) (0 - Real.logb 2 δ)]
  have hlog : paperLog ((M : ℝ)/ε) ≤ M * (1/ε) := by
    rw [← mul_div_assoc, mul_one]
    exact paperLog_le_self_of_ge_one ((le_div_iff₀ he).mpr (by linarith))
  have hlevels : (peelingLevels η : ℝ) ≤ 8 * ((M : ℝ) * (1/ε)) := by
    have h2 : 2 ≤ (M : ℝ) / η := (le_div_iff₀ hη).mpr (by unfold η; linarith [min_le_right ε (1/2)])
    refine (peelingLevels_le_four_paperLog hM hη ((min_le_left _ _).trans he1) h2).trans ?_
    have hh := paperLog_le_self_of_ge_one (one_le_two.trans h2)
    rw [div_eq_mul_one_div] at hh ⊢
    linarith [mul_le_mul_of_nonneg_left hclamp (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hl : L ≤ C * (((n : ℝ)+1)*M*S*(2*(1/ε)))^d := by
    unfold L
    rw [div_eq_mul_one_div]
    gcongr
  have hgate : G ≤ (2 : ℝ)^540 * max 1 fsk.constC * (2 : ℝ)^(100*fsk.polyDeg) *
      ((M : ℝ)^2*S*(2*(1/ε)) + (M : ℝ)*n*(2*(1/ε))^2) *
        (2 + (M : ℝ)*((n : ℝ)+1)*S*(2*(1/ε)))^(fsk.polyDeg+54) := by
    have h1 : (1 : ℝ) ≤ max 2 ((M : ℝ)*((n : ℝ)+1)*S/η) := one_le_two.trans (le_max_left _ _)
    have ha := paperLog_le_self_of_ge_one h1
    have hb : paperLog (max 2 ((M : ℝ)*((n : ℝ)+1)*S/η)) ≤
        2 + (M : ℝ)*((n : ℝ)+1)*S*(2*(1/ε)) := by
      refine ha.trans (max_le (le_add_of_nonneg_right (by positivity)) ?_)
      refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
      rw [div_eq_mul_one_div]
      gcongr
    unfold G retainedRunCost
    rw [div_eq_mul_one_div ((M : ℝ)^2*S), div_eq_mul_one_div ((M : ℝ)*n), ← one_div_pow]
    push_cast
    have := zero_le_one.trans (paperLog_ge_one (max 2 ((M : ℝ)*((n : ℝ)+1)*S/η)))
    gcongr
  have hD := zero_le_one.trans (paperLog_ge_one ((M : ℝ)/δ))
  have hE := zero_le_one.trans (paperLog_ge_one ((M : ℝ)/ε))
  have hY := zero_le_one.trans (paperLog_ge_one (1/δ))
  have hL : 0 ≤ L := by unfold L; positivity
  have hP := fsk.constC_pos
  unfold H post structuralAmpPost W main2WorkPoly peelingDispatchCost
  dsimp only
  constructor
  · apply add_le_add
    · apply mul_le_mul _ (hgate.trans (le_add_of_nonneg_right (by positivity))) _ (by positivity)
      · gcongr
      · unfold G retainedRunCost
        have := zero_le_one.trans (paperLog_ge_one (max 2 ((M : ℝ)*((n+1 : ℕ) : ℝ)*S/η)))
        positivity
    · gcongr
  · apply add_le_add
    · refine mul_le_mul ?_ (le_trans ?_ (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity)
      · gcongr
      · gcongr
    · gcongr

end WUP.GeneralTomography
