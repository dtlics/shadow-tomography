import WUP.ADAPTGradients.Extensions

namespace WUP.ADAPTGradients
open WUP.Foundations

/-- Choose a precision large enough for the size of its own compiled circuit,
keeping the original logarithmic exponent. -/
theorem structuralSweepPrecision (C : ℝ) (d : ℕ) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ (m n : ℕ) (Ξ η : ℝ) (S : ℕ → ℕ),
      1 ≤ m → 0 ≤ Ξ → 0 < η → η ≤ 1 →
      (∀ p : ℕ, 1520 * paperLog (max 2 ((m : ℝ) * (n + 2) * Ξ / η)) ≤ p →
        Ξ ≤ (2 : ℝ)^p → (S p : ℝ) ≤ Ξ*C*(p+1 : ℝ)^d) →
      ∃ p : ℕ, 1520 * paperLog (max 2 ((m : ℝ) * (n + 2) * Ξ / η)) ≤ p ∧
        Ξ ≤ (2 : ℝ)^p ∧
        1520 * paperLog (max 2 ((m : ℝ) * (n + 2) * S p / η)) ≤ p ∧
        (S p : ℝ) ≤ Ξ*C'*(paperLog (max 2 ((m : ℝ) * (n + 2) * Ξ / η)))^d := by
  let A := max 1 C
  let D := max 1 (d : ℝ)
  let B := 1520 * (1 + paperLog A + D * 6)
  have ha : 1 ≤ A := le_max_left _ _
  have hd : 1 ≤ D := le_max_left _ _
  have hb : 1520 ≤ B := by unfold B; linarith [paperLog_ge_one A]
  have hb1 : 1 ≤ B := by linarith
  have hk : 1 ≤ 3 * B * B := one_le_mul_of_one_le_of_one_le (by linarith) hb1
  refine ⟨A * (3 * B * B)^d, one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hk), ?_⟩
  intro m n Ξ η S hm hΞ hη hη' hS
  let X := max 2 ((m : ℝ) * (n + 2) * Ξ / η)
  let L := paperLog X
  have hx : 2 ≤ X := le_max_left _ _
  have hx1 : 1 ≤ X := by linarith
  have hl : 1 ≤ L := paperLog_ge_one _
  have ht : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hb1 hl
  have hbl : L ≤ B * L := le_mul_of_one_le_left (by linarith) hb1
  have hbt : B ≤ B * L := le_mul_of_one_le_right (by linarith) hl
  let p := Nat.ceil (B * (B * L))
  have hp : B * (B * L) ≤ (p : ℝ) := Nat.le_ceil _
  have hp0 : 1520 * L ≤ (p : ℝ) :=
    (mul_le_mul hb hbl (by linarith) (by linarith)).trans hp
  have hpow : Ξ ≤ (2 : ℝ)^p := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc
      Ξ ≤ (m : ℝ) * (n + 2) * Ξ / η := by
        rw [le_div_iff₀ hη]
        have hmn : (1 : ℝ) ≤ m * ((n : ℝ) + 2) :=
          one_le_mul_of_one_le_of_one_le hm' (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact (mul_le_of_le_one_right hΞ hη').trans (le_mul_of_one_le_left hΞ hmn)
      _ ≤ X := le_max_right _ _
      _ = (2 : ℝ) ^ (Real.logb 2 X) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < X)).symm
      _ ≤ (2 : ℝ)^p := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          ((logb_two_le_paperLog X).trans (show L ≤ (p : ℝ) by linarith))
  have hsize : (S p : ℝ) ≤ Ξ * A * (p+1 : ℝ)^d :=
    (hS p hp0 hpow).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hΞ) (by positivity))
  have hup : (p : ℝ) + 1 ≤ 3 * B * (B * L) := by
    have hc : (p : ℝ) < B * (B * L) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le hb1 ht]
  refine ⟨p, hp0, hpow, ?_, ?_⟩
  · have hu : 1 ≤ (p : ℝ) + 1 := by simp
    have hg : paperLog ((p : ℝ) + 1) ≤ 6 * (B * L) := by
      have h3 : (1 : ℝ) ≤ 3 := by norm_num
      refine (paperLog_mono (by positivity) hup).trans
        ((paperLog_mul_le (by linarith : 1 ≤ 3 * B) ht).trans ?_)
      linarith [paperLog_mul_le h3 hb1, paperLog_le_self h3,
        paperLog_le_self hb1, paperLog_le_self ht]
    have hxa : 2 ≤ X * A := hx.trans (le_mul_of_one_le_right (by linarith) ha)
    have hj : max 2 ((m : ℝ) * (n + 2) * S p / η) ≤ X * A * (p+1 : ℝ)^d := by
      refine max_le (hxa.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hu))) ?_
      calc
        _ ≤ (m : ℝ) * (n + 2) * (Ξ * A * (p+1 : ℝ)^d) / η :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity)) hη.le
        _ = ((m : ℝ) * (n + 2) * Ξ / η) * A * (p+1 : ℝ)^d := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    have hlog : paperLog (X * A * (p+1 : ℝ)^d) ≤ (1 + paperLog A + D * 6) * (B * L) := by
      refine (paperLog_mul_le (by linarith : 1 ≤ X * A) (one_le_pow₀ hu)).trans ?_
      have h1 : paperLog (X * A) ≤ L + paperLog A := paperLog_mul_le hx1 ha
      have h2 : paperLog (((p : ℝ)+1)^d) ≤ D * (6 * (B * L)) :=
        (paperLog_pow_le hu d).trans (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ D))
      linarith [le_mul_of_one_le_right (paperLog_pos A).le ht]
    exact (mul_le_mul_of_nonneg_left ((paperLog_mono (by positivity) hj).trans hlog)
      (by norm_num : (0 : ℝ) ≤ 1520)).trans (by rw [← mul_assoc]; exact hp)
  · calc
      _ ≤ Ξ * A * ((3 * B * B) * L)^d := hsize.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by rw [mul_assoc (3 * B)]; exact hup) _) (by positivity))
      _ = Ξ * (A * (3 * B * B)^d) * L^d := by rw [mul_pow]; ring

end WUP.ADAPTGradients
