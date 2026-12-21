import WUP.FermionicPool.Table3AdaptiveRows

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations
set_option maxHeartbeats 1200000

def listPoly (n D L d : ℕ) : ℝ :=
  let N := 10^17 * (n + D + L + d)^5
  rows12Work n D L d +
    ((2*n*(row1FixedPost n D N + row2FixedPost n D N) + matchingPost n D N : ℕ) : ℝ)
    + jointDecisionWork n L N

theorem adaptiveListWork_poly {n : ℕ} (hn : 2 ≤ n)
    (D : ℕ) {L δ a y C : ℝ} (hL : 1 ≤ L) (hd : 0 < δ) (hd' : δ < 1)
    (ha : 0 ≤ a) (han : a ≤ n) (hy : 0 < y) (hyn : y ≤ 2 + n)
    (hc0 : 0 ≤ C) (hc : C ≤ 10 ^ 16)
    (f : ℕ → ℕ) (hf : ∀ N, f N ≤ row1FixedPost n D N + row2FixedPost n D N) :
    let copies := C * a^2 * L^2 * paperLog (y/δ)
    adaptiveWork n D L δ copies (fun N => 2*n*f N + matchingPost n D N) +
      jointDecisionWork n L copies ≤ listPoly n D ⌈L⌉₊ ⌈paperLog (1/δ)⌉₊ := by
  intro copies
  let X := (n : ℝ) + D + L + paperLog (1 / δ)
  have hd1 := paperLog_ge_one (1 / δ)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have haX : a ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hLX : L ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) D]
  have hX : 0 ≤ X := ha.trans haX
  have hlog : paperLog (y / δ) ≤ 10 * X := by
    have h₁ := paperLog_mono (div_pos hy hd) (div_le_div_of_nonneg_right hyn hd.le)
    have h₂ := paperLog_mul_le (show (1 : ℝ) ≤ 2 + n by linarith)
      (show 1 ≤ 1 / δ by rw [one_le_div hd]; exact hd'.le)
    rw [mul_one_div] at h₂
    unfold X
    linarith [paperLog_le_two_mul (show (1 : ℝ) ≤ 2 + n by linarith), Nat.cast_nonneg (α := ℝ) D]
  let N := 10^17 * (n + D + ⌈L⌉₊ + ⌈paperLog (1/δ)⌉₊)^5
  have hL' := Nat.le_ceil L
  have hd'' := Nat.le_ceil (paperLog (1/δ))
  have hd0 := paperLog_pos (1/δ)
  have hy0 := paperLog_pos (y/δ)
  have hL0 : 0 < L := by linarith
  have hcp : copies ≤ N := by
    unfold N
    push_cast
    calc
      _ ≤ (10 : ℝ)^16 * X^2 * X^2 * (10*X) := by unfold copies; gcongr
      _ = 10^17 * X^5 := by ring
      _ ≤ _ := by unfold X; gcongr; norm_num
  have hh : ⌈copies⌉₊ ≤ N := Nat.ceil_le.mpr hcp
  have hm : matchingPost n D ⌈copies⌉₊ ≤ matchingPost n D N := by
    unfold matchingPost
    gcongr
  have hf' := (hf _).trans (Nat.add_le_add
    (row1FixedPost_mono le_rfl le_rfl hh) (row2FixedPost_mono le_rfl le_rfl hh))
  change rows12Work n D L (paperLog (1/δ)) +
    ((2*n*f ⌈copies⌉₊ + matchingPost n D ⌈copies⌉₊ : ℕ) : ℝ) +
    jointDecisionWork n L copies ≤ rows12Work n D ⌈L⌉₊ ⌈paperLog (1/δ)⌉₊ +
    ((2*n*(row1FixedPost n D N + row2FixedPost n D N) + matchingPost n D N : ℕ) : ℝ) +
    jointDecisionWork n ⌈L⌉₊ N
  refine add_le_add (add_le_add ?_ (Nat.cast_le.mpr
    (Nat.add_le_add (Nat.mul_le_mul_left _ hf') hm))) ?_
  · unfold rows12Work
    dsimp only
    gcongr
  · have hcp0 : 0 ≤ copies := by unfold copies; positivity
    unfold jointDecisionWork
    dsimp only
    refine add_le_add (scorePrepareWork_mono (by positivity) (by positivity)
      (by positivity) hL0.le le_rfl ?_ ?_ hL')
      (mul_le_mul_of_nonneg_left (normalizedArgmaxWork_mono (by positivity)
        hL0.le le_rfl hL') (by positivity)) <;> gcongr

end WUP.FermionicPool
