import WUP.PauliTomography.StructuralPauliCompiler

noncomputable section
namespace WUP.PauliTomography
open WUP.Foundations

set_option maxHeartbeats 1200000

/-- Polynomial overhead for storing amplified rows, resetting the decision tree,
and computing coordinatewise medians. The word size also covers the denominator. -/
theorem detPauliOverhead {A : ℝ} (hA : 0 < A) (d : ℕ) :
    ∃ (K : ℝ) (e : ℕ), 0 < K ∧ ∀ (n M G D den b : ℕ) (ε δ : ℝ)
      (_ : 2 ≤ M) (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1/2)
      (_ : ((G + D + den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹)^d)
      (_ : (b:ℝ) ≤ 6*paperLog (1/δ)),
      let N := D+b*M
      let W := N+2*den+b+1
      ((b*G + (b*(M*(9*sramMemOpCost N W) + D * resetTreeUnit N W) +
        M*b^2*(64*sramMemOpCost N W)) + W : ℕ) : ℝ) ≤
        K * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ e := by
  refine ⟨638 * (A+6)^5, (d+1)*5, by positivity, ?_⟩
  intro n M G D den b ε δ hM hε _ _ _ hcost hb N W
  let X := (n : ℝ) + M + ε⁻¹ + paperLog (1 / δ)
  let T := (A+6) * X^(d+1)
  have hlog := paperLog_ge_one (1 / δ)
  have hlogX : paperLog (1/δ) ≤ X := le_add_of_nonneg_left (by positivity)
  have hX := hlog.trans hlogX
  have hXT : X ≤ X^(d+1) := by
    simpa using pow_le_pow_right₀ hX (show 1 ≤ d+1 by omega)
  have hT6 : 6 * X ≤ T :=
    mul_le_mul (by linarith : (6:ℝ) ≤ A+6) hXT (by linarith) (by positivity)
  have hTX : X ≤ T := by linarith
  have hT := hX.trans hTX
  have hT2 : T ≤ T^2 := by nlinarith
  have hT5 : T^2 ≤ T^5 := pow_le_pow_right₀ hT (by decide)
  have hT4 : T^4 ≤ T^5 := pow_le_pow_right₀ hT (by decide)
  have hMT : (M:ℝ) ≤ T := by
    apply le_trans _ hTX
    unfold X
    linarith [inv_pos.mpr hε, Nat.cast_nonneg (α := ℝ) n]
  have hbT : (b:ℝ) ≤ T := by linarith
  have hcostT : (G:ℝ) + D + den ≤ T := by
    push_cast at hcost
    refine hcost.trans (mul_le_mul (by linarith : A ≤ A+6) ?_ (by positivity) (by positivity))
    exact (pow_le_pow_left₀ (by positivity)
      (show (n:ℝ) + M + ε⁻¹ ≤ X from le_add_of_nonneg_right (by linarith)) d).trans
      (pow_le_pow_right₀ hX (by omega))
  have hG : (G:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) D, Nat.cast_nonneg (α := ℝ) den]
  have hD : (D:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) G, Nat.cast_nonneg (α := ℝ) den]
  have hden : (den:ℝ) ≤ T := by linarith [Nat.cast_nonneg (α := ℝ) G, Nat.cast_nonneg (α := ℝ) D]
  have hN : (N:ℝ) ≤ 2*T^2 := by
    dsimp only [N]
    push_cast
    have hbM : (b:ℝ)*M ≤ T*T := by gcongr
    linarith only [hbM,hD,hT2]
  have hW : (W:ℝ) ≤ 6*T^2 := by
    dsimp only [W]
    push_cast
    linarith only [hN,hden,hbT,hT,hT2]
  have hword : sramWordWidth W = W := max_eq_right (by dsimp [W]; omega)
  have hmem : (sramMemOpCost N W:ℝ) ≤ 8*T^2 := by
    have hh : Nat.clog 2 N ≤ N :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
    have haddr' : (sramAddrWidth N : ℝ) ≤ 2*T^2 := by
      unfold sramAddrWidth
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hT, hT2]) ((Nat.cast_le.mpr hh).trans hN)
    rw [sramMemOpCost,hword,Nat.cast_add]
    linarith only [haddr',hW]
  have hreset : (resetTreeUnit N W:ℝ) ≤ 47*T^2 := by
    unfold resetTreeUnit resetReadCost sramAluCost
    rw [hword]
    push_cast
    linarith only [hmem,hW,hT,hT2]
  push_cast
  calc
    _ ≤ T*T + (T*(T*(9*(8*T^2)) + T*(47*T^2)) +
        T*T^2*(64*(8*T^2))) + 6*T^2 := by gcongr
    _ ≤ 638 * T^5 := by linarith only [hT5,hT4]
    _ = _ := by
      dsimp only [T, X]
      rw [pow_mul]
      ring

end WUP.PauliTomography

