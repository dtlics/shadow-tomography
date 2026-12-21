import WUP.ADAPTGradients.StructuralPathTables
import WUP.ADAPTGradients.StructuralPathPilot

/-! Confidence logarithm for the dynamically selected list. -/
namespace WUP.ADAPTGradients
noncomputable section
open WUP.Foundations

set_option maxHeartbeats 700000

lemma pathConfidence {M K : ℕ} (hM : 2 ≤ M) {x δ : ℝ} (hx : 1 ≤ x)
    (hd : 0 < δ) (hd' : δ < 1 / 2) (hk : 1 ≤ K)
    (hc : K ≤ max 1 (Nat.ceil (2304*(6*x)^2 * (Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ)))) :
    paperLog (((M*K:ℕ):ℝ)/(δ/4)) ≤ 26 * paperLog ((M:ℝ)*x/δ) := by
  let z := (M:ℝ)*x/δ
  have hm : (2:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
  have hm' : 1 ≤ (M:ℝ)/δ := (one_le_div hd).mpr (by linarith)
  have hmz : (M:ℝ)/δ ≤ z := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hx) hd.le
  have hxz : x ≤ z := by
    have h := le_mul_of_one_le_left (by linarith : 0 ≤ x) hm'
    unfold z
    rw [div_mul_eq_mul_div] at h
    exact h
  have hz := hx.trans hxz
  have hz3 : 1 ≤ z^3 := one_le_pow₀ hz
  have h2 : 1 ≤ 4*(M:ℝ)/(δ/2) := (one_le_div (by positivity)).mpr (by linarith)
  have hup : (Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ) ≤ 9*z := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans h2)
    refine (Nat.cast_le.mpr ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le)).trans ?_
    rw [show 4*(M:ℝ)/(δ/2) = 8*((M:ℝ)/δ) by ring] at h ⊢
    linarith
  have hK : (K:ℝ) ≤ 2^20*z^3 := by
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith) ?_
    have h : 2304*(6*x)^2 * (Nat.clog 2 (Nat.ceil (4*(M:ℝ)/(δ/2))) : ℝ) ≤ 2304*(6*z)^2*(9*z) := by
      gcongr
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have harg : ((M*K:ℕ):ℝ)/(δ/4) ≤ 2^22 * z^4 := by
    rw [Nat.cast_mul, show (M:ℝ)*(K:ℝ)/(δ/4) = 4*((M:ℝ)/δ)*(K:ℝ) by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hmz (by norm_num : (0:ℝ) ≤ 4)) hK
      (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have h₀ : 0 < ((M*K:ℕ):ℝ)/(δ/4) := by positivity
  refine (paperLog_mono h₀ harg).trans ((paperLog_mul_le (by norm_num) (one_le_pow₀ hz)).trans ?_)
  have h := paperLog_pow_le hz 4
  have h22 : paperLog ((2:ℝ)^22) = 22 := by
    rw [paperLog, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h22]
  norm_num at h
  change 22 + paperLog (z^4) ≤ 26 * paperLog z
  linarith [paperLog_ge_one z]

open L1 WUP.PauliTomography

def pathPairRate (M d : ℕ) (β L x δ : ℝ) :=
  (8800000 * β * L + 36 * β * L * (l1RawC * paperLog (2+(d:ℝ))) *
    (6*β)^4 * x^3) * (26 * paperLog ((M:ℝ)*x/δ))

lemma pathPairCalls {n M K w a : ℕ} (hMK : 2 ≤ M*K)
    (base : GradApproxOracleInput 0 0 w) (hv : base.Valid)
    {x δ : ℝ} (hx : 1 ≤ x)
    (inp : GradApproxOracleInput (M*K) M w)
    (hb : inp.beta = base.beta) (hl : inp.L = base.L) (hd : inp.delta = base.delta)
    (Q : Fin M → PauliString n) (P : Fin (M*K) → PauliString n)
    (hr : (pauliCommMatrix P).rank / 2 ≤ (pauliCommMatrix Q).rank / 2)
    (hlog : paperLog (((M*K:ℕ):ℝ)/base.delta) ≤ 26 * paperLog ((M:ℝ)*x/δ))
    (τ : (pilot n a base).Transcript)
    (q : Proc n a M) (t : q.Transcript) (target : Fin M → ℝ)
    (hj : RankJoint q inp false P x target t) :
    (((pilot n a base).actualOracleCalls τ + q.actualOracleCalls t : ℕ) : ℝ) ≤
      pathPairRate M ((pauliCommMatrix Q).rank/2) base.beta base.L x δ := by
  rw [Nat.cast_add]
  refine (add_le_add (pilot_worst n a hv τ).1 hj.1).trans ?_
  let z := 26 * paperLog ((M:ℝ)*x/δ)
  have hlog' : paperLog (2/base.delta) ≤ z :=
    (paperLog_mono (div_pos (by norm_num) hv.delta_pos)
      (div_le_div_of_nonneg_right (by exact_mod_cast hMK) hv.delta_pos.le)).trans hlog
  have hrank : paperLog (2+(((pauliCommMatrix P).rank/2:ℕ):ℝ)) ≤
      paperLog (2+(((pauliCommMatrix Q).rank/2:ℕ):ℝ)) :=
    paperLog_mono (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hr))
  have hc := l1RawC_ge_one
  have hβ := hv.beta_pos
  have hL := hv.L_pos
  have h₁ := paperLog_pos (((M*K:ℕ):ℝ)/base.delta)
  have h₂ := paperLog_pos (2+(((pauliCommMatrix Q).rank/2:ℕ):ℝ))
  have hz : 0 < z := h₁.trans_le hlog
  simp only [pilotRate, calibrationRate, stageRankRate, hb,hl,hd,Bool.false_eq_true,↓reduceIte]
  calc
    _ ≤ 4400000*base.beta*base.L*z + (4400000*base.beta*base.L*z +
        36*base.beta*base.L * (l1RawC * paperLog (2+(((pauliCommMatrix Q).rank/2:ℕ):ℝ)) * z) *
          (6*base.beta)^4 * x^3) := by
      gcongr
    _ = _ := by unfold pathPairRate z; ring

end
end WUP.ADAPTGradients
