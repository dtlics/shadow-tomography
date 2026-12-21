import WUP.PauliTomography.StructuralMain1Param
import WUP.PauliTomography.StructuralMain1PolyDefs

/-! Uniform polynomial bound for the two branch budgets, including the output
denominator. No dependence on the labels or the observed trajectory enters
the coefficient or degree. -/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace DetBudget
set_option maxHeartbeats 6000000

def runSize (L K n V cap m W R g b e D : ℝ) : ℝ :=
  let GUnit := W * (16*n + R*(m+m)*(8*(n+n)+g)) + (W*(R*m*(8*n+g))+2*n)
  let DRead := b + (W*(m*(n+3)+n+m) + (W*(m*(n+3)+n+m*(b+1))+n))
  let DUnit := DRead + m*W*(W+e) + (b + (2*W + (W*m+b+(2*n+2*n))))
  (L * (K * (3*n)) + (V*(2*n) + cap * GUnit)) +
    (L * (K * (1+n)) + (V*(2*n+2*n) + cap * DUnit)) + D

lemma runSize_le {L K n V cap m W R g b e D : ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hL : (L : ℝ) ≤ Y) (hK : (K : ℝ) ≤ Y) (hn : (n : ℝ) ≤ Y)
    (hV : (V : ℝ) ≤ Y) (hc : (cap : ℝ) ≤ Y) (hm : (m : ℝ) ≤ Y)
    (hW : (W : ℝ) ≤ Y) (hR : (R : ℝ) ≤ Y) (hg : (g : ℝ) ≤ Y)
    (hb : (b : ℝ) ≤ Y) (he : (e : ℝ) ≤ Y) (hD : (D : ℝ) ≤ Y) :
    runSize L K n V cap m W R g b e D ≤ 99 * Y ^ 5 := by
  calc
    _ ≤ runSize Y Y Y Y Y Y Y Y Y Y Y Y := by dsimp only [runSize]; gcongr
    _ = 43*Y^5 + 5*Y^4 + 31*Y^3 + 19*Y^2 + Y := by unfold runSize; ring
    _ ≤ 99 * Y ^ 5 := by
      have hpow : ∀ i : ℕ, i ≤ 5 → Y ^ i ≤ Y ^ 5 := fun _ h => pow_le_pow_right₀ hY h
      linarith only [hpow 4 (by decide), hpow 3 (by decide), hpow 2 (by decide), hpow 1 (by decide)]

def runCoeff (s : UniformFiniteSynth1) : ℝ :=
  500000 + rtKV * 16 * 65536 + rtKC + rtKL + rtKR + rtKpb + rtKtmin +
    s.constC * rtKpsk ^ s.polyDeg

lemma runCoeff_pos (s : UniformFiniteSynth1) : 0 < runCoeff s := by
  have := rtKV_pos; have := rtKC_pos; have := rtKL_pos; have := rtKR_pos
  have := rtKpb_pos; have := rtKtmin_pos; have := s.constC_pos; have := rtKpsk_pos
  unfold runCoeff
  positivity

lemma runSizeEstimate (s : UniformFiniteSynth1)
    {n L K_dir V_J cap m_max L_max R_trot p_sk p_bits eMax D : ℕ} {X : ℝ}
    (hX_ge1 : 1 ≤ X) (hn_le_X : (n:ℝ) ≤ X) (hL_X : (L:ℝ) ≤ X)
    (hm_X : (m_max:ℝ) ≤ 2*X) (hW : (L_max:ℝ) ≤ rtKL * X)
    (hcap : (cap:ℝ) ≤ rtKC * X ^ 6)
    (hR : (R_trot:ℝ) ≤ rtKR * X ^ 57) (hb : (p_bits:ℝ) ≤ rtKpb * X)
    (hp : (p_sk:ℝ) ≤ rtKpsk * X) (hp1 : 1 ≤ p_sk)
    (he : (eMax:ℝ) ≤ rtKtmin * X ^ 5 + 1)
    (hK : (K_dir:ℝ) ≤ 327680 * X ^ 3)
    (hV : (V_J:ℝ) ≤ rtKV * 16 * 65536 * X ^ 5)
    (hden : (D:ℝ) ≤ 327680 * X ^ 3) :
    runSize L K_dir n V_J cap m_max L_max R_trot (s.gateCount p_sk) p_bits eMax D ≤
      99 * (runCoeff s * X ^ (s.polyDeg + 57)) ^ 5 := by
  have hC := runCoeff_pos s
  let d := s.polyDeg + 57
  let Y := runCoeff s * X ^ d
  have hc1 := rtKV_pos; have hc2 := rtKC_pos; have hc3 := rtKL_pos; have hc4 := rtKR_pos
  have hc5 := rtKpb_pos; have hc6 := rtKtmin_pos; have hc7 := rtKpsk_pos
  have hc8 : 0 < s.constC * rtKpsk ^ s.polyDeg := mul_pos s.constC_pos (pow_pos hc7 _)
  have liftY : ∀ {u c : ℝ} {j : ℕ}, u ≤ c * X ^ j → c ≤ runCoeff s → j ≤ d → u ≤ Y := by
    intro u c j hu hc' hj
    exact hu.trans (mul_le_mul hc' (pow_le_pow_right₀ hX_ge1 hj) (by positivity) hC.le)
  have h2X : 2 * X ≤ Y := by
    apply liftY (j := 1) (c := 2) (by simp) _ (by unfold d; omega)
    unfold runCoeff; linarith only [hc1,hc2,hc3,hc4,hc5,hc6,hc8]
  have hXY : X ≤ Y := by linarith only [h2X, hX_ge1]
  have hY : 1 ≤ Y := hX_ge1.trans hXY
  have hLY := hL_X.trans hXY
  have hmY := hm_X.trans h2X
  have hgate : (s.gateCount p_sk : ℝ) ≤ s.constC * rtKpsk ^ s.polyDeg * X ^ s.polyDeg := by
    rw [mul_assoc, ← mul_pow]
    exact (s.gateCount_poly p_sk hp1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp _) s.constC_pos.le)
  have he' : (eMax : ℝ) ≤ (rtKtmin + 1) * X ^ 5 := by
    linarith only [show (eMax : ℝ) ≤ rtKtmin * X ^ 5 + 1 from he, one_le_pow₀ (n := 5) hX_ge1]
  have hW' : (L_max:ℝ) ≤ rtKL * X ^ 1 := by rw [pow_one]; exact hW
  have hb' : (p_bits:ℝ) ≤ rtKpb * X ^ 1 := by rw [pow_one]; exact hb
  have hbound : runSize L K_dir n V_J cap m_max L_max R_trot (s.gateCount p_sk) p_bits eMax
      (D) ≤ 99 * Y ^ 5 := by
    refine runSize_le hY hLY (liftY hK ?_ ?_) (hn_le_X.trans hXY)
      (liftY hV ?_ ?_) (liftY hcap ?_ ?_) hmY (liftY hW' ?_ ?_)
      (liftY hR ?_ ?_) (liftY hgate ?_ ?_) (liftY hb' ?_ ?_) (liftY he' ?_ ?_) (liftY hden ?_ ?_)
    all_goals first | unfold d; omega | unfold runCoeff; linarith only [hc1,hc2,hc3,hc4,hc5,hc6,hc8]

  exact hbound

end DetBudget
end WUP.PauliTomography
