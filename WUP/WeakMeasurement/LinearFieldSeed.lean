import WUP.WeakMeasurement.LinearFieldSeedStable

/-! Dyadic replacement of continuous KEEP seeds. The exceptional set only concerns the
stopping threshold. Clipping the measured counts is continuous at its own threshold. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
namespace WUP.WeakMeasurement
variable {d : Type} [Fintype d] [DecidableEq d]
variable {M T N B p : ℕ} {b X : ℝ}

def gridRiskRate (M T N : ℕ) (b : ℝ) : ℝ :=
  1 + 2*M*(1 + gridPulseRate M T N b) + M*(T*4 : ℝ)

/-- Bits per seed coordinate, including the growth of the raw product before stopping. -/
def keepGridBits (M T N : ℕ) (b X : ℝ) : ℕ :=
  8*T + Nat.clog 2 ⌈8*X*gridRiskRate M T N b*T⌉₊

lemma gridBudget (hb : 2 ≤ b) (hX : 2 ≤ X) (hp : keepGridBits M T N b X ≤ p) :
    gridDelta T p ≤ b / 2 ∧
    2*M*(gridDelta T p + gridPulseRate M T N b * gridDelta T p) +
      M*(T*(4*gridDelta T p) : ℝ) ≤ 1/(8*X) := by
  have hX0 : 0 < X := by linarith
  let K := 8*X*gridRiskRate M T N b*T
  have hk : K ≤ (2:ℝ)^Nat.clog 2 ⌈K⌉₊ := (Nat.le_ceil K).trans (by
    exact_mod_cast Nat.le_pow_clog one_lt_two ⌈K⌉₊)
  have hk' : (256:ℝ)^T*K ≤ (2:ℝ)^p := by
    rw [show (256:ℝ)^T = 2^(8*T) by rw [pow_mul]; norm_num]
    refine (mul_le_mul_of_nonneg_left hk (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hp
  have h : gridRiskRate M T N b * gridDelta T p ≤ 1/(8*X) := by
    unfold gridDelta
    rw [pow_succ]
    field_simp
    dsimp only [K] at hk'
    linarith only [hk']
  have hδ : 0 ≤ gridDelta T p := by unfold gridDelta; positivity
  have hr : 1 ≤ gridRiskRate M T N b := by
    unfold gridRiskRate gridPulseRate
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  constructor
  · have ha := (le_mul_of_one_le_left hδ hr).trans h
    have h1 : 1/(8*X) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · unfold gridRiskRate at h
    linarith only [h,hδ]

set_option maxHeartbeats 1000000 in
theorem keepGridRisk_le (hM : 1 ≤ M) (hT : 1 ≤ T) (hB : 2 ≤ B) (hN : 1 ≤ N)
    (hb : 2 ≤ b) (hX : 2 ≤ X) (S : Fin M → HermitianMat d ℂ)
    (hS : ∀ i, 0 ≤ S i ∧ S i ≤ 1) (τ : MState d)
    (hp : keepGridBits M T N b X ≤ p) :
    (1/(2:ℝ)^(T*p))*∑ c : Fin (2^(T*p)), keepCondRisk B S (N:=N) τ b 0 (gridVec T p c) ≤
      retainedBatchRisk B S (N:=N) (T:=T) τ b 0 + 1/(8*X) := by
  let δ := gridDelta T p
  let r := keepCondRisk B S (N:=N) (T:=T) τ b 0
  let F := fun w : Fin T → Fin (2^p) => r (fun j => gridMid p (w j))
  let band := fun (j : Fin T) (u : Fin T → ℝ) =>
    if |keepBetaRaw T u j.succ - b| ≤ δ then (1:ℝ) else 0
  let C := 2*M*(δ + gridPulseRate M T N b * δ)
  have hδ : 0 ≤ δ := by unfold δ gridDelta; positivity
  have hC : 0 ≤ C := by unfold C gridPulseRate; positivity
  have hr : BoxInt T r := boxInt_keepCondRisk S τ b
  have hF : BoxInt T (fun u => F (gridSnapVec T p u)) :=
    boxInt_of_measurable_bounded ((measurable_of_countable F).comp (measurable_gridSnapVec T p))
      (Nat.cast_nonneg M) fun u _ => by
        have h := gridRiskBounds B N S hS τ b (fun j => gridMid p (gridSnapVec T p u j))
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2
  have hi (j : Fin T) : BoxInt T (band j) := by
    have hm : Measurable (fun u : Fin T → ℝ => keepBetaRaw T u j.succ) := by
      unfold keepBetaRaw
      exact measurable_const.mul (Finset.measurable_prod _ fun a _ =>
        measurable_const.mul ((measurable_pi_apply _).pow_const 2))
    unfold band
    exact boxInt_of_measurable_bounded
      (Measurable.ite (measurableSet_le ((hm.sub measurable_const).norm) measurable_const)
        measurable_const measurable_const)
      zero_le_one fun u _ => by split_ifs <;> simp
  have hs := boxInt_finset_sum Finset.univ band fun j _ => hi j
  have hm := boxInt_const_mul (M:ℝ) hs
  change (1/(2:ℝ)^(T*p))*∑ c, F (gridTupleEquiv T p c) ≤ avgBox T r + _
  rw [← avgBox_gridSnapVec_fin_eq]
  refine (avgBox_mono_Ioc hF (boxInt_add hr (boxInt_add (boxInt_const T C) hm)) ?_).trans ?_
  · intro u hu
    have hnn (j : Fin T) : 0 ≤ band j u := by unfold band; split <;> norm_num
    by_cases hg : ∀ j : Fin T, δ < |keepBetaRaw T u j.succ - b|
    · refine (gridStable hM hT hB hN hb S hS τ u hu hg).trans ?_
      exact add_le_add le_rfl (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun j _ => hnn j)))
    · push Not at hg
      obtain ⟨j,hj⟩ := hg
      have h1 : 1 ≤ ∑ i, band i u := by
        have h := Finset.single_le_sum (f:=fun i => band i u) (fun i _ => hnn i) (Finset.mem_univ j)
        rwa [show band j u = 1 from if_pos hj] at h
      exact (gridRiskBounds B N S hS τ b _).2.trans
        (le_add_of_nonneg_of_le (gridRiskBounds B N S hS τ b u).1
          (le_add_of_nonneg_of_le hC (le_mul_of_one_le_right (Nat.cast_nonneg M) h1)))
  · rw [avgBox_add hr (boxInt_add (boxInt_const T C) hm),
        avgBox_add (boxInt_const T C) hm, avgBox_const, avgBox_const_mul,
        avgBox_finset_sum Finset.univ band fun j _ => hi j]
    obtain ⟨hδb,hcost⟩ := gridBudget hb hX hp
    have hav : ∑ j, avgBox T (band j) ≤ (T:ℝ)*(4*δ) := by
      calc
        _ ≤ ∑ _ : Fin T, 4*δ := Finset.sum_le_sum fun j _ =>
          (avgBox_keepBetaRaw_band_le j (by linarith : 0 < b) hδ hδb).trans
            (div_le_self (by positivity) (by linarith))
        _ = _ := by simp
    exact add_le_add le_rfl ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hav
      (Nat.cast_nonneg M))).trans hcost)
end WUP.WeakMeasurement
