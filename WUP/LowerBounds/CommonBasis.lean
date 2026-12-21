import WUP.LowerBounds.PauliSigns

noncomputable section
namespace WUP.LowerBounds
open BigOperators Finset Matrix WUP.Foundations
open scoped ComplexOrder RealInnerProductSpace

/-- A single common readout suffices for the entire Pauli list. -/
theorem sharedReadout_upper {n M m B : ℕ} (hB : 1 ≤ B) (hm : 0 < m) (hM : 2 ≤ M)
    (P : Fin M → PauliString n) (Λ : POVM (Fin m) (QubitVec n))
    (g : Fin M → Fin m → ℝ) (hg : ∀ i y, -1 ≤ g i y ∧ g i y ≤ 1)
    (hmean : ∀ (ρ : MState (QubitVec n)) i,
      probExpect (Λ.measure ρ) (g i) = ρ.exp_val (pauliHerm (P i)))
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B,
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ @protocolEventProb _ _ _ _ B prot ρ (pauliEstSuccess P ε ρ) (Classical.decPred _) ∧
        prot.expectedCopies ρ ≤ 5 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
  classical
  let T := max 1 (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ)))
  let raw := repeatMeasureClean hB hm (povmSingleCopy Λ) T
  let post := fun (x : Fin T → Fin m) i => (T : ℝ)⁻¹ * ∑ t, g i (x t)
  refine ⟨protocolMapOut post raw, fun ρ => ?_⟩
  have hr := repeatMeasureClean_law_and_copies hB hm (povmSingleCopy Λ) T ρ
  have hmap := @protocolMapOut_event_and_copies _ _ _ _ _ B post raw ρ
    (pauliEstSuccess P ε ρ) (Classical.decPred _)
  constructor
  · rw [hmap.1, protocolEventProb_eq_protocolLaw, hr.1, povmSingleCopy_measure]
    have hh := hoeffding_union_bound (by omega : 1 ≤ M)
      (Nat.zero_lt_one.trans_le (le_max_left _ _) : 0 < T) (Λ.measure ρ) g hg hε0 hδ0
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
    simp only [hmean] at hh
    exact hh.trans (probEvent_mono _ fun _ h => h)
  · rw [hmap.2, hr.2, Nat.cast_one, mul_one]
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMd4 : (4 : ℝ) ≤ (M : ℝ) / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog2M : Real.log (2 * (M : ℝ) / δ) ≤ 2 * paperLog ((M : ℝ) / δ) := by
      have h1 : 2 * (M : ℝ) / δ ≤ ((M : ℝ) / δ) ^ 2 := by rw [mul_div_assoc]; nlinarith only [hMd4]
      have h2 : Real.log (2 * (M : ℝ) / δ) ≤ Real.log (((M : ℝ) / δ) ^ 2) :=
        Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      have hlog_le : Real.log ((M : ℝ) / δ) ≤ paperLog ((M : ℝ) / δ) := by
        rw [paperLog_eq_logb (by linarith), Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
        have hnn : 0 ≤ Real.log ((M : ℝ) / δ) := Real.log_nonneg (by linarith)
        nlinarith [log_two_le_one]
      norm_num at h2
      linarith
    have hε2_eq : 1 / ε ^ 2 = ε ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
    have hε2_ge16 : (16 : ℝ) ≤ ε ^ (-2 : ℤ) := by
      rw [← hε2_eq, le_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith
    have hp_ge1 : (1 : ℝ) ≤ paperLog ((M : ℝ) / δ) := by
      rw [paperLog_eq_logb (by linarith), Real.logb, one_le_div (Real.log_pos one_lt_two)]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hT_le : (T : ℝ) ≤ 5 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
      dsimp only [T]
      rw [Nat.cast_max, Nat.cast_one]
      have h1le : 1 ≤ ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by nlinarith only [hε2_ge16, hp_ge1]
      apply max_le
      · linarith only [h1le]
      · have hceil : (Nat.ceil ((2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ)) : ℝ) ≤
            (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) + 1 := by
          have hnn : 0 ≤ (2 / ε ^ 2) * Real.log (2 * (M : ℝ) / δ) :=
            mul_nonneg (by positivity) (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
          exact (Nat.ceil_lt_add_one hnn).le
        have h2eq : (2 / ε ^ 2) = 2 * ε ^ (-2 : ℤ) := by rw [← hε2_eq]; ring
        rw [h2eq] at hceil ⊢
        have hmul := mul_le_mul_of_nonneg_left hlog2M (show (0 : ℝ) ≤ 2 * ε ^ (-2 : ℤ) by linarith only [hε2_ge16])
        have hmul' : 2 * ε ^ (-2 : ℤ) * Real.log (2 * (M : ℝ) / δ) ≤
            4 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
          linarith only [hmul, show 2 * ε ^ (-2 : ℤ) * (2 * paperLog ((M : ℝ) / δ)) =
            4 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) by ring]
        linarith only [hceil, hmul', h1le]
    exact hT_le

/-- Appendix I, common-basis matching upper bound, including the specific
choice m i = i.val + 1 at n = clog 2 (M + 1) used in commuting_total_copies_lb. -/
theorem commuting_total_copies_ub {n M B : ℕ} (hB : 1 ≤ B) (hM : 2 ≤ M)
    (m : Fin M → ℕ) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B,
      ∀ ρ : MState (QubitVec n),
        1 - δ ≤ @protocolEventProb _ _ _ _ B prot ρ
          (pauliEstSuccess (fun i => diagPauliOfNat n (m i)) ε ρ) (Classical.decPred _) ∧
        prot.expectedCopies ρ ≤ 5 * ε ^ (-2 : ℤ) * paperLog ((M : ℝ) / δ) := by
  classical
  let e := (Fintype.equivFin (QubitVec n)).symm
  let Λ : POVM (Fin (Fintype.card (QubitVec n))) (QubitVec n) :=
    { mats := fun y => (compBasisPOVM _).mats (e y)
      nonneg := fun y => (compBasisPOVM _).nonneg (e y)
      normalized := (Equiv.sum_comp e (compBasisPOVM _).mats).trans (compBasisPOVM _).normalized }
  refine sharedReadout_upper hB Fintype.card_pos hM _ Λ
    (fun i y => diagPauliChar n (m i) (e y)) ?_ ?_ hε0 hε1 hδ0 hδ1
  · intro i y
    constructor <;> nlinarith [diagPauliChar_sq n (m i) (e y)]
  · intro ρ i
    have hp (y) : (Λ.measure ρ y : ℝ) = (ρ.m (e y) (e y)).re := by
      change ⟪Λ.mats y, ρ.M⟫ = _
      rw [HermitianMat.inner_eq_re_trace]
      change (Matrix.trace (Matrix.single (e y) (e y) (1 : ℂ) * ρ.m)).re = _
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, apply_ite Complex.re]
    change (∑ y, (Λ.measure ρ y : ℝ) * diagPauliChar n (m i) (e y)) =
      (Matrix.trace (ρ.m * pauliMat (diagPauliOfNat n (m i)))).re
    simp only [hp]
    rw [Equiv.sum_comp e (fun x => (ρ.m x x).re * diagPauliChar n (m i) x)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliMat_diagPauliOfNat]
    simp [apply_ite Complex.re, Complex.mul_re]

end WUP.LowerBounds

