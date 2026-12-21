import WUP.WeakMeasurement.AnalyticRefinements
import WUP.FeedbackInfo.Core

/-!
# Structural Scope Closures Core (`WUP.FeedbackInfo.ScopeClosuresCore`)

Closes structural correspondence items `REUSE` (Proposition C.1), `STOP` (Lemma A.5 continuous
time-dependent occupation & Lemma A.2 arbitrary measurable nonincreasing stopping density), and
`PUBLIC` Part A (Lemma D.2 on general measurable integrable probability spaces and general
measurable stop spaces with discontinuous threshold-dependent Hermitian tests):

1. **`REUSE` (Prop. C.1, `sec_estimator.tex:8–29`)**:
   - `prop_reuse_pauli`: exports the `d + 2` Majorana Pauli string witnesses `P`, pairwise
     symplectic/matrix anticommutation, `tests i = pauliProjectiveTest (P i.succ)`,
     `ρ₀ = pauliEigenState (P 0) (hP_ne_I 0)`, `totalVar tests ρ₀ - minVariance tests = 1`,
     loss commutation/preservation, and squared drift `≥ 1 / (d + 1)` directly in the exported type.
   - `check_reuse_pauli_exported`: concrete check consuming only the exported type of
     `prop_reuse_pauli`.
2. **`STOP` (Lemma A.5 + Lemma A.2, `app_measurement.tex:139–147, 256–267`)**:
   - `dysonPropagator`, `dysonPropagator_hasDerivAt`, `dysonPropagator_unitary`: explicit Dyson-series
     time-ordered unitary propagator for any continuous time-dependent Hermitian `H : ℝ → HermitianMat d ℂ`.
   - `lem_occupation_time_dependent` & `lem_occupation_dyson`: direct continuous-time occupation
     bound `occNorm level m (ψ t) ≤ (a * t)^m / √(m!)` for any continuous tridiagonal `H(t)` and
     Schrödinger trajectory `ψ(t)`.
   - `check_stop_time_varying_coupling`: explicit check on non-commuting time-varying
     `H(t) = (1 + t) X + (1 - t) Z`.
   - `nonincreasing_stop_work_measurable` & `lem_conservation_any_nonincreasing_density`: Fubini–Tonelli
     proof of `eq:stop-work` and exact field conservation for ANY nonnegative `AntitoneOn`
     `IntervalIntegrable` stopping density `w` on `[0, 1]` with `∫_0^1 w = 1` (no continuity on `w`).
   - `check_stop_step_density_half`: explicit check on the discontinuous step density
     `stepHalfDensity t := if t ≤ 1/2 then 2 else 0`, including proof of discontinuity at `1/2`.
3. **`PUBLIC` Part A (Lemma D.2, `sec_information.tex:137–184`)**:
   - `lem_gain_information_rademacher_measurable`, `lem_gain_holevo_bound_measurable`,
     `lem_gain_entropy_prediction_measurable`, `lem_gain_target_update_measurable`,
     `lem_gain_target_update_public_measurable`, `lem_gain_measurable`: full Lemma D.2 lifted to
     arbitrary measurable probability spaces `(Ω, μ)` and arbitrary measurable stop spaces
     `(T_stop, ν)` with measurable integrable stop-dependent Hermitian tests (no continuity required).
   - `check_public_threshold_test_continuous_stop`: explicit check on discontinuous threshold test
     `U(t) = if t ≤ 1/2 then Z else X` at continuous stop `t ~ Unif[0, 1]`.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1 (`REUSE`): Proposition C.1 with Exported Majorana Pauli Witnesses -/

section ReusePauli

/-- **Proposition C.1 (`prop_reuse_pauli`, `prop:reuse`, `sec_estimator.tex:8–29`)**:
    Exports the `d + 2` pairwise-anticommuting Majorana Pauli strings `P : Fin (d + 2) → PauliString (d + 1)`,
    their non-identity proof, pairwise symplectic/matrix anticommutation, the projective Pauli tests
    `tests i = pauliProjectiveTest (P i.succ)`, the initial Pauli eigenstate `ρ₀ = pauliEigenState (P 0) _`,
    the unitaries `U_t`, exact variance excess `totalVar tests ρ₀ - minVariance tests = 1`, exact
    loss-operator commutation and loss preservation, and the `1 / (d + 1)` squared-drift lower bound
    directly in the exported theorem type. -/
theorem prop_reuse_pauli (T d : ℕ) (α : Fin T → ℝ) (β : Fin T → Fin T → ℝ)
    (hcausal : ∀ t s : Fin T, ¬ s < t → β t s = 0)
    (hdeg : ∀ s : Fin T, (Finset.univ.filter (fun t : Fin T => s < t ∧ β t s ≠ 0)).card ≤ d) :
    let n := d + 1
    ∃ (P : Fin (d + 2) → PauliString n)
      (hP_ne_I : ∀ k : Fin (d + 2), P k ≠ fun _ => .I)
      (tests : Fin (d + 1) → QuantumTest (QubitVec n))
      (ρ₀ : MState (QubitVec n))
      (U : Fin T → Matrix.unitaryGroup (QubitVec n) ℂ),
      let b : Fin (d + 1) → ℝ := fun i => (tests i).testMean ρ₀
      let ρ_out : Fin T → MState (QubitVec n) := fun t => ρ₀.uConj (U t)
      let m : Fin T → Fin (d + 1) → ℝ := fun t i => (tests i).testMean (ρ_out t)
      let pred : Fin T → Fin (d + 1) → ℝ :=
        fun t i => α t * b i + ∑ s : Fin T, β t s * m s i
      (∀ k l : Fin (d + 2), k ≠ l → pauliSymplectic (P k) (P l) = 1) ∧
      (∀ k l : Fin (d + 2), k ≠ l →
        pauliMat (P k) * pauliMat (P l) = -(pauliMat (P l) * pauliMat (P k))) ∧
      (∀ i : Fin (d + 1), tests i = pauliProjectiveTest (P i.succ)) ∧
      ρ₀ = pauliEigenState (P 0) (hP_ne_I 0) ∧
      totalVar tests ρ₀ - minVariance tests = 1 ∧
      (∀ t : Fin T,
        (U t : Matrix (QubitVec n) (QubitVec n) ℂ) * (lossOp tests (pred t)).mat =
          (lossOp tests (pred t)).mat * (U t : Matrix (QubitVec n) (QubitVec n) ℂ) ∧
        lossVal tests (ρ_out t) (pred t) = lossVal tests ρ₀ (pred t)) ∧
      (∀ w : Fin T → ℝ, (∀ t, 0 ≤ w t) → (∑ t : Fin T, w t = 1) →
        1 / ((d + 1 : ℕ) : ℝ) ≤
          ∑ i : Fin (d + 1), ((∑ t : Fin T, w t * m t i) - b i) ^ 2) := by
  intro n
  let P : Fin (d + 2) → PauliString n :=
    fun k => majoranaPauli n ⟨k.val, by omega⟩
  have hP_ne_I : ∀ k : Fin (d + 2), P k ≠ fun _ => .I :=
    fun k => majoranaPauli_ne_id ⟨k.val, by omega⟩
  have hP_anti : ∀ k l : Fin (d + 2), k ≠ l → pauliSymplectic (P k) (P l) = 1 := by
    intro k l hkl
    apply majoranaPauli_symplectic_of_ne
    intro h
    apply hkl
    exact Fin.ext (by simpa using congrArg Fin.val h)
  have hP_mat_anti : ∀ k l : Fin (d + 2), k ≠ l →
      pauliMat (P k) * pauliMat (P l) = -(pauliMat (P l) * pauliMat (P k)) :=
    fun k l hkl => pauliMat_anticomm_of_symplectic_one (hP_anti k l hkl)
  let tests : Fin (d + 1) → QuantumTest (QubitVec n) :=
    fun i => pauliProjectiveTest (P i.succ)
  let ρ₀ : MState (QubitVec n) := pauliEigenState (P 0) (hP_ne_I 0)
  obtain ⟨col, hcol⟩ := exists_backward_coloring T d β hdeg
  have hH_herm : ∀ i : Fin (d + 1),
      (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))).IsHermitian := by
    intro i
    have hanti := hP_mat_anti i.succ 0 (Fin.succ_ne_zero i)
    change (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      show (pauliMat (P 0))ᴴ = pauliMat (P 0) from pauliMat_hermitian _,
      show (pauliMat (P i.succ))ᴴ = pauliMat (P i.succ) from pauliMat_hermitian _,
      Complex.star_def, Complex.conj_I]
    have hcomm : pauliMat (P 0) * pauliMat (P i.succ) = -(pauliMat (P i.succ) * pauliMat (P 0)) := by
      rw [hanti, neg_neg]
    rw [hcomm, smul_neg, neg_smul, neg_neg]
  let Hgen : Fin (d + 1) → HermitianMat (QubitVec n) ℂ :=
    fun i => ⟨Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)), hH_herm i⟩
  have hH_sq : ∀ i : Fin (d + 1), (Hgen i).mat * (Hgen i).mat = 1 := by
    intro i
    have hanti := hP_mat_anti 0 i.succ (Fin.succ_ne_zero i).symm
    change (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))) *
        (Complex.I • (pauliMat (P i.succ) * pauliMat (P 0))) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    calc (-1 : ℂ) • (pauliMat (P i.succ) * pauliMat (P 0) * (pauliMat (P i.succ) * pauliMat (P 0)))
        = (-1 : ℂ) • (pauliMat (P i.succ) * (pauliMat (P 0) * pauliMat (P i.succ)) * pauliMat (P 0)) := by
          simp only [Matrix.mul_assoc]
      _ = (-1 : ℂ) • (pauliMat (P i.succ) * (-(pauliMat (P i.succ) * pauliMat (P 0))) * pauliMat (P 0)) := by
          rw [hanti]
      _ = (pauliMat (P i.succ) * pauliMat (P i.succ)) * (pauliMat (P 0) * pauliMat (P 0)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, one_smul, neg_neg,
            Matrix.mul_assoc]
      _ = 1 := by simp [pauliMat_sq_one]
  let Ucol : Fin (d + 1) → Matrix.unitaryGroup (QubitVec n) ℂ :=
    fun i => ⟨unitaryEvol (Hgen i) (Real.pi / 4), unitaryEvol_unitary (Hgen i) (Real.pi / 4)⟩
  have hUcol_eq : ∀ i : Fin (d + 1),
      (Ucol i : Matrix (QubitVec n) (QubitVec n) ℂ) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) := by
    intro i
    change unitaryEvol (Hgen i) (Real.pi / 4) = _
    rw [unitaryEvol_of_sq_one (Hgen i) (hH_sq i) (Real.pi / 4),
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hHmat : (Hgen i).mat = Complex.I • (pauliMat (P i.succ) * pauliMat (P 0)) := rfl
    rw [hHmat]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Real.sqrt 2 / 2 : ℝ) : ℂ) *
      (pauliMat (P i.succ) * pauliMat (P 0)) x y * Complex.I_mul_I
  have hUcol_conj : ∀ i : Fin (d + 1),
      ρ₀.uConj (Ucol i) = pauliEigenState (P i.succ) (hP_ne_I i.succ) := by
    intro i
    apply MState.ext_m
    change (Ucol i : Matrix _ _ ℂ) * ρ₀.m * (Ucol i : Matrix _ _ ℂ)ᴴ =
      (pauliEigenState (P i.succ) (hP_ne_I i.succ)).m
    have hU := hUcol_eq i
    have hUH : (Ucol i : Matrix _ _ ℂ)ᴴ =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) - pauliMat (P i.succ) * pauliMat (P 0)) := by
      rw [hU, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Complex.star_def, Complex.conj_ofReal,
        show (pauliMat (P 0))ᴴ = pauliMat (P 0) from pauliMat_hermitian _,
        show (pauliMat (P i.succ))ᴴ = pauliMat (P i.succ) from pauliMat_hermitian _,
        hP_mat_anti 0 i.succ (Fin.succ_ne_zero i).symm, sub_eq_add_neg]
    have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hreal : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
        have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
      rw [hreal]; norm_num
    have hP0_rot :
        (Ucol i : Matrix _ _ ℂ) * pauliMat (P 0) * (Ucol i : Matrix _ _ ℂ)ᴴ =
          pauliMat (P i.succ) := by
      rw [hUH, hU]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq2]
      have hmid :
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) *
              pauliMat (P 0) *
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) - pauliMat (P i.succ) * pauliMat (P 0)) =
            (2 : ℂ) • pauliMat (P i.succ) := by
        have h1 :
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) + pauliMat (P i.succ) * pauliMat (P 0)) *
              pauliMat (P 0) = pauliMat (P 0) + pauliMat (P i.succ) := by
          rw [add_mul, Matrix.one_mul, Matrix.mul_assoc, pauliMat_sq_one, Matrix.mul_one]
        rw [h1, mul_sub, Matrix.mul_one, add_mul]
        have h2 : pauliMat (P 0) * (pauliMat (P i.succ) * pauliMat (P 0)) = -pauliMat (P i.succ) := by
          rw [← Matrix.mul_assoc, hP_mat_anti 0 i.succ (Fin.succ_ne_zero i).symm,
            Matrix.neg_mul, Matrix.mul_assoc, pauliMat_sq_one, Matrix.mul_one]
        have h3 : pauliMat (P i.succ) * (pauliMat (P i.succ) * pauliMat (P 0)) = pauliMat (P 0) := by
          rw [← Matrix.mul_assoc, pauliMat_sq_one, Matrix.one_mul]
        rw [h2, h3, two_smul]; abel
      rw [hmid, smul_smul]; norm_num
    have h1_rot : (Ucol i).val * (1 : Matrix _ _ ℂ) * (Ucol i).valᴴ = 1 := by
      rw [Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff (A := (Ucol i).val)).mp (Ucol i).2
    simp only [ρ₀, pauliEigenState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
      HermitianMat.mat_one, pauliHerm_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, h1_rot, hP0_rot]
  have hUcol_comm : ∀ i j : Fin (d + 1), j ≠ i →
      (Ucol i : Matrix _ _ ℂ) * pauliMat (P j.succ) =
        pauliMat (P j.succ) * (Ucol i : Matrix _ _ ℂ) := by
    intro i j hji
    rw [hUcol_eq i]
    simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    congr 2
    have h1 := hP_mat_anti 0 j.succ (Fin.succ_ne_zero j).symm
    have h2 := hP_mat_anti i.succ j.succ (fun h => hji (Fin.succ_inj.mp h).symm)
    calc pauliMat (P i.succ) * pauliMat (P 0) * pauliMat (P j.succ)
        = pauliMat (P i.succ) * (pauliMat (P 0) * pauliMat (P j.succ)) := by rw [Matrix.mul_assoc]
      _ = pauliMat (P i.succ) * (-(pauliMat (P j.succ) * pauliMat (P 0))) := by rw [h1]
      _ = -((pauliMat (P i.succ) * pauliMat (P j.succ)) * pauliMat (P 0)) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -((-(pauliMat (P j.succ) * pauliMat (P i.succ))) * pauliMat (P 0)) := by rw [h2]
      _ = pauliMat (P j.succ) * (pauliMat (P i.succ) * pauliMat (P 0)) := by
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  refine ⟨P, hP_ne_I, tests, ρ₀, fun t => Ucol (col t),
    hP_anti, hP_mat_anti, fun _ => rfl, rfl, ?_, ?_, ?_⟩
  · -- Variance excess `totalVar tests ρ₀ - minVariance tests = 1`
    have hb : ∀ i : Fin (d + 1), (tests i).testMean ρ₀ = 0 := by
      intro i
      change ρ₀.exp_val (tests i).R = 0
      rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
      exact pauliEigenState_exp_val_anticomm (hP_ne_I 0) (hP_ne_I i.succ)
        (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm)
    have hvar_formula : ∀ σ : MState (QubitVec n),
        totalVar tests σ = ((d + 1 : ℕ) : ℝ) - ∑ i : Fin (d + 1), (σ.exp_val (pauliHerm (P i.succ))) ^ 2 := by
      intro σ
      unfold totalVar QuantumTest.testVar QuantumTest.testMean
      simp_rw [show ∀ i, (tests i).D = (1 : HermitianMat (QubitVec n) ℂ) from
          fun i => pauliProjectiveTest_D (P i.succ),
        show ∀ i, (tests i).R = pauliHerm (P i.succ) from
          fun i => pauliProjectiveTest_R (P i.succ),
        MState.exp_val_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hV0 : totalVar tests ρ₀ = ((d + 1 : ℕ) : ℝ) := by
      rw [hvar_formula]
      have h0 : ∀ i : Fin (d + 1), ρ₀.exp_val (pauliHerm (P i.succ)) = 0 := by
        intro i
        have := hb i
        rwa [QuantumTest.testMean, show (tests i).R = pauliHerm (P i.succ) from
          pauliProjectiveTest_R (P i.succ)] at this
      simp [h0]
    have hv_ge : (d : ℝ) ≤ minVariance tests := by
      unfold minVariance
      refine le_csInf ⟨totalVar tests ρ₀, ρ₀, rfl⟩ ?_
      rintro _ ⟨σ, rfl⟩
      rw [hvar_formula]
      have hunc := (pauli_anticomm_uncertainty (fun i : Fin (d + 1) => P i.succ)
        (fun i j hij => hP_anti i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)))).2 σ
      push_cast; linarith
    have hv_le : minVariance tests ≤ (d : ℝ) := by
      let ρ₁ : MState (QubitVec n) := pauliEigenState (P (0 : Fin (d + 1)).succ) (hP_ne_I _)
      have hle := minVariance_le_totalVar tests ρ₁
      have hV1 : totalVar tests ρ₁ = (d : ℝ) := by
        rw [hvar_formula]
        have hsum : ∑ i : Fin (d + 1), (ρ₁.exp_val (pauliHerm (P i.succ))) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (0 : Fin (d + 1))]
          · rw [pauliEigenState_exp_val_self]; norm_num
          · intro i _ hi0
            rw [pauliEigenState_exp_val_anticomm (hP_ne_I _) (hP_ne_I _)
              (hP_anti _ _ (fun h => hi0 (Fin.succ_inj.mp h).symm))]
            norm_num
          · simp
        rw [hsum]; push_cast; ring
      linarith
    have hv_eq : minVariance tests = (d : ℝ) := le_antisymm hv_le hv_ge
    rw [hV0, hv_eq]; push_cast; ring
  · -- Loss-operator commutation and loss preservation
    intro t
    have hb : ∀ i : Fin (d + 1), (tests i).testMean ρ₀ = 0 := fun i => by
      change ρ₀.exp_val (tests i).R = 0
      rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
      exact pauliEigenState_exp_val_anticomm (hP_ne_I 0) (hP_ne_I i.succ)
        (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm)
    have hm : ∀ s : Fin T, ∀ i : Fin (d + 1),
        (tests i).testMean (ρ₀.uConj (Ucol (col s))) = if col s = i then 1 else 0 := fun s i => by
      rw [hUcol_conj (col s)]
      change (pauliEigenState (P (col s).succ) _).exp_val (tests i).R = _
      rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
      by_cases hci : col s = i
      · subst hci; simp [pauliEigenState_exp_val_self]
      · simp only [hci, ↓reduceIte]
        exact pauliEigenState_exp_val_anticomm (hP_ne_I (col s).succ) (hP_ne_I i.succ)
          (hP_anti (col s).succ i.succ (fun h => hci (Fin.succ_inj.mp h)))
    have hpred_col : (α t * (tests (col t)).testMean ρ₀ +
        ∑ s : Fin T, β t s * (tests (col t)).testMean (ρ₀.uConj (Ucol (col s)))) = 0 := by
      rw [hb (col t), mul_zero, zero_add]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hst : s < t
      · by_cases hβ : β t s = 0
        · simp [hβ]
        · have hne : col s ≠ col t := hcol t s hst hβ
          rw [hm s (col t)]
          simp [hne]
      · rw [hcausal t s hst, zero_mul]
    let c : Fin (d + 1) → ℝ := fun i => α t * (tests i).testMean ρ₀ +
      ∑ s : Fin T, β t s * (tests i).testMean (ρ₀.uConj (Ucol (col s)))
    have hcomm : (Ucol (col t) : Matrix _ _ ℂ) * (lossOp tests c).mat =
        (lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ) := by
      unfold lossOp
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_add, HermitianMat.mat_sub,
        HermitianMat.mat_smul, HermitianMat.mat_one,
        show ∀ i, (tests i).D = (1 : HermitianMat (QubitVec n) ℂ) from
          fun i => pauliProjectiveTest_D (P i.succ),
        show ∀ i, (tests i).R = pauliHerm (P i.succ) from
          fun i => pauliProjectiveTest_R (P i.succ),
        pauliHerm_mat]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      congr 1; congr 1
      by_cases hi : i = col t
      · subst hi
        have hc0 : c (col t) = 0 := hpred_col
        simp [hc0]
      · rw [hUcol_comm (col t) i hi]
    refine ⟨hcomm, ?_⟩
    unfold lossVal
    change ((ρ₀.uConj (Ucol (col t))).m * (lossOp tests c).mat).trace.re =
      (ρ₀.m * (lossOp tests c).mat).trace.re
    have hrot : (ρ₀.uConj (Ucol (col t))).m * (lossOp tests c).mat =
        (Ucol (col t) : Matrix _ _ ℂ) * (ρ₀.m * (lossOp tests c).mat) *
          (Ucol (col t) : Matrix _ _ ℂ)ᴴ := by
      have hcommH : (Ucol (col t) : Matrix _ _ ℂ)ᴴ * (lossOp tests c).mat =
          (lossOp tests c).mat * (Ucol (col t) : Matrix _ _ ℂ)ᴴ := by
        have h1 := congrArg Matrix.conjTranspose hcomm
        have hlossH : (lossOp tests c).matᴴ = (lossOp tests c).mat := (lossOp tests c).H
        simp only [Matrix.conjTranspose_mul] at h1
        rw [hlossH] at h1
        exact h1.symm
      change (Ucol (col t) : Matrix _ _ ℂ) * ρ₀.m * (Ucol (col t) : Matrix _ _ ℂ)ᴴ *
          (lossOp tests c).mat = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hcommH, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      congr 1; exact Matrix.mul_assoc _ _ _
    have hUU : (Ucol (col t) : Matrix (QubitVec n) (QubitVec n) ℂ)ᴴ *
        (Ucol (col t) : Matrix (QubitVec n) (QubitVec n) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (Ucol (col t)).2
    rw [hrot, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  · -- Convex average squared drift `≥ 1 / (d + 1)`
    intro w hw hsum
    have hb : ∀ i : Fin (d + 1), (tests i).testMean ρ₀ = 0 := fun i => by
      change ρ₀.exp_val (tests i).R = 0
      rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
      exact pauliEigenState_exp_val_anticomm (hP_ne_I 0) (hP_ne_I i.succ)
        (hP_anti 0 i.succ (Fin.succ_ne_zero i).symm)
    have hm : ∀ s : Fin T, ∀ i : Fin (d + 1),
        (tests i).testMean (ρ₀.uConj (Ucol (col s))) = if col s = i then 1 else 0 := fun s i => by
      rw [hUcol_conj (col s)]
      change (pauliEigenState (P (col s).succ) _).exp_val (tests i).R = _
      rw [show (tests i).R = pauliHerm (P i.succ) from pauliProjectiveTest_R (P i.succ)]
      by_cases hci : col s = i
      · subst hci; simp [pauliEigenState_exp_val_self]
      · simp only [hci, ↓reduceIte]
        exact pauliEigenState_exp_val_anticomm (hP_ne_I (col s).succ) (hP_ne_I i.succ)
          (hP_anti (col s).succ i.succ (fun h => hci (Fin.succ_inj.mp h)))
    let a : Fin (d + 1) → ℝ := fun i => ∑ t : Fin T, w t * (tests i).testMean (ρ₀.uConj (Ucol (col t)))
    have ha_sum : ∑ i : Fin (d + 1), a i = 1 := by
      dsimp only [a]
      simp_rw [hm]
      rw [Finset.sum_comm]
      have hinner : ∀ t : Fin T,
          ∑ i : Fin (d + 1), w t * (if col t = i then (1 : ℝ) else 0) = w t := fun t => by
        rw [Finset.sum_eq_single (col t)]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · simp
      simp_rw [hinner]; exact hsum
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1))) (fun _ => (1 : ℝ)) a
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ha_sum] at hcs
    have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hrew : ∑ i : Fin (d + 1), ((∑ t : Fin T, w t * (tests i).testMean (ρ₀.uConj (Ucol (col t)))) - (tests i).testMean ρ₀) ^ 2 =
        ∑ i : Fin (d + 1), (a i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hb i, sub_zero]
    rw [hrew, div_le_iff₀ hpos]; linarith

/-- Concrete check consuming ONLY the exported type of `prop_reuse_pauli` for `T = 2, d = 1`
    with causal feedback `β 1 0 = 1` and uniform weights `w = (1/2, 1/2)`. -/
theorem check_reuse_pauli_exported :
    let α : Fin 2 → ℝ := fun _ => 0
    let β : Fin 2 → Fin 2 → ℝ := fun t s => if s < t then 1 else 0
    ∃ (P : Fin 3 → PauliString 2)
      (hP_ne_I : ∀ k : Fin 3, P k ≠ fun _ => .I)
      (tests : Fin 2 → QuantumTest (QubitVec 2))
      (ρ₀ : MState (QubitVec 2))
      (U : Fin 2 → Matrix.unitaryGroup (QubitVec 2) ℂ),
      let b : Fin 2 → ℝ := fun i => (tests i).testMean ρ₀
      let m : Fin 2 → Fin 2 → ℝ := fun t i => (tests i).testMean (ρ₀.uConj (U t))
      let pred : Fin 2 → Fin 2 → ℝ := fun t i => α t * b i + ∑ s : Fin 2, β t s * m s i
      pauliMat (P 0) * pauliMat (P 1) = -(pauliMat (P 1) * pauliMat (P 0)) ∧
      pauliMat (P 1) * pauliMat (P 2) = -(pauliMat (P 2) * pauliMat (P 1)) ∧
      (∀ i : Fin 2, tests i = pauliProjectiveTest (P i.succ)) ∧
      ρ₀ = pauliEigenState (P 0) (hP_ne_I 0) ∧
      totalVar tests ρ₀ - minVariance tests = 1 ∧
      (∀ t : Fin 2, lossVal tests (ρ₀.uConj (U t)) (pred t) = lossVal tests ρ₀ (pred t)) ∧
      (1 / 2 : ℝ) ≤ ∑ i : Fin 2,
        ((∑ t : Fin 2, (1 / 2 : ℝ) * m t i) - b i) ^ 2 := by
  intro α β
  have hcausal : ∀ t s : Fin 2, ¬ s < t → β t s = 0 := fun t s h => by simp [β, h]
  have hdeg : ∀ s : Fin 2, (Finset.univ.filter (fun t : Fin 2 => s < t ∧ β t s ≠ 0)).card ≤ 1 := by
    intro s
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    fin_cases s <;> fin_cases a <;> fin_cases b <;> simp at ha hb ⊢
  obtain ⟨P, hP_ne_I, tests, ρ₀, U, _, hmat, htests, hρ₀, hvar, hloss, hdrift⟩ :=
    prop_reuse_pauli 2 1 α β hcausal hdeg
  refine ⟨P, hP_ne_I, tests, ρ₀, U,
    hmat 0 1 (by decide), hmat 1 2 (by decide), htests, hρ₀, hvar,
    fun t => (hloss t).2, ?_⟩
  have hsum : ∑ _t : Fin 2, (1 / 2 : ℝ) = 1 := by simp
  have hd := hdrift (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) hsum
  have h12 : (1 : ℝ) / ((1 + 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  rwa [h12] at hd

end ReusePauli

/-! ## Section 2 (`STOP`): Continuous Time-Dependent Occupation & Arbitrary Measurable Nonincreasing Stopping -/

section StopClosures

open scoped Matrix.Norms.L2Operator

/-! ### Section 2A: Continuous Time-Dependent Dyson Propagator & Lemma A.5 -/

/-- Operator-valued `k`-th iterated Dyson term in `EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d`. -/
def dysonOpTerm {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) : ℕ → ℝ → (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d)
  | 0, _ => 1
  | k + 1, t =>
      ∫ s in (0 : ℝ)..t,
        ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOpTerm H k s

/-- Continuous-time Dyson-series propagator in `EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d`. -/
def dysonOp {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (t : ℝ) : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d :=
  ∑' k : ℕ, dysonOpTerm H k t

/-- Matrix-valued continuous-time Dyson-series propagator `U(t) = (toEuclideanCLM)⁻¹ (dysonOp H t)`. -/
def dysonPropagator {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (t : ℝ) : Matrix d d ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (dysonOp H t)

private lemma toEuclideanCLM_norm_eq {d : Type} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = ‖A‖ :=
  rfl

private lemma toEuclideanCLM_continuous_comp {d : Type} [Fintype d] [DecidableEq d]
    {f : ℝ → Matrix d d ℂ} (hf : Continuous f) :
    Continuous (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ) (f s)) := by
  let toCLM : Matrix d d ℂ →L[ℂ] (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => Matrix.toEuclideanCLM (𝕜 := ℂ) A
        map_add' := fun A B => map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B
        map_smul' := fun c A => map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) c A }
  exact toCLM.continuous.comp hf

lemma dysonOpTerm_zero_arg {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (k : ℕ) :
    dysonOpTerm H k 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => rfl
  | succ k => simp [dysonOpTerm]

lemma dysonOpTerm_continuous {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) :
    ∀ k : ℕ, Continuous (dysonOpTerm H k)
  | 0 => continuous_const
  | k + 1 => by
      have hint : Continuous (fun s =>
          ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOpTerm H k s) :=
        ((toEuclideanCLM_continuous_comp hH).const_smul (-Complex.I)).mul (dysonOpTerm_continuous H hH k)
      exact intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable a b) 0

private lemma dysonOpTerm_norm_le {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat))
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hbound : ∀ s ∈ Icc (-R) R, ‖(H s).mat‖ ≤ M) :
    ∀ (k : ℕ) {t : ℝ}, t ∈ Icc (-R) R →
      ‖dysonOpTerm H k t‖ ≤ (M * |t|) ^ k / (Nat.factorial k : ℝ)
  | 0, t, _ => by
      simp only [dysonOpTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ContinuousLinearMap.norm_id_le
  | k + 1, t, ht => by
      have hsub : ∀ s ∈ uIcc (0 : ℝ) t, s ∈ Icc (-R) R := by
        intro s hs
        rw [mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [ht.1, hR], by linarith [ht.2]⟩
        · exact ⟨by linarith [ht.1], by linarith [ht.2, hR]⟩
      have hnorm_pt : ∀ s ∈ uIcc (0 : ℝ) t,
          ‖((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOpTerm H k s‖ ≤
            M * ((M * |s|) ^ k / (Nat.factorial k : ℝ)) := by
        intro s hs
        have hs' : s ∈ Icc (-R) R := hsub s hs
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        calc ‖((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOpTerm H k s‖
            ≤ ‖(-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat‖ * ‖dysonOpTerm H k s‖ :=
              norm_mul_le _ _
          _ = ‖(H s).mat‖ * ‖dysonOpTerm H k s‖ := by
              rw [norm_smul, hI, one_mul, toEuclideanCLM_norm_eq]
          _ ≤ M * ((M * |s|) ^ k / (Nat.factorial k : ℝ)) :=
              mul_le_mul (hbound s hs') (dysonOpTerm_norm_le H hH hR hM hbound k hs')
                (norm_nonneg _) hM
      have hcont_rhs : Continuous (fun s : ℝ => M * ((M * |s|) ^ k / (Nat.factorial k : ℝ))) :=
        continuous_const.mul (((continuous_const.mul continuous_abs).pow k).div_const _)
      have hnn_int : ∀ {u : ℝ}, 0 ≤ u →
          ∫ s in (0 : ℝ)..u, M * ((M * s) ^ k / (Nat.factorial k : ℝ)) =
            (M * u) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        intro u _
        have hd : ∀ s : ℝ,
            HasDerivAt (fun r : ℝ => (M * r) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
              (M * ((M * s) ^ k / (Nat.factorial k : ℝ))) s := fun s => by
          have h1 : HasDerivAt (fun r : ℝ => M * r) M s := by
            simpa using (hasDerivAt_id s).const_mul M
          have h2 := (h1.pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)
          refine h2.congr_deriv ?_
          have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
          field_simp [hfac_ne, hk1_ne]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
          ((continuous_const.mul (((continuous_const.mul continuous_id).pow k).div_const _)).intervalIntegrable 0 u)
        simpa [Nat.succ_ne_zero] using hftc
      rcases le_total 0 t with ht0 | ht0
      · have hle := intervalIntegral.norm_integral_le_of_norm_le ht0
          (Filter.Eventually.of_forall fun s hs => hnorm_pt s (Ioc_subset_Icc_self hs |> fun h => by
            rwa [uIcc_of_le ht0]))
          (hcont_rhs.intervalIntegrable (μ := volume) 0 t)
        have hcongr : ∫ s in (0 : ℝ)..t, M * ((M * |s|) ^ k / (Nat.factorial k : ℝ)) =
            ∫ s in (0 : ℝ)..t, M * ((M * s) ^ k / (Nat.factorial k : ℝ)) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1]
        rw [hcongr, hnn_int ht0] at hle
        rwa [abs_of_nonneg ht0]
      · change ‖∫ s in (0 : ℝ)..t,
            ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOpTerm H k s‖ ≤ _
        rw [intervalIntegral.integral_symm, norm_neg]
        have hle := intervalIntegral.norm_integral_le_of_norm_le ht0
          (Filter.Eventually.of_forall fun s hs => hnorm_pt s (Ioc_subset_Icc_self hs |> fun h => by
            rwa [uIcc_of_ge ht0]))
          (hcont_rhs.intervalIntegrable (μ := volume) t 0)
        have hcongr : ∫ s in t..0, M * ((M * |s|) ^ k / (Nat.factorial k : ℝ)) =
            ∫ s in t..0, M * ((M * (-s)) ^ k / (Nat.factorial k : ℝ)) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [uIcc_of_le ht0] at hs; rw [abs_of_nonpos hs.2]
        rw [hcongr] at hle
        have hneg := intervalIntegral.integral_comp_neg (a := t) (b := (0 : ℝ))
          (f := fun s : ℝ => M * ((M * s) ^ k / (Nat.factorial k : ℝ)))
        simp only [neg_zero] at hneg
        rw [hneg, hnn_int (neg_nonneg.mpr ht0)] at hle
        rwa [abs_of_nonpos ht0]

lemma dysonOp_zero {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) :
    dysonOp H 0 = 1 := by
  unfold dysonOp
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk; rw [dysonOpTerm_zero_arg]; simp [hk]

lemma dysonPropagator_zero {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) :
    dysonPropagator H 0 = 1 := by
  unfold dysonPropagator
  rw [dysonOp_zero, map_one]

private lemma dyson_exists_bound {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-R) R, ‖(H s).mat‖ ≤ M := by
  have hnorm_cont : Continuous (fun s => ‖(H s).mat‖) :=
    (toEuclideanCLM_continuous_comp hH).norm
  rcases isCompact_Icc.bddAbove_image (hnorm_cont.continuousOn (s := Icc (-R) R)) with ⟨B, hB⟩
  refine ⟨max B 0, le_max_right _ _, fun s hs => (hB ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩

private lemma dysonOp_tendstoUniformlyOn {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat))
    {R : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N t => ∑ k ∈ Finset.range N, dysonOpTerm H k t)
      (dysonOp H) Filter.atTop (Icc (-R) R) := by
  obtain ⟨M, hM, hbound⟩ := dyson_exists_bound H hH R
  let u : ℕ → ℝ := fun k => (M * R) ^ k / (Nat.factorial k : ℝ)
  have hu_sum : Summable u := Real.summable_pow_div_factorial (M * R)
  have hle : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (-R) R → ‖dysonOpTerm H k t‖ ≤ u k := by
    intro k t ht
    have habs : |t| ≤ R := abs_le.mpr ht
    exact (dysonOpTerm_norm_le H hH hR hM hbound k ht).trans
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg t)) (mul_le_mul_of_nonneg_left habs hM) k)
        (Nat.cast_nonneg _))
  have hfin := tendstoUniformlyOn_tsum hu_sum hle
  rw [Metric.tendstoUniformlyOn_iff] at hfin ⊢
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (hfin ε hε)
  refine Filter.eventually_atTop.mpr ⟨s₀.sup id + 1, fun N hN t ht => ?_⟩
  have hsub : s₀ ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    have hkle : k ≤ s₀.sup id := Finset.le_sup (f := id) hk
    omega
  exact hs₀ (Finset.range N) hsub t ht

lemma dysonOp_continuous {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) :
    Continuous (dysonOp H) := by
  rw [continuous_iff_continuousAt]
  intro t
  let R : ℝ := |t| + 1
  have hR : 0 ≤ R := by positivity
  have ht_mem : Icc (-R) R ∈ nhds t := by
    refine Filter.mem_of_superset (Ioo_mem_nhds (a := -R) (b := R) ?_ ?_) Ioo_subset_Icc_self
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  have hcont_on : ContinuousOn (dysonOp H) (Icc (-R) R) :=
    (dysonOp_tendstoUniformlyOn H hH hR).continuousOn
      ((Filter.Eventually.of_forall fun N =>
        (continuous_finsetSum (Finset.range N) fun k _ => dysonOpTerm_continuous H hH k).continuousOn).frequently)
  exact hcont_on.continuousAt ht_mem

lemma dysonOp_volterra {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) (t : ℝ) :
    dysonOp H t =
      1 + ∫ s in (0 : ℝ)..t,
        ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOp H s := by
  let R : ℝ := |t| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨M, hM, hbound⟩ := dyson_exists_bound H hH R
  let K : ℝ → (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) :=
    fun s => (-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat
  have hK_cont : Continuous K := (toEuclideanCLM_continuous_comp hH).const_smul (-Complex.I)
  let S : ℕ → ℝ → (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) :=
    fun N s => ∑ k ∈ Finset.range N, dysonOpTerm H k s
  have hS_rec : ∀ N : ℕ, S (N + 1) t = 1 + ∫ s in (0 : ℝ)..t, K s * S N s := by
    intro N
    induction N with
    | zero =>
        simp [S, dysonOpTerm]
    | succ N ih =>
        have hstep : S (N + 2) t = S (N + 1) t + dysonOpTerm H (N + 1) t := by
          dsimp only [S]; rw [Finset.sum_range_succ]
        have hSN_cont : Continuous (S N) :=
          continuous_finsetSum (Finset.range N) fun k _ => dysonOpTerm_continuous H hH k
        have hint1 : IntervalIntegrable (fun s => K s * S N s) volume 0 t :=
          (hK_cont.mul hSN_cont).intervalIntegrable 0 t
        have hint2 : IntervalIntegrable (fun s => K s * dysonOpTerm H N s) volume 0 t :=
          (hK_cont.mul (dysonOpTerm_continuous H hH N)).intervalIntegrable 0 t
        rw [hstep, ih, add_assoc]
        congr 1
        change (∫ s in (0 : ℝ)..t, K s * S N s) + (∫ s in (0 : ℝ)..t, K s * dysonOpTerm H N s) =
          ∫ s in (0 : ℝ)..t, K s * S (N + 1) s
        rw [← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [S]
        rw [Finset.sum_range_succ, mul_add]
  have hunif := dysonOp_tendstoUniformlyOn H hH hR
  have ht_mem : t ∈ Icc (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hLHS : Filter.Tendsto (fun N => S (N + 1) t) Filter.atTop (nhds (dysonOp H t)) :=
    (hunif.tendsto_at ht_mem).comp (Filter.tendsto_add_atTop_nat 1)
  have hcont_U := dysonOp_continuous H hH
  have hRHS : Filter.Tendsto
      (fun N => 1 + ∫ s in (0 : ℝ)..t, K s * S N s)
      Filter.atTop
      (nhds (1 + ∫ s in (0 : ℝ)..t, K s * dysonOp H s)) := by
    refine Filter.Tendsto.const_add 1 ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := (M + 1) * (|t| + 1)
    have hC_pos : 0 < C := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif (ε / (2 * C)) (by positivity))
    refine ⟨N₀, fun N hN => ?_⟩
    rw [dist_eq_norm]
    have hint_diff :
        (∫ s in (0 : ℝ)..t, K s * S N s) - (∫ s in (0 : ℝ)..t, K s * dysonOp H s) =
        ∫ s in (0 : ℝ)..t, K s * (S N s - dysonOp H s) := by
      have hint1 : IntervalIntegrable (fun s => K s * S N s) volume 0 t :=
        (hK_cont.mul (continuous_finsetSum _ fun k _ => dysonOpTerm_continuous H hH k)).intervalIntegrable 0 t
      have hint2 : IntervalIntegrable (fun s => K s * dysonOp H s) volume 0 t :=
        (hK_cont.mul hcont_U).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun s _ => (mul_sub _ _ _).symm
    rw [hint_diff]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := M * (ε / (2 * C)))
      (f := fun s => K s * (S N s - dysonOp H s))
      (fun s hs => by
        have hs_mem : s ∈ Icc (-R) R := by
          have hs' := uIoc_subset_uIcc hs
          rw [mem_uIcc] at hs'
          rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [ht_mem.1, hR], by linarith [ht_mem.2]⟩
          · exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2, hR]⟩
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        have hdist : ‖S N s - dysonOp H s‖ < ε / (2 * C) := by
          simpa [dist_eq_norm, norm_sub_rev] using hN₀ N hN s hs_mem
        calc ‖K s * (S N s - dysonOp H s)‖
            ≤ ‖K s‖ * ‖S N s - dysonOp H s‖ := norm_mul_le _ _
          _ = ‖(H s).mat‖ * ‖S N s - dysonOp H s‖ := by
              dsimp only [K]; rw [norm_smul, hI, one_mul, toEuclideanCLM_norm_eq]
          _ ≤ M * (ε / (2 * C)) := mul_le_mul (hbound s hs_mem) hdist.le (norm_nonneg _) hM)
    simp only [sub_zero] at hle
    have hlt : M * (ε / (2 * C)) * |t| < ε := by
      have hMC : M * |t| ≤ C := by dsimp only [C]; nlinarith [abs_nonneg t]
      have h1 : M * (ε / (2 * C)) * |t| = (M * |t|) / C * (ε / 2) := by field_simp [hC_pos.ne']
      rw [h1]
      have h2 : (M * |t|) / C ≤ 1 := (div_le_one hC_pos).mpr hMC
      nlinarith
    exact lt_of_le_of_lt hle hlt
  have hRHS' : Filter.Tendsto (fun N => S (N + 1) t) Filter.atTop
      (nhds (1 + ∫ s in (0 : ℝ)..t, K s * dysonOp H s)) := by
    simpa only [hS_rec] using hRHS
  exact tendsto_nhds_unique hLHS hRHS'

lemma dysonOp_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) (t : ℝ) :
    HasDerivAt (dysonOp H)
      (((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H t).mat) * dysonOp H t) t := by
  have hcont : Continuous (fun s =>
      ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOp H s) :=
    ((toEuclideanCLM_continuous_comp hH).const_smul (-Complex.I)).mul (dysonOp_continuous H hH)
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt).const_add (1 : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d)
  have heq : (fun r => (1 : EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) +
      ∫ s in (0 : ℝ)..r, ((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOp H s) =
      dysonOp H := funext fun r => (dysonOp_volterra H hH r).symm
  rwa [heq] at hd

lemma dysonPropagator_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) (t : ℝ) :
    HasDerivAt (dysonPropagator H) (((-Complex.I) • (H t).mat) * dysonPropagator H t) t := by
  let _ : NormedSpace ℝ (Matrix d d ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  let backCLM : (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) →L[ℝ] Matrix d d ℂ :=
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun L => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm L
         map_add' := fun L₁ L₂ => map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm L₁ L₂
         map_smul' := fun c L => map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm c L } :
        (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) →ₗ[ℂ] Matrix d d ℂ)).restrictScalars ℝ
  have hd : HasDerivAt (dysonPropagator H)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H t).mat) * dysonOp H t)) t :=
    backCLM.hasFDerivAt.comp_hasDerivAt t (dysonOp_hasDerivAt H hH t)
  refine hd.congr_deriv ?_
  have hinj := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := d)).injective
  apply hinj
  change Matrix.toEuclideanCLM (𝕜 := ℂ)
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      (((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H t).mat) * dysonOp H t)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (((-Complex.I) • (H t).mat) * dysonPropagator H t)
  rw [StarAlgEquiv.apply_symm_apply, map_mul, map_smul, dysonPropagator, StarAlgEquiv.apply_symm_apply]

lemma dysonPropagator_unitary {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ) (hH : Continuous (fun s => (H s).mat)) (t : ℝ) :
    dysonPropagator H t ∈ Matrix.unitaryGroup d ℂ := by
  let _ : NormedSpace ℝ (Matrix d d ℂ) := NormedSpace.restrictScalars ℝ ℂ _
  rw [Matrix.mem_unitaryGroup_iff']
  let g : ℝ → Matrix d d ℂ := fun s => (dysonPropagator H s)ᴴ * dysonPropagator H s
  let hconjCLM : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => Aᴴ
        map_add' := fun A B => Matrix.conjTranspose_add A B
        map_smul' := fun r A => by
          change (r • A)ᴴ = r • Aᴴ
          ext x y; simp [Complex.real_smul, Complex.conj_ofReal] }
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s => by
    have hU := dysonPropagator_hasDerivAt H hH s
    have hUH : HasDerivAt (fun r => (dysonPropagator H r)ᴴ)
        ((((-Complex.I) • (H s).mat) * dysonPropagator H s)ᴴ) s :=
      hconjCLM.hasFDerivAt.comp_hasDerivAt s hU
    have hprod := hUH.mul hU
    refine hprod.congr_deriv ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Complex.star_def,
      map_neg, Complex.conj_I, neg_neg, (H s).H, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    simp only [neg_smul, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
    (fun s => (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g, dysonPropagator_zero]
  exact hconst.trans hg0

private lemma euclidean_norm_sq_hasDerivAt {d : Type} [Fintype d] [DecidableEq d]
    {φ : ℝ → EuclideanSpace ℂ d} {v : EuclideanSpace ℂ d} {s : ℝ}
    (hφ : HasDerivAt φ v s) :
    HasDerivAt (fun r => ‖φ r‖ ^ 2) (2 * (star (φ s).ofLp ⬝ᵥ v.ofLp).re) s := by
  have hnorm_eq : (fun r => ‖φ r‖ ^ 2) =
      fun r => ∑ x : d, (((φ r).ofLp x).re ^ 2 + ((φ r).ofLp x).im ^ 2) := by
    funext r
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply, sq, sq]
  rw [hnorm_eq]
  have hcoord : ∀ x : d, HasDerivAt (fun r => (φ r).ofLp x) (v.ofLp x) s := fun x => by
    let ev : EuclideanSpace ℂ d →L[ℝ] ℂ :=
      ({ toFun := fun u => u.ofLp x
         map_add' := fun _ _ => rfl
         map_smul' := fun r u => by simp [Complex.real_smul] } :
        EuclideanSpace ℂ d →ₗ[ℝ] ℂ).toContinuousLinearMap
    exact ev.hasFDerivAt.comp_hasDerivAt s hφ
  have hterm : ∀ x : d,
      HasDerivAt (fun r => ((φ r).ofLp x).re ^ 2 + ((φ r).ofLp x).im ^ 2)
        (2 * (star ((φ s).ofLp x) * v.ofLp x).re) s := fun x => by
    have hre : HasDerivAt (fun r => ((φ r).ofLp x).re) ((v.ofLp x).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hcoord x)
    have him : HasDerivAt (fun r => ((φ r).ofLp x).im) ((v.ofLp x).im) s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hcoord x)
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    simp [Complex.mul_re]
    ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => hterm x
  refine hsum.congr_deriv ?_
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]

private lemma herm_quad_neg_I_re_zero {d : Type} [Fintype d] [DecidableEq d]
    (A : Matrix d d ℂ) (hA : Aᴴ = A) (u : d → ℂ) :
    (star u ⬝ᵥ (((-Complex.I) • A) *ᵥ u)).re = 0 := by
  have hq : star (star u ⬝ᵥ (A *ᵥ u)) = star u ⬝ᵥ (A *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, Finset.mul_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hxy : star (A y x) = A x y := by
      have h := congrFun₂ hA x y
      simpa [Matrix.conjTranspose_apply] using h
    rw [star_star, hxy]; ring
  have him : (star u ⬝ᵥ (A *ᵥ u)).im = 0 := by
    have := congrArg Complex.im hq
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hsmul : star u ⬝ᵥ (((-Complex.I) • A) *ᵥ u) = (-Complex.I) * (star u ⬝ᵥ (A *ᵥ u)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsmul]
  simp [him]

private lemma projGe_mul_trid_compl {d : Type} [Fintype d] [DecidableEq d]
    (level : d → ℕ) (A : Matrix d d ℂ)
    (htrid : ∀ x y : d, level x + 1 < level y ∨ level y + 1 < level x → A x y = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    projGe level m * A * (1 - projGe level m) =
      projEq level m * A * projEq level (m - 1) := by
  ext x y
  simp only [projGe, projEq, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.diagonal_apply]
  have hL : ∑ k : d, (∑ j : d, (if x = j then if m ≤ level x then (1 : ℂ) else 0 else 0) * A j k) *
        ((if k = y then (1 : ℂ) else 0) - if k = y then if m ≤ level k then (1 : ℂ) else 0 else 0) =
      (if m ≤ level x then (1 : ℂ) else 0) * A x y * (if m ≤ level y then 0 else 1) := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · by_cases hmy : m ≤ level y <;> simp [hmy]
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro k _ hk; simp [hk]
    · simp
  have hR : ∑ k : d, (∑ j : d, (if x = j then if level x = m then (1 : ℂ) else 0 else 0) * A j k) *
        (if k = y then if level k = m - 1 then (1 : ℂ) else 0 else 0) =
      (if level x = m then (1 : ℂ) else 0) * A x y * (if level y = m - 1 then 1 else 0) := by
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [hL, hR]
  by_cases hmx : m ≤ level x
  · by_cases hmy : m ≤ level y
    · have hny : level y ≠ m - 1 := by omega
      simp [hmx, hmy, hny]
    · by_cases hx : level x = m
      · by_cases hy : level y = m - 1
        · have hnot : ¬ m ≤ m - 1 := by omega
          simp [hx, hy, hnot]
        · have hgap : level y + 1 < level x := by omega
          simp [htrid x y (Or.inr hgap)]
      · have hgap : level y + 1 < level x := by omega
        simp [htrid x y (Or.inr hgap)]
  · have hnx : level x ≠ m := by omega
    simp [hmx, hnx]

/-- **Lemma A.5 (`lem_occupation_time_dependent`, `lem:occupation`, `app_measurement.tex:256–267`)**:
    For ANY continuous time-dependent tridiagonal Hermitian Hamiltonian `H : ℝ → HermitianMat d ℂ`
    with `(m - 1) → m` transition block norm `≤ a √m` on `[0, t]`, and ANY Schrödinger solution
    `ψ : ℝ → EuclideanSpace ℂ d` (`ψ'(s) = -i H(s) ψ(s)`, `‖ψ 0‖ ≤ 1`, supported at level `0`),
    the level-`≥ m` occupation amplitude satisfies `occNorm level m (ψ t) ≤ (a * t)^m / √(m!)`. -/
theorem lem_occupation_time_dependent {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ)
    (_hH_cont : Continuous (fun s => (H s).mat))
    (level : d → ℕ)
    (ψ : ℝ → EuclideanSpace ℂ d)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hψ_ode : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H s).mat) (ψ s)) s)
    (hψ_norm : ‖ψ 0‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → (ψ 0).ofLp x = 0)
    (htrid : ∀ s ∈ Icc (0 : ℝ) t, ∀ x y : d,
      level x + 1 < level y ∨ level y + 1 < level x → (H s).mat x y = 0)
    (hblk : ∀ s ∈ Icc (0 : ℝ) t, ∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * (H s).mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (m : ℕ) :
    occNorm level m (ψ t) ≤ (a * t) ^ m / Real.sqrt (Nat.factorial m) := by
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    fun s hs => (hψ_ode s hs).continuousAt.continuousWithinAt
  have hnorm_const : ∀ s ∈ Icc (0 : ℝ) t, ‖ψ s‖ ≤ 1 := by
    intro s hs
    have hsq_cont : ContinuousOn (fun r => ‖ψ r‖ ^ 2) (Icc 0 t) :=
      (hψ_cont.norm).pow 2
    have hsq_deriv : ∀ r ∈ Icc (0 : ℝ) t, HasDerivAt (fun u => ‖ψ u‖ ^ 2) 0 r := fun r hr => by
      have hd := euclidean_norm_sq_hasDerivAt (hψ_ode r hr)
      refine hd.congr_deriv ?_
      rw [Matrix.ofLp_toEuclideanCLM, herm_quad_neg_I_re_zero (H r).mat (H r).H, mul_zero]
    have hanti : AntitoneOn (fun r => ‖ψ r‖ ^ 2) (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hsq_cont
        (fun r hr => (hsq_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by rw [(hsq_deriv r (interior_subset hr)).deriv])
    have hle : ‖ψ s‖ ^ 2 ≤ ‖ψ 0‖ ^ 2 := hanti ⟨le_rfl, ht⟩ hs hs.1
    have h1 : ‖ψ 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ψ 0)]
    nlinarith [norm_nonneg (ψ s)]
  have hstep : ∀ (n : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) t →
      occNorm level (n + 1) (ψ s) ≤
        a * Real.sqrt (n + 1 : ℕ) * ∫ u in (0 : ℝ)..s, occNorm level n (ψ u) := by
    intro n s hs
    let Pm : Matrix d d ℂ := projGe level (n + 1)
    let PmCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm).restrictScalars ℝ
    let φ : ℝ → EuclideanSpace ℂ d := fun r => PmCLM (ψ r)
    have hφ_norm : ∀ r, ‖φ r‖ = occNorm level (n + 1) (ψ r) := fun _ => rfl
    have hφ_zero : φ 0 = 0 := by
      ext x
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm (ψ 0)).ofLp x = 0
      rw [Matrix.ofLp_toEuclideanCLM]
      simp only [Pm, projGe, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      change ∑ y : d, (if x = y then if n + 1 ≤ level x then (1 : ℂ) else 0 else 0) * (ψ 0).ofLp y = 0
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy
        by_cases hl : n + 1 ≤ level x
        · rw [hψ_zero x (by omega), mul_zero]
        · simp [hl]
      · simp [hxy]
    have hφ_deriv : ∀ r ∈ Icc (0 : ℝ) t,
        HasDerivAt φ (PmCLM (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H r).mat) (ψ r))) r :=
      fun r hr => PmCLM.hasFDerivAt.comp_hasDerivAt r (hψ_ode r hr)
    have hφ_sq_le : ∀ r ∈ Icc (0 : ℝ) t,
        ∃ dval : ℝ, HasDerivAt (fun u => ‖φ u‖ ^ 2) dval r ∧
          dval ≤ 2 * ‖φ r‖ * (a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r)) := by
      intro r hr
      refine ⟨_, euclidean_norm_sq_hasDerivAt (hφ_deriv r hr), ?_⟩
      let v : d → ℂ := (PmCLM (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H r).mat) (ψ r))).ofLp
      have hv_raw : v = (Pm * ((-Complex.I) • (H r).mat)) *ᵥ (ψ r).ofLp := by
        dsimp only [v, PmCLM]
        change (Matrix.toEuclideanCLM (𝕜 := ℂ) Pm
          (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H r).mat) (ψ r))).ofLp = _
        rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
      have hv_eq : v = ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (φ r).ofLp +
          ((-Complex.I) • (projEq level (n + 1) * (H r).mat * projEq level n)) *ᵥ
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)).ofLp := by
        have hPm_idemp : Pm * Pm = Pm := by
          ext x y
          simp only [Pm, projGe, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst hxy; by_cases h : n + 1 ≤ level x <;> simp [h]
            · simp [hxy]
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        have hEq_Ge : projEq level n * projGe level n = projEq level n := by
          ext x y
          simp only [projEq, projGe, Matrix.mul_apply, Matrix.diagonal_apply]
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y
            · subst hxy
              by_cases h : level x = n
              · simp [h]
              · simp [h]
            · simp [hxy]
          · intro k _ hk; simp [Ne.symm hk]
          · simp
        have hsplit : Pm * (H r).mat =
            Pm * (H r).mat * Pm + Pm * (H r).mat * (1 - Pm) := by
          rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
        have htrid_r := projGe_mul_trid_compl level (H r).mat (htrid r hr) (Nat.succ_pos n)
        conv_lhs => rw [hv_raw, Matrix.mul_smul, hsplit, smul_add, Matrix.add_mulVec]
        congr 1
        · change ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (ψ r).ofLp =
            ((-Complex.I) • (Pm * (H r).mat * Pm)) *ᵥ (Pm *ᵥ (ψ r).ofLp)
          rw [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Matrix.mul_assoc, hPm_idemp]
        · change ((-Complex.I) • (Pm * (H r).mat * (1 - Pm))) *ᵥ (ψ r).ofLp =
            ((-Complex.I) • (projEq level (n + 1) * (H r).mat * projEq level n)) *ᵥ
              (projGe level n *ᵥ (ψ r).ofLp)
          rw [Matrix.mulVec_mulVec, Matrix.smul_mul]
          have hR_eq : projEq level (n + 1) * (H r).mat * projEq level n * projGe level n =
              projEq level (n + 1) * (H r).mat * projEq level n := by
            rw [Matrix.mul_assoc (projEq level (n + 1) * (H r).mat), hEq_Ge]
          rw [hR_eq]
          exact congrArg (fun M => ((-Complex.I) • M) *ᵥ (ψ r).ofLp) (by simpa [Pm] using htrid_r)
      have hPmH : (Pm * (H r).mat * Pm)ᴴ = Pm * (H r).mat * Pm := by
        have hPmH' : Pmᴴ = Pm := by
          ext x y; simp only [Pm, projGe, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy; by_cases h : n + 1 ≤ level x <;> simp [h]
          · simp [hxy, Ne.symm hxy]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPmH', (H r).H, Matrix.mul_assoc]
      change 2 * (star (φ r).ofLp ⬝ᵥ v).re ≤ _
      rw [hv_eq, dotProduct_add, Complex.add_re, herm_quad_neg_I_re_zero _ hPmH, zero_add]
      let B : Matrix d d ℂ := projEq level (n + 1) * (H r).mat * projEq level n
      let w : EuclideanSpace ℂ d :=
        Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • B)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r))
      have hw_ofLp : w.ofLp =
          ((-Complex.I) • B) *ᵥ (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)).ofLp :=
        Matrix.ofLp_toEuclideanCLM _ _
      have hre_le : (star (φ r).ofLp ⬝ᵥ w.ofLp).re ≤ ‖φ r‖ * ‖w‖ := by
        have hin : star (φ r).ofLp ⬝ᵥ w.ofLp = inner ℂ (φ r) w := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hin]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hw_le : ‖w‖ ≤ a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r) := by
        have hI : ‖(-Complex.I : ℂ)‖ = 1 := by simp
        calc ‖w‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • B)‖ *
                ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n) (ψ r)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖(-Complex.I) • B‖ * occNorm level n (ψ r) := rfl
          _ = ‖B‖ * occNorm level n (ψ r) := by rw [norm_smul, hI, one_mul]
          _ ≤ (a * Real.sqrt (n + 1 : ℕ)) * occNorm level n (ψ r) :=
              mul_le_mul_of_nonneg_right (hblk r hr (n + 1) (Nat.succ_pos n)) (norm_nonneg _)
      rw [← hw_ofLp]
      have hprod := mul_le_mul_of_nonneg_left hw_le (norm_nonneg (φ r))
      linarith
    have hocc_cont : ContinuousOn (fun u => occNorm level n (ψ u)) (Icc 0 t) := by
      let PnCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n)).restrictScalars ℝ
      exact (PnCLM.continuous.comp_continuousOn hψ_cont).norm
    have hocc_int : ∀ r ∈ Icc (0 : ℝ) s,
        IntervalIntegrable (fun u => occNorm level n (ψ u)) volume 0 r := fun r hr =>
      (hocc_cont.mono (fun u hu => ⟨hu.1, hu.2.trans (hr.2.trans hs.2)⟩)).intervalIntegrable_of_Icc hr.1
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let reg : ℝ → ℝ := fun r => Real.sqrt (‖φ r‖ ^ 2 + δ ^ 2)
    let g : ℝ → ℝ := fun r =>
      reg r - a * Real.sqrt (n + 1 : ℕ) * ∫ u in (0 : ℝ)..r, occNorm level n (ψ u)
    have hφ_cont : ContinuousOn φ (Icc 0 t) := PmCLM.continuous.comp_continuousOn hψ_cont
    have hreg_cont : ContinuousOn reg (Icc 0 s) :=
      Real.continuous_sqrt.comp_continuousOn (((hφ_cont.mono (Icc_subset_Icc_right hs.2)).norm.pow 2).add continuousOn_const)
    have hprim_cont : ContinuousOn (fun r => ∫ u in (0 : ℝ)..r, occNorm level n (ψ u)) (Icc 0 s) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := s) (μ := volume)
        (by rw [uIcc_of_le hs.1]; exact (hocc_int s ⟨hs.1, le_rfl⟩).1.congr_set_ae Ioc_ae_eq_Icc.symm)
      rwa [uIcc_of_le hs.1] at hc
    have hg_cont : ContinuousOn g (Icc 0 s) :=
      hreg_cont.sub (continuousOn_const.mul hprim_cont)
    have hg_deriv : ∀ r ∈ Ioo (0 : ℝ) s, ∃ dval : ℝ, HasDerivAt g dval r ∧ dval ≤ 0 := by
      intro r hr
      have hr_t : r ∈ Icc (0 : ℝ) t := ⟨hr.1.le, hr.2.le.trans hs.2⟩
      obtain ⟨dφ, hdφ, hdφ_le⟩ := hφ_sq_le r hr_t
      have hpos : 0 < ‖φ r‖ ^ 2 + δ ^ 2 := by positivity
      have hreg_d : HasDerivAt reg (dφ / (2 * reg r)) r := by
        have h1 : HasDerivAt (fun u => ‖φ u‖ ^ 2 + δ ^ 2) dφ r := hdφ.add_const (δ ^ 2)
        have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp r h1
        refine h2.congr_deriv ?_; ring
      have hocc_Ioo : ContinuousOn (fun u => occNorm level n (ψ u)) (Ioo 0 s) :=
        hocc_cont.mono (fun u hu => ⟨hu.1.le, hu.2.le.trans hs.2⟩)
      have hprim_d : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, occNorm level n (ψ u))
          (occNorm level n (ψ r)) r :=
        intervalIntegral.integral_hasDerivAt_right
          (hocc_int r ⟨hr.1.le, hr.2.le⟩)
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hocc_Ioo r hr)
          (hocc_Ioo.continuousAt (Ioo_mem_nhds hr.1 hr.2))
      refine ⟨dφ / (2 * reg r) - a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r),
        hreg_d.sub (hprim_d.const_mul _), ?_⟩
      have hreg_pos : 0 < reg r := Real.sqrt_pos.mpr hpos
      have hφ_le_reg : ‖φ r‖ ≤ reg r := by
        rw [← Real.sqrt_sq (norm_nonneg (φ r))]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hdiv_le : dφ / (2 * reg r) ≤ a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r) := by
        rw [div_le_iff₀ (by positivity)]
        calc dφ ≤ 2 * ‖φ r‖ * (a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r)) := hdφ_le
          _ ≤ 2 * reg r * (a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r)) := by
              have hnn : 0 ≤ a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r) :=
                mul_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (norm_nonneg _)
              gcongr
          _ = a * Real.sqrt (n + 1 : ℕ) * occNorm level n (ψ r) * (2 * reg r) := by ring
      linarith
    have hanti : AntitoneOn g (Icc 0 s) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hg_cont
        (fun r hr => by
          rw [interior_Icc] at hr
          obtain ⟨_, hd, _⟩ := hg_deriv r hr
          exact hd.differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [interior_Icc] at hr
          obtain ⟨_, hd, hle⟩ := hg_deriv r hr
          rwa [hd.deriv])
    have hgs_le_g0 : g s ≤ g 0 := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hg0 : g 0 = δ := by
      dsimp only [g, reg]
      rw [hφ_zero, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le,
        intervalIntegral.integral_same, mul_zero, sub_zero]
    have hφ_le_reg_s : occNorm level (n + 1) (ψ s) ≤ reg s := by
      rw [← hφ_norm s, ← Real.sqrt_sq (norm_nonneg (φ s))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    dsimp only [g] at hgs_le_g0
    linarith
  suffices hgen : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc (0 : ℝ) t →
      occNorm level k (ψ s) ≤ (a * s) ^ k / Real.sqrt (Nat.factorial k) from
    hgen m ⟨ht, le_rfl⟩
  intro k
  induction k with
  | zero =>
      intro s hs
      unfold occNorm
      rw [projGe_zero]
      have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 : Matrix d d ℂ) (ψ s) = ψ s := by
        ext x; simp
      rw [h1]; simpa using hnorm_const s hs
  | succ n ih =>
      intro s hs
      have hocc_cont : ContinuousOn (fun u => occNorm level n (ψ u)) (Icc 0 t) := by
        let PnCLM : EuclideanSpace ℂ d →L[ℝ] EuclideanSpace ℂ d :=
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (projGe level n)).restrictScalars ℝ
        exact (PnCLM.continuous.comp_continuousOn hψ_cont).norm
      have hint_L : IntervalIntegrable (fun u => occNorm level n (ψ u)) volume 0 s :=
        (hocc_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      have hcont_R : Continuous (fun u : ℝ => (a * u) ^ n / Real.sqrt (Nat.factorial n)) :=
        ((continuous_const.mul continuous_id).pow n).div_const _
      have hint_le : ∫ u in (0 : ℝ)..s, occNorm level n (ψ u) ≤
          ∫ u in (0 : ℝ)..s, (a * u) ^ n / Real.sqrt (Nat.factorial n) :=
        intervalIntegral.integral_mono_on hs.1 hint_L (hcont_R.intervalIntegrable 0 s)
          fun u hu => ih ⟨hu.1, hu.2.trans hs.2⟩
      have hint_eval : ∫ u in (0 : ℝ)..s, (a * u) ^ n / Real.sqrt (Nat.factorial n) =
          (a ^ n / Real.sqrt (Nat.factorial n)) * (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
        have hrew : (fun u : ℝ => (a * u) ^ n / Real.sqrt (Nat.factorial n)) =
            fun u => (a ^ n / Real.sqrt (Nat.factorial n)) * u ^ n := funext fun u => by
          rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        simp
      have hcomb := (hstep n hs).trans
        (mul_le_mul_of_nonneg_left hint_le (mul_nonneg ha (Real.sqrt_nonneg _)))
      rw [hint_eval] at hcomb
      refine hcomb.trans (le_of_eq ?_)
      have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hsqrt_n1 : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
      have hsqrt_fact : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hfact_pos).ne'
      have hfact_succ : Real.sqrt (Nat.factorial (n + 1) : ℝ) =
          Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hn1_pos.le]
      rw [hfact_succ, mul_pow, pow_succ a n]
      push_cast
      field_simp [hn1_pos.ne', hsqrt_n1, hsqrt_fact]
      linear_combination (a ^ n * a * s ^ (n + 1)) * Real.sq_sqrt hn1_pos.le

/-- Corollary of `lem_occupation_time_dependent` directly on the Dyson propagator
    `dysonPropagator H t`. -/
theorem lem_occupation_dyson {d : Type} [Fintype d] [DecidableEq d]
    (H : ℝ → HermitianMat d ℂ)
    (hH_cont : Continuous (fun s => (H s).mat))
    (level : d → ℕ)
    (ψ₀ : EuclideanSpace ℂ d)
    {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hψ_norm : ‖ψ₀‖ ≤ 1)
    (hψ_zero : ∀ x : d, level x ≠ 0 → ψ₀.ofLp x = 0)
    (htrid : ∀ s ∈ Icc (0 : ℝ) t, ∀ x y : d,
      level x + 1 < level y ∨ level y + 1 < level x → (H s).mat x y = 0)
    (hblk : ∀ s ∈ Icc (0 : ℝ) t, ∀ m : ℕ, 1 ≤ m →
      ‖projEq level m * (H s).mat * projEq level (m - 1)‖ ≤ a * Real.sqrt m)
    (m : ℕ) :
    occNorm level m (Matrix.toEuclideanCLM (𝕜 := ℂ) (dysonPropagator H t) ψ₀) ≤
      (a * t) ^ m / Real.sqrt (Nat.factorial m) := by
  let ψ : ℝ → EuclideanSpace ℂ d := fun s => dysonOp H s ψ₀
  have hψ_eq : ∀ s, ψ s = Matrix.toEuclideanCLM (𝕜 := ℂ) (dysonPropagator H s) ψ₀ := fun s => by
    dsimp only [ψ, dysonPropagator]
    rw [StarAlgEquiv.apply_symm_apply]
  let applyCLM : (EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ d) →L[ℝ] EuclideanSpace ℂ d :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ d) ψ₀).restrictScalars ℝ
  have hψ_ode : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt ψ (Matrix.toEuclideanCLM (𝕜 := ℂ) ((-Complex.I) • (H s).mat) (ψ s)) s := fun s _ => by
    have hd := applyCLM.hasFDerivAt.comp_hasDerivAt s (dysonOp_hasDerivAt H hH_cont s)
    refine hd.congr_deriv ?_
    change (((-Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (H s).mat) * dysonOp H s) ψ₀ = _
    ext x
    simp [ψ, Matrix.ofLp_toEuclideanCLM]
  have hψ0 : ψ 0 = ψ₀ := by simp [ψ, dysonOp_zero]
  rw [← hψ_eq t]
  exact lem_occupation_time_dependent H hH_cont level ψ ht ha hψ_ode
    (by rwa [hψ0]) (by simpa [hψ0] using hψ_zero) htrid hblk m

/-- Concrete time-varying non-commuting 1-qubit Hamiltonian `H(t) = (1 + t) X + (1 - t) Z`. -/
def timeVaryingXZ (t : ℝ) : HermitianMat Qubit ℂ :=
  (1 + t) • (⟨pauli1Mat Pauli1.X, selfAdjoint.mem_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact pauli1Mat_hermitian Pauli1.X)⟩ : HermitianMat Qubit ℂ) +
  (1 - t) • (⟨pauli1Mat Pauli1.Z, selfAdjoint.mem_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact pauli1Mat_hermitian Pauli1.Z)⟩ : HermitianMat Qubit ℂ)

private lemma timeVaryingXZ_mat (t : ℝ) :
    (timeVaryingXZ t).mat =
      ((1 + t : ℝ) : ℂ) • pauli1Mat Pauli1.X + ((1 - t : ℝ) : ℂ) • pauli1Mat Pauli1.Z := by
  ext a b
  simp [timeVaryingXZ, HermitianMat.mat, Complex.real_smul]

/-- Concrete check of `STOP` (Lemma A.5): on the strictly time-varying non-commuting Hamiltonian
    `H(t) = (1 + t) X + (1 - t) Z`, `H 0` and `H 1` do not commute, `dysonPropagator H T` is unitary,
    and `occNorm` satisfies `≤ ((1 + T) * T)^m / √(m!)`. -/
theorem check_stop_time_varying_coupling {T : ℝ} (hT : 0 ≤ T)
    (ψ₀ : EuclideanSpace ℂ Qubit) (hψ_norm : ‖ψ₀‖ ≤ 1) (hψ_zero : ψ₀.ofLp (1 : Qubit) = 0)
    (m : ℕ) :
    (timeVaryingXZ 0).mat * (timeVaryingXZ 1).mat ≠ (timeVaryingXZ 1).mat * (timeVaryingXZ 0).mat ∧
    dysonPropagator timeVaryingXZ T ∈ Matrix.unitaryGroup Qubit ℂ ∧
    occNorm (fun x : Qubit => x.val) m
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (dysonPropagator timeVaryingXZ T) ψ₀) ≤
      ((1 + T) * T) ^ m / Real.sqrt (Nat.factorial m) := by
  have hH_cont : Continuous (fun s => (timeVaryingXZ s).mat) := by
    have heq : (fun s : ℝ => (timeVaryingXZ s).mat) =
        fun s => ((1 + s : ℝ) : ℂ) • pauli1Mat Pauli1.X + ((1 - s : ℝ) : ℂ) • pauli1Mat Pauli1.Z :=
      funext timeVaryingXZ_mat
    rw [heq]
    exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const)
  have hnc : (timeVaryingXZ 0).mat * (timeVaryingXZ 1).mat ≠
      (timeVaryingXZ 1).mat * (timeVaryingXZ 0).mat := by
    intro heq
    have h01 := congrFun₂ heq (0 : Qubit) (1 : Qubit)
    rw [timeVaryingXZ_mat 0, timeVaryingXZ_mat 1] at h01
    simp [pauli1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨hnc, dysonPropagator_unitary timeVaryingXZ hH_cont T, ?_⟩
  refine lem_occupation_dyson timeVaryingXZ hH_cont (fun x : Qubit => x.val) ψ₀ hT (by linarith)
    hψ_norm
    (fun x hx => by
      fin_cases x
      · exact absurd rfl hx
      · change ψ₀.ofLp (1 : Qubit) = 0; exact hψ_zero)
    (fun s _ x y hxy => by fin_cases x <;> fin_cases y <;> simp at hxy)
    (fun s hs k hk => ?_) m
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (projEq (fun x : Qubit => x.val) k * (timeVaryingXZ s).mat *
        projEq (fun x : Qubit => x.val) (k - 1))‖ ≤ (1 + T) * Real.sqrt k
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) fun v => ?_
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hmat : projEq (fun x : Qubit => x.val) 1 * (timeVaryingXZ s).mat *
        projEq (fun x : Qubit => x.val) 0 =
        Matrix.of fun a b : Qubit => if a = 1 ∧ b = 0 then ((1 + s : ℝ) : ℂ) else 0 := by
      rw [timeVaryingXZ_mat s]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [projEq, pauli1Mat, Qubit.X, Qubit.Z, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hmat]
    have hvec_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun a b : Qubit => if a = 1 ∧ b = 0 then ((1 + s : ℝ) : ℂ) else 0) v‖ ^ 2 ≤
        ((1 + T) * Real.sqrt (1 : ℕ) * ‖v‖) ^ 2 := by
      simp only [Nat.cast_one, Real.sqrt_one, mul_one]
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h01 : (0 : Qubit) ≠ 1 := by decide
      have h10 : (1 : Qubit) ≠ 0 := by decide
      simp only [Matrix.ofLp_toEuclideanCLM, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Fin.isValue, h01, h10, and_self, and_false, false_and, ↓reduceIte,
        zero_mul, zero_add, add_zero, norm_zero, zero_pow two_ne_zero, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow]
      rw [abs_of_nonneg (by linarith [hs.1])]
      have hle_s : (1 + s) ^ 2 ≤ (1 + T) ^ 2 := by nlinarith [hs.1, hs.2]
      have hle_v : ‖v.ofLp 0‖ ^ 2 ≤ ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact mul_le_mul hle_s hle_v (sq_nonneg _) (sq_nonneg _)
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun a b : Qubit => if a = 1 ∧ b = 0 then ((1 + s : ℝ) : ℂ) else 0) v),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + T) (Real.sqrt_nonneg (1 : ℕ))) (norm_nonneg v)]
  · have hzero : projEq (fun x : Qubit => x.val) k = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [projEq] <;> omega
    rw [hzero, Matrix.zero_mul, Matrix.zero_mul, map_zero, _root_.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (norm_nonneg v)

/-! ### Section 2B: Arbitrary Measurable Nonincreasing Density (`eq:stop-work` & Lemma A.2) -/

/-- **General Measurable Stopping-Time Work Inequality (`nonincreasing_stop_work_measurable`, `eq:stop-work`)**:
    For ANY nonnegative `AntitoneOn` `IntervalIntegrable` density `w` on `[0, 1]` (with NO
    continuity hypothesis on `w`) and any continuous nonnegative `a` on `[0, 1]`:
    `2 ∫_0^1 w(t) a(t) (∫_0^t a(s) ds) dt ≤ (∫_0^1 √(w t) a(t) dt)² ≤ ∫_0^1 w(t) a(t)² dt`. -/
theorem nonincreasing_stop_work_measurable
    {w a : ℝ → ℝ}
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Icc 0 1))
    (hw_int : IntervalIntegrable w volume 0 1)
    (ha_cont : ContinuousOn a (Icc 0 1))
    (ha_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t) :
    2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
      (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ∧
    (∫ t in (0 : ℝ)..1, Real.sqrt (w t) * a t) ^ 2 ≤
      ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
  let μ1 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let f : ℝ → ℝ := fun t => Real.sqrt (w t) * a t
  have hμ1_fin : IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Ioc]⟩
  have hw_int_μ1 : Integrable w μ1 := hw_int.1
  have hsqrt_int_μ1 : Integrable (fun t => Real.sqrt (w t)) μ1 := by
    refine Integrable.mono' (hw_int_μ1.add (integrable_const (1 : ℝ)))
      (Real.continuous_sqrt.comp_aestronglyMeasurable hw_int_μ1.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have hwt : 0 ≤ w t := hw_nn t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    change Real.sqrt (w t) ≤ w t + 1
    have hsq : (Real.sqrt (w t)) ^ 2 ≤ (w t + 1) ^ 2 := by
      rw [Real.sq_sqrt hwt]; nlinarith [sq_nonneg (w t)]
    nlinarith [Real.sqrt_nonneg (w t)]
  have ha_cont_u : ContinuousOn a (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
  have hf_int_iv : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr hsqrt_int_μ1).mul_continuousOn ha_cont_u
  have hf_int_μ1 : Integrable f μ1 := hf_int_iv.1
  have hf_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ f t := fun t ht =>
    mul_nonneg (Real.sqrt_nonneg _) (ha_nn t ⟨ht.1.le, ht.2⟩)
  -- Part 1: Fubini–Tonelli on `μ1 × μ1`
  have hpart1 : 2 * ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
      (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
    let F : ℝ × ℝ → ℝ := fun p => f p.1 * f p.2
    have hF_int : Integrable F (μ1.prod μ1) := hf_int_μ1.mul_prod hf_int_μ1
    have hF_sq : ∫ p, F p ∂(μ1.prod μ1) = (∫ t in (0 : ℝ)..1, f t) ^ 2 := by
      rw [integral_prod_mul f f, ← sq, intervalIntegral.integral_of_le zero_le_one]
    let T_lt : Set (ℝ × ℝ) := {p | p.2 < p.1}
    let T_gt : Set (ℝ × ℝ) := {p | p.1 < p.2}
    have hT_lt_meas : MeasurableSet T_lt := measurableSet_lt measurable_snd measurable_fst
    have hT_gt_meas : MeasurableSet T_gt := measurableSet_lt measurable_fst measurable_snd
    have hdisj : Disjoint T_lt T_gt := Set.disjoint_left.mpr fun p h1 h2 =>
      lt_asymm (show p.2 < p.1 from h1) (show p.1 < p.2 from h2)
    have hswap_eq : ∫ p in T_gt, F p ∂(μ1.prod μ1) = ∫ p in T_lt, F p ∂(μ1.prod μ1) := by
      have hmp := Measure.measurePreserving_swap (μ := μ1) (ν := μ1)
      have hpre : Prod.swap ⁻¹' T_gt = T_lt := by ext p; rfl
      have h1 := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F T_gt
      change ∫ p in Prod.swap ⁻¹' T_gt, F (Prod.swap p) ∂(μ1.prod μ1) = ∫ p in T_gt, F p ∂(μ1.prod μ1) at h1
      rw [← h1, hpre]
      refine setIntegral_congr_fun hT_lt_meas fun p _ => mul_comm _ _
    have hF_nn_ae : 0 ≤ᵐ[μ1.prod μ1] F := by
      have hmem : ∀ᵐ p ∂(μ1.prod μ1), p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      filter_upwards [hmem] with p hp
      exact mul_nonneg (hf_nn p.1 hp.1) (hf_nn p.2 hp.2)
    have h2T_le : 2 * ∫ p in T_lt, F p ∂(μ1.prod μ1) ≤ ∫ p, F p ∂(μ1.prod μ1) := by
      have hunion : (∫ p in T_lt ∪ T_gt, F p ∂(μ1.prod μ1)) =
          (∫ p in T_lt, F p ∂(μ1.prod μ1)) + (∫ p in T_gt, F p ∂(μ1.prod μ1)) :=
        setIntegral_union hdisj hT_gt_meas hF_int.integrableOn hF_int.integrableOn
      have hsub : ∫ p in T_lt ∪ T_gt, F p ∂(μ1.prod μ1) ≤ ∫ p, F p ∂(μ1.prod μ1) :=
        setIntegral_le_integral hF_int hF_nn_ae
      linarith
    have hT_fubini : ∫ p in T_lt, F p ∂(μ1.prod μ1) =
        ∫ t in (0 : ℝ)..1, f t * ∫ s in (0 : ℝ)..t, f s := by
      rw [← integral_indicator hT_lt_meas, integral_prod _ (hF_int.indicator hT_lt_meas),
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have hind_eq : (fun s : ℝ => T_lt.indicator F (t, s)) =
          fun s => f t * (Iio t).indicator f s := funext fun s => by
        by_cases hst : s < t
        · simp [T_lt, F, hst]
        · simp [T_lt, F, hst]
      rw [hind_eq, integral_const_mul, integral_indicator measurableSet_Iio]
      congr 1
      change ∫ s in Iio t, f s ∂(volume.restrict (Ioc (0 : ℝ) 1)) = ∫ s in (0 : ℝ)..t, f s
      rw [Measure.restrict_restrict measurableSet_Iio, intervalIntegral.integral_of_le ht.1.le]
      have hset : Iio t ∩ Ioc (0 : ℝ) 1 = Ioo (0 : ℝ) t := by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans ht.2⟩⟩
      rw [hset]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    have hpt_le : ∀ t ∈ Ioc (0 : ℝ) 1,
        w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤ f t * (∫ s in (0 : ℝ)..t, f s) := by
      intro t ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hinner : Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s) ≤ ∫ s in (0 : ℝ)..t, f s := by
        rw [← intervalIntegral.integral_const_mul]
        have ha_int_t : IntervalIntegrable (fun s => Real.sqrt (w t) * a s) volume 0 t :=
          ((ha_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1.le).const_mul _
        have hf_int_t : IntervalIntegrable f volume 0 t :=
          hf_int_iv.mono_set (by
            intro x hx; rw [uIcc_of_le ht.1.le] at hx; rw [uIcc_of_le zero_le_one]
            exact ⟨hx.1, hx.2.trans ht.2⟩)
        refine intervalIntegral.integral_mono_on ht.1.le ha_int_t hf_int_t fun s hs => ?_
        have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hws : w t ≤ w s := hw_anti hs_icc ht_icc hs.2
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hws) (ha_nn s hs_icc)
      have hfac : w t * a t * (∫ s in (0 : ℝ)..t, a s) =
          f t * (Real.sqrt (w t) * (∫ s in (0 : ℝ)..t, a s)) := by
        dsimp only [f]
        calc w t * a t * (∫ s in (0 : ℝ)..t, a s)
            = (Real.sqrt (w t) * Real.sqrt (w t)) * a t * (∫ s in (0 : ℝ)..t, a s) := by
              rw [Real.mul_self_sqrt (hw_nn t ht_icc)]
          _ = _ := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hinner (hf_nn t ht)
    have hA_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, a s) (Icc 0 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact ha_cont.integrableOn_Icc)
      rwa [uIcc_of_le zero_le_one] at hc
    have hF_prim_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 1) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) (μ := volume)
        (by rw [uIcc_of_le zero_le_one]; exact hf_int_iv.1.congr_set_ae Ioc_ae_eq_Icc.symm)
      rwa [uIcc_of_le zero_le_one] at hc
    have hint_L : IntervalIntegrable (fun t => w t * a t * ∫ s in (0 : ℝ)..t, a s) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t => w t * (a t * ∫ s in (0 : ℝ)..t, a s)) volume 0 1 :=
        hw_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact ha_cont.mul hA_cont)
      exact h1.congr fun t _ => by ring
    have hint_R : IntervalIntegrable (fun t => f t * ∫ s in (0 : ℝ)..t, f s) volume 0 1 :=
      hf_int_iv.mul_continuousOn (by rwa [uIcc_of_le zero_le_one])
    have hmono : ∫ t in (0 : ℝ)..1, w t * a t * (∫ s in (0 : ℝ)..t, a s) ≤
        ∫ t in (0 : ℝ)..1, f t * (∫ s in (0 : ℝ)..t, f s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_on hint_L.1 hint_R.1 measurableSet_Ioc hpt_le
    linarith [hF_sq, h2T_le, hT_fubini, hmono]
  -- Part 2: `L²` Cauchy–Schwarz `(∫_0^1 f)^2 ≤ ∫_0^1 f^2 = ∫_0^1 w a^2`
  have hpart2 : (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
    let c : ℝ := ∫ t in (0 : ℝ)..1, f t
    have hfsq_eq : ∀ t ∈ Icc (0 : ℝ) 1, f t ^ 2 = w t * a t ^ 2 := fun t ht => by
      dsimp only [f]; rw [mul_pow, Real.sq_sqrt (hw_nn t ht)]
    have hfsq_int : IntervalIntegrable (fun t => f t ^ 2) volume 0 1 := by
      have hwa : IntervalIntegrable (fun t => w t * a t ^ 2) volume 0 1 :=
        hw_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact ha_cont.pow 2)
      exact hwa.congr fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact (hfsq_eq t ⟨ht.1.le, ht.2⟩).symm
    have h0_le : 0 ≤ ∫ t in (0 : ℝ)..1, (f t - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : (fun t => (f t - c) ^ 2) = fun t => f t ^ 2 - (2 * c) * f t + c ^ 2 :=
      funext fun t => by ring
    rw [hexp, intervalIntegral.integral_add (hfsq_int.sub (hf_int_iv.const_mul (2 * c)))
        (intervalIntegrable_const (c := c ^ 2)),
      intervalIntegral.integral_sub hfsq_int (hf_int_iv.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul] at h0_le
    have hcongr : ∫ t in (0 : ℝ)..1, f t ^ 2 = ∫ t in (0 : ℝ)..1, w t * a t ^ 2 :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; exact hfsq_eq t ht
    rw [hcongr] at h0_le
    change 0 ≤ (∫ t in (0 : ℝ)..1, w t * a t ^ 2) - 2 * c * c + c ^ 2 at h0_le
    linarith
  exact ⟨hpart1, hpart2⟩

private lemma field_pure_int_scope {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d) (t : ℝ) :
    (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      2 * u ^ 2 * ∫ s in (0 : ℝ)..t,
        ∑ i : Fin M,
          (vecExpVal (WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec)
            (heis (weakMeasH F A u) s (probeX M i ⊗ₖ (A i).mat) *
              heis (weakMeasH F A u) t ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ (A i).mat))).im := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let I_d : Matrix d d ℂ := 1
  have hH_const : heis H t H.mat = H.mat := by
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    unfold heis
    rw [Matrix.mul_assoc, ← unitaryEvol_comm_H H t, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hZ_heis : ∀ i : Fin M, heis H t (probeZ M i ⊗ₖ I_d) = probeZ M i ⊗ₖ I_d := by
    intro i; unfold heis
    have hu : (unitaryEvol H t)ᴴ * unitaryEvol H t = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H t)
    have hUZ : unitaryEvol H t * (probeZ M i ⊗ₖ I_d) = (probeZ M i ⊗ₖ I_d) * unitaryEvol H t := by
      have hU := unitaryEvol_blockDiag (branchH F A u) t
      change unitaryEvol H t = _ at hU
      rw [hU]; ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [I_d, WeakMeasurement.blockDiag, Matrix.mul_apply, Matrix.of_apply,
        Matrix.kroneckerMap_apply, probeZ_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
      · by_cases hz : z₁ = z₂
        · subst hz
          rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro k _ hkx; simp [Ne.symm hkx]
          · simp
          · intro k _ hky; simp [hky]
          · simp
        · simp [hz]
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [hz']
      · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hz']
      · simp
    rw [Matrix.mul_assoc, ← hUZ, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hrel : ∀ i : Fin M,
      (probeZ M i ⊗ₖ I_d) *ᵥ ψ.ofLp = Complex.I • ((probeY M i ⊗ₖ I_d) *ᵥ ψ.ofLp) := by
    intro i; ext ⟨z, x⟩
    have hvec : ∀ a' b', ψ.ofLp (a', b') = (ketPlusAll M).vec a' * φ.vec b' := fun _ _ => rfl
    simp only [I_d, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, hvec]
    have hinner : ∀ (P : Matrix (QubitVec M) (QubitVec M) ℂ) (a' : QubitVec M),
        ∑ b' : d, (P z a' * (if x = b' then 1 else 0)) * ((ketPlusAll M).vec a' * φ.vec b') =
          P z a' * (ketPlusAll M).vec a' * φ.vec x := fun P a' => by
      rw [Finset.sum_eq_single x]
      · simp [mul_assoc]
      · intro b' _ hb'; simp [Ne.symm hb']
      · simp
    simp_rw [hinner, ← Finset.sum_mul, ← mul_assoc]
    have hZ := congrFun (probeZ_mulVec_ketPlusAll M i) z
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hZ
    rw [hZ]
  have hcov : ∀ (i : Fin M) (r : ℝ),
      (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H r (I_M ⊗ₖ (A i).mat))).re =
        -2 * u * ∫ s in (0 : ℝ)..r,
          (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H r (I_M ⊗ₖ (A i).mat))).im := by
    intro i r
    have hZH : (probeZ M i ⊗ₖ I_d).IsHermitian := by
      show (probeZ M i ⊗ₖ I_d)ᴴ = probeZ M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hYH : (probeY M i ⊗ₖ I_d).IsHermitian := by
      show (probeY M i ⊗ₖ I_d)ᴴ = probeY M i ⊗ₖ I_d
      rw [Matrix.conjTranspose_kronecker, show I_dᴴ = I_d from Matrix.conjTranspose_one]
      exact congrArg (fun X => X ⊗ₖ I_d) (pauliMat_hermitian _)
    have hAH : (I_M ⊗ₖ (A i).mat).IsHermitian := by
      show (I_M ⊗ₖ (A i).mat)ᴴ = I_M ⊗ₖ (A i).mat
      rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H]
    have hcommYA : (probeY M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) =
        (I_M ⊗ₖ (A i).mat) * (probeY M i ⊗ₖ I_d) := by
      simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
    have hc := cov_identity_conserve H ψ hZH hYH hAH (hrel i) hcommYA r
    rw [hc.1, hc.2]
    have hpull : ∀ s : ℝ,
        Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat) =
        ((2 * u : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (A i).mat) := fun s => by
      rw [heis_comm_H, weakMeasH_comm_probeY]; unfold heis
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hcongr : ∀ s : ℝ,
        (vecExpVal ψ ((Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
          heis H s (probeY M i ⊗ₖ I_d) * H.mat)) *
          heis H r (I_M ⊗ₖ (A i).mat))).im =
        (2 * u) * (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) *
          heis H r (I_M ⊗ₖ (A i).mat))).im := fun s => by
      rw [hpull s, Matrix.smul_mul, vecExpVal_smul, Complex.im_ofReal_mul]
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul]; ring
  have hF_diff : (reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F =
      -u * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
    have hFt : (reducedDataState F A u (MState.pure φ) t).exp_val F =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re := by
      rw [← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hF0 : (MState.pure φ).exp_val F = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      have h0 := (weakMeasState_exp_val_data F A u (MState.pure φ) 0 F).symm
      have hred0 : reducedDataState F A u (MState.pure φ) 0 = MState.pure φ := by
        apply MState.ext_m; rw [reducedDataState_eq_avg]
        simp only [unitaryEvol_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
        have h2 : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) * ((2 : ℂ) ^ M)) = 1 := by
          have h2pos : (2 : ℝ) ^ M ≠ 0 := by positivity
          exact_mod_cast (one_div_mul_cancel h2pos)
        ext x y; rw [Matrix.smul_apply, Matrix.smul_apply]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [← mul_assoc, h2, one_mul]
      rw [← hred0, h0]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; simp [ψ, I_M]
    have hH_split : H.mat = I_M ⊗ₖ F.mat + ∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat) :=
      weakMeasH_eq_sum F A u
    have hH_heis_split : heis H t H.mat =
        heis H t (I_M ⊗ₖ F.mat) +
        ∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
      rw [hH_split]; unfold heis
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1
      have hprod : probeZ M i ⊗ₖ (A i).mat = (probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat) := by
        simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
      rw [hprod]
      have hu : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
      calc (unitaryEvol H t)ᴴ * ((probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (A i).mat)) * unitaryEvol H t
          = ((unitaryEvol H t)ᴴ * (probeZ M i ⊗ₖ I_d) * unitaryEvol H t) *
            ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t) := by
            symm; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (unitaryEvol H t) (unitaryEvol H t)ᴴ, hu, Matrix.one_mul]
        _ = (probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat) := by
            change heis H t (probeZ M i ⊗ₖ I_d) * _ = _; rw [hZ_heis i]; rfl
    have hE : (vecExpVal ψ (heis H t H.mat)).re = (vecExpVal ψ H.mat).re := by rw [hH_const]
    have hE_lhs : (vecExpVal ψ (heis H t H.mat)).re =
        (vecExpVal ψ (heis H t (I_M ⊗ₖ F.mat))).re +
        u * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))).re := by
      rw [hH_heis_split, vecExpVal_add, Complex.add_re]; congr 1
      have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat))) =
          ∑ i : Fin M, (u : ℂ) * vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (A i).mat)) := by
        simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsum_v, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul u _
    have hE_rhs : (vecExpVal ψ H.mat).re = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      rw [hH_split, vecExpVal_add, Complex.add_re]
      have hsum0 : (vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat))).re = 0 := by
        have hsum_v : vecExpVal ψ (∑ i : Fin M, (u : ℂ) • (probeZ M i ⊗ₖ (A i).mat)) =
            ∑ i : Fin M, (u : ℂ) * vecExpVal ψ (probeZ M i ⊗ₖ (A i).mat) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hsum_v, Complex.re_sum]; refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.re_ofReal_mul]
        have hprod : probeZ M i ⊗ₖ (A i).mat = (probeZ M i ⊗ₖ I_d) * heis H 0 (I_M ⊗ₖ (A i).mat) := by
          simp [I_M, I_d, heis_zero, ← Matrix.mul_kronecker_mul]
        rw [hprod, hcov i 0]; simp
      rw [hsum0, add_zero]
    rw [hFt, hF0]; linarith [hE, hE_lhs, hE_rhs]
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) := fun i => by
    refine Complex.continuous_im.comp ?_
    simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
    refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
      (continuous_finsetSum _ fun r _ =>
        ((continuous_apply r).comp ((continuous_apply p).comp (continuous_heis H _))).mul continuous_const).mul
        continuous_const)
  rw [hF_diff]; simp_rw [hcov _ t, ← Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_im i).intervalIntegrable 0 t)]; ring

private lemma field_pure_pt_scope {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (A : Fin M → HermitianMat d ℂ) (u : ℝ) (φ : Ket d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F| ≤
      2 * u ^ 2 *
        (Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) *
          ∫ s in (0 : ℝ)..t,
            Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2))) := by
  let H := weakMeasH F A u
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
  let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
  let a : ℝ → ℝ := fun r =>
    Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
  have ha_cont : Continuous a := by
    refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
    change Continuous (fun r => Complex.re (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace))
    refine Complex.continuous_re.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
      (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
  have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
      (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im) := fun i => by
    refine Complex.continuous_im.comp ?_
    simp only [vecExpVal, dotProduct, Matrix.mulVec, Matrix.mul_apply]
    refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_finsetSum _ fun q _ =>
      (continuous_finsetSum _ fun r _ =>
        ((continuous_apply r).comp ((continuous_apply p).comp (continuous_heis H _))).mul continuous_const).mul
        continuous_const)
  have hF_int := field_pure_int_scope F A u φ t
  have hintegrand : ∀ s : ℝ,
      |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      a s * a t := fun s => by
    let uvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H s (probeX M i ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    let vvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
      WithLp.toLp 2 (heis H t (I_M ⊗ₖ (A i).mat) *ᵥ ψ.ofLp)
    have hu_sq : ∀ i : Fin M, ‖uvec i‖ ^ 2 = (reducedDataState F A u (MState.pure φ) s).exp_val (A i ^ 2) := fun i => by
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H s (probeX M i ⊗ₖ (A i).mat))
      have hX2 : probeX M i * probeX M i = 1 := pauliMat_sq_one _
      have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
      have hsq : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ * heis H s (probeX M i ⊗ₖ (A i).mat) =
          heis H s (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
        calc ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)ᴴ *
              ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s)
            = (unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (A i).mat)ᴴ * (unitaryEvol H s * (unitaryEvol H s)ᴴ) *
              (probeX M i ⊗ₖ (A i).mat) * unitaryEvol H s := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * ((probeX M i ⊗ₖ (A i).mat)ᴴ * (probeX M i ⊗ₖ (A i).mat)) * unitaryEvol H s := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H s)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H s := by
              rw [Matrix.conjTranspose_kronecker, hXH, (A i).H, ← Matrix.mul_kronecker_mul,
                hX2, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv; simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hv_sq : ∀ i : Fin M, ‖vvec i‖ ^ 2 = (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2) := fun i => by
      have hv := vecExpVal_conjTranspose_mul_self ψ (heis H t (I_M ⊗ₖ (A i).mat))
      have hsq : (heis H t (I_M ⊗ₖ (A i).mat))ᴴ * heis H t (I_M ⊗ₖ (A i).mat) =
          heis H t (I_M ⊗ₖ (A i ^ 2).mat) := by
        unfold heis
        have hu1 : unitaryEvol H t * (unitaryEvol H t)ᴴ = 1 :=
          (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H t)
        calc ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)ᴴ *
              ((unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat) * unitaryEvol H t)
            = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i).mat)ᴴ * (unitaryEvol H t * (unitaryEvol H t)ᴴ) *
              (I_M ⊗ₖ (A i).mat) * unitaryEvol H t := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * ((I_M ⊗ₖ (A i).mat)ᴴ * (I_M ⊗ₖ (A i).mat)) * unitaryEvol H t := by
              rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (unitaryEvol H t)ᴴ * (I_M ⊗ₖ (A i ^ 2).mat) * unitaryEvol H t := by
              rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one, (A i).H,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, HermitianMat.mat_pow, sq]
      rw [hsq] at hv
      have hre := congrArg Complex.re hv; simp only [Complex.ofReal_re] at hre
      rw [← hre, ← weakMeasState_exp_val_data]; unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hterm : ∀ i : Fin M,
        |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
        ‖uvec i‖ * ‖vvec i‖ := fun i => by
      have hH_u : (heis H s (probeX M i ⊗ₖ (A i).mat))ᴴ = heis H s (probeX M i ⊗ₖ (A i).mat) := by
        have hXH : (probeX M i)ᴴ = probeX M i := pauliMat_hermitian _
        unfold heis
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_kronecker, hXH, (A i).H, Matrix.mul_assoc]
      have hinner : vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat)) =
          inner ℂ (uvec i) (vvec i) := by
        rw [vecExpVal_mul, hH_u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hinner]
      exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
    calc |∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im|
        ≤ ∑ i : Fin M, |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, ‖uvec i‖ * ‖vvec i‖ := Finset.sum_le_sum fun i _ => hterm i
      _ ≤ Real.sqrt (∑ i : Fin M, ‖uvec i‖ ^ 2) * Real.sqrt (∑ i : Fin M, ‖vvec i‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = a s * a t := by simp_rw [hu_sq, hv_sq]; rfl
  rw [hF_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)]
  have habs_int :
      |∫ s in (0 : ℝ)..t, ∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| ≤
      ∫ s in (0 : ℝ)..t, |∑ i : Fin M,
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm ht.1
      (f := fun s => ∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (A i).mat) * heis H t (I_M ⊗ₖ (A i).mat))).im)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (((continuous_finsetSum _ fun i _ => hcont_im i).abs).intervalIntegrable 0 t)
    ((ha_cont.mul continuous_const).intervalIntegrable 0 t)
    (fun s _ => hintegrand s)
  simp only [Pi.mul_apply] at hmono
  have hmul_out : ∫ s in (0 : ℝ)..t, a s * a t = a t * ∫ s in (0 : ℝ)..t, a s := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [hmul_out] at hmono
  nlinarith [habs_int, hmono, show (0 : ℝ) ≤ 2 * u ^ 2 by positivity]

/-- **Lemma A.2 (`lem_conservation_any_nonincreasing_density`, `app_measurement.tex:139–147`)**:
    For ANY nonnegative `IntervalIntegrable` `AntitoneOn` density `w : ℝ → ℝ` on `[0, 1]` with
    `∫_0^1 w(t) dt = 1` (requiring NO continuity of `w`), the weighted replay state
    `σ_w = ∫_0^1 w(t) ω_t dt` obeys exact field conservation
    `|Tr((σ_w - ω) F)| ≤ u² ∑_i Var_{σ_w}(R_i)`. -/
theorem lem_conservation_any_nonincreasing_density {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : ℝ → ℝ)
    (hw_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_anti : AntitoneOn w (Icc 0 1))
    (hw_int : IntervalIntegrable w volume 0 1)
    (hw_sum : ∫ t in (0 : ℝ)..1, w t = 1)
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    let σ := weightedReplayState w hw_nn hw_int hw_sum F R u ω
    |σ.exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M, (σ.exp_val (R i ^ 2) - (σ.exp_val (R i)) ^ 2) := by
  have hpure : ∀ (A : Fin M → HermitianMat d ℂ) (φ : Ket d),
      |(weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F| ≤
        u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val (A i ^ 2) := by
    intro A φ
    let a : ℝ → ℝ := fun r =>
      Real.sqrt (∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2))
    have ha_sq_nn : ∀ r : ℝ,
        0 ≤ ∑ i : Fin M, (reducedDataState F A u (MState.pure φ) r).exp_val (A i ^ 2) := fun r =>
      Finset.sum_nonneg fun i _ => MState.exp_val_nonneg _ (by
        rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
        nth_rw 1 [← (A i).H]; exact Matrix.posSemidef_conjTranspose_mul_self _)
    have ha_cont : Continuous a := by
      refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => ?_)
      change Continuous (fun r => (((reducedDataState F A u (MState.pure φ) r).m * (A i ^ 2).mat).trace).re)
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
    have hcont_F0 : Continuous (fun t : ℝ => (reducedDataState F A u (MState.pure φ) t).exp_val F) := by
      change Continuous (fun t => (((reducedDataState F A u (MState.pure φ) t).m * F.mat).trace).re)
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
        (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
    have hdiff_rep :
        (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val F - (MState.pure φ).exp_val F =
        ∫ t in (0 : ℝ)..1,
          w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F) := by
      rw [weightedReplayState_exp_val]
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub (hw_int.mul_continuousOn hcont_F0.continuousOn)
        (hw_int.mul_const _), intervalIntegral.integral_mul_const, hw_sum, one_mul]
    have hA_cont : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, a s) :=
      intervalIntegral.continuous_primitive (fun a' b' => ha_cont.intervalIntegrable a' b') 0
    rw [hdiff_rep]
    have habs_int :
        |∫ t in (0 : ℝ)..1, w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)| ≤
        ∫ t in (0 : ℝ)..1, |w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm zero_le_one
        (f := fun t => w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F))
    have hint_lhs : IntervalIntegrable
        (fun t => |w t * ((reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F)|) volume 0 1 :=
      (hw_int.mul_continuousOn (hcont_F0.sub continuous_const).continuousOn).abs
    have hint_rhs : IntervalIntegrable
        (fun t => (2 * u ^ 2) * (w t * a t * ∫ s in (0 : ℝ)..t, a s)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun t => w t * (a t * ∫ s in (0 : ℝ)..t, a s)) volume 0 1 :=
        hw_int.mul_continuousOn (ha_cont.mul hA_cont).continuousOn
      exact (h1.const_mul (2 * u ^ 2)).congr (fun t _ => by ring)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one hint_lhs hint_rhs
      fun t ht => by
        rw [abs_mul, abs_of_nonneg (hw_nn t ht)]
        have hpt := field_pure_pt_scope F A u φ ht
        calc w t * |(reducedDataState F A u (MState.pure φ) t).exp_val F - (MState.pure φ).exp_val F|
            ≤ w t * (2 * u ^ 2 * (a t * ∫ s in (0 : ℝ)..t, a s)) :=
              mul_le_mul_of_nonneg_left hpt (hw_nn t ht)
          _ = (2 * u ^ 2) * (w t * a t * ∫ s in (0 : ℝ)..t, a s) := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    have hwork := nonincreasing_stop_work_measurable hw_nn hw_anti hw_int ha_cont.continuousOn
      (fun t _ => Real.sqrt_nonneg _)
    have hstop := hwork.1.trans hwork.2
    have ha_sq_int : ∫ t in (0 : ℝ)..1, w t * a t ^ 2 =
        ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure φ)).exp_val (A i ^ 2) := by
      simp_rw [weightedReplayState_exp_val]
      have hint_i : ∀ i : Fin M, IntervalIntegrable
          (fun t => w t * (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) volume 0 1 := fun i => by
        have hc : Continuous (fun t => (reducedDataState F A u (MState.pure φ) t).exp_val (A i ^ 2)) := by
          change Continuous (fun t => (((reducedDataState F A u (MState.pure φ) t).m * (A i ^ 2).mat).trace).re)
          refine Complex.continuous_re.comp ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            (continuous_reducedDataState_entry F A u (MState.pure φ) x y).mul continuous_const
        exact hw_int.mul_continuousOn hc.continuousOn
      rw [← intervalIntegral.integral_finsetSum (fun i _ => hint_i i)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Real.sq_sqrt (ha_sq_nn t), Finset.mul_sum]
    have hbound : 2 * u ^ 2 * ∫ t in (0 : ℝ)..1, w t * a t * ∫ s in (0 : ℝ)..t, a s ≤
        u ^ 2 * ∫ t in (0 : ℝ)..1, w t * a t ^ 2 := by
      nlinarith [hstop, sq_nonneg u]
    rw [ha_sq_int] at hbound
    linarith [habs_int, hmono, hbound]
  have huncentered : ∀ (A : Fin M → HermitianMat d ℂ),
      |(weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val F - ω.exp_val F| ≤
        u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val (A i ^ 2) := by
    intro A
    obtain ⟨p, φ, hp_nn, _, hω_decomp⟩ := mstate_spectral_decomp ω
    have hlin_exp : ∀ (B : HermitianMat d ℂ),
        (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val B =
          ∑ k : d, p k * (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val B := by
      intro B
      simp_rw [weightedReplayState_exp_val]
      have hint_k : ∀ k : d, IntervalIntegrable
          (fun t => p k * (w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B)) volume 0 1 := fun k => by
        have hc : Continuous (fun t => (reducedDataState F A u (MState.pure (φ k)) t).exp_val B) := by
          change Continuous (fun t => (((reducedDataState F A u (MState.pure (φ k)) t).m * B.mat).trace).re)
          refine Complex.continuous_re.comp ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            (continuous_reducedDataState_entry F A u (MState.pure (φ k)) x y).mul continuous_const
        exact (hw_int.mul_continuousOn hc.continuousOn).const_mul (p k)
      have hpull : ∑ k : d, p k * ∫ t in (0 : ℝ)..1, w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B =
          ∫ t in (0 : ℝ)..1, ∑ k : d, p k * (w t * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B) := by
        simp_rw [← intervalIntegral.integral_const_mul]
        exact (intervalIntegral.integral_finsetSum (fun k _ => hint_k k)).symm
      rw [hpull]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hlin_t : (reducedDataState F A u ω t).exp_val B =
          ∑ k : d, p k * (reducedDataState F A u (MState.pure (φ k)) t).exp_val B := by
        change ((reducedDataState F A u ω t).m * B.mat).trace.re = _
        rw [reducedDataState_eq_avg, hω_decomp]
        have hmat : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) •
            ∑ z : QubitVec M, unitaryEvol (branchH F A u z) t *
              (∑ k : d, (p k : ℂ) • (MState.pure (φ k)).m) *
              (unitaryEvol (branchH F A u z) t)ᴴ) * B.mat =
            ∑ k : d, (p k : ℂ) • ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ) •
              ∑ z : QubitVec M, unitaryEvol (branchH F A u z) t * (MState.pure (φ k)).m *
                (unitaryEvol (branchH F A u z) t)ᴴ) * B.mat) := by
          simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.sum_mul, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun z _ => by rw [Matrix.smul_mul, smul_comm]
        rw [hmat, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 1; change _ = ((reducedDataState F A u (MState.pure (φ k)) t).m * B.mat).trace.re
        rw [reducedDataState_eq_avg]
      rw [hlin_t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hω_exp : ω.exp_val F = ∑ k : d, p k * (MState.pure (φ k)).exp_val F := by
      change (ω.m * F.mat).trace.re = _
      rw [hω_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    rw [hlin_exp F, hω_exp, ← Finset.sum_sub_distrib]
    calc |∑ k : d, (p k * (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val F -
            p k * (MState.pure (φ k)).exp_val F)|
        ≤ ∑ k : d, |p k * ((weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val F -
            (MState.pure (φ k)).exp_val F)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [← mul_sub]))
      _ ≤ ∑ k : d, p k * (u ^ 2 * ∑ i : Fin M,
            (weightedReplayState w hw_nn hw_int hw_sum F A u (MState.pure (φ k))).exp_val (A i ^ 2)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hp_nn k)]
          exact mul_le_mul_of_nonneg_left (hpure A (φ k)) (hp_nn k)
      _ = u ^ 2 * ∑ i : Fin M, (weightedReplayState w hw_nn hw_int hw_sum F A u ω).exp_val (A i ^ 2) := by
          simp_rw [hlin_exp, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  set σ := weightedReplayState w hw_nn hw_int hw_sum F R u ω
  let m : Fin M → ℝ := fun i => σ.exp_val (R i)
  let A : Fin M → HermitianMat d ℂ := fun i => R i - m i • (1 : HermitianMat d ℂ)
  have hshift_state : weightedReplayState w hw_nn hw_int hw_sum F A u ω = σ := by
    apply MState.ext_m; ext x y
    change ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F A u ω t).m x y =
      ∫ t in (0 : ℝ)..1, (w t : ℂ) * (reducedDataState F R u ω t).m x y
    exact intervalIntegral.integral_congr fun t _ => by
      rw [reducedDataState_shift_eq F R u m ω t]
  have hbase := huncentered A
  rw [hshift_state] at hbase
  refine hbase.trans (le_of_eq ?_)
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hsq : A i ^ 2 = R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • (1 : HermitianMat d ℂ) := by
    apply Subtype.ext
    change (A i ^ 2).mat = (R i ^ 2 - (2 * m i) • R i + (m i ^ 2) • (1 : HermitianMat d ℂ)).mat
    dsimp only [A]
    rw [HermitianMat.mat_pow, sq, HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_sub,
      HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one,
      HermitianMat.mat_pow, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext a b; simp [Complex.real_smul]; ring
  rw [hsq, MState.exp_val_add, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_smul,
    MState.exp_val_one]
  dsimp only [m]; ring

/-- Discontinuous nonincreasing step density `w(t) = 2 · 1_{[0, 1/2]}(t)` on `[0, 1]`. -/
def stepHalfDensity (t : ℝ) : ℝ :=
  if t ≤ (1 / 2 : ℝ) then 2 else 0

lemma stepHalfDensity_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ stepHalfDensity t := fun t _ => by
  unfold stepHalfDensity; split_ifs <;> norm_num

lemma stepHalfDensity_antitoneOn : AntitoneOn stepHalfDensity (Icc 0 1) := by
  intro a _ b _ hab
  unfold stepHalfDensity
  split_ifs with hb ha
  · exact le_rfl
  · linarith
  · norm_num
  · exact le_rfl

lemma stepHalfDensity_intervalIntegrable : IntervalIntegrable stepHalfDensity volume 0 1 := by
  have heq : stepHalfDensity = (Iic (1 / 2 : ℝ)).indicator (fun _ => (2 : ℝ)) := by
    funext t; unfold stepHalfDensity; simp [Set.indicator_apply]
  rw [heq]
  have h1 : IntegrableOn ((Iic (1 / 2 : ℝ)).indicator (fun _ : ℝ => (2 : ℝ))) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_const (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ)) (μ := volume)).1.indicator
      measurableSet_Iic
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1

lemma stepHalfDensity_integral_eq_one : ∫ t in (0 : ℝ)..1, stepHalfDensity t = 1 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := 1) (μ := volume)
    (stepHalfDensity_intervalIntegrable.mono_set (by
      intro x hx; rw [uIcc_of_le (by norm_num)] at hx; rw [uIcc_of_le zero_le_one]
      exact ⟨hx.1, by linarith [hx.2]⟩))
    (stepHalfDensity_intervalIntegrable.mono_set (by
      intro x hx; rw [uIcc_of_le (by norm_num)] at hx; rw [uIcc_of_le zero_le_one]
      exact ⟨by linarith [hx.1], hx.2⟩))
  rw [← hsplit]
  have h1 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), stepHalfDensity t = 1 := by
    have hc : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), stepHalfDensity t = ∫ _t in (0 : ℝ)..(1 / 2 : ℝ), (2 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by norm_num)] at ht
        unfold stepHalfDensity
        exact ite_eq_left_iff.mpr fun h => absurd ht.2 h
    rw [hc, intervalIntegral.integral_const]; norm_num
  have h2 : ∫ t in (1 / 2 : ℝ)..1, stepHalfDensity t = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    unfold stepHalfDensity
    exact ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr ht.1)
  rw [h1, h2, add_zero]

lemma stepHalfDensity_not_continuousAt : ¬ ContinuousAt stepHalfDensity (1 / 2 : ℝ) := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont 1 zero_lt_one
  have hmem : dist ((1 / 2 : ℝ) + δ / 2) (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hbad := h hmem
  have hval1 : stepHalfDensity ((1 / 2 : ℝ) + δ / 2) = 0 := by
    unfold stepHalfDensity; exact ite_eq_right_iff.mpr fun hle => by linarith
  have hval2 : stepHalfDensity (1 / 2 : ℝ) = 2 := by
    unfold stepHalfDensity; exact ite_eq_left_iff.mpr fun hnot => absurd le_rfl hnot
  rw [hval1, hval2, Real.dist_eq] at hbad
  norm_num at hbad

/-- Concrete check of `STOP` (Lemma A.2): the discontinuous step density `stepHalfDensity`
    is not continuous at `1 / 2` (so continuous-density conservation cannot accept it), yet
    `lem_conservation_any_nonincreasing_density` yields exact field conservation directly. -/
theorem check_stop_step_density_half {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    ¬ ContinuousAt stepHalfDensity (1 / 2 : ℝ) ∧
    let σ := weightedReplayState stepHalfDensity stepHalfDensity_nonneg
      stepHalfDensity_intervalIntegrable stepHalfDensity_integral_eq_one F R u ω
    |σ.exp_val F - ω.exp_val F| ≤
      u ^ 2 * ∑ i : Fin M, (σ.exp_val (R i ^ 2) - (σ.exp_val (R i)) ^ 2) :=
  ⟨stepHalfDensity_not_continuousAt,
    lem_conservation_any_nonincreasing_density stepHalfDensity
      stepHalfDensity_nonneg stepHalfDensity_antitoneOn
      stepHalfDensity_intervalIntegrable stepHalfDensity_integral_eq_one F R u ω⟩

end StopClosures

/-! ## Section 3 (`PUBLIC` Part A): Measurable Lemma D.2 (`lem_gain_measurable`) -/

section PublicInfoGain

/-- Elementary `L²(μ)` Cauchy–Schwarz: if `(a ω)² ≤ C * q ω * g ω` pointwise with `q, g ≥ 0`,
    then `(∫ a ∂μ)² ≤ C * (∫ q ∂μ) * (∫ g ∂μ)`. -/
lemma integral_sq_le_mul_of_pointwise_sq {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {a q g : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (ha_int : Integrable a μ) (hq_int : Integrable q μ) (hg_int : Integrable g μ)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hpt : ∀ ω, (a ω) ^ 2 ≤ C * q ω * g ω) :
    (∫ ω, a ω ∂μ) ^ 2 ≤ C * (∫ ω, q ω ∂μ) * (∫ ω, g ω ∂μ) := by
  have hQ_nn : 0 ≤ ∫ ω, q ω ∂μ := integral_nonneg hq_nn
  have hG_nn : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg hg_nn
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (C * ∫ ω, q ω ∂μ) - 2 * t * (∫ ω, a ω ∂μ) + (∫ ω, g ω ∂μ) := by
    intro t
    have hpt_t : ∀ ω, 0 ≤ t ^ 2 * (C * q ω) - 2 * t * a ω + g ω := by
      intro ω
      have h1 : (t * a ω) ^ 2 ≤ (t ^ 2 * (C * q ω)) * g ω := by
        calc (t * a ω) ^ 2 = t ^ 2 * (a ω) ^ 2 := by ring
          _ ≤ t ^ 2 * (C * q ω * g ω) := mul_le_mul_of_nonneg_left (hpt ω) (sq_nonneg t)
          _ = (t ^ 2 * (C * q ω)) * g ω := by ring
      have hnn1 : 0 ≤ t ^ 2 * (C * q ω) := mul_nonneg (sq_nonneg t) (mul_nonneg hC (hq_nn ω))
      have hsq := sq_nonneg (Real.sqrt (t ^ 2 * (C * q ω)) - Real.sqrt (g ω))
      have hsqrt_le : |t * a ω| ≤ Real.sqrt (t ^ 2 * (C * q ω)) * Real.sqrt (g ω) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
        exact Real.sqrt_le_sqrt h1
      have hle_abs : t * a ω ≤ |t * a ω| := le_abs_self _
      rw [sub_sq, Real.sq_sqrt hnn1, Real.sq_sqrt (hg_nn ω)] at hsq
      linarith
    have h0 : 0 ≤ ∫ ω, (t ^ 2 * (C * q ω) - 2 * t * a ω + g ω) ∂μ :=
      MeasureTheory.integral_nonneg (μ := μ) hpt_t
    have h1 : Integrable (fun ω => t ^ 2 * (C * q ω)) μ := (hq_int.const_mul C).const_mul (t ^ 2)
    have h2 : Integrable (fun ω => 2 * t * a ω) μ := ha_int.const_mul (2 * t)
    rw [integral_add (f := fun ω => t ^ 2 * (C * q ω) - 2 * t * a ω) (g := g) (h1.sub h2) hg_int,
      integral_sub (f := fun ω => t ^ 2 * (C * q ω)) (g := fun ω => 2 * t * a ω) h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul] at h0
    linarith
  set A := C * ∫ ω, q ω ∂μ
  set B := ∫ ω, a ω ∂μ
  set G := ∫ ω, g ω ∂μ
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h := hquad ((G + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at h
      have hsimp : 2 * ((G + 1) / (2 * B)) * B = G + 1 := by field_simp [hne]
      linarith
    rw [hB0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg hC hQ_nn) hG_nn
  · have hA_pos : 0 < A := lt_of_le_of_ne (mul_nonneg hC hQ_nn) (Ne.symm hA0)
    have h := hquad (B / A)
    have hmul := mul_le_mul_of_nonneg_left h hA_pos.le
    have hid : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + G) = A * G - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    rw [mul_zero, hid] at hmul
    linarith

/-- **Lemma D.2, Assertion 2 (Measurable Public-Data Information–Rademacher Bound)**:
    Lifts `lem_gain_information_rademacher` to any measurable probability space `(Ω, μ)`. -/
theorem lem_gain_information_rademacher_measurable {k r : ℕ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (τ : ∀ ω j, SignVec k → MState (d ω j))
    (c : Ω → Fin k → ℝ)
    (Q : ∀ ω, Matrix (ReplayReg (d ω) r) (ReplayReg (d ω) r) ℂ)
    (hQ : ∀ ω, (Q ω)ᴴ = Q ω)
    (ha_int : Integrable (fun ω =>
      ∑ s : SignVec k, (uniformSigns k s : ℝ) * (∑ a : Fin k, c ω a * signCoord a s) *
        ((replayPrefix (τ ω) r s).m * Q ω).trace.re) μ)
    (hb_int : Integrable (fun ω =>
      ∑ s : SignVec k, (uniformSigns k s : ℝ) *
        ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) μ)
    (hc_int : Integrable (fun ω =>
      ∑ j ∈ Finset.range r, replayGamma (uniformSigns k) (τ ω) j
        (fun s => ∑ a : Fin k, c ω a * signCoord a s)) μ) :
    let p := uniformSigns k
    let x : Ω → SignVec k → ℝ := fun ω s => ∑ a : Fin k, c ω a * signCoord a s
    (∫ ω, ∑ s : SignVec k, (p s : ℝ) * x ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re ∂μ) ^ 2 ≤
      4 * Real.exp 8 *
        (∫ ω, ∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re ∂μ) *
        (∫ ω, ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (x ω) ∂μ) := by
  intro p x
  have hpt : ∀ ω : Ω,
      (∑ s : SignVec k, (p s : ℝ) * x ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re) ^ 2 ≤
      4 * Real.exp 8 *
        (∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) *
        (∑ j ∈ Finset.range r, replayGamma p (τ ω) j (x ω)) := fun ω => by
    have h1 := lem_gain_information_rademacher (r := r) (ProbDistribution.constant ())
      (fun _ => τ ω) (fun _ => c ω) (fun _ => Q ω) (fun _ => hQ ω)
    simpa [ProbDistribution.constant, p, x] using h1
  have hq_nn : ∀ ω : Ω,
      0 ≤ ∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re := fun ω =>
    Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) (by
      have hpsd : (Q ω * Q ω).PosSemidef := by
        rw [← hQ ω]; nth_rw 2 [hQ ω]; exact Matrix.posSemidef_conjTranspose_mul_self (Q ω)
      let QM : HermitianMat (ReplayReg (d ω) r) ℂ := ⟨Q ω * Q ω, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
      have hM : 0 ≤ ⟪(replayPrefix (τ ω) r s).M, QM⟫ :=
        HermitianMat.inner_ge_zero (replayPrefix (τ ω) r s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
      rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM
      exact hM)
  have hg_nn : ∀ ω : Ω, 0 ≤ ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (x ω) := fun ω =>
    Finset.sum_nonneg fun j _ => (lem_gain_quad_form p _ _).2.1.nonneg (x ω)
  exact integral_sq_le_mul_of_pointwise_sq μ (by positivity) ha_int hb_int hc_int hq_nn hg_nn hpt

/-- **Lemma D.2, Assertion 3a (Measurable Public-Data Holevo Gain Bound)**:
    Lifts `lem_gain_holevo_bound` to any measurable probability space `(Ω, μ)`. -/
theorem lem_gain_holevo_bound_measurable {k : ℕ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d_prev dB : Ω → Type}
    [∀ ω, Fintype (d_prev ω)] [∀ ω, DecidableEq (d_prev ω)]
    [∀ ω, Fintype (dB ω)] [∀ ω, DecidableEq (dB ω)]
    (p : ProbDistribution (SignVec k))
    (τ_prev : ∀ ω, SignVec k → MState (d_prev ω))
    (τ_B : ∀ ω, SignVec k → MState (dB ω))
    (hL_int : Integrable (fun ω => ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a)) μ)
    (hR_int : Integrable (fun ω => WUP.InfoGain.holevoInfo p (τ_B ω)) μ) :
    ∫ ω, ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) ∂μ ≤
      (3 / Real.pi) * ∫ ω, WUP.InfoGain.holevoInfo p (τ_B ω) ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono hL_int (hR_int.const_mul (3 / Real.pi)) fun ω => ?_
  have h1 := lem_gain_holevo_bound (ProbDistribution.constant ()) p (fun _ => τ_prev ω) (fun _ => τ_B ω)
  simpa [ProbDistribution.constant] using h1

/-- **Lemma D.2, Assertion 3b (Measurable Public-Data Entropy-Prediction Bound)**:
    Lifts `lem_gain_entropy_prediction` to any measurable probability space `(Ω, μ)`. -/
theorem lem_gain_entropy_prediction_measurable {k : ℕ}
    {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι]
    {d_prev dB : Ω → Type}
    [∀ ω, Fintype (d_prev ω)] [∀ ω, DecidableEq (d_prev ω)]
    [∀ ω, Fintype (dB ω)] [∀ ω, DecidableEq (dB ω)]
    (p : ProbDistribution (SignVec k))
    (τ_prev : ∀ ω, SignVec k → MState (d_prev ω))
    (σ₀ : ∀ ω, MState (dB ω))
    (H₀ : ∀ ω, HermitianMat (dB ω) ℂ)
    (lam : ℝ)
    (x : Ω → ι → SignVec k → ℝ)
    (T : ∀ ω, ι → HermitianMat (dB ω) ℂ)
    (hG_int : Integrable (fun ω =>
      let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
      ∑ a : Fin k, ∫ t in (0 : ℝ)..1,
        replayGain p (τ_prev ω) (fun s => evolveState (H_s s) t (σ₀ ω)) (signCoord a)) μ)
    (hE_int : Integrable (fun ω =>
      let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
      ∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
        ((evolveState (H_s s) t (σ₀ ω)).m * ((T ω i).mat * (T ω i).mat)).trace.re) μ)
    (hΓ_int : Integrable (fun ω =>
      let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
      ∑ i : ι, ∫ t in (0 : ℝ)..1,
        replayGain p (τ_prev ω) (fun s => evolveState (H_s s) t (σ₀ ω)) (x ω i)) μ) :
    let H_s : ∀ ω, SignVec k → HermitianMat (dB ω) ℂ :=
      fun ω s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
    let τ_B : ∀ ω, ℝ → SignVec k → MState (dB ω) :=
      fun ω t s => evolveState (H_s ω s) t (σ₀ ω)
    let G_j : ℝ := ∫ ω, (∑ a : Fin k, ∫ t in (0 : ℝ)..1,
      replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)) ∂μ
    let E_j : ℝ := ∫ ω, (∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re) ∂μ
    let Γ_x : ℝ := ∫ ω, (∑ i : ι, ∫ t in (0 : ℝ)..1,
      replayGain p (τ_prev ω) (τ_B ω t) (x ω i)) ∂μ
    G_j ≤ 2 * Real.sqrt 3 * |lam| * Real.sqrt (E_j * Γ_x) := by
  intro H_s τ_B G_j E_j Γ_x
  have hG_nn : 0 ≤ G_j := integral_nonneg fun ω => Finset.sum_nonneg fun a _ =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      (lem_gain_quad_form p (τ_prev ω) (τ_B ω t)).2.1.nonneg (signCoord a)
  have hE_nn : ∀ ω, 0 ≤ ∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re := fun ω =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg p s) (by
        have hpsd : ((T ω i).mat * (T ω i).mat).PosSemidef := by
          nth_rw 1 [← (T ω i).H]; exact Matrix.posSemidef_conjTranspose_mul_self (T ω i).mat
        let TM : HermitianMat (dB ω) ℂ := ⟨(T ω i).mat * (T ω i).mat, by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hpsd.isHermitian.eq⟩
        have hM : 0 ≤ ⟪(τ_B ω t s).M, TM⟫ :=
          HermitianMat.inner_ge_zero (τ_B ω t s).nonneg (HermitianMat.zero_le_iff.mpr hpsd)
        rw [HermitianMat.inner_eq_re_trace, RCLike.re_to_complex] at hM; exact hM)
  have hΓ_nn : ∀ ω, 0 ≤ ∑ i : ι, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i) := fun ω =>
    Finset.sum_nonneg fun i _ => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      (lem_gain_quad_form p (τ_prev ω) (τ_B ω t)).2.1.nonneg (x ω i)
  have hpt_sq : ∀ ω : Ω,
      (∑ a : Fin k, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)) ^ 2 ≤
      (12 * lam ^ 2) *
        (∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re) *
        (∑ i : ι, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)) := fun ω => by
    have h1 := (lem_gain_entropy_prediction (ProbDistribution.constant ()) p
      (fun _ => τ_prev ω) (fun _ => σ₀ ω) (fun _ => H₀ ω) lam (fun _ => x ω) (fun _ => T ω)).2
    have hconst : (ProbDistribution.constant () default : ℝ) = 1 := by
      simp [ProbDistribution.constant]
    simp only [Finset.univ_unique, Finset.sum_singleton, hconst, one_mul] at h1
    have hGω_nn : 0 ≤ ∑ a : Fin k, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a) :=
      Finset.sum_nonneg fun a _ => intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        (lem_gain_quad_form p (τ_prev ω) (τ_B ω t)).2.1.nonneg (signCoord a)
    have hsq := pow_le_pow_left₀ hGω_nn h1 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs,
      Real.sq_sqrt (mul_nonneg (hE_nn ω) (hΓ_nn ω))] at hsq
    linarith
  have hcs := integral_sq_le_mul_of_pointwise_sq μ (by positivity : 0 ≤ 12 * lam ^ 2)
    hG_int hE_int hΓ_int hE_nn hΓ_nn hpt_sq
  change G_j ^ 2 ≤ 12 * lam ^ 2 * E_j * Γ_x at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hG_nn] at hsqrt
  refine hsqrt.trans (le_of_eq ?_)
  have hrew : 12 * lam ^ 2 * E_j * Γ_x = (2 * Real.sqrt 3 * |lam|) ^ 2 * (E_j * Γ_x) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs]; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- Pointwise single-stop target-update inequality for candidate predictor `P_old ⊗ 1 + 1 ⊗ U`. -/
lemma pgmRisk_target_update_pointwise_pub {S d_old dB : Type} [Fintype S]
    [Fintype d_old] [DecidableEq d_old] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution S) (oldState : S → MState d_old) (τ_B : S → MState dB)
    (U : Matrix dB dB ℂ) (hU : Uᴴ = U) (x y : S → ℝ) :
    let newState : S → MState (d_old × dB) := fun s => oldState s ⊗ᴹ τ_B s
    pgmRisk p newState (fun s => x s + y s) ≤
      pgmRisk p oldState x +
      ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∑ s : S, (p s : ℝ) *
          (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re)) +
      ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
  intro newState
  have hθ_bound : ∀ θ : ℝ,
      pairNormSq p newState
          (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                     (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2)) ≤
        pairNormSq p oldState
          (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                     (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2)) +
        ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re) +
        ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re := by
    intro θ
    let Pold := optPred p oldState θ x
    let I_old : Matrix d_old d_old ℂ := 1
    let I_B : Matrix dB dB ℂ := 1
    let Qcand : Matrix (d_old × dB) (d_old × dB) ℂ := Pold ⊗ₖ I_B + I_old ⊗ₖ U
    have hmin := (adjoint_pair_normal_eq p newState θ (fun t => x t + y t)).2.2.2 Qcand
    have hle_cand : pairNormSq p newState
        (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                   (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2)) ≤
        pairNormSq p newState
        (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ Qcand s).1,
                   (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ Qcand s).2)) := by
      linarith [pairNormSq_nonneg p newState (J_theta θ (optPred p newState θ (fun t => x t + y t) - Qcand))]
    let A : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
      fun s => (((J_theta_target θ x s).1 - (J_theta θ Pold s).1) ⊗ₖ I_B,
                ((J_theta_target θ x s).2 - (J_theta θ Pold s).2) ⊗ₖ I_B)
    let B : S → Matrix (d_old × dB) (d_old × dB) ℂ × Matrix (d_old × dB) (d_old × dB) ℂ :=
      fun s => (I_old ⊗ₖ ((Real.sin θ : ℂ) • ((y s : ℂ) • I_B - U)),
                I_old ⊗ₖ ((Real.cos θ : ℂ) • ((y s : ℂ) • I_B - U)))
    have hsplit : (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ Qcand s).1,
                             (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ Qcand s).2)) =
        fun s => ((A s).1 + (B s).1, (A s).2 + (B s).2) := by
      funext s
      ext i j <;> (
        simp only [A, B, Qcand, I_old, I_B, J_theta_target, J_theta, hU, Matrix.conjTranspose_add,
          Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          smul_eq_mul, Prod.ext_iff]
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, mul_one, one_mul,
            mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] <;>
          (push_cast; ring))
    have hexp : pairNormSq p newState (fun s => ((A s).1 + (B s).1, (A s).2 + (B s).2)) =
        pairNormSq p newState A + 2 * pairInner p newState A B + pairNormSq p newState B := by
      unfold pairNormSq
      rw [pairInner_add_left, pairInner_add_right, pairInner_add_right, pairInner_symm p newState B A]
      ring
    have hA_norm : pairNormSq p newState A = pairNormSq p oldState
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Pold s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Pold s).2)) := by
      unfold pairNormSq
      let U0 : S → Matrix d_old d_old ℂ × Matrix d_old d_old ℂ :=
        fun s => ((J_theta_target θ x s).1 - (J_theta θ Pold s).1,
                  (J_theta_target θ x s).2 - (J_theta θ Pold s).2)
      have hA_eq : A = fun s => ((U0 s).1 ⊗ₖ I_B, (U0 s).2 ⊗ₖ I_B) := rfl
      rw [hA_eq, pairInner_tensor_right]
      congr 1; funext s; exact MState.traceRight_prod_eq (oldState s) (τ_B s)
    have hB_norm : pairNormSq p newState B =
        ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • I_B) * (U - (y s : ℂ) • I_B))).trace.re := by
      unfold pairNormSq pairInner
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hcomp : ∀ c : ℝ,
          ((newState s).m * (I_old ⊗ₖ ((c : ℂ) • ((y s : ℂ) • I_B - U)))ᴴ *
            (I_old ⊗ₖ ((c : ℂ) • ((y s : ℂ) • I_B - U)))).trace.re =
          c ^ 2 * ((τ_B s).m * ((U - (y s : ℂ) • I_B) * (U - (y s : ℂ) • I_B))).trace.re := by
        intro c
        change (((oldState s).m ⊗ₖ (τ_B s).m) * (I_old ⊗ₖ ((c : ℂ) • ((y s : ℂ) • I_B - U)))ᴴ *
            (I_old ⊗ₖ ((c : ℂ) • ((y s : ℂ) • I_B - U)))).trace.re = _
        have hdiffH : ((y s : ℂ) • I_B - U)ᴴ = (y s : ℂ) • I_B - U := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            show I_Bᴴ = I_B from Matrix.conjTranspose_one, hU,
            Complex.star_def, Complex.conj_ofReal]
        have hsq_eq : ((y s : ℂ) • I_B - U) * ((y s : ℂ) • I_B - U) =
            (U - (y s : ℂ) • I_B) * (U - (y s : ℂ) • I_B) := by
          rw [← neg_sub U ((y s : ℂ) • I_B), Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [Matrix.conjTranspose_kronecker, show I_oldᴴ = I_old from Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, hdiffH, Complex.star_def, Complex.conj_ofReal,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          show (oldState s).m * I_old = (oldState s).m from Matrix.mul_one _,
          show (oldState s).m * I_old = (oldState s).m from Matrix.mul_one _,
          Matrix.trace_kronecker, (oldState s).tr', one_mul]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, hsq_eq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
        ring
      change ((newState s).m * (B s).1ᴴ * (B s).1).trace.re +
          ((newState s).m * (B s).2ᴴ * (B s).2).trace.re = _
      dsimp only [B]
      rw [hcomp (Real.sin θ), hcomp (Real.cos θ)]
      linear_combination ((τ_B s).m * ((U - (y s : ℂ) • I_B) * (U - (y s : ℂ) • I_B))).trace.re *
        Real.sin_sq_add_cos_sq θ
    have hAB_inner : 2 * pairInner p newState A B =
        ∑ s : S, (p s : ℝ) * (2 * (x s - ((oldState s).m * Pold).trace.re)) *
          (y s - ((τ_B s).m * U).trace.re) := by
      unfold pairInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have htrB : ((τ_B s).m * ((y s : ℂ) • I_B - U)).trace =
          (((y s - ((τ_B s).m * U).trace.re) : ℝ) : ℂ) := by
        have him : ((τ_B s).m * U).trace.im = 0 := by
          have hτH : (τ_B s).mᴴ = (τ_B s).m := (τ_B s).M.H
          have hc : star ((τ_B s).m * U).trace = ((τ_B s).m * U).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hτH, hU,
              Matrix.trace_mul_comm]
          have := congrArg Complex.im hc
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        rw [Matrix.mul_sub, Matrix.mul_smul, show (τ_B s).m * I_B = (τ_B s).m from Matrix.mul_one _,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, (τ_B s).tr', mul_one]
        exact Complex.ext (by simp) (by simp [him])
      have h1 : ((newState s).m * (A s).1ᴴ * (B s).1).trace.re =
          (Real.sin θ) ^ 2 * (x s - ((oldState s).m * Pold).trace.re) *
            (y s - ((τ_B s).m * U).trace.re) := by
        have hA1 : (A s).1 = ((Real.sin θ : ℂ) • ((x s : ℂ) • I_old - Pold)) ⊗ₖ I_B := by
          dsimp only [A, J_theta_target, J_theta, I_old]
          congr 1; rw [Complex.ofReal_mul, smul_sub, smul_smul]
        rw [hA1]
        change (((oldState s).m ⊗ₖ (τ_B s).m) *
            (((Real.sin θ : ℂ) • ((x s : ℂ) • I_old - Pold)) ⊗ₖ I_B)ᴴ *
            (I_old ⊗ₖ ((Real.sin θ : ℂ) • ((y s : ℂ) • I_B - U)))).trace.re = _
        rw [Matrix.conjTranspose_kronecker, show I_Bᴴ = I_B from Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          show (τ_B s).m * I_B = (τ_B s).m from Matrix.mul_one _,
          show (oldState s).m * ((Real.sin θ : ℂ) • ((x s : ℂ) • I_old - Pold)ᴴ) * I_old =
            (oldState s).m * ((Real.sin θ : ℂ) • ((x s : ℂ) • I_old - Pold)ᴴ) from Matrix.mul_one _,
          Matrix.trace_kronecker, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htrB]
        have htrA : ((oldState s).m * ((x s : ℂ) • I_old - Pold)ᴴ).trace.re =
            x s - ((oldState s).m * Pold).trace.re := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            show I_oldᴴ = I_old from Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
            Matrix.mul_sub, Matrix.mul_smul, show (oldState s).m * I_old = (oldState s).m from Matrix.mul_one _,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, (oldState s).tr', mul_one,
            Complex.sub_re, Complex.ofReal_re]
          have hP : ((oldState s).m * Poldᴴ).trace = star ((oldState s).m * Pold).trace := by
            have hH : (oldState s).mᴴ = (oldState s).m := (oldState s).M.H
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH, Matrix.trace_mul_comm]
          rw [hP, Complex.star_def, Complex.conj_re]
        have hmul_re : ((Real.sin θ : ℂ) * ((oldState s).m * ((x s : ℂ) • I_old - Pold)ᴴ).trace *
            ((Real.sin θ : ℂ) * ((y s - ((τ_B s).m * U).trace.re : ℝ) : ℂ))).re =
            (Real.sin θ) ^ 2 * ((oldState s).m * ((x s : ℂ) • I_old - Pold)ᴴ).trace.re *
              (y s - ((τ_B s).m * U).trace.re) := by
          have hrew : (Real.sin θ : ℂ) * ((oldState s).m * ((x s : ℂ) • I_old - Pold)ᴴ).trace *
              ((Real.sin θ : ℂ) * ((y s - ((τ_B s).m * U).trace.re : ℝ) : ℂ)) =
              (((Real.sin θ) ^ 2 * (y s - ((τ_B s).m * U).trace.re) : ℝ) : ℂ) *
                ((oldState s).m * ((x s : ℂ) • I_old - Pold)ᴴ).trace := by push_cast; ring
          rw [hrew, Complex.re_ofReal_mul]; ring
        rw [hmul_re, htrA]
      have h2 : ((newState s).m * (A s).2ᴴ * (B s).2).trace.re =
          (Real.cos θ) ^ 2 * (x s - ((oldState s).m * Pold).trace.re) *
            (y s - ((τ_B s).m * U).trace.re) := by
        have hA2 : (A s).2 = ((Real.cos θ : ℂ) • ((x s : ℂ) • I_old - Poldᴴ)) ⊗ₖ I_B := by
          dsimp only [A, J_theta_target, J_theta, I_old]
          congr 1; rw [Complex.ofReal_mul, smul_sub, smul_smul]
        rw [hA2]
        change (((oldState s).m ⊗ₖ (τ_B s).m) *
            (((Real.cos θ : ℂ) • ((x s : ℂ) • I_old - Poldᴴ)) ⊗ₖ I_B)ᴴ *
            (I_old ⊗ₖ ((Real.cos θ : ℂ) • ((y s : ℂ) • I_B - U)))).trace.re = _
        rw [Matrix.conjTranspose_kronecker, show I_Bᴴ = I_B from Matrix.conjTranspose_one,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          show (τ_B s).m * I_B = (τ_B s).m from Matrix.mul_one _,
          show (oldState s).m * ((Real.cos θ : ℂ) • ((x s : ℂ) • I_old - Poldᴴ)ᴴ) * I_old =
            (oldState s).m * ((Real.cos θ : ℂ) • ((x s : ℂ) • I_old - Poldᴴ)ᴴ) from Matrix.mul_one _,
          Matrix.trace_kronecker, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, htrB]
        have htrA : ((oldState s).m * ((x s : ℂ) • I_old - Poldᴴ)ᴴ).trace.re =
            x s - ((oldState s).m * Pold).trace.re := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
            show I_oldᴴ = I_old from Matrix.conjTranspose_one,
            Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
            Matrix.mul_sub, Matrix.mul_smul, show (oldState s).m * I_old = (oldState s).m from Matrix.mul_one _,
            Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, (oldState s).tr', mul_one,
            Complex.sub_re, Complex.ofReal_re]
        have hmul_re : ((Real.cos θ : ℂ) * ((oldState s).m * ((x s : ℂ) • I_old - Poldᴴ)ᴴ).trace *
            ((Real.cos θ : ℂ) * ((y s - ((τ_B s).m * U).trace.re : ℝ) : ℂ))).re =
            (Real.cos θ) ^ 2 * ((oldState s).m * ((x s : ℂ) • I_old - Poldᴴ)ᴴ).trace.re *
              (y s - ((τ_B s).m * U).trace.re) := by
          have hrew : (Real.cos θ : ℂ) * ((oldState s).m * ((x s : ℂ) • I_old - Poldᴴ)ᴴ).trace *
              ((Real.cos θ : ℂ) * ((y s - ((τ_B s).m * U).trace.re : ℝ) : ℂ)) =
              (((Real.cos θ) ^ 2 * (y s - ((τ_B s).m * U).trace.re) : ℝ) : ℂ) *
                ((oldState s).m * ((x s : ℂ) • I_old - Poldᴴ)ᴴ).trace := by push_cast; ring
          rw [hrew, Complex.re_ofReal_mul]; ring
        rw [hmul_re, htrA]
      rw [h1, h2]
      linear_combination 2 * (p s : ℝ) * (x s - ((oldState s).m * Pold).trace.re) *
        (y s - ((τ_B s).m * U).trace.re) * Real.sin_sq_add_cos_sq θ
    rw [hsplit, hexp, hA_norm, hB_norm, hAB_inner] at hle_cand
    exact hle_cand
  have hcont_L : Continuous (fun θ : ℝ => pairNormSq p newState
      (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                 (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2))) := by
    have heq := funext fun θ => (adjoint_pair_normal_eq p newState θ (fun t => x t + y t)).2.2.1
    rw [heq]
    exact continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p newState _)).matrix_trace))
  have hcont_R1 : Continuous (fun θ : ℝ => pairNormSq p oldState
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
                 (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2))) := by
    have heq := funext fun θ => (adjoint_pair_normal_eq p oldState θ x).2.2.1
    rw [heq]
    exact continuous_const.sub (Complex.continuous_re.comp
      ((continuous_const.mul (optPred_continuous p oldState x)).matrix_trace))
  have hcont_R2 : Continuous (fun θ : ℝ => ∑ s : S, (p s : ℝ) *
      (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) * (y s - ((τ_B s).m * U).trace.re)) :=
    continuous_finsetSum Finset.univ fun s _ =>
      (continuous_const.mul (continuous_const.mul (continuous_const.sub
        (Complex.continuous_re.comp ((continuous_const.mul (optPred_continuous p oldState x)).matrix_trace))))).mul
          continuous_const
  let fR1 : ℝ → ℝ := fun θ => pairNormSq p oldState
    (fun s => ((J_theta_target θ x s).1 - (J_theta θ (optPred p oldState θ x) s).1,
               (J_theta_target θ x s).2 - (J_theta θ (optPred p oldState θ x) s).2))
  let fR2 : ℝ → ℝ := fun θ => ∑ s : S, (p s : ℝ) *
    (2 * (x s - ((oldState s).m * optPred p oldState θ x).trace.re)) * (y s - ((τ_B s).m * U).trace.re)
  let C_var : ℝ := ∑ s : S, (p s : ℝ) * ((τ_B s).m * ((U - (y s : ℂ) • 1) * (U - (y s : ℂ) • 1))).trace.re
  have hmono :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), pairNormSq p newState
        (fun s => ((J_theta_target θ (fun t => x t + y t) s).1 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).1,
                   (J_theta_target θ (fun t => x t + y t) s).2 - (J_theta θ (optPred p newState θ (fun t => x t + y t)) s).2))) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (fR1 θ + fR2 θ + C_var) :=
    intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le
      (hcont_L.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      (((hcont_R1.add hcont_R2).add (continuous_const (y := C_var))).intervalIntegrable (μ := volume) 0 (Real.pi / 2))
      fun θ _ => hθ_bound θ
  rw [intervalIntegral.integral_add (f := fun θ => fR1 θ + fR2 θ) (g := fun _ => C_var)
        ((hcont_R1.add hcont_R2).intervalIntegrable _ _) (intervalIntegrable_const (c := C_var)),
    intervalIntegral.integral_add (f := fR1) (g := fR2)
        (hcont_R1.intervalIntegrable _ _) (hcont_R2.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / Real.pi)
  rw [(two_kernels_pgm_identity p newState _).2, (two_kernels_pgm_identity p oldState x).2]
  have hpi : (2 / Real.pi) * (Real.pi / 2 * C_var) = C_var := by field_simp [Real.pi_pos.ne']
  dsimp only [fR1, fR2, C_var] at hmul hpi
  linarith

/-- Joint measurability of `pgmRisk` in any measurable parameter `a : α` whenever the
    matrix entries `(ρ a s).m i j` are measurable, proved via a countable dense infimum
    over `d → d → ℂ` (no constant-rank assumption needed). -/
lemma measurable_pgmRisk_of_measurable {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    {α : Type} [MeasurableSpace α]
    (p : ProbDistribution S)
    (ρ : α → S → MState d)
    (hρ_meas : ∀ s i j, Measurable (fun a => (ρ a s).m i j))
    (x : S → ℝ) :
    Measurable (fun a => pgmRisk p (ρ a) x) := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (d → d → ℂ)
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨seq, hseq_range⟩ := hD_count.exists_eq_range hD_ne
  let F : ℝ → (d → d → ℂ) → α → ℝ := fun θ P a =>
    pairNormSq p (ρ a) (fun s => ((J_theta_target θ x s).1 - (J_theta θ (Matrix.of P) s).1,
                                  (J_theta_target θ x s).2 - (J_theta θ (Matrix.of P) s).2))
  have hF_meas : ∀ P : d → d → ℂ, Measurable (fun aθ : α × ℝ => F aθ.2 P aθ.1) := fun P => by
    unfold F pairNormSq pairInner J_theta_target J_theta
    refine Finset.measurable_sum Finset.univ fun s _ => ?_
    refine measurable_const.mul (Measurable.add ?_ ?_) <;>
    · refine Complex.measurable_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ =>
          (Finset.measurable_sum Finset.univ fun k _ => ?_).mul ?_
      · refine ((hρ_meas s i k).comp measurable_fst).mul ?_
        simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        exact continuous_star.measurable.comp ((((Complex.measurable_ofReal.comp
          (by first | exact (Real.continuous_sin.measurable.comp measurable_snd).mul measurable_const
                    | exact (Real.continuous_cos.measurable.comp measurable_snd).mul measurable_const)).mul measurable_const).sub
          ((Complex.measurable_ofReal.comp
          (by first | exact Real.continuous_sin.measurable.comp measurable_snd
                    | exact Real.continuous_cos.measurable.comp measurable_snd)).mul measurable_const)))
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        exact (((Complex.measurable_ofReal.comp
          (by first | exact (Real.continuous_sin.measurable.comp measurable_snd).mul measurable_const
                    | exact (Real.continuous_cos.measurable.comp measurable_snd).mul measurable_const)).mul measurable_const).sub
          ((Complex.measurable_ofReal.comp
          (by first | exact Real.continuous_sin.measurable.comp measurable_snd
                    | exact Real.continuous_cos.measurable.comp measurable_snd)).mul measurable_const))
  have hopt_eq_iInf : ∀ (a : α) (θ : ℝ),
      pairNormSq p (ρ a) (fun s =>
        ((J_theta_target θ x s).1 - (J_theta θ (optPred p (ρ a) θ x) s).1,
         (J_theta_target θ x s).2 - (J_theta θ (optPred p (ρ a) θ x) s).2)) =
      ⨅ n : ℕ, F θ (seq n) a := by
    intro a θ
    have hcont_P : Continuous (fun P : d → d → ℂ => F θ P a) := by
      have hE : ∀ i j : d, Continuous (fun P : d → d → ℂ => P i j) := fun i j =>
        (continuous_apply j).comp (continuous_apply i)
      unfold F pairNormSq pairInner J_theta_target J_theta
      refine continuous_finsetSum Finset.univ fun s _ =>
        continuous_const.mul (Continuous.add ?_ ?_) <;>
      · refine Complex.continuous_re.comp ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
        refine continuous_finsetSum Finset.univ fun i _ =>
          continuous_finsetSum Finset.univ fun j _ =>
            (continuous_finsetSum Finset.univ fun k _ =>
              continuous_const.mul (continuous_star.comp
                (continuous_const.sub (continuous_const.mul
                  (by first | exact hE j k | exact continuous_star.comp (hE k j)))))).mul
              (continuous_const.sub (continuous_const.mul
                (by first | exact hE j i | exact continuous_star.comp (hE i j))))
    have hbdd : BddBelow (Set.range fun n : ℕ => F θ (seq n) a) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact pairNormSq_nonneg p (ρ a) _⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun n => ?_
      have hmin := (adjoint_pair_normal_eq p (ρ a) θ x).2.2.2 (Matrix.of (seq n))
      linarith [pairNormSq_nonneg p (ρ a) (J_theta θ (optPred p (ρ a) θ x - Matrix.of (seq n)))]
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      let P0 : d → d → ℂ := fun i j => optPred p (ρ a) θ x i j
      have hP0_eq : Matrix.of P0 = optPred p (ρ a) θ x := rfl
      let val0 : ℝ := F θ P0 a
      have hopen : IsOpen {P : d → d → ℂ | F θ P a < val0 + ε} :=
        isOpen_lt hcont_P continuous_const
      obtain ⟨P, hP_D, hP_lt⟩ := hD_dense.exists_mem_open hopen ⟨P0, show F θ P0 a < val0 + ε by linarith⟩
      rw [hseq_range] at hP_D
      obtain ⟨n, rfl⟩ := hP_D
      exact (ciInf_le hbdd n).trans (le_of_lt (by simpa [val0, F, hP0_eq] using hP_lt))
  have hmeas_prod : Measurable (fun aθ : α × ℝ =>
      pairNormSq p (ρ aθ.1) (fun s =>
        ((J_theta_target aθ.2 x s).1 - (J_theta aθ.2 (optPred p (ρ aθ.1) aθ.2 x) s).1,
         (J_theta_target aθ.2 x s).2 - (J_theta aθ.2 (optPred p (ρ aθ.1) aθ.2 x) s).2))) := by
    have heq : (fun aθ : α × ℝ =>
        pairNormSq p (ρ aθ.1) (fun s =>
          ((J_theta_target aθ.2 x s).1 - (J_theta aθ.2 (optPred p (ρ aθ.1) aθ.2 x) s).1,
           (J_theta_target aθ.2 x s).2 - (J_theta aθ.2 (optPred p (ρ aθ.1) aθ.2 x) s).2))) =
        fun aθ => ⨅ n : ℕ, F aθ.2 (seq n) aθ.1 := funext fun aθ => hopt_eq_iInf aθ.1 aθ.2
    rw [heq]
    exact Measurable.iInf fun n => hF_meas (seq n)
  have hpgm_eq : (fun a => pgmRisk p (ρ a) x) = fun a =>
      (2 / Real.pi) * ∫ θ in Ioc (0 : ℝ) (Real.pi / 2),
        pairNormSq p (ρ a) (fun s =>
          ((J_theta_target θ x s).1 - (J_theta θ (optPred p (ρ a) θ x) s).1,
           (J_theta_target θ x s).2 - (J_theta θ (optPred p (ρ a) θ x) s).2)) := by
    funext a
    rw [(two_kernels_pgm_identity p (ρ a) x).2,
      intervalIntegral.integral_of_le (half_pos Real.pi_pos).le]
  rw [hpgm_eq]
  exact measurable_const.mul (hmeas_prod.stronglyMeasurable.integral_prod_right').measurable

/-- **Lemma D.2, Assertion 4 (General Measurable Stop-Space & Measurable Test Target-Update Bound)**:
    For ANY measurable probability space `(T_stop, ν)` (`[MeasurableSpace T_stop] (ν : Measure T_stop)
    [IsProbabilityMeasure ν]`), ANY measurable family of replay states `τ_B : T_stop → SignVec k → MState dB`,
    and ANY measurable integrable Hermitian stop-dependent test `U : T_stop → Matrix dB dB ℂ` (with ZERO
    continuity hypothesis on `τ_B` or `U`!), if `∫ t, Tr(τ_B t s · U t) ∂ν = y_target s` for all `s`, then
    `∫ t, V_j(t; x + y_target) ∂ν ≤ V_{j-1}(x) + ∫ t, ∑ s, p_s Tr(τ_B t s · (U t - y_target s I)²) ∂ν`. -/
theorem lem_gain_target_update_measurable {k : ℕ} {T_stop d_prev dB : Type}
    [MeasurableSpace T_stop] (ν : Measure T_stop) [IsProbabilityMeasure ν]
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev)
    (τ_B : T_stop → SignVec k → MState dB)
    (hτ_meas : ∀ s x y, Measurable (fun t => (τ_B t s).m x y))
    (U : T_stop → Matrix dB dB ℂ)
    (hU_herm : ∀ t, (U t)ᴴ = U t)
    (x y_target : SignVec k → ℝ)
    (hU_mean_int : ∀ s : SignVec k, Integrable (fun t => ((τ_B t s).m * U t).trace.re) ν)
    (hU_var_int : Integrable (fun t => ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re) ν)
    (hunbiased : ∀ s : SignVec k, ∫ t, ((τ_B t s).m * U t).trace.re ∂ν = y_target s) :
    ∫ t, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y_target s) ∂ν ≤
      replayRisk p τ_prev x +
      ∫ t, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re ∂ν := by
  let μh : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμh_prob : IsProbabilityMeasure μh := ⟨by simp [μh, Real.volume_Ioc]⟩
  have hnew_meas : ∀ (s : SignVec k) (i j : QubitVec k × (d_prev × dB)),
      Measurable (fun ht : ℝ × T_stop =>
        (recState k ht.1 s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B ht.2 s)).m i j) := by
    intro s i j
    change Measurable (fun ht : ℝ × T_stop =>
      (recState k ht.1 s).m i.1 j.1 * ((τ_prev s).m i.2.1 j.2.1 * (τ_B ht.2 s).m i.2.2 j.2.2))
    have hrec_cont : Continuous (fun h : ℝ => (recState k h s).m i.1 j.1) :=
      (continuous_apply j.1).comp ((continuous_apply i.1).comp (continuous_recState_mat k s))
    exact (hrec_cont.measurable.comp measurable_fst).mul
      (measurable_const.mul ((hτ_meas s i.2.2 j.2.2).comp measurable_snd))
  let F_ht : ℝ × T_stop → ℝ := fun ht =>
    pgmRisk p (fun s => recState k ht.1 s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B ht.2 s)) (fun s => x s + y_target s)
  have hpgm_meas : Measurable F_ht :=
    measurable_pgmRisk_of_measurable p _ hnew_meas (fun s => x s + y_target s)
  let G_ht : ℝ × T_stop → ℝ := fun ht => 3 * ht.1 ^ 2 * F_ht ht
  have hG_int : Integrable G_ht (μh.prod ν) := by
    have hG_meas : Measurable G_ht :=
      (measurable_const.mul (measurable_fst.pow_const 2)).mul hpgm_meas
    refine Integrable.of_bound hG_meas.aestronglyMeasurable
      (3 * probExpect p (fun s => (x s + y_target s) ^ 2)) ?_
    have hmem : ∀ᵐ ht ∂(μh.prod ν), ht.1 ∈ Ioc (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem] with ht hht
    have hV_nn := pgmRisk_nonneg p (fun s => recState k ht.1 s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B ht.2 s))
      (fun s => x s + y_target s)
    have hV_le := pgmRisk_le_expect_sq p (fun s => recState k ht.1 s ⊗ᴹ (τ_prev s ⊗ᴹ τ_B ht.2 s))
      (fun s => x s + y_target s)
    have hh2 : ht.1 ^ 2 ≤ 1 := by nlinarith [hht.1, hht.2]
    have hE_nn : 0 ≤ probExpect p (fun s => (x s + y_target s) ^ 2) :=
      probExpect_nonneg p fun _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hV_nn)]
    nlinarith [sq_nonneg ht.1]
  have hfixed_h : ∀ h : ℝ,
      ∫ t, F_ht (h, t) ∂ν ≤
        pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x +
        ∫ t, ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re ∂ν := by
    intro h
    let oldS : SignVec k → MState (QubitVec k × d_prev) := fun s => recState k h s ⊗ᴹ τ_prev s
    let coeff_s : SignVec k → ℝ := fun s =>
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re))
    have hcross_eq : ∀ t : T_stop,
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∑ s : SignVec k, (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
            (y_target s - ((τ_B t s).m * U t).trace.re)) =
        ∑ s : SignVec k, coeff_s s * (y_target s - ((τ_B t s).m * U t).trace.re) := by
      intro t
      have hcont : ∀ s : SignVec k, IntervalIntegrable
          (fun θ : ℝ => (p s : ℝ) * (2 * (x s - ((oldS s).m * optPred p oldS θ x).trace.re)) *
            (y_target s - ((τ_B t s).m * U t).trace.re)) volume 0 (Real.pi / 2) := fun s =>
        ((continuous_const.mul (continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp
          ((continuous_const.mul (optPred_continuous p oldS x)).matrix_trace))))).mul
            continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum fun s _ => hcont s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [intervalIntegral.integral_mul_const]; dsimp only [coeff_s]; ring
    have hpt : ∀ t : T_stop,
        F_ht (h, t) ≤
          pgmRisk p oldS x +
          (∑ s : SignVec k, coeff_s s * (y_target s - ((τ_B t s).m * U t).trace.re)) +
          ∑ s : SignVec k, (p s : ℝ) *
            ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re := fun t => by
      dsimp only [F_ht]
      rw [pgmRisk_assoc p (recState k h) τ_prev (τ_B t), ← hcross_eq t]
      exact pgmRisk_target_update_pointwise_pub p oldS (τ_B t) (U t) (hU_herm t) x y_target
    have hint_L : Integrable (fun t : T_stop => F_ht (h, t)) ν := by
      have hm : Measurable (fun t : T_stop => F_ht (h, t)) :=
        hpgm_meas.comp ((measurable_const (a := h)).prodMk measurable_id)
      refine Integrable.of_bound hm.aestronglyMeasurable
        (probExpect p (fun s => (x s + y_target s) ^ 2)) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pgmRisk_nonneg _ _ _)]
      exact pgmRisk_le_expect_sq _ _ _
    let f1 : T_stop → ℝ := fun _ => pgmRisk p oldS x
    let f2 : T_stop → ℝ := fun t => ∑ s : SignVec k, coeff_s s * (y_target s - ((τ_B t s).m * U t).trace.re)
    let f3 : T_stop → ℝ := fun t => ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re
    have hint_cross : ∀ s : SignVec k,
        Integrable (fun t => coeff_s s * (y_target s - ((τ_B t s).m * U t).trace.re)) ν := fun s =>
      ((integrable_const (y_target s)).sub (hU_mean_int s)).const_mul (coeff_s s)
    have hf1_int : Integrable f1 ν := integrable_const _
    have hf2_int : Integrable f2 ν := integrable_finsetSum Finset.univ fun s _ => hint_cross s
    have hf3_int : Integrable f3 ν := hU_var_int
    have hmono : (∫ t, F_ht (h, t) ∂ν) ≤ ∫ t, (f1 t + f2 t + f3 t) ∂ν :=
      integral_mono hint_L ((hf1_int.add hf2_int).add hf3_int) hpt
    rw [integral_add (f := fun t => f1 t + f2 t) (g := f3) (hf1_int.add hf2_int) hf3_int,
      integral_add (f := f1) (g := f2) hf1_int hf2_int,
      integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun s _ => hint_cross s] at hmono
    have hcross0 : ∑ s : SignVec k, ∫ t, coeff_s s * (y_target s - ((τ_B t s).m * U t).trace.re) ∂ν = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [integral_const_mul, integral_sub (integrable_const _) (hU_mean_int s),
        integral_const, probReal_univ, one_smul, hunbiased s, sub_self, mul_zero]
    rw [hcross0, add_zero] at hmono
    exact hmono
  have hLHS_swap : ∫ t, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y_target s) ∂ν =
      ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * ∫ t, F_ht (h, t) ∂ν := by
    have hrew : (fun t => replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y_target s)) =
        fun t => ∫ h, G_ht (h, t) ∂μh := funext fun t => by
      unfold replayRisk; rw [intervalIntegral.integral_of_le zero_le_one]
    rw [hrew, ← integral_integral_swap (f := fun h t => G_ht (h, t)) hG_int,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun h _ => ?_
    dsimp only [G_ht]; rw [integral_const_mul]
  let C_var : ℝ := ∫ t, ∑ s : SignVec k, (p s : ℝ) *
    ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re ∂ν
  have hL_h_int : IntervalIntegrable (fun h => 3 * h ^ 2 * ∫ t, F_ht (h, t) ∂ν) volume 0 1 := by
    have h1 := hG_int.integral_prod_left
    have heq : (fun h => ∫ t, G_ht (h, t) ∂ν) =
        fun h => 3 * h ^ 2 * ∫ t, F_ht (h, t) ∂ν :=
      funext fun h => integral_const_mul (3 * h ^ 2) (fun t => F_ht (h, t))
    rw [heq] at h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1
  have hR_h_int : IntervalIntegrable (fun h =>
      3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x + 3 * h ^ 2 * C_var) volume 0 1 :=
    (intervalIntegrable_replayRisk_integrand p τ_prev x).add
      (((continuous_const.mul (continuous_pow 2)).mul continuous_const).intervalIntegrable 0 1)
  have hmono_h := intervalIntegral.integral_mono_on zero_le_one hL_h_int hR_h_int fun h _ => by
    have h1 := mul_le_mul_of_nonneg_left (hfixed_h h) (by positivity : (0 : ℝ) ≤ 3 * h ^ 2)
    linarith
  rw [intervalIntegral.integral_add
        (f := fun h => 3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) x)
        (g := fun h => 3 * h ^ 2 * C_var)
        (intervalIntegrable_replayRisk_integrand p τ_prev x)
        (((continuous_const.mul (continuous_pow 2)).mul continuous_const).intervalIntegrable 0 1),
    intervalIntegral.integral_mul_const] at hmono_h
  have h3h2 : ∫ h in (0 : ℝ)..1, (3 : ℝ) * h ^ 2 = 1 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  rw [h3h2, one_mul] at hmono_h
  rw [hLHS_swap]; exact hmono_h

/-- Public-averaged measurable target-update variance bound over any measurable probability space `(Ω, μ)`. -/
theorem lem_gain_target_update_public_measurable {k : ℕ}
    {Ω T_stop d_prev dB : Type}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace T_stop] (ν : Measure T_stop) [IsProbabilityMeasure ν]
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k))
    (τ_prev : Ω → SignVec k → MState d_prev)
    (τ_B : Ω → T_stop → SignVec k → MState dB)
    (hτ_meas : ∀ ω s x y, Measurable (fun t => (τ_B ω t s).m x y))
    (U : Ω → T_stop → Matrix dB dB ℂ)
    (hU_herm : ∀ ω t, (U ω t)ᴴ = U ω t)
    (x y_target : Ω → SignVec k → ℝ)
    (hU_mean_int : ∀ ω s, Integrable (fun t => ((τ_B ω t s).m * U ω t).trace.re) ν)
    (hU_var_int : ∀ ω, Integrable (fun t => ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B ω t s).m * ((U ω t - (y_target ω s : ℂ) • 1) * (U ω t - (y_target ω s : ℂ) • 1))).trace.re) ν)
    (hunbiased : ∀ ω s, ∫ t, ((τ_B ω t s).m * U ω t).trace.re ∂ν = y_target ω s)
    (hL_int : Integrable (fun ω =>
      ∫ t, replayRisk p (fun s => τ_prev ω s ⊗ᴹ τ_B ω t s) (fun s => x ω s + y_target ω s) ∂ν) μ)
    (hV_int : Integrable (fun ω => replayRisk p (τ_prev ω) (x ω)) μ)
    (hVar_int : Integrable (fun ω =>
      ∫ t, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B ω t s).m * ((U ω t - (y_target ω s : ℂ) • 1) * (U ω t - (y_target ω s : ℂ) • 1))).trace.re ∂ν) μ) :
    ∫ ω, (∫ t, replayRisk p (fun s => τ_prev ω s ⊗ᴹ τ_B ω t s) (fun s => x ω s + y_target ω s) ∂ν) ∂μ ≤
      (∫ ω, replayRisk p (τ_prev ω) (x ω) ∂μ) +
      ∫ ω, (∫ t, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B ω t s).m * ((U ω t - (y_target ω s : ℂ) • 1) * (U ω t - (y_target ω s : ℂ) • 1))).trace.re ∂ν) ∂μ := by
  rw [← integral_add hV_int hVar_int]
  exact integral_mono hL_int (hV_int.add hVar_int) fun ω =>
    lem_gain_target_update_measurable ν p (τ_prev ω) (τ_B ω) (hτ_meas ω)
      (U ω) (hU_herm ω) (x ω) (y_target ω) (hU_mean_int ω) (hU_var_int ω) (hunbiased ω)

/-- **Lemma D.2 (`lem_gain_measurable`, `lem:gain`, `sec_information.tex:137–184`)**:
    Bundled 4-assertion Lemma D.2 lifted to arbitrary measurable integrable public probability
    spaces `(Ω, μ)` and arbitrary measurable stop spaces `(T_stop, ν)` with measurable integrable
    stop-dependent Hermitian tests (zero finiteness or continuity restrictions). -/
theorem lem_gain_measurable :
    -- (1) PSD quadratic forms V_j, Γ_j with V_j(x) ≤ E[x²]
    (∀ {k : ℕ} {d_prev dB : Type} [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB),
      IsPSDQuadForm (replayRisk p τ_prev) ∧
      IsPSDQuadForm (replayGain p τ_prev τ_B) ∧
      (∀ x : SignVec k → ℝ, replayRisk p τ_prev x ≤ probExpect p (fun s => (x s) ^ 2))) ∧
    -- (2) Information–Rademacher inequality on arbitrary measurable probability spaces `(Ω, μ)`
    (∀ {k r : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
      (τ : ∀ ω j, SignVec k → MState (d ω j)) (c : Ω → Fin k → ℝ)
      (Q : ∀ ω, Matrix (ReplayReg (d ω) r) (ReplayReg (d ω) r) ℂ) (_hQ : ∀ ω, (Q ω)ᴴ = Q ω)
      (_ha : Integrable (fun ω =>
        ∑ s : SignVec k, (uniformSigns k s : ℝ) * (∑ a : Fin k, c ω a * signCoord a s) *
          ((replayPrefix (τ ω) r s).m * Q ω).trace.re) μ)
      (_hb : Integrable (fun ω =>
        ∑ s : SignVec k, (uniformSigns k s : ℝ) *
          ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re) μ)
      (_hc : Integrable (fun ω =>
        ∑ j ∈ Finset.range r, replayGamma (uniformSigns k) (τ ω) j
          (fun s => ∑ a : Fin k, c ω a * signCoord a s)) μ),
      let p := uniformSigns k
      let x : Ω → SignVec k → ℝ := fun ω s => ∑ a : Fin k, c ω a * signCoord a s
      (∫ ω, ∑ s : SignVec k, (p s : ℝ) * x ω s * ((replayPrefix (τ ω) r s).m * Q ω).trace.re ∂μ) ^ 2 ≤
        4 * Real.exp 8 *
          (∫ ω, ∑ s : SignVec k, (p s : ℝ) * ((replayPrefix (τ ω) r s).m * (Q ω * Q ω)).trace.re ∂μ) *
          (∫ ω, ∑ j ∈ Finset.range r, replayGamma p (τ ω) j (x ω) ∂μ)) ∧
    -- (3a) Holevo gain bound on arbitrary measurable probability spaces `(Ω, μ)`
    (∀ {k : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {d_prev dB : Ω → Type} [∀ ω, Fintype (d_prev ω)] [∀ ω, DecidableEq (d_prev ω)]
      [∀ ω, Fintype (dB ω)] [∀ ω, DecidableEq (dB ω)]
      (p : ProbDistribution (SignVec k))
      (τ_prev : ∀ ω, SignVec k → MState (d_prev ω)) (τ_B : ∀ ω, SignVec k → MState (dB ω))
      (_hL : Integrable (fun ω => ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a)) μ)
      (_hR : Integrable (fun ω => WUP.InfoGain.holevoInfo p (τ_B ω)) μ),
      ∫ ω, ∑ a : Fin k, replayGain p (τ_prev ω) (τ_B ω) (signCoord a) ∂μ ≤
        (3 / Real.pi) * ∫ ω, WUP.InfoGain.holevoInfo p (τ_B ω) ∂μ) ∧
    -- (3b) Entropy–prediction bound on arbitrary measurable probability spaces `(Ω, μ)`
    (∀ {k : ℕ} {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι]
      {d_prev dB : Ω → Type} [∀ ω, Fintype (d_prev ω)] [∀ ω, DecidableEq (d_prev ω)]
      [∀ ω, Fintype (dB ω)] [∀ ω, DecidableEq (dB ω)]
      (p : ProbDistribution (SignVec k))
      (τ_prev : ∀ ω, SignVec k → MState (d_prev ω)) (σ₀ : ∀ ω, MState (dB ω))
      (H₀ : ∀ ω, HermitianMat (dB ω) ℂ) (lam : ℝ)
      (x : Ω → ι → SignVec k → ℝ) (T : ∀ ω, ι → HermitianMat (dB ω) ℂ)
      (_hG : Integrable (fun ω =>
        let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
        ∑ a : Fin k, ∫ t in (0 : ℝ)..1,
          replayGain p (τ_prev ω) (fun s => evolveState (H_s s) t (σ₀ ω)) (signCoord a)) μ)
      (_hE : Integrable (fun ω =>
        let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
        ∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
          ((evolveState (H_s s) t (σ₀ ω)).m * ((T ω i).mat * (T ω i).mat)).trace.re) μ)
      (_hΓ : Integrable (fun ω =>
        let H_s : SignVec k → HermitianMat (dB ω) ℂ := fun s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
        ∑ i : ι, ∫ t in (0 : ℝ)..1,
          replayGain p (τ_prev ω) (fun s => evolveState (H_s s) t (σ₀ ω)) (x ω i)) μ),
      let H_s : ∀ ω, SignVec k → HermitianMat (dB ω) ℂ :=
        fun ω s => H₀ ω + ∑ i : ι, (lam * x ω i s) • T ω i
      let τ_B : ∀ ω, ℝ → SignVec k → MState (dB ω) :=
        fun ω t s => evolveState (H_s ω s) t (σ₀ ω)
      (∫ ω, (∑ a : Fin k, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (signCoord a)) ∂μ) ≤
        2 * Real.sqrt 3 * |lam| *
          Real.sqrt ((∫ ω, (∫ t in (0 : ℝ)..1, ∑ i : ι, ∑ s : SignVec k, (p s : ℝ) *
              ((τ_B ω t s).m * ((T ω i).mat * (T ω i).mat)).trace.re) ∂μ) *
            (∫ ω, (∑ i : ι, ∫ t in (0 : ℝ)..1, replayGain p (τ_prev ω) (τ_B ω t) (x ω i)) ∂μ))) ∧
    -- (4) Target-update variance bound for ANY measurable stop space `(T_stop, ν)` & measurable test `U`
    (∀ {k : ℕ} {T_stop d_prev dB : Type} [MeasurableSpace T_stop] (ν : Measure T_stop) [IsProbabilityMeasure ν]
      [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
      (p : ProbDistribution (SignVec k))
      (τ_prev : SignVec k → MState d_prev) (τ_B : T_stop → SignVec k → MState dB)
      (_hτ : ∀ s x y, Measurable (fun t => (τ_B t s).m x y))
      (U : T_stop → Matrix dB dB ℂ) (_hU : ∀ t, (U t)ᴴ = U t)
      (x y_target : SignVec k → ℝ)
      (_hmean : ∀ s, Integrable (fun t => ((τ_B t s).m * U t).trace.re) ν)
      (_hvar : Integrable (fun t => ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re) ν)
      (_hunb : ∀ s, ∫ t, ((τ_B t s).m * U t).trace.re ∂ν = y_target s),
      ∫ t, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y_target s) ∂ν ≤
        replayRisk p τ_prev x +
        ∫ t, ∑ s : SignVec k, (p s : ℝ) *
          ((τ_B t s).m * ((U t - (y_target s : ℂ) • 1) * (U t - (y_target s : ℂ) • 1))).trace.re ∂ν) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k d_prev dB _ _ _ _ p τ_prev τ_B
    exact lem_gain_quad_form p τ_prev τ_B
  · intro k r Ω _ μ _ d _ _ τ c Q hQ ha hb hc
    exact lem_gain_information_rademacher_measurable μ τ c Q hQ ha hb hc
  · intro k Ω _ μ _ d_prev dB _ _ _ _ p τ_prev τ_B hL hR
    exact lem_gain_holevo_bound_measurable μ p τ_prev τ_B hL hR
  · intro k Ω ι _ μ _ _ d_prev dB _ _ _ _ p τ_prev σ₀ H₀ lam x T hG hE hΓ
    exact lem_gain_entropy_prediction_measurable μ p τ_prev σ₀ H₀ lam x T hG hE hΓ
  · intro k T_stop d_prev dB _ ν _ _ _ _ _ p τ_prev τ_B hτ U hU x y hmean hvar hunb
    exact lem_gain_target_update_measurable ν p τ_prev τ_B hτ U hU x y hmean hvar hunb

/-- Discontinuous threshold-dependent Hermitian test on `[0, 1]`: `Z` for `t ≤ 1/2`, `X` for `t > 1/2`. -/
def thresholdTestZX (t : ℝ) : Matrix Qubit Qubit ℂ :=
  if t ≤ (1 / 2 : ℝ) then pauli1Mat Pauli1.Z else pauli1Mat Pauli1.X

lemma thresholdTestZX_herm (t : ℝ) : (thresholdTestZX t)ᴴ = thresholdTestZX t := by
  unfold thresholdTestZX; split_ifs <;> exact pauli1Mat_hermitian _

lemma thresholdTestZX_not_continuous : ¬ Continuous thresholdTestZX := by
  intro hcont
  have hc00 : Continuous (fun t => thresholdTestZX t (0 : Qubit) (0 : Qubit)) :=
    (continuous_apply (0 : Qubit)).comp ((continuous_apply (0 : Qubit)).comp hcont)
  have hat := Metric.continuousAt_iff.mp (hc00.continuousAt (x := (1 / 2 : ℝ))) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, h⟩ := hat
  have hmem : dist ((1 / 2 : ℝ) + δ / 2) (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hbad := h hmem
  have hv1 : thresholdTestZX ((1 / 2 : ℝ) + δ / 2) (0 : Qubit) (0 : Qubit) = 0 := by
    unfold thresholdTestZX
    rw [ite_eq_right_iff.mpr (fun hle => by linarith)]
    simp [pauli1Mat, Qubit.X]
  have hv2 : thresholdTestZX (1 / 2 : ℝ) (0 : Qubit) (0 : Qubit) = 1 := by
    unfold thresholdTestZX
    rw [ite_eq_left_iff.mpr (fun hnot => absurd le_rfl hnot)]
    simp [pauli1Mat, Qubit.Z]
  rw [hv1, hv2, dist_zero_left, norm_one] at hbad
  norm_num at hbad

/-- Concrete check of `PUBLIC` (Lemma D.2): on the continuous stop `t ~ Unif[0, 1]` with the
    strictly discontinuous threshold-dependent Hermitian test `thresholdTestZX t = if t ≤ 1/2 then Z else X`,
    `¬ Continuous thresholdTestZX` (so `lem_gain_target_update_uniform` cannot accept it), yet
    `lem_gain_target_update_measurable` applies directly and yields the exact target-update bound. -/
theorem check_public_threshold_test_continuous_stop {k : ℕ} {d_prev : Type}
    [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k))
    (τ_prev : SignVec k → MState d_prev)
    (σ₀ : MState Qubit) (H_s : SignVec k → HermitianMat Qubit ℂ)
    (x : SignVec k → ℝ) :
    let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let τ_B : ℝ → SignVec k → MState Qubit := fun t s => evolveState (H_s s) t σ₀
    let y : SignVec k → ℝ := fun s => ∫ t, ((τ_B t s).m * thresholdTestZX t).trace.re ∂ν
    ¬ Continuous thresholdTestZX ∧
    IsProbabilityMeasure ν ∧
    ∫ t, replayRisk p (fun s => τ_prev s ⊗ᴹ τ_B t s) (fun s => x s + y s) ∂ν ≤
      replayRisk p τ_prev x +
      ∫ t, ∑ s : SignVec k, (p s : ℝ) *
        ((τ_B t s).m * ((thresholdTestZX t - (y s : ℂ) • 1) * (thresholdTestZX t - (y s : ℂ) • 1))).trace.re ∂ν := by
  intro ν τ_B y
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hτ_cont : ∀ (s : SignVec k) (a b : Qubit), Continuous (fun t : ℝ => (τ_B t s).m a b) := fun s a b => by
    have heq : (fun t : ℝ => (τ_B t s).m) =
        fun t => unitaryEvol (H_s s) t * σ₀.m * (unitaryEvol (H_s s) t)ᴴ :=
      funext fun t => evolveState_mat (H_s s) t σ₀
    have hU := continuous_unitaryEvol (H_s s)
    have hUH : Continuous (fun t => (unitaryEvol (H_s s) t)ᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hU))
    have hmat : Continuous (fun t => (τ_B t s).m) := by
      rw [heq]; exact (hU.mul continuous_const).mul hUH
    exact (continuous_apply b).comp ((continuous_apply a).comp hmat)
  have hU_meas : ∀ a b : Qubit, Measurable (fun t : ℝ => thresholdTestZX t a b) := fun a b => by
    have heq : (fun t : ℝ => thresholdTestZX t a b) =
        fun t => if t ≤ (1 / 2 : ℝ) then pauli1Mat Pauli1.Z a b else pauli1Mat Pauli1.X a b :=
      funext fun t => by unfold thresholdTestZX; split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite
      (measurableSet_le (f := (id : ℝ → ℝ)) (g := fun _ : ℝ => (1 / 2 : ℝ)) measurable_id measurable_const)
      measurable_const measurable_const
  have hmean_int : ∀ s : SignVec k, Integrable (fun t => ((τ_B t s).m * thresholdTestZX t).trace.re) ν := by
    intro s
    have hmeas : Measurable (fun t => ((τ_B t s).m * thresholdTestZX t).trace.re) := by
      refine Complex.measurable_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun a _ =>
        Finset.measurable_sum Finset.univ fun b _ =>
          (hτ_cont s a b).measurable.mul (hU_meas b a)
    have hcont_Z : Continuous (fun t => ((τ_B t s).m * pauli1Mat Pauli1.Z).trace.re) := by
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => (hτ_cont s a b).mul continuous_const
    have hcont_X : Continuous (fun t => ((τ_B t s).m * pauli1Mat Pauli1.X).trace.re) := by
      refine Complex.continuous_re.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum Finset.univ fun a _ =>
        continuous_finsetSum Finset.univ fun b _ => (hτ_cont s a b).mul continuous_const
    obtain ⟨BZ, hBZ⟩ := isCompact_Icc.bddAbove_image (hcont_Z.norm.continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨BX, hBX⟩ := isCompact_Icc.bddAbove_image (hcont_X.norm.continuousOn (s := Icc (0 : ℝ) 1))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max BZ BX) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    unfold thresholdTestZX
    split_ifs
    · exact (hBZ ⟨t, ht_icc, rfl⟩).trans (le_max_left _ _)
    · exact (hBX ⟨t, ht_icc, rfl⟩).trans (le_max_right _ _)
  have hvar_int : Integrable (fun t => ∑ s : SignVec k, (p s : ℝ) *
      ((τ_B t s).m * ((thresholdTestZX t - (y s : ℂ) • 1) * (thresholdTestZX t - (y s : ℂ) • 1))).trace.re) ν := by
    refine integrable_finsetSum Finset.univ fun s _ => (Integrable.const_mul ?_ _)
    have hsq : ∀ t : ℝ, (thresholdTestZX t - (y s : ℂ) • 1) * (thresholdTestZX t - (y s : ℂ) • 1) =
        ((1 + (y s) ^ 2 : ℝ) : ℂ) • (1 : Matrix Qubit Qubit ℂ) -
        ((2 * y s : ℝ) : ℂ) • thresholdTestZX t := fun t => by
      have hU2 : thresholdTestZX t * thresholdTestZX t = 1 := by
        unfold thresholdTestZX
        split_ifs
        · ext a b; fin_cases a <;> fin_cases b <;>
            simp [pauli1Mat, Qubit.Z, Matrix.mul_apply, Fin.sum_univ_two]
        · ext a b; fin_cases a <;> fin_cases b <;>
            simp [pauli1Mat, Qubit.X, Matrix.mul_apply, Fin.sum_univ_two]
      rw [sub_mul, mul_sub, mul_sub, hU2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      by_cases hab : a = b <;> simp [hab] <;> ring
    have heq : (fun t => ((τ_B t s).m * ((thresholdTestZX t - (y s : ℂ) • 1) *
        (thresholdTestZX t - (y s : ℂ) • 1))).trace.re) =
        fun t => (1 + (y s) ^ 2) - (2 * y s) * ((τ_B t s).m * thresholdTestZX t).trace.re := funext fun t => by
      rw [hsq t, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        (τ_B t s).tr', mul_one, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [heq]
    exact (integrable_const _).sub ((hmean_int s).const_mul (2 * y s))
  exact ⟨thresholdTestZX_not_continuous, hν_prob,
    lem_gain_target_update_measurable ν p τ_prev τ_B (fun s a b => (hτ_cont s a b).measurable)
      thresholdTestZX thresholdTestZX_herm x y hmean_int hvar_int (fun _ => rfl)⟩

end PublicInfoGain

end WUP.FeedbackInfo
