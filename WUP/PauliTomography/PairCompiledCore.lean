import WUP.Foundations.CompiledProtocol
import WUP.PauliTomography.CompiledCore
import WUP.PauliTomography.PairNoCapCore

/-!
# Two-Copy Empirical-Square Pauli Tomography — Compiled Pulse & Transition Core
  (`WUP.PauliTomography.PairCompiledCore`)

Clifford+T compilation and executed-resource accounting for **Proposition E.4**
(`prop:pair-nocap`, `app_full_pair.tex:6–56`):
1. Exact Pauli-string expansions of the two-copy empirical-square training pulse
   (`pairTrainingPulse_eq_pauliSum`, `6 * m` Pauli strings on `2 * n + m` qubits, `0` extra ancillas)
   and single-copy verification pulse (`singleVerifPulse_eq_pauliSum`, `2 * m` non-identity Pauli
   strings on `n + m` qubits modulo exact global phase `c₀ • 1`).
2. Clifford+T synthesis (`compile_pairTrainingPulse_cliffordT`, `compile_singleVerifPulse_cliffordT`)
   via `compile_pauli_pulse_cliffordT` (`first_order_trotter_pauli_bound` + `SolovayKitaevSpec`)
   with uniform operator-norm, gate-count, synthesis bit-op, and Born-rule TV bounds, plus
   deterministic `L∞` feedback-prediction bound `pairFeedback_cHat_abs_le`.
3. Costed compiled circuits & leaf helpers built on `WUP.Foundations.CostedBatchProtocol`:
   - `compiledOffsetCellsCosted`, `bellPilotCosted`, `pauliDirectStepCosted`,
   - `CompiledPairTrainCircuit` & `CompiledPairVerifCircuit` (exact `.toIdeal`, readout & Bell-compare
     costed protocols, `compiledPairColdStartCircuit`),
   - `CompiledPairSavedBundle`, `CompiledPairTransitionOut`, and `compiledPairTransitionCosted` with
     `compiledPairTransitionCosted_spec` (exact copy cap, peak live qubits `≤ 2 n + m_max`, executed
     Clifford+T + SK + classical work `≤ copyCap * pairWorkUnit`, preserved output invariants, and
     uniform state-independent `ProtoOutTVLe` `≤ copyCap * pairCopyTVErr`).
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

section PairCompiledPulse

/-! ### Section 1: Exact Pauli-String Expansions & Clifford+T Compilation (0 Extra Ancillas) -/

/-- Canonical basis equivalence between `(probe m, (data1 n, data2 n))` and `QubitVec (2 * n + m)`:
    indices `0 .. n-1` hold `data1`, `n .. 2*n-1` hold `data2`, `2*n .. 2*n+m-1` hold `probe`. -/
def pairTrainRegEquiv (n m : ℕ) :
    (QubitVec m × (QubitVec n × QubitVec n)) ≃ QubitVec (2 * n + m) where
  toFun p j :=
    if h1 : j.val < n then p.2.1 ⟨j.val, h1⟩
    else if h2 : j.val < 2 * n then p.2.2 ⟨j.val - n, by omega⟩
    else p.1 ⟨j.val - 2 * n, by omega⟩
  invFun w :=
    (fun i => w ⟨2 * n + i.val, by omega⟩,
      (fun j => w ⟨j.val, by omega⟩, fun j => w ⟨n + j.val, by omega⟩))
  left_inv p := by
    rcases p with ⟨z, ⟨x₁, x₂⟩⟩
    apply Prod.ext
    · funext i
      have h1 : ¬ (2 * n + i.val < n) := by omega
      have h2 : ¬ (2 * n + i.val < 2 * n) := by omega
      simp only [dite_eq_right h1, dite_eq_right h2]
      congr 1; apply Fin.ext; dsimp only; omega
    · apply Prod.ext
      · funext j
        simp only [dite_eq_left j.isLt]
      · funext j
        have h1 : ¬ (n + j.val < n) := by omega
        have h2 : n + j.val < 2 * n := by omega
        simp only [dite_eq_right h1, dite_eq_left h2]
        congr 1; apply Fin.ext; dsimp only; omega
  right_inv w := by
    funext j
    by_cases h1 : j.val < n
    · simp only [dite_eq_left h1]
    · by_cases h2 : j.val < 2 * n
      · simp only [dite_eq_right h1, dite_eq_left h2]
        congr 1; apply Fin.ext; dsimp only; omega
      · simp only [dite_eq_right h1, dite_eq_right h2]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Canonical basis equivalence between `(probe m, data n)` and `QubitVec (n + m)`:
    indices `0 .. n-1` hold `data`, `n .. n+m-1` hold `probe`. -/
def singleVerifRegEquiv (n m : ℕ) : (QubitVec m × QubitVec n) ≃ QubitVec (n + m) where
  toFun p j :=
    if h1 : j.val < n then p.2 ⟨j.val, h1⟩
    else p.1 ⟨j.val - n, by omega⟩
  invFun w :=
    (fun i => w ⟨n + i.val, by omega⟩, fun j => w ⟨j.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨z, x⟩
    apply Prod.ext
    · funext i
      have h1 : ¬ (n + i.val < n) := by omega
      simp only [dite_eq_right h1]
      congr 1; apply Fin.ext; dsimp only; omega
    · funext j
      simp only [dite_eq_left j.isLt]
  right_inv w := by
    funext j
    by_cases h1 : j.val < n
    · simp only [dite_eq_left h1]
    · simp only [dite_eq_right h1]
      congr 1; apply Fin.ext; dsimp only; omega

/-- Pack `(P_z, P₁, P₂)` onto `PauliString (2 * n + m)` matching `pairTrainRegEquiv`. -/
def joinTrainPauli {n m : ℕ} (P_z : PauliString m) (P₁ P₂ : PauliString n) :
    PauliString (2 * n + m) := fun j =>
  if h1 : j.val < n then P₁ ⟨j.val, h1⟩
  else if h2 : j.val < 2 * n then P₂ ⟨j.val - n, by omega⟩
  else P_z ⟨j.val - 2 * n, by omega⟩

/-- Pack `(P_z, P₁)` onto `PauliString (n + m)` matching `singleVerifRegEquiv`. -/
def joinVerifPauli {n m : ℕ} (P_z : PauliString m) (P₁ : PauliString n) :
    PauliString (n + m) := fun j =>
  if h1 : j.val < n then P₁ ⟨j.val, h1⟩
  else P_z ⟨j.val - n, by omega⟩

lemma pauliMat_joinTrainPauli_apply {n m : ℕ} (P_z : PauliString m) (P₁ P₂ : PauliString n)
    (a b : QubitVec m × (QubitVec n × QubitVec n)) :
    pauliMat (joinTrainPauli P_z P₁ P₂) (pairTrainRegEquiv n m a) (pairTrainRegEquiv n m b) =
      (pauliMat P_z ⊗ₖ (pauliMat P₁ ⊗ₖ pauliMat P₂)) a b := by
  simp only [pauliMat_apply, Matrix.kroneckerMap_apply]
  rw [Fin.prod_univ_add (a := 2 * n) (b := m)]
  have hhead :
      (∏ i : Fin (2 * n),
        pauli1Mat (joinTrainPauli P_z P₁ P₂ (Fin.castAdd m i))
          (pairTrainRegEquiv n m a (Fin.castAdd m i))
          (pairTrainRegEquiv n m b (Fin.castAdd m i))) =
      (∏ j : Fin n, pauli1Mat (P₁ j) (a.2.1 j) (b.2.1 j)) *
      (∏ j : Fin n, pauli1Mat (P₂ j) (a.2.2 j) (b.2.2 j)) := by
    let e2n : Fin (n + n) ≃ Fin (2 * n) := finCongr (by omega)
    rw [← Equiv.prod_comp e2n, Fin.prod_univ_add (a := n) (b := n)]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hj : (Fin.castAdd m (e2n (Fin.castAdd n j))).val < n := by
        simp [e2n]
      simp only [joinTrainPauli, pairTrainRegEquiv, Equiv.coe_fn_mk, dite_eq_left hj]
      have hv : (⟨(Fin.castAdd m (e2n (Fin.castAdd n j))).val, hj⟩ : Fin n) = j := by
        apply Fin.ext; simp [e2n]
      rw [hv]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : ¬ ((Fin.castAdd m (e2n (Fin.natAdd n j))).val < n) := by
        simp [e2n]
      have h2 : (Fin.castAdd m (e2n (Fin.natAdd n j))).val < 2 * n := by
        simp [e2n]; omega
      simp only [joinTrainPauli, pairTrainRegEquiv, Equiv.coe_fn_mk, dite_eq_right h1, dite_eq_left h2]
      have hv : (⟨(Fin.castAdd m (e2n (Fin.natAdd n j))).val - n, by omega⟩ : Fin n) = j := by
        apply Fin.ext; simp [e2n]
      rw [hv]
  have htail :
      (∏ i : Fin m,
        pauli1Mat (joinTrainPauli P_z P₁ P₂ (Fin.natAdd (2 * n) i))
          (pairTrainRegEquiv n m a (Fin.natAdd (2 * n) i))
          (pairTrainRegEquiv n m b (Fin.natAdd (2 * n) i))) =
      ∏ i : Fin m, pauli1Mat (P_z i) (a.1 i) (b.1 i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ¬ ((Fin.natAdd (2 * n) i).val < n) := by simp; omega
    have h2 : ¬ ((Fin.natAdd (2 * n) i).val < 2 * n) := by simp
    simp only [joinTrainPauli, pairTrainRegEquiv, Equiv.coe_fn_mk, dite_eq_right h1, dite_eq_right h2]
    have hv : (⟨(Fin.natAdd (2 * n) i).val - 2 * n, by omega⟩ : Fin m) = i := by
      apply Fin.ext; simp
    rw [hv]
  rw [hhead, htail]; ring

lemma pauliMat_joinVerifPauli_apply {n m : ℕ} (P_z : PauliString m) (P₁ : PauliString n)
    (a b : QubitVec m × QubitVec n) :
    pauliMat (joinVerifPauli P_z P₁) (singleVerifRegEquiv n m a) (singleVerifRegEquiv n m b) =
      (pauliMat P_z ⊗ₖ pauliMat P₁) a b := by
  simp only [pauliMat_apply, Matrix.kroneckerMap_apply]
  rw [Fin.prod_univ_add (a := n) (b := m), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ¬ ((Fin.natAdd n i).val < n) := by simp
    simp only [joinVerifPauli, singleVerifRegEquiv, Equiv.coe_fn_mk, dite_eq_right h1]
    have hv : (⟨(Fin.natAdd n i).val - n, by omega⟩ : Fin m) = i := by
      apply Fin.ext; simp
    rw [hv]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : (Fin.castAdd m j).val < n := by simp
    simp only [joinVerifPauli, singleVerifRegEquiv, Equiv.coe_fn_mk, dite_eq_left h1]
    have hv : (⟨(Fin.castAdd m j).val, h1⟩ : Fin n) = j := by
      apply Fin.ext; simp
    rw [hv]

/-- The `6 * m` Pauli strings on `QubitVec (2 * n + m)` appearing in the two-copy empirical-square
    training Hamiltonian (`app_full_pair.tex:19–22`):
    per active position `i`: `I⊗I⊗I`, `I⊗P_i⊗P_i`, `I⊗P_i⊗I`, `I⊗I⊗P_i`, `Z_i⊗P_i⊗I`, `Z_i⊗I⊗P_i`. -/
def pairTrainPulsePauli {n m : ℕ} (P_pos : Fin m → PauliString n) :
    Fin (6 * m) → PauliString (2 * n + m) := fun idx =>
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => joinTrainPauli (pauliId m) (pauliId n) (pauliId n)
  | ⟨1, _⟩ => joinTrainPauli (pauliId m) (P_pos p.2) (P_pos p.2)
  | ⟨2, _⟩ => joinTrainPauli (pauliId m) (P_pos p.2) (pauliId n)
  | ⟨3, _⟩ => joinTrainPauli (pauliId m) (pauliId n) (P_pos p.2)
  | ⟨4, _⟩ => joinTrainPauli (probePauli m p.2 .Z) (P_pos p.2) (pauliId n)
  | ⟨5, _⟩ => joinTrainPauli (probePauli m p.2 .Z) (pauliId n) (P_pos p.2)

/-- Real coefficients of the `6 * m` Pauli terms in the two-copy training Hamiltonian. -/
def pairTrainPulseCoeff {m : ℕ} (u : ℝ) (cHat : Fin m → ℝ) : Fin (6 * m) → ℝ := fun idx =>
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => -(2 * u ^ 2 + 16 * u ^ 2 * (cHat p.2) ^ 2)
  | ⟨1, _⟩ => -(2 * u ^ 2)
  | ⟨2, _⟩ => 8 * u ^ 2 * cHat p.2
  | ⟨3, _⟩ => 8 * u ^ 2 * cHat p.2
  | ⟨4, _⟩ => u / 4
  | ⟨5, _⟩ => u / 4

/-- Exact Pauli-sum expansion of the two-copy empirical-square training Hamiltonian on `2 * n + m`
    qubits (`app_full_pair.tex:19–22`, `6 * m` Pauli terms, `0` extra ancillas). -/
theorem pairTrainingPulse_eq_pauliSum {n m : ℕ} (P_pos : Fin m → PauliString n)
    (u : ℝ) (cHat : Fin m → ℝ) :
    ∀ a b : QubitVec m × (QubitVec n × QubitVec n),
      (weakMeasH (pairLossField P_pos u cHat) (fun i => pairTestOp (P_pos i)) u).mat a b =
        (∑ j : Fin (6 * m), pairTrainPulseCoeff u cHat j •
          pauliHerm (pairTrainPulsePauli P_pos j)).mat
          (pairTrainRegEquiv n m a) (pairTrainRegEquiv n m b) := by
  intro a b
  have hR :
      (∑ j : Fin (6 * m), pairTrainPulseCoeff u cHat j •
        pauliHerm (pairTrainPulsePauli P_pos j)).mat
        (pairTrainRegEquiv n m a) (pairTrainRegEquiv n m b) =
      ∑ i : Fin m,
        (((-(2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2) : ℝ) : ℂ) *
            ((1 : Matrix (QubitVec m) (QubitVec m) ℂ) ⊗ₖ ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) a b +
         ((-(2 * u ^ 2) : ℝ) : ℂ) *
            ((1 : Matrix (QubitVec m) (QubitVec m) ℂ) ⊗ₖ (pauliMat (P_pos i) ⊗ₖ pauliMat (P_pos i))) a b +
         ((8 * u ^ 2 * cHat i : ℝ) : ℂ) *
            ((1 : Matrix (QubitVec m) (QubitVec m) ℂ) ⊗ₖ (pauliMat (P_pos i) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) a b +
         ((8 * u ^ 2 * cHat i : ℝ) : ℂ) *
            ((1 : Matrix (QubitVec m) (QubitVec m) ℂ) ⊗ₖ ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat (P_pos i))) a b +
         ((u / 4 : ℝ) : ℂ) *
            (pauliMat (probePauli m i .Z) ⊗ₖ (pauliMat (P_pos i) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) a b +
         ((u / 4 : ℝ) : ℂ) *
            (pauliMat (probePauli m i .Z) ⊗ₖ ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat (P_pos i))) a b) := by
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    have hterm : ∀ (k : Fin 6) (i : Fin m),
        pairTrainPulseCoeff u cHat (finProdFinEquiv (k, i)) =
          match k with
          | ⟨0, _⟩ => -(2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2)
          | ⟨1, _⟩ => -(2 * u ^ 2)
          | ⟨2, _⟩ => 8 * u ^ 2 * cHat i
          | ⟨3, _⟩ => 8 * u ^ 2 * cHat i
          | ⟨4, _⟩ => u / 4
          | ⟨5, _⟩ => u / 4 := fun k i => by
      unfold pairTrainPulseCoeff; simp [Equiv.symm_apply_apply]
    have hpauli : ∀ (k : Fin 6) (i : Fin m),
        pairTrainPulsePauli P_pos (finProdFinEquiv (k, i)) =
          match k with
          | ⟨0, _⟩ => joinTrainPauli (pauliId m) (pauliId n) (pauliId n)
          | ⟨1, _⟩ => joinTrainPauli (pauliId m) (P_pos i) (P_pos i)
          | ⟨2, _⟩ => joinTrainPauli (pauliId m) (P_pos i) (pauliId n)
          | ⟨3, _⟩ => joinTrainPauli (pauliId m) (pauliId n) (P_pos i)
          | ⟨4, _⟩ => joinTrainPauli (probePauli m i .Z) (P_pos i) (pauliId n)
          | ⟨5, _⟩ => joinTrainPauli (probePauli m i .Z) (pauliId n) (P_pos i) := fun k i => by
      unfold pairTrainPulsePauli; simp [Equiv.symm_apply_apply]
    simp_rw [HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply, Complex.real_smul]
    rw [Fin.sum_univ_six]
    simp_rw [hterm, hpauli, pauliMat_joinTrainPauli_apply, pauliMat_pauliId, ← Finset.sum_add_distrib]
  -- Expand LHS into per-position sum
  have hF_mat : (pairLossField P_pos u cHat).mat a.2 b.2 =
      ∑ i : Fin m,
        (((-(2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2) : ℝ) : ℂ) * ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) a.2 b.2 +
         ((-(2 * u ^ 2) : ℝ) : ℂ) * (pauliMat (P_pos i) ⊗ₖ pauliMat (P_pos i)) a.2 b.2 +
         ((8 * u ^ 2 * cHat i : ℝ) : ℂ) * (pauliMat (P_pos i) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ)) a.2 b.2 +
         ((8 * u ^ 2 * cHat i : ℝ) : ℂ) * ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat (P_pos i)) a.2 b.2) := by
    change (((-16 * u ^ 2 : ℝ) • ∑ i : Fin m,
      ((pairQuantumTest (P_pos i)).D - (2 * cHat i) • (pairQuantumTest (P_pos i)).R +
        (cHat i ^ 2) • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ))).mat) a.2 b.2 = _
    rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply, Matrix.sum_apply,
      Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairQuantumTest_D, pairQuantumTest_R, pairTestOp_sq, HermitianMat.mat_add,
      HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul,
      HermitianMat.mat_add, HermitianMat.mat_one, kronH_mat, pauliHerm_mat, pairTestOp_mat]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul, smul_eq_mul]
    have h1prod : (if a.2 = b.2 then (1 : ℂ) else 0) =
        (if a.2.1 = b.2.1 then (1 : ℂ) else 0) * (if a.2.2 = b.2.2 then (1 : ℂ) else 0) := by
      simp only [Prod.ext_iff]; split_ifs <;> simp_all
    rw [h1prod]
    push_cast; ring
  have hR_mat : ∀ i : Fin m,
      ((u : ℂ) • (probeZ m i ⊗ₖ (pairTestOp (P_pos i)).mat)) a b =
        ((u / 4 : ℝ) : ℂ) * (pauliMat (probePauli m i .Z) ⊗ₖ (pauliMat (P_pos i) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) a b +
        ((u / 4 : ℝ) : ℂ) * (pauliMat (probePauli m i .Z) ⊗ₖ ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ pauliMat (P_pos i))) a b := fun i => by
    rw [probeZ, pairTestOp_mat]
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  rw [hR, weakMeasH_eq_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    hF_mat, Finset.mul_sum]
  simp_rw [hR_mat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.kroneckerMap_apply]
  ring

/-- `L¹` norm bound on the `6 * m` Pauli coefficients of the two-copy training pulse. -/
lemma pairTrainPulse_l1_le {m : ℕ} (u : ℝ) (cHat : Fin m → ℝ) :
    ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j| ≤
      ∑ i : Fin m, (4 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2 + 16 * u ^ 2 * |cHat i| + |u| / 2) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_six]
  have hterm : ∀ (k : Fin 6) (i : Fin m),
      pairTrainPulseCoeff u cHat (finProdFinEquiv (k, i)) =
        match k with
        | ⟨0, _⟩ => -(2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2)
        | ⟨1, _⟩ => -(2 * u ^ 2)
        | ⟨2, _⟩ => 8 * u ^ 2 * cHat i
        | ⟨3, _⟩ => 8 * u ^ 2 * cHat i
        | ⟨4, _⟩ => u / 4
        | ⟨5, _⟩ => u / 4 := fun k i => by
    unfold pairTrainPulseCoeff; simp [Equiv.symm_apply_apply]
  simp_rw [hterm]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 : |-(2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2)| = 2 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have h1 : |-(2 * u ^ 2)| = 2 * u ^ 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have h2 : |8 * u ^ 2 * cHat i| = 8 * u ^ 2 * |cHat i| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have h4 : |u / 4| = |u| / 4 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [h0, h1, h2, h4]; linarith

/-- The `2 * m` non-identity Pauli strings on `QubitVec (n + m)` for a linear single-copy
    verification pulse (`F_lin = ∑ i, cF i • P_i`, `R'_i = (1/2) P_i`). -/
def singleVerifPulsePauli {n m : ℕ} (P_pos : Fin m → PauliString n) :
    Fin (2 * m) → PauliString (n + m) := fun idx =>
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => joinVerifPauli (pauliId m) (P_pos p.2)
  | ⟨1, _⟩ => joinVerifPauli (probePauli m p.2 .Z) (P_pos p.2)

/-- Real coefficients of the `2 * m` Pauli terms in the single-copy verification pulse. -/
def singleVerifPulseCoeff {m : ℕ} (u : ℝ) (cF : Fin m → ℝ) : Fin (2 * m) → ℝ := fun idx =>
  let p := finProdFinEquiv.symm idx
  match p.1 with
  | ⟨0, _⟩ => cF p.2
  | ⟨1, _⟩ => u / 2

/-- Exact Pauli-sum expansion of the linear single-copy verification Hamiltonian on `n + m` qubits
    (`2 * m` Pauli terms, `0` extra ancillas). -/
theorem singleVerifPulse_eq_pauliSum {n m : ℕ} (P_pos : Fin m → PauliString n)
    (u : ℝ) (cF : Fin m → ℝ) :
    ∀ a b : QubitVec m × QubitVec n,
      (weakMeasH (∑ i : Fin m, cF i • pauliHerm (P_pos i)) (fun i => singleTestOp (P_pos i)) u).mat a b =
        (∑ j : Fin (2 * m), singleVerifPulseCoeff u cF j •
          pauliHerm (singleVerifPulsePauli P_pos j)).mat
          (singleVerifRegEquiv n m a) (singleVerifRegEquiv n m b) := by
  intro a b
  have hR :
      (∑ j : Fin (2 * m), singleVerifPulseCoeff u cF j •
        pauliHerm (singleVerifPulsePauli P_pos j)).mat
        (singleVerifRegEquiv n m a) (singleVerifRegEquiv n m b) =
      ∑ i : Fin m,
        (((cF i : ℝ) : ℂ) * ((1 : Matrix (QubitVec m) (QubitVec m) ℂ) ⊗ₖ pauliMat (P_pos i)) a b +
         ((u / 2 : ℝ) : ℂ) * (pauliMat (probePauli m i .Z) ⊗ₖ pauliMat (P_pos i)) a b) := by
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, ← Equiv.sum_comp finProdFinEquiv,
      Fintype.sum_prod_type]
    have hterm : ∀ (k : Fin 2) (i : Fin m),
        singleVerifPulseCoeff u cF (finProdFinEquiv (k, i)) =
          match k with
          | ⟨0, _⟩ => cF i
          | ⟨1, _⟩ => u / 2 := fun k i => by
      unfold singleVerifPulseCoeff; simp [Equiv.symm_apply_apply]
    have hpauli : ∀ (k : Fin 2) (i : Fin m),
        singleVerifPulsePauli P_pos (finProdFinEquiv (k, i)) =
          match k with
          | ⟨0, _⟩ => joinVerifPauli (pauliId m) (P_pos i)
          | ⟨1, _⟩ => joinVerifPauli (probePauli m i .Z) (P_pos i) := fun k i => by
      unfold singleVerifPulsePauli; simp [Equiv.symm_apply_apply]
    simp_rw [HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply, Complex.real_smul]
    rw [Fin.sum_univ_two]
    simp_rw [hterm, hpauli, pauliMat_joinVerifPauli_apply, pauliMat_pauliId, ← Finset.sum_add_distrib]
  rw [hR, weakMeasH_eq_sum, Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    HermitianMat.mat_finset_sum, Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [probeZ, singleTestOp_mat]
  simp only [HermitianMat.mat_smul, pauliHerm_mat, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- `L¹` norm bound on the `2 * m` Pauli coefficients of the single-copy verification pulse. -/
lemma singleVerifPulse_l1_le {m : ℕ} (u : ℝ) (cF : Fin m → ℝ) :
    ∑ j : Fin (2 * m), |singleVerifPulseCoeff u cF j| =
      (∑ i : Fin m, |cF i|) + (m : ℝ) * |u| / 2 := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hterm : ∀ (k : Fin 2) (i : Fin m),
      singleVerifPulseCoeff u cF (finProdFinEquiv (k, i)) =
        match k with
        | ⟨0, _⟩ => cF i
        | ⟨1, _⟩ => u / 2 := fun k i => by
    unfold singleVerifPulseCoeff; simp [Equiv.symm_apply_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- `singleLossField` splits into a scalar multiple of identity plus a linear Pauli field
    `∑ i, (16 u² cHat i) • pauliHerm (P_pos i)`. -/
lemma singleLossField_eq_const_add_lin {n m : ℕ} (P_pos : Fin m → PauliString n)
    (u : ℝ) (cHat : Fin m → ℝ) :
    singleLossField P_pos u cHat =
      (-(4 * u ^ 2 * (m : ℝ) + 16 * u ^ 2 * ∑ i : Fin m, (cHat i) ^ 2)) •
        (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ i : Fin m, (16 * u ^ 2 * cHat i) • pauliHerm (P_pos i) := by
  apply Subtype.ext
  have hmat : (singleLossField P_pos u cHat).mat =
      ((-(4 * u ^ 2 * (m : ℝ) + 16 * u ^ 2 * ∑ i : Fin m, (cHat i) ^ 2)) •
        (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ i : Fin m, (16 * u ^ 2 * cHat i) • pauliHerm (P_pos i)).mat := by
    unfold singleLossField lossOp
    rw [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one,
      HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
    have hconst : ((-(4 * u ^ 2 * (m : ℝ) + 16 * u ^ 2 * ∑ i : Fin m, (cHat i) ^ 2) : ℝ) : ℂ) *
        (1 : Matrix (QubitVec n) (QubitVec n) ℂ) a b =
        ∑ i : Fin m, (((-(4 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2) : ℝ) : ℂ) *
          (1 : Matrix (QubitVec n) (QubitVec n) ℂ) a b) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      congr 1; congr 1
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [Finset.mul_sum, hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singleQuantumTest_D, singleQuantumTest_R, singleTestOp_sq, singleTestOp]
    simp only [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul,
      HermitianMat.mat_one, pauliHerm_mat, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Complex.real_smul]
    push_cast; ring
  exact hmat

/-- Adding a real scalar multiple of `1` to `F` multiplies `unitaryEvol (weakMeasH F R u) t`
    by a global phase `exp(-i t c₀)`. -/
lemma unitaryEvol_add_const_id {d : Type} [Fintype d] [DecidableEq d]
    (c₀ : ℝ) (H : HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol (c₀ • (1 : HermitianMat d ℂ) + H) t =
      Complex.exp (-Complex.I * ((t * c₀ : ℝ) : ℂ)) • unitaryEvol H t := by
  have hcomm : (c₀ • (1 : HermitianMat d ℂ)).mat * H.mat =
      H.mat * (c₀ • (1 : HermitianMat d ℂ)).mat := by
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
  rw [unitaryEvol_add_of_commute _ _ hcomm, unitaryEvol_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Congruence for `mstateConj` along an equality of unitary matrices. -/
lemma mstateConj_congr {d : Type} [Fintype d] [DecidableEq d]
    {U V : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) (hV : V ∈ Matrix.unitaryGroup d ℂ)
    (h : U = V) (ρ : MState d) :
    mstateConj U hU ρ = mstateConj V hV ρ := by
  subst h; rfl

/-- Global phase cancels identically in `mstateConj`. -/
lemma mstateConj_global_phase {d : Type} [Fintype d] [DecidableEq d]
    (φ : ℝ) (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (hUφ : Complex.exp (Complex.I * (φ : ℂ)) • U ∈ Matrix.unitaryGroup d ℂ)
    (ρ : MState d) :
    mstateConj (Complex.exp (Complex.I * (φ : ℂ)) • U) hUφ ρ = mstateConj U hU ρ := by
  apply MState.ext_m
  change (Complex.exp (Complex.I * (φ : ℂ)) • U) * ρ.m *
      (Complex.exp (Complex.I * (φ : ℂ)) • U)ᴴ = U * ρ.m * Uᴴ
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf; simp
  rw [h1, one_smul]

/-- Adding a scalar multiple of `1` to the feedback field `F` leaves `pairWeakMeasPOVM F R u`
    measurement distributions identical on every state `ω`. -/
lemma pairWeakMeasPOVM_add_const_id_measure {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (c₀ : ℝ) (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    (pairWeakMeasPOVM (c₀ • (1 : HermitianMat d ℂ) + F) R u).measure ω =
      (pairWeakMeasPOVM F R u).measure ω := by
  rw [pairWeakMeasPOVM_measure, pairWeakMeasPOVM_measure]
  refine congrArg (probeYPOVM m d).measure ?_
  have hH : weakMeasH (c₀ • (1 : HermitianMat d ℂ) + F) R u =
      c₀ • (1 : HermitianMat (QubitVec m × d) ℂ) + weakMeasH F R u := by
    apply Subtype.ext
    have hmat : (weakMeasH (c₀ • (1 : HermitianMat d ℂ) + F) R u).mat =
        (c₀ • (1 : HermitianMat (QubitVec m × d) ℂ) + weakMeasH F R u).mat := by
      rw [weakMeasH_eq_sum, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
        HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one, weakMeasH_eq_sum]
      ext a b
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
        Complex.real_smul, Prod.ext_iff]
      split_ifs <;> simp_all
      ring
    exact hmat
  unfold weakMeasState
  have hUeq : unitaryEvol (weakMeasH (c₀ • (1 : HermitianMat d ℂ) + F) R u) 1 =
      Complex.exp (Complex.I * ((-c₀ : ℝ) : ℂ)) • unitaryEvol (weakMeasH F R u) 1 := by
    rw [hH, unitaryEvol_add_const_id]
    congr 1; congr 1; push_cast; ring
  have hUφ : Complex.exp (Complex.I * ((-c₀ : ℝ) : ℂ)) • unitaryEvol (weakMeasH F R u) 1 ∈
      Matrix.unitaryGroup (QubitVec m × d) ℂ := by
    rw [← hUeq]; exact unitaryEvol_unitary _ 1
  exact (mstateConj_congr (unitaryEvol_unitary _ 1) hUφ hUeq _).trans
    (mstateConj_global_phase (-c₀) _ (unitaryEvol_unitary _ 1) hUφ _)

/-- Adding a scalar multiple of `1` to `F` leaves `leftReplayPOVM F R u Λ` measurement distributions
    identical on every product state `ρ ⊗ᴹ σ`. -/
lemma leftReplayPOVM_add_const_id_measure {m : ℕ} {d Y : Type} [Fintype d] [DecidableEq d]
    [Fintype Y] (c₀ : ℝ) (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ)
    (Λ : POVM Y (d × d)) (ρ σ : MState d) :
    (leftReplayPOVM (c₀ • (1 : HermitianMat d ℂ) + F) R u Λ).measure (ρ ⊗ᴹ σ) =
      (leftReplayPOVM F R u Λ).measure (ρ ⊗ᴹ σ) := by
  ext y
  rw [leftReplayPOVM, leftReplayPOVM, convexMixPOVM_measure, convexMixPOVM_measure]
  refine Finset.sum_congr rfl fun z _ => congrArg _ ?_
  rw [leftUnitaryIntegralPOVM_measure, leftUnitaryIntegralPOVM_measure]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hbr : branchH (c₀ • (1 : HermitianMat d ℂ) + F) R u z =
      c₀ • (1 : HermitianMat d ℂ) + branchH F R u z := by
    unfold branchH; abel
  have hUeq : unitaryEvol (branchH (c₀ • (1 : HermitianMat d ℂ) + F) R u z) t =
      Complex.exp (Complex.I * ((-(t * c₀) : ℝ) : ℂ)) • unitaryEvol (branchH F R u z) t := by
    rw [hbr, unitaryEvol_add_const_id]
    congr 1; congr 1; push_cast; ring
  have hUφ : Complex.exp (Complex.I * ((-(t * c₀) : ℝ) : ℂ)) • unitaryEvol (branchH F R u z) t ∈
      Matrix.unitaryGroup d ℂ := by
    rw [← hUeq]; exact unitaryEvol_unitary _ t
  have hst : mstateConj (unitaryEvol (branchH (c₀ • (1 : HermitianMat d ℂ) + F) R u z) t)
        (unitaryEvol_unitary _ t) ρ =
      mstateConj (unitaryEvol (branchH F R u z) t) (unitaryEvol_unitary _ t) ρ :=
    (mstateConj_congr (unitaryEvol_unitary _ t) hUφ hUeq ρ).trans
      (mstateConj_global_phase (-(t * c₀)) _ (unitaryEvol_unitary _ t) hUφ ρ)
  rw [hst]

/-- Reindex a mixed state across a basis equivalence `e : d₁ ≃ d₂`. -/
def mstateReindex {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d₁ ≃ d₂) (ρ : MState d₁) : MState d₂ :=
  let A : Matrix d₂ d₂ ℂ := Matrix.of fun x y => ρ.m (e.symm x) (e.symm y)
  have hH : A.IsHermitian := by
    ext x y; simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact congrFun₂ ρ.M.H (e.symm x) (e.symm y)
  let M_re : HermitianMat d₂ ℂ := ⟨A, hH⟩
  { M := M_re
    tr := by
      change RCLike.re A.trace = 1
      have htr : A.trace = ρ.m.trace := by
        simp only [A, Matrix.trace, Matrix.diag, Matrix.of_apply]
        exact Equiv.sum_comp e.symm (fun i => ρ.m i i)
      rw [htr]
      exact ρ.tr
    nonneg := by
      have hpos : (0 : HermitianMat d₂ ℂ) ≤ M_re := by
        rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨hH, fun v => ?_⟩
        have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (HermitianMat.zero_le_iff.mp ρ.nonneg)).2 (v ∘ e)
        have heq : star v ⬝ᵥ (A *ᵥ v) = star (v ∘ e) ⬝ᵥ (ρ.m *ᵥ (v ∘ e)) := by
          simp only [A, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Function.comp_apply]
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Equiv.symm_apply_apply]; congr 1
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun y _ => by rw [Equiv.symm_apply_apply]
        change 0 ≤ star v ⬝ᵥ (A *ᵥ v)
        rw [heq]; exact hpsd
      exact hpos }

lemma mstateReindex_m {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d₁ ≃ d₂) (ρ : MState d₁) (x y : d₂) :
    (mstateReindex e ρ).m x y = ρ.m (e.symm x) (e.symm y) := rfl

/-- Unitary matrix reindexed across `e : d₁ ≃ d₂` remains unitary. -/
lemma reindex_mem_unitary {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (e : d₁ ≃ d₂) {U : Matrix d₂ d₂ ℂ} (hU : U ∈ Matrix.unitaryGroup d₂ ℂ) :
    Matrix.reindex e.symm e.symm U ∈ Matrix.unitaryGroup d₁ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  ext x y
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.one_apply]
  have h1 := congrFun₂ hU (e x) (e y)
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, e.injective.eq_iff] at h1
  rw [← h1, ← Equiv.sum_comp e]

/-- Ancilla-assisted weak measurement POVM compiled by a Clifford+T gate word `w` on `QubitVec q`
    (with `e : (QubitVec m × d) ≃ QubitVec q` and `0` extra ancillas). -/
def compiledWeakMeasPOVM {m q : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (e : (QubitVec m × d) ≃ QubitVec q) (w : List (CliffordTGate q)) :
    POVM (QubitVec m) d :=
  ancillaPOVM (ketPlusAll m)
    (Matrix.reindex e.symm e.symm (evalCliffordTWord w))
    (reindex_mem_unitary e (evalCliffordTWord_mem_unitary w))
    (probeYPOVM m d)

/-- Generic Born-rule TV bound: if a Clifford+T word `w` on `QubitVec q` compiles `H_q` via
    `compile_pauli_pulse_cliffordT` to TV error `≤ α`, and `H_q` matches `weakMeasH F R u` under
    `e : (QubitVec m × d) ≃ QubitVec q`, then `compiledWeakMeasPOVM e w` matches
    `pairWeakMeasPOVM F R u` within TV `≤ α` on EVERY state `ω : MState d`. -/
lemma compiledWeakMeasPOVM_tvDist_le {m q : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (e : (QubitVec m × d) ≃ QubitVec q) (w : List (CliffordTGate q))
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ)
    (H_q : HermitianMat (QubitVec q) ℂ)
    (hH : ∀ a b : QubitVec m × d, (weakMeasH F R u).mat a b = H_q.mat (e a) (e b))
    {α : ℝ}
    (htv : ∀ (Y : Type) [Fintype Y] (M : POVM Y (QubitVec q)) (σ : MState (QubitVec q)),
      tvDist (M.measure (mstateConj (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) σ))
             (M.measure (mstateConj (unitaryEvol H_q 1) (unitaryEvol_unitary H_q 1) σ)) ≤ α)
    (ω : MState d) :
    tvDist ((compiledWeakMeasPOVM e w).measure ω) ((pairWeakMeasPOVM F R u).measure ω) ≤ α := by
  let σ : MState (QubitVec q) := mstateReindex e (MState.pure (ketPlusAll m) ⊗ᴹ ω)
  let M_q : POVM (QubitVec m) (QubitVec q) := pullbackPOVM_equiv e.symm (probeYPOVM m d)
  have hcomp_eq : (compiledWeakMeasPOVM e w).measure ω =
      M_q.measure (mstateConj (evalCliffordTWord w) (evalCliffordTWord_mem_unitary w) σ) := by
    unfold compiledWeakMeasPOVM
    rw [ancillaPOVM_measure]
    symm
    refine pullbackPOVM_equiv_measure e.symm (probeYPOVM m d) _ _ fun x y => ?_
    change (evalCliffordTWord w * σ.m * (evalCliffordTWord w)ᴴ) x y =
      (Matrix.reindex e.symm e.symm (evalCliffordTWord w) * (MState.pure (ketPlusAll m) ⊗ᴹ ω).m *
        (Matrix.reindex e.symm e.symm (evalCliffordTWord w))ᴴ) (e.symm x) (e.symm y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [σ, mstateReindex_m, Equiv.symm_apply_apply]
  have hideal_eq : (pairWeakMeasPOVM F R u).measure ω =
      M_q.measure (mstateConj (unitaryEvol H_q 1) (unitaryEvol_unitary H_q 1) σ) := by
    rw [pairWeakMeasPOVM_measure]
    unfold weakMeasState
    symm
    refine pullbackPOVM_equiv_measure e.symm (probeYPOVM m d) _ _ fun x y => ?_
    change (unitaryEvol H_q 1 * σ.m * (unitaryEvol H_q 1)ᴴ) x y =
      (unitaryEvol (weakMeasH F R u) 1 * (MState.pure (ketPlusAll m) ⊗ᴹ ω).m *
        (unitaryEvol (weakMeasH F R u) 1)ᴴ) (e.symm x) (e.symm y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hre_a : unitaryEvol (weakMeasH F R u) 1 (e.symm y) a = unitaryEvol H_q 1 y (e a) := by
      simpa [Equiv.apply_symm_apply] using unitaryEvol_reindex e (weakMeasH F R u) H_q hH 1 (e.symm y) a
    rw [hre_a]
    congr 1
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hre_b : unitaryEvol (weakMeasH F R u) 1 (e.symm x) b = unitaryEvol H_q 1 x (e b) := by
      simpa [Equiv.apply_symm_apply] using unitaryEvol_reindex e (weakMeasH F R u) H_q hH 1 (e.symm x) b
    rw [hre_b]
    simp only [σ, mstateReindex_m, Equiv.symm_apply_apply]
  rw [hcomp_eq, hideal_eq]
  exact htv (QubitVec m) M_q σ

/-- Concrete Clifford+T gate word on `2 * n + m` qubits (0 extra ancillas) compiling the two-copy
    empirical-square training pulse `weakMeasH (pairLossField P_pos u cHat) (pairTestOp ∘ P_pos) u`. -/
noncomputable def compiledPairTrainPulseWord (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) : List (CliffordTGate (2 * n + m)) :=
  (compile_pauli_pulse_cliffordT sk (show 1 ≤ 6 * m by omega)
    (pairTrainPulsePauli P_pos) (pairTrainPulseCoeff u cHat) hα).choose

/-- Compiled two-copy training POVM on `QubitVec n × QubitVec n` using `compiledPairTrainPulseWord`. -/
noncomputable def compiledPairTrainPOVM (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) : POVM (QubitVec m) (QubitVec n × QubitVec n) :=
  compiledWeakMeasPOVM (pairTrainRegEquiv n m) (compiledPairTrainPulseWord sk hm P_pos u cHat hα)

/-- **Two-copy empirical-square training pulse Clifford+T compilation theorem (`app_full_pair.tex:19–22`):**
    synthesizes a concrete `List (CliffordTGate (2 * n + m))` word (`0` extra ancillas) with
    operator-norm error `≤ α`, explicit gate and synthesis bit-op bounds, and uniform Born-rule TV
    error `≤ α` against `pairWeakMeasPOVM (pairLossField P_pos u cHat) (pairTestOp ∘ P_pos) u`
    on EVERY two-copy state `ρ ⊗ᴹ ρ`. -/
theorem compile_pairTrainingPulse_cliffordT (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) :
    let H_q : HermitianMat (QubitVec (2 * n + m)) ℂ :=
      ∑ j : Fin (6 * m), pairTrainPulseCoeff u cHat j • pauliHerm (pairTrainPulsePauli P_pos j)
    let D : ℝ := ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j|
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((6 * m : ℕ) : ℝ) / α)))
    let w := compiledPairTrainPulseWord sk hm P_pos u cHat hα
    (∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - unitaryEvol H_q 1‖ ≤ α) ∧
    w.length ≤ R * (6 * m) * (8 * (2 * n + m) + sk.gateCount 1 p) ∧
    (w.length : ℝ) ≤ (R : ℝ) * ((6 * m : ℕ) : ℝ) *
      (8 * ((2 * n + m : ℕ) : ℝ) + sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
    ((R * (6 * m) * sk.bitOps 1 p : ℕ) : ℝ) ≤ (R : ℝ) * ((6 * m : ℕ) : ℝ) *
      (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
    ∀ (ω : MState (QubitVec n × QubitVec n)),
      tvDist ((compiledPairTrainPOVM sk hm P_pos u cHat hα).measure ω)
             ((pairWeakMeasPOVM (pairLossField P_pos u cHat) (fun i => pairTestOp (P_pos i)) u).measure ω) ≤ α := by
  intro H_q D R p w
  obtain ⟨φ, herr, hlen, hlen_r, hbit_r, htv⟩ :=
    (compile_pauli_pulse_cliffordT sk (show 1 ≤ 6 * m by omega)
      (pairTrainPulsePauli P_pos) (pairTrainPulseCoeff u cHat) hα).choose_spec
  refine ⟨⟨φ, herr⟩, hlen, hlen_r, hbit_r, fun ω => ?_⟩
  exact compiledWeakMeasPOVM_tvDist_le (pairTrainRegEquiv n m) w
    (pairLossField P_pos u cHat) (fun i => pairTestOp (P_pos i)) u H_q
    (pairTrainingPulse_eq_pauliSum P_pos u cHat) htv ω

/-- Concrete Clifford+T gate word on `n + m` qubits (0 extra ancillas) compiling the linear
    single-copy verification pulse `weakMeasH (∑ i, cF i • P_i) (singleTestOp ∘ P_pos) u`. -/
noncomputable def compiledSingleVerifPulseWord (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cF : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) : List (CliffordTGate (n + m)) :=
  (compile_pauli_pulse_cliffordT sk (show 1 ≤ 2 * m by omega)
    (singleVerifPulsePauli P_pos) (singleVerifPulseCoeff u cF) hα).choose

/-- Compiled single-copy verification POVM on `QubitVec n` using `compiledSingleVerifPulseWord`. -/
noncomputable def compiledSingleVerifPOVM (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cF : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) : POVM (QubitVec m) (QubitVec n) :=
  compiledWeakMeasPOVM (singleVerifRegEquiv n m) (compiledSingleVerifPulseWord sk hm P_pos u cF hα)

/-- **Single-copy verification pulse Clifford+T compilation theorem (`app_full_pair.tex:20`):**
    synthesizes a concrete `List (CliffordTGate (n + m))` word (`0` extra ancillas) with
    operator-norm error `≤ α`, explicit gate and synthesis bit-op bounds, and uniform Born-rule TV
    error `≤ α` against `pairWeakMeasPOVM (c₀ • 1 + ∑ i, cF i • pauliHerm (P_pos i)) (singleTestOp ∘ P_pos) u`
    for ANY global-phase offset `c₀ : ℝ` (covering both Turn 2 `singleLossField` and cold start `0`!). -/
theorem compile_singleVerifPulse_cliffordT (sk : SolovayKitaevSpec) {n m : ℕ} (hm : 1 ≤ m)
    (P_pos : Fin m → PauliString n) (u : ℝ) (cF : Fin m → ℝ)
    {α : ℝ} (hα : 0 < α) :
    let H_q : HermitianMat (QubitVec (n + m)) ℂ :=
      ∑ j : Fin (2 * m), singleVerifPulseCoeff u cF j • pauliHerm (singleVerifPulsePauli P_pos j)
    let D : ℝ := ∑ j : Fin (2 * m), |singleVerifPulseCoeff u cF j|
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((2 * m : ℕ) : ℝ) / α)))
    let w := compiledSingleVerifPulseWord sk hm P_pos u cF hα
    (∃ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w - unitaryEvol H_q 1‖ ≤ α) ∧
    w.length ≤ R * (2 * m) * (8 * (n + m) + sk.gateCount 1 p) ∧
    (w.length : ℝ) ≤ (R : ℝ) * ((2 * m : ℕ) : ℝ) *
      (8 * ((n + m : ℕ) : ℝ) + sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
    ((R * (2 * m) * sk.bitOps 1 p : ℕ) : ℝ) ≤ (R : ℝ) * ((2 * m : ℕ) : ℝ) *
      (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) ∧
    ∀ (c₀ : ℝ) (ρ : MState (QubitVec n)),
      tvDist ((compiledSingleVerifPOVM sk hm P_pos u cF hα).measure ρ)
             ((pairWeakMeasPOVM (c₀ • (1 : HermitianMat (QubitVec n) ℂ) +
               ∑ i : Fin m, cF i • pauliHerm (P_pos i))
               (fun i => singleTestOp (P_pos i)) u).measure ρ) ≤ α := by
  intro H_q D R p w
  obtain ⟨φ, herr, hlen, hlen_r, hbit_r, htv⟩ :=
    (compile_pauli_pulse_cliffordT sk (show 1 ≤ 2 * m by omega)
      (singleVerifPulsePauli P_pos) (singleVerifPulseCoeff u cF) hα).choose_spec
  refine ⟨⟨φ, herr⟩, hlen, hlen_r, hbit_r, fun c₀ ρ => ?_⟩
  rw [pairWeakMeasPOVM_add_const_id_measure]
  exact compiledWeakMeasPOVM_tvDist_le (singleVerifRegEquiv n m) w
    (∑ i : Fin m, cF i • pauliHerm (P_pos i)) (fun i => singleTestOp (P_pos i)) u H_q
    (singleVerifPulse_eq_pauliSum P_pos u cF) htv ρ

/-- Deterministic `L∞` bound on every feedback prediction `cHat i = pathPred (rotp r 2 1) y_ext j i`
    along EVERY prefix transcript of `pairTransitionStepProto` (even on pilot failure!), whenever
    `|p_pos i / z_prev i| ≤ 2`, `2 ≤ pauliR a`, and `0 < t_min ≤ bun.t, u`. -/
lemma pairFeedback_cHat_abs_le {n m G : ℕ} (a u : ℝ)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hR2 : 2 ≤ pauliR a)
    {t_min : ℝ} (ht_min_pos : 0 < t_min) (ht_bun : t_min ≤ bun.t) (ht_u : t_min ≤ u)
    (k' : ℕ) (hk' : 0 < k') (hk'_lt : k' < 2 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (pairTransitionStepV a u bun) k') (i : Fin m) :
    let r := pauliR a
    let y_ext : Fin (2 * rotStep r 1 + 1) → Fin m → ℝ := fun j i' =>
      if hj : j.val < k' then pairStepReading a u bun p_pos z_prev j.val (depGet j.val hj pref) i' else 0
    |pathPred (rotp r 2 1) y_ext ⟨k', hk'_lt⟩ i| ≤ 4 * (pauliS a : ℝ) / t_min := by
  intro r y_ext
  have hR1 : 1 ≤ r := by omega
  have hy_le : ∀ (j : Fin (2 * rotStep r 1 + 1)), |y_ext j i| ≤ 2 / t_min := fun j => by
    dsimp only [y_ext]
    split_ifs with hj
    · unfold pairStepReading
      have hB_pos : 0 < (if j.val = 0 then rotStep r 1 * pairB a else pairB a) := by
        split_ifs
        · exact Nat.mul_pos (rotStep_bounds hR1 zero_lt_one le_rfl).1 (le_max_left 1 _)
        · exact le_max_left 1 _
      have hu_ge : t_min ≤ (if j.val = 0 then bun.t else u) := by split_ifs; exact ht_bun; exact ht_u
      have hu_pos : 0 < (if j.val = 0 then bun.t else u) := lt_of_lt_of_le ht_min_pos hu_ge
      have hd_le : |if j.val = 0 then p_pos i / z_prev i else (1 : ℝ)| ≤ 2 := by
        split_ifs
        · exact hd0 i
        · norm_num
      let M_k : ℕ := if j.val = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
      let B_k : ℕ := if j.val = 0 then rotStep r 1 * pairB a else pairB a
      let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
      have hcard_fil : (Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i)).card = 1 := by
        symm
        calc 1 = (Finset.univ : Finset (Fin 1)).card := by simp
          _ = (Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i)).card := by
              refine Finset.card_bij (fun t' _ => eS ⟨i, t'⟩) (fun t' _ => by simp)
                (fun t₁ _ t₂ _ h => by
                  have h' := eS.injective h
                  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2)
                (fun q hq => by
                  have h1 : (eS.symm q).1 = i := (Finset.mem_filter.mp hq).2
                  rcases hsq : eS.symm q with ⟨i', t'⟩
                  rw [hsq] at h1; dsimp only at h1; subst h1
                  refine ⟨t', Finset.mem_univ _, ?_⟩
                  rw [← hsq, Equiv.apply_symm_apply])
      have hM_pos : 0 < M_k := by dsimp only [M_k]; split_ifs <;> exact le_max_left 1 _
      have hterm_le : ∀ (l : Fin B_k) (q : Fin (∑ _i : Fin m, (1 : ℕ))),
          |signVal ((depGet j.val hj pref) l q).1 + cellMidpoint M_k ((depGet j.val hj pref) l q).2| ≤ 2 := fun l q => by
        have hs1 : |signVal ((depGet j.val hj pref) l q).1| = 1 := by
          cases ((depGet j.val hj pref) l q).1 <;> simp [signVal]
        have hc1 : |cellMidpoint M_k ((depGet j.val hj pref) l q).2| ≤ 1 := by
          unfold cellMidpoint
          have hM_r : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hM_pos
          have hc_nn : (0 : ℝ) ≤ (((depGet j.val hj pref) l q).2.val : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor
          · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (((depGet j.val hj pref) l q).2.val : ℝ) + 1) hM_r.le]
          · have hle : (2 * (((depGet j.val hj pref) l q).2.val : ℝ) + 1) / (M_k : ℝ) ≤ 2 := by
              rw [div_le_iff₀ hM_r]
              have hnat : 2 * ((depGet j.val hj pref) l q).2.val + 1 ≤ 2 * M_k := by
                have hlt := ((depGet j.val hj pref) l q).2.isLt; omega
              exact_mod_cast hnat
            linarith
        exact (abs_add_le _ _).trans (by linarith)
      have hsum_B : |∑ l : Fin B_k, (1 / Real.sqrt ((1 : ℕ) : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
            (signVal ((depGet j.val hj pref) l q).1 + cellMidpoint M_k ((depGet j.val hj pref) l q).2)| ≤
          (B_k : ℝ) * 2 := by
        calc _ ≤ ∑ l : Fin B_k, |(1 / Real.sqrt ((1 : ℕ) : ℝ)) *
              ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
                (signVal ((depGet j.val hj pref) l q).1 + cellMidpoint M_k ((depGet j.val hj pref) l q).2)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l : Fin B_k, (2 : ℝ) := by
              refine Finset.sum_le_sum fun l _ => ?_
              simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul]
              calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
                    |signVal ((depGet j.val hj pref) l q).1 + cellMidpoint M_k ((depGet j.val hj pref) l q).2| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i), (2 : ℝ) :=
                    Finset.sum_le_sum fun q _ => hterm_le l q
                _ = 2 := by rw [Finset.sum_const, hcard_fil]; norm_num
          _ = (B_k : ℝ) * 2 := by simp
      have hB_rpos : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB_pos
      rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (if j.val = 0 then bun.t else u) * (B_k : ℝ))]
      calc (|if j.val = 0 then p_pos i / z_prev i else (1 : ℝ)| / (2 * (if j.val = 0 then bun.t else u) * (B_k : ℝ))) *
            |∑ l : Fin B_k, _|
          ≤ (2 / (2 * (if j.val = 0 then bun.t else u) * (B_k : ℝ))) * ((B_k : ℝ) * 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hd_le (by positivity)) hsum_B (abs_nonneg _) (by positivity)
        _ = 2 / (if j.val = 0 then bun.t else u) := by field_simp [hu_pos.ne', hB_rpos.ne']
        _ ≤ 2 / t_min := div_le_div_of_nonneg_left (by norm_num) ht_min_pos hu_ge
    · rw [abs_zero]; positivity
  have hl1 := rotp_coeff_l1_bound (r := r) (g := 2) (γ := 1) (by norm_num) hR2 zero_lt_one le_rfl ⟨k', hk'_lt⟩ hk'
  unfold pathPred
  calc |∑ j ∈ Finset.univ.filter (· < ⟨k', hk'_lt⟩), pathCoeff (rotp r 2 1) ⟨k', hk'_lt⟩ j * y_ext j i|
      ≤ ∑ j ∈ Finset.univ.filter (· < ⟨k', hk'_lt⟩), |pathCoeff (rotp r 2 1) ⟨k', hk'_lt⟩ j * y_ext j i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (· < ⟨k', hk'_lt⟩), |pathCoeff (rotp r 2 1) ⟨k', hk'_lt⟩ j| * (2 / t_min) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy_le j) (abs_nonneg _)
    _ = (∑ j ∈ Finset.univ.filter (· < ⟨k', hk'_lt⟩), |pathCoeff (rotp r 2 1) ⟨k', hk'_lt⟩ j|) * (2 / t_min) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (rotStep r 1 : ℝ)) * (2 / t_min) := mul_le_mul_of_nonneg_right hl1 (by positivity)
    _ = 4 * (pauliS a : ℝ) / t_min := by dsimp only [pauliS, r]; ring

end PairCompiledPulse

/-! ### Section 2: Costed Compiled Circuits, Leaf Helpers & Paired Transition Protocol -/

section PairCompiledProtocol

/-! #### 2.1 Combinator Bridges, Costed Primitives & Leaf Helpers -/

lemma batchBind_eq_protoBind {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B),
      WUP.Foundations.batchBind P f = protoBind P f
  | .halt _, _ => rfl
  | .step _ _ _ _ _ next, f => congrArg _ (funext fun y => batchBind_eq_protoBind (next y) f)

lemma batchMap_eq_protoMap {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B) :
    WUP.Foundations.batchMap g P = protoMap g P :=
  batchBind_eq_protoBind P (fun a => .halt (g a))

lemma batchSeq_eq_protoSeq {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (N : ℕ) (Ps : Fin N → AdaptiveBatchProtocol d α B),
      WUP.Foundations.batchSeq N Ps = protoSeq N Ps
  | 0, _ => rfl
  | N + 1, Ps => by
      dsimp only [WUP.Foundations.batchSeq, protoSeq]
      rw [batchBind_eq_protoBind, batchSeq_eq_protoSeq N (fun i => Ps i.castSucc)]
      congr 1; funext pref
      exact batchMap_eq_protoMap _ (Ps (Fin.last N))

lemma batchRepeat_eq_protoRepeat {d α : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (N : ℕ) (P : AdaptiveBatchProtocol d α B) :
    WUP.Foundations.batchRepeat N P = protoRepeat N P :=
  batchSeq_eq_protoSeq N (fun _ => P)

lemma batchDepSeq_eq_protoDepSeq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (G : ℕ) {α : Fin G → Type} (Ps : ∀ g : Fin G, AdaptiveBatchProtocol d (α g) B),
      WUP.Foundations.batchDepSeq G Ps = protoDepSeq G Ps
  | 0, _, _ => rfl
  | G + 1, α, Ps => by
      dsimp only [WUP.Foundations.batchDepSeq, protoDepSeq]
      rw [batchBind_eq_protoBind, batchDepSeq_eq_protoDepSeq G (fun g => Ps g.castSucc)]
      congr 1; funext pref
      exact batchMap_eq_protoMap _ (Ps (Fin.last G))

/-- Adaptive `K`-step dependent-type sequential `CostedBatchProtocol` over `DepPrefix α K`
    (erasing identically to `depPathBatchProto`). -/
def costedDepPathPair {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B) :
    (K : ℕ) → CostedBatchProtocol d (DepPrefix α K) B
  | 0 => .halt () 0 0
  | K + 1 =>
      CostedBatchProtocol.costedBind (costedDepPathPair α stepProto K) fun pref =>
        CostedBatchProtocol.costedMap (fun out => (pref, out)) 0 0 (stepProto K pref)

lemma toProtocol_costedDepPathPair {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B) :
    ∀ K : ℕ,
      (costedDepPathPair α stepProto K).toProtocol =
        depPathBatchProto α (fun k pref => (stepProto k pref).toProtocol) K
  | 0 => rfl
  | K + 1 => by
      dsimp only [costedDepPathPair, depPathBatchProto]
      rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind,
        toProtocol_costedDepPathPair α stepProto K]
      refine congrArg (protoBind _) (funext fun pref => ?_)
      exact (CostedBatchProtocol.toProtocol_costedMap (β := DepPrefix α (K + 1))
        (fun out => (pref, out)) 0 0 (stepProto K pref)).trans (batchMap_eq_protoMap _ _)

lemma costedDepPathPair_transcriptCopies_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (Cs : ℕ → ℕ) (hC : ∀ k pref τ, (stepProto k pref).transcriptCopies τ ≤ Cs k) :
    ∀ K τ, (costedDepPathPair α stepProto K).transcriptCopies τ ≤ ∑ k ∈ Finset.range K, Cs k
  | 0, ⟨⟩ => le_rfl
  | K + 1, τ => by
      rw [Finset.sum_range_succ]
      exact CostedBatchProtocol.costedBind_transcriptCopies_le _ _
        (costedDepPathPair_transcriptCopies_le α stepProto Cs hC K)
        (fun pref τ' => CostedBatchProtocol.costedMap_transcriptCopies_le _ 0 0 _ (hC K pref) τ') τ

lemma costedDepPathPair_transcriptWork_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (Ws : ℕ → ℕ) (hW : ∀ k pref τ, (stepProto k pref).transcriptWork τ ≤ Ws k) :
    ∀ K τ, (costedDepPathPair α stepProto K).transcriptWork τ ≤ ∑ k ∈ Finset.range K, Ws k
  | 0, ⟨⟩ => le_rfl
  | K + 1, τ => by
      rw [Finset.sum_range_succ]
      exact CostedBatchProtocol.costedBind_transcriptWork_le _ _
        (costedDepPathPair_transcriptWork_le α stepProto Ws hW K)
        (fun pref τ' => (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _ (hW K pref) τ').trans (by omega)) τ

lemma costedDepPathPair_transcriptPeakQubits_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (α : ℕ → Type) (stepProto : ∀ k : ℕ, DepPrefix α k → CostedBatchProtocol d (α k) B)
    (Q : ℕ) (hQ : ∀ k pref τ, (stepProto k pref).transcriptPeakQubits τ ≤ Q) :
    ∀ K τ, (costedDepPathPair α stepProto K).transcriptPeakQubits τ ≤ Q
  | 0, ⟨⟩ => Nat.zero_le _
  | K + 1, τ => by
      have h := CostedBatchProtocol.costedBind_transcriptPeakQubits_le _ _
        (costedDepPathPair_transcriptPeakQubits_le α stepProto Q hQ K)
        (fun pref τ' => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _ (hQ K pref) τ').trans
          (max_le le_rfl (Nat.zero_le _))) τ
      exact h.trans (max_le le_rfl le_rfl)

/-- Costed 0-copy classical random draw erasing identically (`rfl`) to `protoConstRand`. -/
def constRandCosted {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps liveQubits : ℕ) :
    CostedBatchProtocol d (Fin m) B :=
  .step 0 (Nat.zero_le B) m hm (constPOVM dist) 0 0 bitOps liveQubits (fun y => .halt y 0 liveQubits)

@[simp]
lemma constRandCosted_toProtocol {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps liveQubits : ℕ) :
    (constRandCosted (d := d) (B := B) hm dist bitOps liveQubits).toProtocol =
      protoConstRand (d := d) (B := B) hm dist := rfl

lemma constRandCosted_copies {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps liveQubits : ℕ)
    (τ : (constRandCosted (d := d) (B := B) hm dist bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 0 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma constRandCosted_work {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps liveQubits : ℕ)
    (τ : (constRandCosted (d := d) (B := B) hm dist bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptWork τ = bitOps := by
  rcases τ with ⟨_, ⟨⟩⟩; simp [constRandCosted, CostedBatchProtocol.transcriptWork,
    CostedBatchProtocol.transcriptGates, CostedBatchProtocol.transcriptOracleCalls,
    CostedBatchProtocol.transcriptBitOps]

lemma constRandCosted_peakQubits {d : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (hm : 0 < m) (dist : ProbDistribution (Fin m)) (bitOps liveQubits : ℕ)
    (τ : (constRandCosted (d := d) (B := B) hm dist bitOps liveQubits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = liveQubits := by
  rcases τ with ⟨_, ⟨⟩⟩; exact max_self liveQubits

/-- Costed 1-copy measurement step erasing identically (`rfl`) to `singleCopyStep`. -/
def singleCopyCosted {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out d) (gateOps oracleCalls bitOps liveQubits : ℕ) :
    CostedBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 1 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin1Equiv d) Λ))
    gateOps oracleCalls bitOps liveQubits (fun y => .halt (eOut y) 0 liveQubits)

@[simp]
lemma singleCopyCosted_toProtocol {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out d) (gateOps oracleCalls bitOps liveQubits : ℕ) :
    (singleCopyCosted Λ gateOps oracleCalls bitOps liveQubits).toProtocol = singleCopyStep Λ := rfl

lemma singleCopyCosted_copies {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out d) (g o b q : ℕ) (τ : (singleCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 1 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma singleCopyCosted_work {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out d) (g o b q : ℕ) (τ : (singleCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptWork τ = g + o + b := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma singleCopyCosted_peakQubits {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out d) (g o b q : ℕ) (τ : (singleCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = q := by
  rcases τ with ⟨_, ⟨⟩⟩; exact max_self q

/-- Costed 2-copy measurement step erasing identically (`rfl`) to `twoCopyStep`. -/
def twoCopyCosted {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (gateOps oracleCalls bitOps liveQubits : ℕ) :
    CostedBatchProtocol d Out 2 :=
  let eOut : Fin (Fintype.card Out) ≃ Out := (Fintype.equivFin Out).symm
  .step 2 (by omega) (Fintype.card Out) Fintype.card_pos
    (reindexPOVM eOut (pullbackPOVM_equiv (fin2Equiv d) Λ))
    gateOps oracleCalls bitOps liveQubits (fun y => .halt (eOut y) 0 liveQubits)

@[simp]
lemma twoCopyCosted_toProtocol {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (gateOps oracleCalls bitOps liveQubits : ℕ) :
    (twoCopyCosted Λ gateOps oracleCalls bitOps liveQubits).toProtocol = twoCopyStep Λ := rfl

lemma twoCopyCosted_copies {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (g o b q : ℕ) (τ : (twoCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 2 := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma twoCopyCosted_work {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (g o b q : ℕ) (τ : (twoCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptWork τ = g + o + b := by
  rcases τ with ⟨_, ⟨⟩⟩; rfl

lemma twoCopyCosted_peakQubits {d Out : Type} [Fintype d] [DecidableEq d] [Fintype Out] [Nonempty Out]
    (Λ : POVM Out (d × d)) (g o b q : ℕ) (τ : (twoCopyCosted Λ g o b q).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = q := by
  rcases τ with ⟨_, ⟨⟩⟩; exact max_self q

/-- Costed `p_bits`-bit rounded uniform offset cell draw (`0` copies, `0` live qubits,
    erasing to `compiledOffsetCellsProto`). -/
def compiledOffsetCellsCosted {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (M_s : Fin S → ℕ) → (∀ q, 0 < M_s q) → (p_bits : ℕ) →
      CostedBatchProtocol d (∀ q : Fin S, Fin (M_s q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q) 0 0
  | S + 1, M_s, hM, p_bits =>
      have : Nonempty (Fin (M_s (Fin.last S))) := ⟨⟨0, hM (Fin.last S)⟩⟩
      CostedBatchProtocol.costedBind
        (compiledOffsetCellsCosted S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits)
        fun pref =>
          CostedBatchProtocol.costedMap (fun last => Fin.snoc pref last) 0 0
            (constRandCosted (hM (Fin.last S))
              (roundCumProbDist (unifProb (α := Fin (M_s (Fin.last S)))) p_bits)
              (M_s (Fin.last S) * p_bits + p_bits) 0)

lemma compiledOffsetCellsCosted_toProtocol {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ),
      (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).toProtocol =
        compiledOffsetCellsProto (d := d) (B := B) S M_s hM p_bits
  | 0, _, _, _ => rfl
  | S + 1, M_s, hM, p_bits => by
      dsimp only [compiledOffsetCellsCosted, compiledOffsetCellsProto]
      rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind,
        compiledOffsetCellsCosted_toProtocol S _ _ p_bits]
      rfl

lemma compiledOffsetCellsCosted_copies {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
    (τ : (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 0 := by
  have h1 := compiledOffsetCellsProto_copies (d := d) (B := B) S M_s hM p_bits
  have heq := compiledOffsetCellsCosted_toProtocol (d := d) (B := B) S M_s hM p_bits
  exact Nat.le_zero.mp (transcriptCopies_le_nat_of_proto_eq heq 0 (fun τ' => (h1 τ').le) τ)

lemma compiledOffsetCellsCosted_peakQubits {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (τ : (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).Transcript),
      CostedBatchProtocol.transcriptPeakQubits τ ≤ 0
  | 0, _, _, _, ⟨⟩ => le_rfl
  | S + 1, M_s, hM, p_bits, τ => by
      have h := CostedBatchProtocol.costedBind_transcriptPeakQubits_le _ _
        (compiledOffsetCellsCosted_peakQubits S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits)
        (fun _ τ' => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _
          (fun τ1 => (constRandCosted_peakQubits _ _ _ _ τ1).le) τ').trans (max_le le_rfl le_rfl)) τ
      exact h.trans (max_le le_rfl le_rfl)

lemma compiledOffsetCellsCosted_work_le {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
      (τ : (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).Transcript),
      CostedBatchProtocol.transcriptWork τ ≤ ∑ q : Fin S, (M_s q * p_bits + p_bits)
  | 0, _, _, _, ⟨⟩ => le_rfl
  | S + 1, M_s, hM, p_bits, τ => by
      rw [Fin.sum_univ_castSucc]
      exact CostedBatchProtocol.costedBind_transcriptWork_le _ _
        (compiledOffsetCellsCosted_work_le S (fun q => M_s q.castSucc) (fun q => hM q.castSucc) p_bits)
        (fun _ τ' => (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _
          (fun τ1 => (constRandCosted_work _ _ _ _ τ1).le) τ').trans (by omega)) τ

lemma compiledOffsetCellsCosted_tv {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (M_s : Fin S → ℕ) (hM : ∀ q, 0 < M_s q) (p_bits : ℕ)
    (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    ProtoOutTVLe id (compiledOffsetCellsCosted (d := d) (B := B) S M_s hM p_bits).toProtocol
      (offsetCellsProto (d := d) (B := B) S M_s hM) sup
      ((∑ q : Fin S, (M_s q : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))) := by
  rw [compiledOffsetCellsCosted_toProtocol]
  exact compiledOffsetCellsProto_tv S M_s hM p_bits sup

/-- Costed 2-copy Bell pilot step (`2` copies, `2 * n` live qubits, `2 * n` Clifford gates,
    `0` oracle calls, `2 * n` classical readout bit-ops; exact `toProtocol = bellPilotStep n`). -/
def bellPilotCosted (n : ℕ) : CostedBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  twoCopyCosted (bellPOVM n) (2 * n) 0 (2 * n) (2 * n)

@[simp]
lemma bellPilotCosted_toProtocol (n : ℕ) :
    (bellPilotCosted n).toProtocol = bellPilotStep n := rfl

lemma bellPilotCosted_copies (n : ℕ) (τ : (bellPilotCosted n).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 2 :=
  twoCopyCosted_copies _ _ _ _ _ τ

lemma bellPilotCosted_peakQubits (n : ℕ) (τ : (bellPilotCosted n).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = 2 * n :=
  twoCopyCosted_peakQubits _ _ _ _ _ τ

lemma bellPilotCosted_work (n : ℕ) (τ : (bellPilotCosted n).Transcript) :
    CostedBatchProtocol.transcriptWork τ = 4 * n := by
  exact (twoCopyCosted_work (bellPOVM n) (2 * n) 0 (2 * n) (2 * n) τ).trans (by omega)

/-- Costed 1-copy direct Pauli measurement step (`1` copy, `n` live qubits, `8 * n` Clifford gates,
    `0` oracle calls, `n` classical parity bit-ops; exact `toProtocol = pauliDirectStep P`). -/
def pauliDirectStepCosted {n : ℕ} (P : PauliString n) : CostedBatchProtocol (QubitVec n) Qubit 2 :=
  singleCopyCosted (pauliPOVM P) (8 * n) 0 n n

@[simp]
lemma pauliDirectStepCosted_toProtocol {n : ℕ} (P : PauliString n) :
    (pauliDirectStepCosted P).toProtocol = pauliDirectStep P := rfl

lemma pauliDirectStepCosted_copies {n : ℕ} (P : PauliString n) (τ : (pauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptCopies τ = 1 :=
  singleCopyCosted_copies _ _ _ _ _ τ

lemma pauliDirectStepCosted_peakQubits {n : ℕ} (P : PauliString n) (τ : (pauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ = n :=
  singleCopyCosted_peakQubits _ _ _ _ _ τ

lemma pauliDirectStepCosted_work {n : ℕ} (P : PauliString n) (τ : (pauliDirectStepCosted P).Transcript) :
    CostedBatchProtocol.transcriptWork τ = 9 * n := by
  exact (singleCopyCosted_work (pauliPOVM P) (8 * n) 0 n n τ).trans (by omega)

/-! #### 2.2 Uniform Pauli-Pulse Work Bound & Convex-Mixture Output-Law Bridges -/

/-- Explicit polynomial upper bound on `w.length + R * K * sk.bitOps 1 p` when compiling a `K`-term
    Pauli pulse on `q` qubits with `L¹` coefficient norm `≤ Dmax` to error `α > 0`. -/
noncomputable def pauliPulseWorkBound (sk : SolovayKitaevSpec) (q K : ℕ) (Dmax α : ℝ) : ℕ :=
  let Rmax : ℕ := max 1 (Nat.ceil (max Dmax (Dmax ^ 2 / α)))
  let pmax : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (Rmax : ℝ) * (K : ℝ) / α)))
  Nat.ceil ((Rmax : ℝ) * (K : ℝ) *
    (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (pmax : ℝ) ^ sk.polyDeg))

lemma pauliPulseWorkBound_mono (sk : SolovayKitaevSpec)
    {q₁ q₂ K₁ K₂ : ℕ} {D₁ D₂ α : ℝ}
    (hq : q₁ ≤ q₂) (hK1 : 1 ≤ K₁) (hK : K₁ ≤ K₂) (hD0 : 0 ≤ D₁) (hD : D₁ ≤ D₂) (hα : 0 < α) :
    pauliPulseWorkBound sk q₁ K₁ D₁ α ≤ pauliPulseWorkBound sk q₂ K₂ D₂ α := by
  unfold pauliPulseWorkBound
  have hDsq : D₁ ^ 2 ≤ D₂ ^ 2 := by nlinarith
  have hR_le : max 1 (Nat.ceil (max D₁ (D₁ ^ 2 / α))) ≤ max 1 (Nat.ceil (max D₂ (D₂ ^ 2 / α))) := by
    refine max_le_max_left 1 (Nat.ceil_mono (max_le_max hD (div_le_div_of_nonneg_right hDsq hα.le)))
  set R₁ := max 1 (Nat.ceil (max D₁ (D₁ ^ 2 / α)))
  set R₂ := max 1 (Nat.ceil (max D₂ (D₂ ^ 2 / α)))
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
  have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg_pos : 0 < 2 * (R₁ : ℝ) * (K₁ : ℝ) / α := by positivity
  have harg_le : 2 * (R₁ : ℝ) * (K₁ : ℝ) / α ≤ 2 * (R₂ : ℝ) * (K₂ : ℝ) / α := by
    refine div_le_div_of_nonneg_right ?_ hα.le
    have hR' : (R₁ : ℝ) ≤ (R₂ : ℝ) := Nat.cast_le.mpr hR_le
    have hK' : (K₁ : ℝ) ≤ (K₂ : ℝ) := Nat.cast_le.mpr hK
    nlinarith
  have hp_le : max 1 (Nat.ceil (Real.logb 2 (2 * (R₁ : ℝ) * (K₁ : ℝ) / α))) ≤
      max 1 (Nat.ceil (Real.logb 2 (2 * (R₂ : ℝ) * (K₂ : ℝ) / α))) :=
    max_le_max_left 1 (Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) harg_pos harg_le))
  set p₁ := max 1 (Nat.ceil (Real.logb 2 (2 * (R₁ : ℝ) * (K₁ : ℝ) / α)))
  set p₂ := max 1 (Nat.ceil (Real.logb 2 (2 * (R₂ : ℝ) * (K₂ : ℝ) / α)))
  refine Nat.ceil_mono ?_
  have hC0 : 0 ≤ sk.constC := sk.constC_pos.le
  have hppow : (p₁ : ℝ) ^ sk.polyDeg ≤ (p₂ : ℝ) ^ sk.polyDeg :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hp_le) _
  have hinner : 8 * (q₁ : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (p₁ : ℝ) ^ sk.polyDeg ≤
      8 * (q₂ : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (p₂ : ℝ) ^ sk.polyDeg := by
    have hq' : (q₁ : ℝ) ≤ (q₂ : ℝ) := Nat.cast_le.mpr hq
    have h2p : (0 : ℝ) ≤ 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg := by positivity
    nlinarith
  have hRK : (R₁ : ℝ) * (K₁ : ℝ) ≤ (R₂ : ℝ) * (K₂ : ℝ) :=
    mul_le_mul (Nat.cast_le.mpr hR_le) (Nat.cast_le.mpr hK) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul hRK hinner (by positivity) (by positivity)

lemma compile_pauli_pulse_work_le (sk : SolovayKitaevSpec) {q K : ℕ} (hK : 1 ≤ K)
    (P : Fin K → PauliString q) (c : Fin K → ℝ) {α : ℝ} (hα : 0 < α)
    {Dmax : ℝ} (hD : ∑ j : Fin K, |c j| ≤ Dmax) :
    let D : ℝ := ∑ j : Fin K, |c j|
    let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α)))
    let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (K : ℝ) / α)))
    let w := (compile_pauli_pulse_cliffordT sk hK P c hα).choose
    w.length + R * K * sk.bitOps 1 p ≤ pauliPulseWorkBound sk q K Dmax α := by
  intro D R p w
  obtain ⟨_, _, _, hlen_r, hbit_r, _⟩ := (compile_pauli_pulse_cliffordT sk hK P c hα).choose_spec
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hlen_r' : (w.length : ℝ) ≤ (R : ℝ) * (K : ℝ) *
      (8 * (q : ℝ) + sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) := hlen_r
  have hbit_r' : ((R * K * sk.bitOps 1 p : ℕ) : ℝ) ≤ (R : ℝ) * (K : ℝ) *
      (sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) := hbit_r
  have hle_D : w.length + R * K * sk.bitOps 1 p ≤ pauliPulseWorkBound sk q K D α := by
    have hreal : ((w.length + R * K * sk.bitOps 1 p : ℕ) : ℝ) ≤
        (R : ℝ) * (K : ℝ) *
          (8 * (q : ℝ) + 2 * sk.constC * (2 : ℝ) ^ sk.polyDeg * (p : ℝ) ^ sk.polyDeg) := by
      rw [Nat.cast_add]
      linarith
    have hceil : ((w.length + R * K * sk.bitOps 1 p : ℕ) : ℝ) ≤
        ((pauliPulseWorkBound sk q K D α : ℕ) : ℝ) :=
      hreal.trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hceil
  exact hle_D.trans (pauliPulseWorkBound_mono sk le_rfl hK le_rfl hD0 hD hα)

private lemma protoBind_constRand_singleCopyStep_outputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] [Nonempty Out] {L : ℕ} (hL : 0 < L)
    (w : ProbDistribution (Fin L)) (M : Fin L → POVM Out d) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw
        (protoBind (protoConstRand hL w) fun l => singleCopyStep (M l))
        (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw
        (singleCopyStep (convexMixPOVM w M))
        (AdaptiveBatchProtocol.iidSupply ρ) := by
  classical
  ext y
  rw [singleCopyStep_outputLaw, convexMixPOVM_measure]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw
      (protoBind (protoConstRand hL w) fun l => singleCopyStep (M l))
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have h1 : ∀ l : Fin L,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (singleCopyStep (M l))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((M l).measure ρ y : ℝ) := fun l => by
    have h2 := congrArg (fun p => (p y : ℝ)) (singleCopyStep_outputLaw (M l) ρ)
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
  simp_rw [h1]
  rw [WUP.PauliTomography.probExpect_transcript_eq_output (f := fun l : Fin L => ((M l).measure ρ y : ℝ)),
    protoConstRand_outputLaw]
  rfl

private lemma protoBind_constRand_twoCopyStep_outputLaw {d Out : Type} [Fintype d] [DecidableEq d]
    [Fintype Out] [DecidableEq Out] [Nonempty Out] {L : ℕ} (hL : 0 < L)
    (w : ProbDistribution (Fin L)) (M : Fin L → POVM Out (d × d)) (ρ : MState d) :
    AdaptiveBatchProtocol.outputLaw
        (protoBind (protoConstRand hL w) fun l => twoCopyStep (M l))
        (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw
        (twoCopyStep (convexMixPOVM w M))
        (AdaptiveBatchProtocol.iidSupply ρ) := by
  classical
  ext y
  rw [twoCopyStep_outputLaw, convexMixPOVM_measure]
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw
      (protoBind (protoConstRand hL w) fun l => twoCopyStep (M l))
      (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoBind_probEvent_out (E := (· = y))]
  have h1 : ∀ l : Fin L,
      probEvent (AdaptiveBatchProtocol.transcriptLaw (twoCopyStep (M l))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) =
      ((M l).measure (ρ ⊗ᴹ ρ) y : ℝ) := fun l => by
    have h2 := congrArg (fun p => (p y : ℝ)) (twoCopyStep_outputLaw (M l) ρ)
    simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent] using h2
  simp_rw [h1]
  rw [WUP.PauliTomography.probExpect_transcript_eq_output (f := fun l : Fin L => ((M l).measure (ρ ⊗ᴹ ρ) y : ℝ)),
    protoConstRand_outputLaw]
  rfl

/-! #### 2.3 Full-Transcript `cHat` Bound -/

/-- Single-step reading bound `|pairStepReading ... k out i| ≤ 2 / t_min` for every step `k`
    and every step output `out` (deterministic, holds even on pilot failure). -/
lemma pairStepReading_abs_le {n m G : ℕ} (a u : ℝ)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hR1 : 1 ≤ pauliR a)
    {t_min : ℝ} (ht_min_pos : 0 < t_min) (ht_bun : t_min ≤ bun.t) (ht_u : t_min ≤ u)
    (k : ℕ) (out : pairTransitionStepV a u bun k) (i : Fin m) :
    |pairStepReading a u bun p_pos z_prev k out i| ≤ 2 / t_min := by
  let r := pauliR a
  unfold pairStepReading
  have hB_pos : 0 < (if k = 0 then rotStep r 1 * pairB a else pairB a) := by
    split_ifs
    · exact Nat.mul_pos (rotStep_bounds hR1 zero_lt_one le_rfl).1 (le_max_left 1 _)
    · exact le_max_left 1 _
  have hu_ge : t_min ≤ (if k = 0 then bun.t else u) := by split_ifs; exact ht_bun; exact ht_u
  have hu_pos : 0 < (if k = 0 then bun.t else u) := lt_of_lt_of_le ht_min_pos hu_ge
  have hd_le : |if k = 0 then p_pos i / z_prev i else (1 : ℝ)| ≤ 2 := by
    split_ifs
    · exact hd0 i
    · norm_num
  let M_k : ℕ := if k = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
  let B_k : ℕ := if k = 0 then rotStep r 1 * pairB a else pairB a
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  have hcard_fil : (Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i)).card = 1 := by
    symm
    calc 1 = (Finset.univ : Finset (Fin 1)).card := by simp
      _ = (Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i)).card := by
          refine Finset.card_bij (fun t' _ => eS ⟨i, t'⟩) (fun t' _ => by simp)
            (fun t₁ _ t₂ _ h => by
              have h' := eS.injective h
              exact eq_of_heq (Sigma.mk.inj_iff.mp h').2)
            (fun q hq => by
              have h1 : (eS.symm q).1 = i := (Finset.mem_filter.mp hq).2
              rcases hsq : eS.symm q with ⟨i', t'⟩
              rw [hsq] at h1; dsimp only at h1; subst h1
              refine ⟨t', Finset.mem_univ _, ?_⟩
              rw [← hsq, Equiv.apply_symm_apply])
  have hM_pos : 0 < M_k := by dsimp only [M_k]; split_ifs <;> exact le_max_left 1 _
  have hterm_le : ∀ (l : Fin B_k) (q : Fin (∑ _i : Fin m, (1 : ℕ))),
      |signVal (out l q).1 + cellMidpoint M_k (out l q).2| ≤ 2 := fun l q => by
    have hs1 : |signVal (out l q).1| = 1 := by cases (out l q).1 <;> simp [signVal]
    have hc1 : |cellMidpoint M_k (out l q).2| ≤ 1 := by
      unfold cellMidpoint
      have hM_r : (0 : ℝ) < (M_k : ℝ) := Nat.cast_pos.mpr hM_pos
      have hc_nn : (0 : ℝ) ≤ ((out l q).2.val : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor
      · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 2 * ((out l q).2.val : ℝ) + 1) hM_r.le]
      · have hle : (2 * ((out l q).2.val : ℝ) + 1) / (M_k : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hM_r]
          have hnat : 2 * (out l q).2.val + 1 ≤ 2 * M_k := by
            have hlt := (out l q).2.isLt; omega
          exact_mod_cast hnat
        linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hsum_B : |∑ l : Fin B_k, (1 / Real.sqrt ((1 : ℕ) : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
        (signVal (out l q).1 + cellMidpoint M_k (out l q).2)| ≤
      (B_k : ℝ) * 2 := by
    calc _ ≤ ∑ l : Fin B_k, |(1 / Real.sqrt ((1 : ℕ) : ℝ)) *
          ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
            (signVal (out l q).1 + cellMidpoint M_k (out l q).2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin B_k, (2 : ℝ) := by
          refine Finset.sum_le_sum fun l _ => ?_
          simp only [Nat.cast_one, Real.sqrt_one, div_one, one_mul]
          calc _ ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
                |signVal (out l q).1 + cellMidpoint M_k (out l q).2| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i), (2 : ℝ) :=
                Finset.sum_le_sum fun q _ => hterm_le l q
            _ = 2 := by rw [Finset.sum_const, hcard_fil]; norm_num
      _ = (B_k : ℝ) * 2 := by simp
  have hB_rpos : (0 : ℝ) < (B_k : ℝ) := Nat.cast_pos.mpr hB_pos
  rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (if k = 0 then bun.t else u) * (B_k : ℝ))]
  calc (|if k = 0 then p_pos i / z_prev i else (1 : ℝ)| / (2 * (if k = 0 then bun.t else u) * (B_k : ℝ))) *
        |∑ l : Fin B_k, _|
      ≤ (2 / (2 * (if k = 0 then bun.t else u) * (B_k : ℝ))) * ((B_k : ℝ) * 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hd_le (by positivity)) hsum_B (abs_nonneg _) (by positivity)
    _ = 2 / (if k = 0 then bun.t else u) := by field_simp [hu_pos.ne', hB_rpos.ne']
    _ ≤ 2 / t_min := div_le_div_of_nonneg_left (by norm_num) ht_min_pos hu_ge

/-- Deterministic `L∞` bound on `pathPred` for every step `0 < k' < 2 * s + 1` of the full
    transcript `h : DepPrefix (pairTransitionStepV a u bun) (2 * s + 1)`. -/
lemma pairFeedback_full_cHat_abs_le {n m G : ℕ} (a u : ℝ)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (hR2 : 2 ≤ pauliR a)
    {t_min : ℝ} (ht_min_pos : 0 < t_min) (ht_bun : t_min ≤ bun.t) (ht_u : t_min ≤ u)
    (h : DepPrefix (pairTransitionStepV a u bun) (2 * rotStep (pauliR a) 1 + 1))
    (k' : Fin (2 * rotStep (pauliR a) 1 + 1)) (hk' : 0 < k'.val) (i : Fin m) :
    let r := pauliR a
    let y_full : Fin (2 * rotStep r 1 + 1) → Fin m → ℝ := fun j i' =>
      pairStepReading a u bun p_pos z_prev j.val (depGet j.val j.isLt h) i'
    |pathPred (rotp r 2 1) y_full k' i| ≤ 4 * (pauliS a : ℝ) / t_min := by
  intro r y_full
  have hR1 : 1 ≤ r := by omega
  have hl1 := rotp_coeff_l1_bound (r := r) (g := 2) (γ := 1) (by norm_num) hR2 zero_lt_one le_rfl k' hk'
  unfold pathPred
  calc |∑ j ∈ Finset.univ.filter (· < k'), pathCoeff (rotp r 2 1) k' j * y_full j i|
      ≤ ∑ j ∈ Finset.univ.filter (· < k'), |pathCoeff (rotp r 2 1) k' j * y_full j i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (· < k'), |pathCoeff (rotp r 2 1) k' j| * (2 / t_min) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (pairStepReading_abs_le a u bun p_pos z_prev hd0 hR1 ht_min_pos ht_bun ht_u j.val (depGet j.val j.isLt h) i)
          (abs_nonneg _)
    _ = (∑ j ∈ Finset.univ.filter (· < k'), |pathCoeff (rotp r 2 1) k' j|) * (2 / t_min) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * (rotStep r 1 : ℝ)) * (2 / t_min) := mul_le_mul_of_nonneg_right hl1 (by positivity)
    _ = 4 * (pauliS a : ℝ) / t_min := by dsimp only [pauliS, r]; ring

/-! #### 2.4 Compiled Two-Copy Training & Single-Copy Verification Circuits -/

/-- Compiled two-copy empirical-square training circuit storing the exact Pauli-pulse prediction
    vectors `cHat l : Fin m → ℝ` for each mixture branch `l : Fin L_mix`. -/
structure CompiledPairTrainCircuit (n m : ℕ) where
  hm : 1 ≤ m
  P_pos : Fin m → PauliString n
  u : ℝ
  hu_pos : 0 < u
  L_mix : ℕ
  hL_pos : 0 < L_mix
  weights : ProbDistribution (Fin L_mix)
  cHat : Fin L_mix → Fin m → ℝ

namespace CompiledPairTrainCircuit

/-- Exact erasure to the ideal `PairTrainCircuit n m`. -/
def toIdeal {n m : ℕ} (C : CompiledPairTrainCircuit n m) : PairTrainCircuit n m where
  P_pos := C.P_pos
  u := C.u
  hu_pos := C.hu_pos
  L_mix := C.L_mix
  weights := C.weights
  fields := fun l => pairLossField C.P_pos C.u (C.cHat l)

/-- Costed compiled 2-copy readout protocol (`2` copies, `2 * n + m` live qubits, `0` extra ancillas):
    samples `l` from `roundCumProbDist C.weights p_bits`, then executes `compiledPairTrainPOVM`
    charging actual Clifford+T gate count + Solovay-Kitaev synthesis bit-ops. -/
noncomputable def compiledReadoutCosted {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  CostedBatchProtocol.costedBind
    (constRandCosted C.hL_pos (roundCumProbDist C.weights p_bits) (C.L_mix * p_bits + p_bits) 0)
    fun l =>
      let w := compiledPairTrainPulseWord sk C.hm C.P_pos C.u (C.cHat l) hα
      let D : ℝ := ∑ j : Fin (6 * m), |pairTrainPulseCoeff C.u (C.cHat l) j|
      let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
      let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((6 * m : ℕ) : ℝ) / α_pulse)))
      twoCopyCosted (compiledPairTrainPOVM sk C.hm C.P_pos C.u (C.cHat l) hα)
        (w.length + 2 * m) 0 (R * (6 * m) * sk.bitOps 1 p + m) (2 * n + m)

lemma compiledReadoutCosted_copies {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ 2 := by
  unfold compiledReadoutCosted at τ
  exact (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ1 => (constRandCosted_copies _ _ _ _ τ1).le)
    (fun _ τ2 => (twoCopyCosted_copies _ _ _ _ _ τ2).le) τ).trans (by omega)

lemma compiledReadoutCosted_peakQubits {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n + m := by
  unfold compiledReadoutCosted at τ
  exact (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := 2 * n + m) _ _
    (fun τ1 => (constRandCosted_peakQubits _ _ _ _ τ1).le)
    (fun _ τ2 => (twoCopyCosted_peakQubits _ _ _ _ _ τ2).le) τ).trans (max_le (Nat.zero_le _) le_rfl)

lemma compiledReadoutCosted_work_le {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    {u_max c_max : ℝ} (hu : C.u ≤ u_max) (hc : ∀ l i, |C.cHat l i| ≤ c_max)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    let D_tr : ℝ := (m : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * c_max ^ 2 +
      16 * u_max ^ 2 * c_max + u_max / 2)
    CostedBatchProtocol.transcriptWork τ ≤
      (C.L_mix * p_bits + p_bits) + 3 * m + pauliPulseWorkBound sk (2 * n + m) (6 * m) D_tr α_pulse := by
  intro D_tr
  unfold compiledReadoutCosted at τ ⊢
  have hu0 : 0 ≤ C.u := C.hu_pos.le
  have hD_le : ∀ l : Fin C.L_mix, ∑ j : Fin (6 * m), |pairTrainPulseCoeff C.u (C.cHat l) j| ≤ D_tr := fun l => by
    calc ∑ j : Fin (6 * m), |pairTrainPulseCoeff C.u (C.cHat l) j|
        ≤ ∑ i : Fin m, (4 * C.u ^ 2 + 16 * C.u ^ 2 * (C.cHat l i) ^ 2 +
            16 * C.u ^ 2 * |C.cHat l i| + |C.u| / 2) := pairTrainPulse_l1_le C.u (C.cHat l)
      _ ≤ ∑ _i : Fin m, (4 * u_max ^ 2 + 16 * u_max ^ 2 * c_max ^ 2 +
            16 * u_max ^ 2 * c_max + u_max / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hci := hc l i
          have hci0 : 0 ≤ |C.cHat l i| := abs_nonneg _
          have hcsq : (C.cHat l i) ^ 2 ≤ c_max ^ 2 := by rw [← sq_abs]; nlinarith
          have husq : C.u ^ 2 ≤ u_max ^ 2 := by nlinarith
          have hc0 : 0 ≤ c_max := le_trans hci0 hci
          have habsu : |C.u| = C.u := abs_of_nonneg hu0
          rw [habsu]
          have h1 : C.u ^ 2 * (C.cHat l i) ^ 2 ≤ u_max ^ 2 * c_max ^ 2 :=
            mul_le_mul husq hcsq (sq_nonneg _) (sq_nonneg _)
          have h2 : C.u ^ 2 * |C.cHat l i| ≤ u_max ^ 2 * c_max :=
            mul_le_mul husq hci hci0 (sq_nonneg _)
          linarith
      _ = D_tr := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D_tr]
  have hstep := CostedBatchProtocol.costedBind_transcriptWork_le
    (C₁ := C.L_mix * p_bits + p_bits)
    (C₂ := 3 * m + pauliPulseWorkBound sk (2 * n + m) (6 * m) D_tr α_pulse) _ _
    (fun τ1 => (constRandCosted_work _ _ _ _ τ1).le)
    (fun l τ2 => by
      rw [twoCopyCosted_work]
      have hw := compile_pauli_pulse_work_le sk (show 1 ≤ 6 * m by have := C.hm; omega)
        (pairTrainPulsePauli C.P_pos) (pairTrainPulseCoeff C.u (C.cHat l)) hα (hD_le l)
      dsimp only [compiledPairTrainPulseWord]
      omega) τ
  exact hstep.trans (by omega)

lemma compiledReadoutCosted_tv {n m : ℕ} (C : CompiledPairTrainCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.compiledReadoutCosted sk hα p_bits).toProtocol C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  have hcomp_eq : (C.compiledReadoutCosted sk hα p_bits).toProtocol =
      protoBind (protoConstRand C.hL_pos (roundCumProbDist C.weights p_bits))
        (fun l => twoCopyStep (compiledPairTrainPOVM sk C.hm C.P_pos C.u (C.cHat l) hα)) := by
    unfold compiledReadoutCosted
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, constRandCosted_toProtocol]
    rfl
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.weights)
    (fun l => twoCopyStep (pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => pairTestOp (C.P_pos i)) C.u))
  have hmid : ProtoOutTVLe id (C.compiledReadoutCosted sk hα p_bits).toProtocol P_mid
      (AdaptiveBatchProtocol.iidSupply ρ) ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
    rw [hcomp_eq]
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact roundCumProbDist_tvDist_le C.weights p_bits
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
      exact (compile_pairTrainingPulse_cliffordT sk C.hm C.P_pos C.u (C.cHat l) hα).2.2.2.2 (ρ ⊗ᴹ ρ)
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_twoCopyStep_outputLaw C.hL_pos C.weights
      (fun l => pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => pairTestOp (C.P_pos i)) C.u) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact hmid f hf0 hf1

end CompiledPairTrainCircuit

/-- Compiled single-copy verification circuit storing global-phase offsets `c0 l : ℝ` and
    linear Pauli coefficients `cF l : Fin m → ℝ` so that `fields l = c0 l • 1 + ∑ i, cF l i • P_i`.
    Covers BOTH Turn 2 `singleLossField` (via `singleLossField_eq_const_add_lin`) AND cold start
    (`c0 = 0, cF = 0`) while compiling only `2 * m` non-identity Pauli strings! -/
structure CompiledPairVerifCircuit (n m : ℕ) where
  hm : 1 ≤ m
  P_pos : Fin m → PauliString n
  u : ℝ
  hu_pos : 0 < u
  L_mix : ℕ
  hL_pos : 0 < L_mix
  weights : ProbDistribution (Fin L_mix)
  c0 : Fin L_mix → ℝ
  cF : Fin L_mix → Fin m → ℝ

namespace CompiledPairVerifCircuit

/-- Exact erasure to the ideal `PairVerifCircuit n m`. -/
def toIdeal {n m : ℕ} (C : CompiledPairVerifCircuit n m) : PairVerifCircuit n m where
  P_pos := C.P_pos
  u := C.u
  hu_pos := C.hu_pos
  L_mix := C.L_mix
  weights := C.weights
  fields := fun l =>
    C.c0 l • (1 : HermitianMat (QubitVec n) ℂ) +
      ∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i)

/-- Costed compiled 1-copy verification readout (`1` copy, `n + m` live qubits, `0` extra ancillas). -/
noncomputable def compiledReadoutCosted {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  CostedBatchProtocol.costedBind
    (constRandCosted C.hL_pos (roundCumProbDist C.weights p_bits) (C.L_mix * p_bits + p_bits) 0)
    fun l =>
      let w := compiledSingleVerifPulseWord sk C.hm C.P_pos C.u (C.cF l) hα
      let D : ℝ := ∑ j : Fin (2 * m), |singleVerifPulseCoeff C.u (C.cF l) j|
      let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
      let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((2 * m : ℕ) : ℝ) / α_pulse)))
      singleCopyCosted (compiledSingleVerifPOVM sk C.hm C.P_pos C.u (C.cF l) hα)
        (w.length + 2 * m) 0 (R * (2 * m) * sk.bitOps 1 p + m) (n + m)

lemma compiledReadoutCosted_copies {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ 1 := by
  unfold compiledReadoutCosted at τ
  exact (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 0) (C₂ := 1) _ _
    (fun τ1 => (constRandCosted_copies _ _ _ _ τ1).le)
    (fun _ τ2 => (singleCopyCosted_copies _ _ _ _ _ τ2).le) τ).trans (by omega)

lemma compiledReadoutCosted_peakQubits {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ n + m := by
  unfold compiledReadoutCosted at τ
  exact (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := n + m) _ _
    (fun τ1 => (constRandCosted_peakQubits _ _ _ _ τ1).le)
    (fun _ τ2 => (singleCopyCosted_peakQubits _ _ _ _ _ τ2).le) τ).trans (max_le (Nat.zero_le _) le_rfl)

lemma compiledReadoutCosted_work_le {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    {D_f u_max : ℝ} (hDf : ∀ l, ∑ i : Fin m, |C.cF l i| ≤ D_f) (hu : C.u ≤ u_max)
    (τ : (C.compiledReadoutCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      (C.L_mix * p_bits + p_bits) + 3 * m +
        pauliPulseWorkBound sk (n + m) (2 * m) (D_f + (m : ℝ) * u_max / 2) α_pulse := by
  unfold compiledReadoutCosted at τ ⊢
  have hD_le : ∀ l : Fin C.L_mix,
      ∑ j : Fin (2 * m), |singleVerifPulseCoeff C.u (C.cF l) j| ≤ D_f + (m : ℝ) * u_max / 2 := fun l => by
    rw [singleVerifPulse_l1_le, abs_of_pos C.hu_pos]
    have h1 := hDf l
    have h2 : (m : ℝ) * C.u / 2 ≤ (m : ℝ) * u_max / 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    linarith
  have hstep := CostedBatchProtocol.costedBind_transcriptWork_le
    (C₁ := C.L_mix * p_bits + p_bits)
    (C₂ := 3 * m + pauliPulseWorkBound sk (n + m) (2 * m) (D_f + (m : ℝ) * u_max / 2) α_pulse) _ _
    (fun τ1 => (constRandCosted_work _ _ _ _ τ1).le)
    (fun l τ2 => by
      rw [singleCopyCosted_work]
      have hw := compile_pauli_pulse_work_le sk (show 1 ≤ 2 * m by have := C.hm; omega)
        (singleVerifPulsePauli C.P_pos) (singleVerifPulseCoeff C.u (C.cF l)) hα (hD_le l)
      dsimp only [compiledSingleVerifPulseWord]
      omega) τ
  exact hstep.trans (by omega)

lemma compiledReadoutCosted_tv {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.compiledReadoutCosted sk hα p_bits).toProtocol C.toIdeal.readoutProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  have hcomp_eq : (C.compiledReadoutCosted sk hα p_bits).toProtocol =
      protoBind (protoConstRand C.hL_pos (roundCumProbDist C.weights p_bits))
        (fun l => singleCopyStep (compiledSingleVerifPOVM sk C.hm C.P_pos C.u (C.cF l) hα)) := by
    unfold compiledReadoutCosted
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, constRandCosted_toProtocol]
    rfl
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.weights)
    (fun l => singleCopyStep (pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u))
  have hmid : ProtoOutTVLe id (C.compiledReadoutCosted sk hα p_bits).toProtocol P_mid
      (AdaptiveBatchProtocol.iidSupply ρ) ((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
    rw [hcomp_eq]
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact roundCumProbDist_tvDist_le C.weights p_bits
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [singleCopyStep_outputLaw, singleCopyStep_outputLaw]
      exact (compile_singleVerifPulse_cliffordT sk C.hm C.P_pos C.u (C.cF l) hα).2.2.2.2 (C.c0 l) ρ
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_singleCopyStep_outputLaw C.hL_pos C.weights
      (fun l => pairWeakMeasPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.readoutProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact hmid f hf0 hf1

/-- Costed compiled 2-copy Bell comparison against `C.toIdeal.replayState ρ` (`2` copies,
    `2 * n` live qubits, `0` extra ancillas): draws mixture index `l` via `roundCumProbDist`,
    uniform branch sign `z ∈ {0, 1}^m`, and midpoint stopping time `τ_q`, executes
    `compiledBranchWord` on the left copy, then performs Clifford Bell measurement `bellPOVM n`. -/
noncomputable def compiledBellCompareCosted {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ) :
    CostedBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  let eZ : Fin (Fintype.card (QubitVec m)) ≃ QubitVec m := (Fintype.equivFin (QubitVec m)).symm
  have hcardZ : 0 < Fintype.card (QubitVec m) := Fintype.card_pos
  have hNq : 0 < 2 ^ p_bits := pow_pos (by norm_num) p_bits
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  have : Nonempty (Fin (Fintype.card (QubitVec m))) := ⟨⟨0, hcardZ⟩⟩
  have : Nonempty (Fin (2 ^ p_bits)) := ⟨⟨0, hNq⟩⟩
  CostedBatchProtocol.costedBind
    (constRandCosted C.hL_pos (roundCumProbDist C.weights p_bits) (C.L_mix * p_bits + p_bits) 0)
    fun l =>
      CostedBatchProtocol.costedBind
        (constRandCosted hcardZ (unifProb (α := Fin (Fintype.card (QubitVec m)))) m 0)
        fun iz =>
          let z := eZ iz
          CostedBatchProtocol.costedBind
            (constRandCosted hNq (unifProb (α := Fin (2 ^ p_bits))) p_bits 0)
            fun q =>
              let τ_q : ℝ := ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)
              let w := compiledBranchWord sk C.hm C.P_pos (C.cF l) C.u z τ_q hα
              let D : ℝ := ∑ i : Fin m, |τ_q * (C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2)|
              let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
              let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (m : ℝ) / α_pulse)))
              twoCopyCosted
                (unitaryPullbackPOVM
                  (evalCliffordTWord w ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
                  (kronecker_mem_unitary (evalCliffordTWord_mem_unitary w) (Submonoid.one_mem _))
                  (bellPOVM n))
                (w.length + 2 * n) 0 (R * m * sk.bitOps 1 p + 2 * n) (2 * n)

lemma compiledBellCompareCosted_copies {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledBellCompareCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ 2 := by
  unfold compiledBellCompareCosted at τ
  refine (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
    (fun τ1 => (constRandCosted_copies _ _ _ _ τ1).le)
    (fun _ τ2 => (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
      (fun τ3 => (constRandCosted_copies _ _ _ _ τ3).le)
      (fun _ τ4 => (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 0) (C₂ := 2) _ _
        (fun τ5 => (constRandCosted_copies _ _ _ _ τ5).le)
        (fun _ τ6 => (twoCopyCosted_copies _ _ _ _ _ τ6).le) τ4).trans (by omega))
      τ2).trans (by omega)) τ).trans (by omega)

lemma compiledBellCompareCosted_peakQubits {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (τ : (C.compiledBellCompareCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n := by
  unfold compiledBellCompareCosted at τ
  refine (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := 2 * n) _ _
    (fun τ1 => (constRandCosted_peakQubits _ _ _ _ τ1).le)
    (fun _ τ2 => (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := 2 * n) _ _
      (fun τ3 => (constRandCosted_peakQubits _ _ _ _ τ3).le)
      (fun _ τ4 => (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := 0) (Q₂ := 2 * n) _ _
        (fun τ5 => (constRandCosted_peakQubits _ _ _ _ τ5).le)
        (fun _ τ6 => (twoCopyCosted_peakQubits _ _ _ _ _ τ6).le) τ4).trans (max_le (Nat.zero_le _) le_rfl))
      τ2).trans (max_le (Nat.zero_le _) le_rfl)) τ).trans (max_le (Nat.zero_le _) le_rfl)

lemma compiledBellCompareCosted_work_le {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    {D_f u_max : ℝ} (hDf : ∀ l, ∑ i : Fin m, |C.cF l i| ≤ D_f) (hu : C.u ≤ u_max)
    (τ : (C.compiledBellCompareCosted sk hα p_bits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      (C.L_mix * p_bits + p_bits) + m + p_bits + 4 * n +
        pauliPulseWorkBound sk n m (D_f + u_max * (m : ℝ) / 2) α_pulse := by
  unfold compiledBellCompareCosted at τ ⊢
  have hD_le : ∀ (l : Fin C.L_mix) (z : QubitVec m) (q : Fin (2 ^ p_bits)),
      let τ_q : ℝ := ((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)
      ∑ i : Fin m, |τ_q * (C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2)| ≤
        D_f + u_max * (m : ℝ) / 2 := fun l z q => by
    intro τ_q
    have hNq_pos : (0 : ℝ) < ((2 ^ p_bits : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos (by norm_num) p_bits)
    have hτ0 : 0 ≤ τ_q := by
      dsimp only [τ_q]; positivity
    have hτ1 : τ_q ≤ 1 := by
      dsimp only [τ_q]
      rw [div_le_one hNq_pos]
      have hlt : (q.val : ℝ) + 1 ≤ ((2 ^ p_bits : ℕ) : ℝ) := by exact_mod_cast q.isLt
      linarith
    calc ∑ i : Fin m, |τ_q * (C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2)|
        = ∑ i : Fin m, τ_q * |C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2| := by
          refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg hτ0]
      _ ≤ ∑ i : Fin m, (|C.cF l i| + u_max / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : τ_q * |C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2| ≤
              1 * |C.cF l i + C.u * WUP.WeakMeasurement.qubitSign (z i) / 2| :=
            mul_le_mul_of_nonneg_right hτ1 (abs_nonneg _)
          have hs : |WUP.WeakMeasurement.qubitSign (z i)| = 1 := by
            unfold WUP.WeakMeasurement.qubitSign; split_ifs <;> norm_num
          have h2 : |C.u * WUP.WeakMeasurement.qubitSign (z i) / 2| = C.u / 2 := by
            rw [abs_div, abs_mul, hs, mul_one, abs_of_pos C.hu_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h3 := abs_add_le (C.cF l i) (C.u * WUP.WeakMeasurement.qubitSign (z i) / 2)
          linarith
      _ = (∑ i : Fin m, |C.cF l i|) + (m : ℝ) * (u_max / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ D_f + u_max * (m : ℝ) / 2 := by linarith [hDf l]
  have hstep := CostedBatchProtocol.costedBind_transcriptWork_le
    (C₁ := C.L_mix * p_bits + p_bits)
    (C₂ := m + (p_bits + (4 * n + pauliPulseWorkBound sk n m (D_f + u_max * (m : ℝ) / 2) α_pulse))) _ _
    (fun τ1 => (constRandCosted_work _ _ _ _ τ1).le)
    (fun l τ2 => CostedBatchProtocol.costedBind_transcriptWork_le
      (C₁ := m) (C₂ := p_bits + (4 * n + pauliPulseWorkBound sk n m (D_f + u_max * (m : ℝ) / 2) α_pulse)) _ _
      (fun τ3 => (constRandCosted_work _ _ _ _ τ3).le)
      (fun iz τ4 => CostedBatchProtocol.costedBind_transcriptWork_le
        (C₁ := p_bits) (C₂ := 4 * n + pauliPulseWorkBound sk n m (D_f + u_max * (m : ℝ) / 2) α_pulse) _ _
        (fun τ5 => (constRandCosted_work _ _ _ _ τ5).le)
        (fun q τ6 => by
          rw [twoCopyCosted_work]
          have hw := compile_pauli_pulse_work_le sk C.hm C.P_pos
            (fun i => (((q.val : ℝ) + 1 / 2) / ((2 ^ p_bits : ℕ) : ℝ)) *
              (C.cF l i + C.u * WUP.WeakMeasurement.qubitSign ((Fintype.equivFin (QubitVec m)).symm iz i) / 2))
            hα (hD_le l ((Fintype.equivFin (QubitVec m)).symm iz) q)
          dsimp only [compiledBranchWord]
          omega) τ4) τ2) τ
  exact hstep.trans (by omega)

lemma compiledBellCompareCosted_tv {n m : ℕ} (C : CompiledPairVerifCircuit n m)
    (sk : SolovayKitaevSpec) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    {D_f : ℝ} (hDf : ∀ l, ∑ i : Fin m, |C.cF l i| ≤ D_f)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe id (C.compiledBellCompareCosted sk hα p_bits).toProtocol C.toIdeal.bellCompareProto
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.L_mix : ℝ) + D_f + |C.u| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
  have : Nonempty (Fin C.L_mix) := ⟨⟨0, C.hL_pos⟩⟩
  have hcomp_eq : (C.compiledBellCompareCosted sk hα p_bits).toProtocol =
      protoBind (protoConstRand C.hL_pos (roundCumProbDist C.weights p_bits))
        (fun l => compiledLeftSlotReplayProto sk C.hm C.P_pos (C.cF l) C.u hα p_bits 0 []) := by
    unfold compiledBellCompareCosted
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, constRandCosted_toProtocol]
    refine congrArg (protoBind _) (funext fun l => ?_)
    dsimp only [compiledLeftSlotReplayProto]
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, constRandCosted_toProtocol]
    refine congrArg (protoBind _) (funext fun iz => ?_)
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, constRandCosted_toProtocol]
    refine congrArg (protoBind _) (funext fun q => ?_)
    rw [twoCopyCosted_toProtocol]
    simp only [List.append_nil]
  let P_mid := protoBind (protoConstRand (d := QubitVec n) (B := 2) C.hL_pos C.weights)
    (fun l => twoCopyStep (leftReplayPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
  have hmid : ProtoOutTVLe id (C.compiledBellCompareCosted sk hα p_bits).toProtocol P_mid
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((C.L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ))) +
        ((D_f + |C.u| * (m : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse)) := by
    rw [hcomp_eq]
    refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) ?_ (fun l => ?_)
    · refine ProtoOutTVLe.of_tvDist ?_
      rw [protoConstRand_outputLaw, protoConstRand_outputLaw]
      exact roundCumProbDist_tvDist_le C.weights p_bits
    · have h0 := compiledLeftSlotReplayProto_tv sk C.hm C.P_pos (C.cF l) C.u hα p_bits 0
        [] (1 : Matrix (QubitVec n) (QubitVec n) ℂ) (Submonoid.one_mem _) 0 0
        (by simp [evalCliffordTWord]) ρ
      have hp_eq : unitaryPullbackPOVM
            ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
            (kronecker_mem_unitary (Submonoid.one_mem _) (Submonoid.one_mem _))
            (leftSlotReplayPOVM (∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) 0) =
          leftReplayPOVM (∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i))
            (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) := by
        have hPOVM : ∀ {α d : Type} [Fintype α] [Fintype d] [DecidableEq d] {P Q : POVM α d},
            (∀ y, P.mats y = Q.mats y) → P = Q := by
          intro α d _ _ _ P Q h; cases P; cases Q; congr 1; funext y; exact h y
        refine hPOVM fun y => Subtype.ext ?_
        change (((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))ᴴ * _ *
          ((1 : Matrix (QubitVec n) (QubitVec n) ℂ) ⊗ₖ (1 : Matrix (QubitVec n) (QubitVec n) ℂ))) = _
        simp [leftSlotReplayPOVM]
      rw [hp_eq] at h0
      have hphase_law : AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (leftReplayPOVM (∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ) =
          AdaptiveBatchProtocol.outputLaw
            (twoCopyStep (leftReplayPOVM (C.toIdeal.fields l)
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ) := by
        rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
        exact (leftReplayPOVM_add_const_id_measure (C.c0 l)
          (∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i))
          (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n) ρ ρ).symm
      intro f hf0 hf1
      have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftReplayPOVM (∑ i : Fin m, C.cF l i • pauliHerm (C.P_pos i))
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
          probExpect (AdaptiveBatchProtocol.transcriptLaw
            (twoCopyStep (leftReplayPOVM (C.toIdeal.fields l)
              (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)))
            (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
        rw [WUP.PauliTomography.probExpect_transcript_eq_output,
          WUP.PauliTomography.probExpect_transcript_eq_output, hphase_law]
      dsimp only [id]
      rw [← hpeq]
      refine (h0 f hf0 hf1).trans ?_
      have hDF_l := hDf l
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
      simp only [zero_add, Nat.cast_one, one_mul, add_zero]
      nlinarith
  have hlaw : AdaptiveBatchProtocol.outputLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ) =
      AdaptiveBatchProtocol.outputLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) :=
    protoBind_constRand_twoCopyStep_outputLaw C.hL_pos C.weights
      (fun l => leftReplayPOVM (C.toIdeal.fields l) (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n)) ρ
  intro f hf0 hf1
  have hpeq : probExpect (AdaptiveBatchProtocol.transcriptLaw P_mid (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw C.toIdeal.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
    rw [WUP.PauliTomography.probExpect_transcript_eq_output,
      WUP.PauliTomography.probExpect_transcript_eq_output, hlaw]
  rw [← hpeq]
  exact (hmid f hf0 hf1).trans (by ring_nf; exact le_rfl)

end CompiledPairVerifCircuit

/-- Compiled cold-start zero-field verification circuit (`L_mix = 1`, `c0 = 0`, `cF = 0`),
    erasing identically to `pairColdStartCircuit`. -/
def compiledPairColdStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) :
    CompiledPairVerifCircuit n m₀ where
  hm := hm₀
  P_pos := P_pos
  u := pauliStartStrength H m₀ a
  hu_pos := (pauliStartStrength_spec hH hm₀ ha).1
  L_mix := 1
  hL_pos := Nat.one_pos
  weights := ProbDistribution.constant (0 : Fin 1)
  c0 := fun _ => 0
  cF := fun _ _ => 0

lemma compiledPairColdStartCircuit_toIdeal {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) :
    (compiledPairColdStartCircuit P_pos H a hH hm₀ ha).toIdeal =
      pairColdStartCircuit P_pos H a hH hm₀ ha := by
  unfold compiledPairColdStartCircuit CompiledPairVerifCircuit.toIdeal pairColdStartCircuit
  congr 1; funext _; simp

/-! #### 2.5 Compiled Saved Bundle, Costed Two-Turn Transition & Resource/TV Specification -/

/-- Bundle of `G` compiled saved verification circuits at common strength `t`. -/
structure CompiledPairSavedBundle (n m G : ℕ) where
  t : ℝ
  ht_pos : 0 < t
  P_pos : Fin m → PauliString n
  mGrp : Fin G → ℕ
  circ : ∀ g : Fin G, CompiledPairVerifCircuit n (mGrp g)
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hP_eq : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  ht_eq : ∀ g : Fin G, (circ g).u = t
  hG_pos : 1 ≤ G
  hpos_inj : ∀ i₁ i₂ : Fin m, (hg : grp i₁ = grp i₂) →
    hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

/-- Exact erasure to the ideal `PairSavedBundle n m G`. -/
def CompiledPairSavedBundle.toIdeal {n m G : ℕ} (cbun : CompiledPairSavedBundle n m G) :
    PairSavedBundle n m G where
  t := cbun.t
  ht_pos := cbun.ht_pos
  P_pos := cbun.P_pos
  mGrp := cbun.mGrp
  circ := fun g => (cbun.circ g).toIdeal
  grp := cbun.grp
  posInGrp := cbun.posInGrp
  hP_eq := cbun.hP_eq
  ht_eq := cbun.ht_eq
  hG_pos := cbun.hG_pos
  hpos_inj := cbun.hpos_inj

/-- Output of a compiled two-turn PairNoCap transition attempt (`app_full_pair.tex:16–45`). -/
structure CompiledPairTransitionOut (n m : ℕ) where
  outVerif : CompiledPairVerifCircuit n m
  outTrain : CompiledPairTrainCircuit n m
  zNew : Fin m → ℝ
  passed : Fin m → Bool
  voteSign : Fin m → Option Bool

/-- Exact erasure to the ideal `PairTransitionOut n m`. -/
def CompiledPairTransitionOut.toIdeal {n m : ℕ} (out : CompiledPairTransitionOut n m) :
    PairTransitionOut n m where
  outVerif := out.outVerif.toIdeal
  outTrain := out.outTrain.toIdeal
  zNew := out.zNew
  passed := out.passed
  voteSign := out.voteSign

/-- Self-preserving `L¹` verification-field bound `64 * u_max² * m_max * pauliS a / t_min`
    satisfied by both cold start (`0`) and every two-turn transition's `outVerif.cF`. -/
def pairVerifFieldBound (a : ℝ) (m_max : ℕ) (t_min u_max : ℝ) : ℝ :=
  64 * u_max ^ 2 * (m_max : ℝ) * (pauliS a : ℝ) / t_min

/-- Uniform per-copy compilation TV error dominating every training, verification, offset-cell,
    and Bell-comparison step inside a compiled two-turn paired transition. -/
noncomputable def pairCopyTVErr (a : ℝ) (m_max : ℕ) (t_min u_max α_pulse : ℝ) (p_bits : ℕ) : ℝ :=
  ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
    pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) *
    (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse

/-- Uniform per-copy executed work unit (Clifford+T gates + Solovay-Kitaev synthesis bit-ops +
    classical rounding/sampling/prediction/voting bit-ops) dominating every copy inside a
    compiled two-turn paired transition. -/
noncomputable def pairWorkUnit (sk : SolovayKitaevSpec) (n m_max : ℕ) (a t_min u_max α_pulse : ℝ)
    (p_bits : ℕ) : ℕ :=
  let cMax : ℝ := 4 * (pauliS a : ℝ) / t_min
  let D_tr : ℝ := (m_max : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
    16 * u_max ^ 2 * cMax + u_max / 2)
  let D_v : ℝ := pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2
  let M_max : ℕ := max 1 (Nat.ceil (1 / t_min))
  let W_tr : ℕ := pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse
  let W_v : ℕ := pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse
  let W_br : ℕ := pauliPulseWorkBound sk n m_max D_v α_pulse
  (pauliS a * p_bits + p_bits) +
  (m_max * (M_max * p_bits + p_bits) + m_max) +
  (2 * pauliS a + 1) * m_max * p_bits +
  (m_max * n + 3 * m_max * p_bits + 4 * n + 4 * m_max + p_bits) +
  W_tr + W_v + W_br

/-- Costed step-`k'` batch protocol for compiled two-turn PairNoCap training (`0`: `cbun` readout;
    `1..s`: compiled 2-copy `pairTestOp`; `s+1..2s`: compiled 1-copy `singleTestOp`). -/
noncomputable def compiledPairTransitionStepCosted (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k') :
    CostedBatchProtocol (QubitVec n) (pairTransitionStepV a u cbun.toIdeal k') 2 :=
  let r := pauliR a
  let s := rotStep r 1
  let B := pairB a
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / cbun.t)) else max 1 (Nat.ceil (1 / u))
  have hMk : 0 < M_k := by dsimp only [M_k]; split_ifs <;> exact le_max_left 1 _
  let S_k := ∑ _i : Fin m, (1 : ℕ)
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin S_k :=
    Fintype.equivFinOfCardEq (by simp [S_k, Fintype.card_sigma, Fintype.card_fin])
  if hk0 : k' = 0 then
    have hB_eq : (if k' = 0 then s * B else B) = s * B := ite_eq_left hk0
    CostedBatchProtocol.costedMap (fun f l => f (Fin.cast hB_eq l)) 0 0
      (CostedBatchProtocol.costedRepeat (s * B)
        (CostedBatchProtocol.costedBind
          (CostedBatchProtocol.costedDepSeq G fun g' =>
            (cbun.circ g').compiledReadoutCosted sk hα p_bits)
          fun trajs =>
            CostedBatchProtocol.costedMap
              (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                let i := (eS.symm q).1
                (boolToQubit.symm (trajs (cbun.grp i) (cbun.posInGrp i)), cells q))
              m 0
              (compiledOffsetCellsCosted (B := 2) S_k (fun _ => M_k) (fun _ => hMk) p_bits)))
  else if hk_lt : k' < 2 * s + 1 then
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    let y_ext : Fin (2 * s + 1) → Fin m → ℝ := fun j i =>
      if hj : j.val < k' then pairStepReading a u cbun.toIdeal p_pos z_prev j.val (depGet j.val hj pref) i else 0
    let cHat : Fin m → ℝ := pathPred (rotp r 2 1) y_ext ⟨k', hk_lt⟩
    if k' ≤ s then
      let w := compiledPairTrainPulseWord sk hm cbun.P_pos u cHat hα
      let D : ℝ := ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j|
      let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
      let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((6 * m : ℕ) : ℝ) / α_pulse)))
      CostedBatchProtocol.addEntryCost ((2 * pauliS a + 1) * m * p_bits) 0
        (CostedBatchProtocol.costedMap (fun f l => f (Fin.cast hB_eq l)) 0 0
          (CostedBatchProtocol.costedRepeat B
            (CostedBatchProtocol.costedBind
              (twoCopyCosted (compiledPairTrainPOVM sk hm cbun.P_pos u cHat hα)
                (w.length + 2 * m) 0 (R * (6 * m) * sk.bitOps 1 p + m) (2 * n + m))
              fun y =>
                CostedBatchProtocol.costedMap
                  (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                    (boolToQubit.symm (y (eS.symm q).1), cells q))
                  m 0
                  (compiledOffsetCellsCosted (B := 2) S_k (fun _ => M_k) (fun _ => hMk) p_bits))))
    else
      let cF_s : Fin m → ℝ := fun i => 16 * u ^ 2 * cHat i
      let w := compiledSingleVerifPulseWord sk hm cbun.P_pos u cF_s hα
      let D : ℝ := ∑ j : Fin (2 * m), |singleVerifPulseCoeff u cF_s j|
      let R : ℕ := max 1 (Nat.ceil (max D (D ^ 2 / α_pulse)))
      let p : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * ((2 * m : ℕ) : ℝ) / α_pulse)))
      CostedBatchProtocol.addEntryCost ((2 * pauliS a + 1) * m * p_bits) 0
        (CostedBatchProtocol.costedMap (fun f l => f (Fin.cast hB_eq l)) 0 0
          (CostedBatchProtocol.costedRepeat B
            (CostedBatchProtocol.costedBind
              (singleCopyCosted (compiledSingleVerifPOVM sk hm cbun.P_pos u cF_s hα)
                (w.length + 2 * m) 0 (R * (2 * m) * sk.bitOps 1 p + m) (n + m))
              fun y =>
                CostedBatchProtocol.costedMap
                  (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                    (boolToQubit.symm (y (eS.symm q).1), cells q))
                  m 0
                  (compiledOffsetCellsCosted (B := 2) S_k (fun _ => M_k) (fun _ => hMk) p_bits))))
  else
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    CostedBatchProtocol.costedMap (fun f l => f (Fin.cast hB_eq l)) 0 0
      (CostedBatchProtocol.costedRepeat B
        (CostedBatchProtocol.costedMap
          (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) => (false, cells q))
          m 0
          (compiledOffsetCellsCosted (B := 2) S_k (fun _ => M_k) (fun _ => hMk) p_bits)))

/-- Extract compiled `(C_tr, C_v)` from the `2 s + 1`-step transcript `h`, matching
    `pairTransitionBuildCircuits` identically under `.toIdeal`. -/
def compiledPairTransitionBuildCircuits {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * rotStep (pauliR a) 1 + 1)) :
    CompiledPairTrainCircuit n m × CompiledPairVerifCircuit n m :=
  let r := pauliR a
  let s := rotStep r 1
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hr2 : 2 ≤ r := by
    have hR : (r : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
    have hge : (2 : ℝ) ≤ (r : ℝ) := by rw [hR, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast hge
  have hs_pos : 0 < s := (rotStep_bounds (by omega : 1 ≤ r) zero_lt_one le_rfl).1
  have hpi1 := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl (by omega) zero_lt_one le_rfl
  have hpi2 := piWeight_nonneg_and_sum (r := r) (g := 2) (γ := 1) (by omega) hr2 zero_lt_one le_rfl
  let wTr : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 1 1 ⟨j.val + 1, by omega⟩ ⟨1, by omega⟩ /
          rotP r 1 1 ⟨1 * s, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
      (fun j => hpi1.2.1 ⟨j.val, by omega⟩)
      (by
        have hsum := hpi1.2.2
        refine (Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin (1 * s)))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).trans hsum)
  let wV : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 2 1 ⟨s + j.val + 1, by omega⟩ ⟨2, by omega⟩ /
          rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩)
      (fun j => hpi2.2.1 ⟨s + j.val, by omega⟩)
      (by
        have hsum := hpi2.2.2
        have hzero : ∀ j' : Fin (2 * s), j'.val < s →
            rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ = 0 := fun j' hj' => by
          have h0 := (rotp_prefix_one_two r 1 ⟨j'.val + 1, by omega⟩).2
          change rotp r 2 1 ⟨j'.val + 1, by omega⟩ ⟨2, by omega⟩ / _ = 0
          rw [h0, zero_div]
        refine Eq.trans ?_ hsum
        have hsplit : ∑ j' : Fin (2 * s),
              rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ =
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * s) => j'.val < s), _) +
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * s) => ¬ j'.val < s), _) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit, Finset.sum_eq_zero (fun j' hj' => hzero j' (Finset.mem_filter.mp hj').2), zero_add]
        refine Finset.sum_bij (fun j _ => (⟨s + j.val, by omega⟩ : Fin (2 * s)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j' hj' => ⟨⟨j'.val - s, by have := (Finset.mem_filter.mp hj').2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hj').2; dsimp; omega)⟩)
          (fun j _ => rfl))
  let y_full : Fin (2 * s + 1) → Fin m → ℝ := fun k i =>
    pairStepReading a u cbun.toIdeal p_pos z_prev k.val (depGet k.val k.isLt h) i
  let C_tr : CompiledPairTrainCircuit n m :=
    { hm := hm, P_pos := cbun.P_pos, u := u, hu_pos := hu, L_mix := s, hL_pos := hs_pos,
      weights := wTr,
      cHat := fun j => pathPred (rotp r 2 1) y_full ⟨j.val + 1, by omega⟩ }
  let C_v : CompiledPairVerifCircuit n m :=
    { hm := hm, P_pos := cbun.P_pos, u := u, hu_pos := hu, L_mix := s, hL_pos := hs_pos,
      weights := wV,
      c0 := fun j => -(4 * u ^ 2 * (m : ℝ) +
        16 * u ^ 2 * ∑ i : Fin m, (pathPred (rotp r 2 1) y_full ⟨s + j.val + 1, by omega⟩ i) ^ 2),
      cF := fun j i => 16 * u ^ 2 * pathPred (rotp r 2 1) y_full ⟨s + j.val + 1, by omega⟩ i }
  (C_tr, C_v)

lemma compiledPairTransitionBuildCircuits_toIdeal {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * rotStep (pauliR a) 1 + 1)) :
    let cc := compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    let idc := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev h
    cc.1.toIdeal = idc.1 ∧ cc.2.toIdeal = idc.2 := by
  refine ⟨rfl, ?_⟩
  unfold compiledPairTransitionBuildCircuits pairTransitionBuildCircuits CompiledPairVerifCircuit.toIdeal
  dsimp only
  congr 1; funext j
  exact (singleLossField_eq_const_add_lin cbun.P_pos u _).symm

/-- Full costed compiled two-turn PairNoCap transition protocol (`app_full_pair.tex:16–46`). -/
noncomputable def compiledPairTransitionCosted (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ) :
    CostedBatchProtocol (QubitVec n) (CompiledPairTransitionOut n m) 2 :=
  let s := rotStep (pauliR a) 1
  let V_E := pauliV a E
  CostedBatchProtocol.costedBind
    (costedDepPathPair (pairTransitionStepV a u cbun.toIdeal)
      (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev) (2 * s + 1))
    fun h =>
      let circuits := compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
      let C_tr := circuits.1
      let C_v := circuits.2
      CostedBatchProtocol.costedBind
        (CostedBatchProtocol.costedRepeat V_E (C_v.compiledBellCompareCosted sk hα p_bits))
        fun bellOuts =>
          let zNew : Fin m → ℝ := fun i =>
            (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign (cbun.P_pos i) (bellOuts r') / 4
          match isFinal with
          | true =>
            CostedBatchProtocol.costedBind
              (CostedBatchProtocol.costedRepeat V_E (C_tr.compiledReadoutCosted sk hα p_bits))
              fun trReads =>
                CostedBatchProtocol.costedMap
                  (fun vReads : Fin V_E → QubitVec m =>
                    let htr_hat : Fin m → ℝ := fun i =>
                      (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u)
                    let hv_hat : Fin m → ℝ := fun i =>
                      (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (vReads r' i) / (2 * u)
                    let passed : Fin m → Bool := fun i =>
                      decide (p_pos i / 2 ≤ |zNew i| ∧ 0 < htr_hat i * ((p_pos i / zNew i) * hv_hat i))
                    { outVerif := C_v
                      outTrain := C_tr
                      zNew := zNew
                      passed := passed
                      voteSign := fun i => if passed i then some (decide (0 ≤ htr_hat i)) else none })
                  (V_E * (m * n + 3 * m * p_bits)) 0
                  (CostedBatchProtocol.costedRepeat V_E (C_v.compiledReadoutCosted sk hα p_bits))
          | false =>
            .halt
              { outVerif := C_v
                outTrain := C_tr
                zNew := zNew
                passed := fun i => decide (p_pos i / 2 ≤ |zNew i|)
                voteSign := fun _ => none }
              (V_E * (m * n + 3 * m * p_bits)) 0

private lemma pairTransition_step_sum_eval (s G B : ℕ) :
    ∑ k' ∈ Finset.range (2 * s + 1), (if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B) =
      (G + 3) * (s * B) := by
  rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  have hsplit : ∑ x : Fin (2 * s), (if x.val + 1 ≤ s then 2 * B else B) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * s) => x.val < s), 2 * B) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * s) => ¬ x.val < s), B) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 * s) => x.val < s)
      (fun x : Fin (2 * s) => if x.val + 1 ≤ s then 2 * B else B)]
    congr 1
    · refine Finset.sum_congr rfl fun x hx => ite_eq_left (by have := (Finset.mem_filter.mp hx).2; omega)
    · refine Finset.sum_congr rfl fun x hx => ite_eq_right (by have := (Finset.mem_filter.mp hx).2; omega)
  have hc1 : (Finset.univ.filter (fun x : Fin (2 * s) => x.val < s)).card = s := by
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin s)))
      (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun y _ => ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)).trans ?_
    simp
  have hc2 : (Finset.univ.filter (fun x : Fin (2 * s) => ¬ x.val < s)).card = s := by
    have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (2 * s))))
      (p := fun x : Fin (2 * s) => x.val < s) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    omega
  rw [hsplit, Finset.sum_const, hc1, Finset.sum_const, hc2, smul_eq_mul, smul_eq_mul]
  ring

private lemma costed_copies_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : CostedBatchProtocol d Out B} (h : P = Q) {C : ℕ}
    (hQ : ∀ τ : Q.Transcript, CostedBatchProtocol.transcriptCopies τ ≤ C) (τ : P.Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ C := by
  subst h; exact hQ τ

private lemma costed_peakQubits_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : CostedBatchProtocol d Out B} (h : P = Q) {C : ℕ}
    (hQ : ∀ τ : Q.Transcript, CostedBatchProtocol.transcriptPeakQubits τ ≤ C) (τ : P.Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ C := by
  subst h; exact hQ τ

private lemma costed_work_le_of_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P Q : CostedBatchProtocol d Out B} (h : P = Q) {C : ℕ}
    (hQ : ∀ τ : Q.Transcript, CostedBatchProtocol.transcriptWork τ ≤ C) (τ : P.Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤ C := by
  subst h; exact hQ τ

private lemma compiledPairTransitionBuildCircuits_bounds {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_u : u ≤ u_max)
    (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * rotStep (pauliR a) 1 + 1)) :
    let cc := compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    (∀ (j : Fin (rotStep (pauliR a) 1)) (i : Fin m), |cc.1.cHat j i| ≤ 4 * (pauliS a : ℝ) / t_min) ∧
    (∀ (j : Fin (rotStep (pauliR a) 1)),
      ∑ i : Fin m, |cc.2.cF j i| ≤ pairVerifFieldBound a m_max t_min u_max) := by
  intro cc
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hR2 : 2 ≤ pauliR a := by
    have hR : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
    have hge : (2 : ℝ) ≤ (pauliR a : ℝ) := by rw [hR, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast hge
  refine ⟨fun j i => ?_, fun j => ?_⟩
  · have hj := j.isLt
    exact pairFeedback_full_cHat_abs_le a u cbun.toIdeal p_pos z_prev hd0 hR2 ht_min_pos ht_bun ht_u
      h ⟨j.val + 1, by omega⟩ (by simp) i
  · have hj := j.isLt
    have hpt : ∀ i : Fin m, |cc.2.cF j i| ≤ 64 * u_max ^ 2 * (pauliS a : ℝ) / t_min := fun i => by
      change |16 * u ^ 2 * _| ≤ _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * u ^ 2)]
      have hc := pairFeedback_full_cHat_abs_le a u cbun.toIdeal p_pos z_prev hd0 hR2 ht_min_pos ht_bun ht_u
        h ⟨rotStep (pauliR a) 1 + j.val + 1, by omega⟩ (by simp) i
      have husq : u ^ 2 ≤ u_max ^ 2 := by nlinarith [hu.le]
      calc 16 * u ^ 2 * |pathPred _ _ _ i|
          ≤ 16 * u_max ^ 2 * (4 * (pauliS a : ℝ) / t_min) :=
            mul_le_mul (by linarith) hc (abs_nonneg _) (by positivity)
        _ = 64 * u_max ^ 2 * (pauliS a : ℝ) / t_min := by ring
    calc ∑ i : Fin m, |cc.2.cF j i|
        ≤ ∑ _i : Fin m, (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := Finset.sum_le_sum fun i _ => hpt i
      _ = (m : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := by simp
      _ ≤ (m_max : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by positivity)
      _ = pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; ring

lemma compiledPairTransitionCosted_copies (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤
      (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E := by
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let V_E := pauliV a E
  have hstep_copies : ∀ (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k')
      (τs : (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev k' pref).Transcript),
      CostedBatchProtocol.transcriptCopies τs ≤
        if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B := by
    intro k' pref τs
    by_cases hk0 : k' = 0
    · simp only [hk0, ↓reduceIte]
      refine (costed_copies_le_of_eq
        (by unfold compiledPairTransitionStepCosted; simp only [hk0, ↓reduceDIte]; rfl)
        (fun τ' => CostedBatchProtocol.costedMap_transcriptCopies_le _ 0 0 _
          (CostedBatchProtocol.costedRepeat_transcriptCopies_le (s * B) _ (C := G) fun τ1 =>
            (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := G) (C₂ := 0) _ _
              (fun τseq => (CostedBatchProtocol.costedDepSeq_transcriptCopies_le G _ (fun _ => 1)
                (fun g' τg => (cbun.circ g').compiledReadoutCosted_copies sk hα p_bits τg) τseq).trans_eq (by simp))
              (fun _ τoff => CostedBatchProtocol.costedMap_transcriptCopies_le _ m 0 _
                (fun τo => (compiledOffsetCellsCosted_copies _ _ _ _ τo).le) τoff) τ1).trans (by omega)) τ') τs).trans_eq (mul_comm _ _)
    · by_cases hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1
      · by_cases hks : k' ≤ rotStep (pauliR a) 1
        · have hks' : k' ≤ s := hks
          simp only [hk0, hks', ↓reduceIte]
          refine (costed_copies_le_of_eq
            (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
            (fun τ' => by
              rw [CostedBatchProtocol.addEntryCost_transcriptCopies]
              exact CostedBatchProtocol.costedMap_transcriptCopies_le _ 0 0 _
                (CostedBatchProtocol.costedRepeat_transcriptCopies_le B _ (C := 2) fun τ1 =>
                  (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 2) (C₂ := 0) _ _
                    (fun τw => (twoCopyCosted_copies _ _ _ _ _ τw).le)
                    (fun _ τoff => CostedBatchProtocol.costedMap_transcriptCopies_le _ m 0 _
                      (fun τo => (compiledOffsetCellsCosted_copies _ _ _ _ τo).le) τoff) τ1).trans (by omega)) _) τs).trans_eq (mul_comm _ _)
        · have hks' : ¬ k' ≤ s := hks
          simp only [hk0, hks', ↓reduceIte]
          refine (costed_copies_le_of_eq
            (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
            (fun τ' => by
              rw [CostedBatchProtocol.addEntryCost_transcriptCopies]
              exact CostedBatchProtocol.costedMap_transcriptCopies_le _ 0 0 _
                (CostedBatchProtocol.costedRepeat_transcriptCopies_le B _ (C := 1) fun τ1 =>
                  (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 1) (C₂ := 0) _ _
                    (fun τw => (singleCopyCosted_copies _ _ _ _ _ τw).le)
                    (fun _ τoff => CostedBatchProtocol.costedMap_transcriptCopies_le _ m 0 _
                      (fun τo => (compiledOffsetCellsCosted_copies _ _ _ _ τo).le) τoff) τ1).trans (by omega)) _) τs).trans_eq (mul_one _)
      · simp only [hk0, ↓reduceIte]
        have h0 : CostedBatchProtocol.transcriptCopies τs ≤ 0 :=
          (costed_copies_le_of_eq
            (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, ↓reduceDIte]; rfl)
            (fun τ' => CostedBatchProtocol.costedMap_transcriptCopies_le _ 0 0 _
              (CostedBatchProtocol.costedRepeat_transcriptCopies_le B _ (C := 0) fun τ1 =>
                CostedBatchProtocol.costedMap_transcriptCopies_le _ m 0 _
                  (fun τo => (compiledOffsetCellsCosted_copies _ _ _ _ τo).le) τ1) τ') τs).trans_eq (mul_zero _)
        exact h0.trans (Nat.zero_le _)
  unfold compiledPairTransitionCosted at τ ⊢
  have htrain : ∀ τh, CostedBatchProtocol.transcriptCopies τh ≤ (G + 3) * pairN a := fun τh => by
    have h1 := costedDepPathPair_transcriptCopies_le (pairTransitionStepV a u cbun.toIdeal)
      (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev)
      (fun k' => if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B) hstep_copies (2 * s + 1) τh
    exact h1.trans_eq (pairTransition_step_sum_eval s G B)
  refine CostedBatchProtocol.costedBind_transcriptCopies_le
    (C₁ := (G + 3) * pairN a) (C₂ := (if isFinal then 5 else 2) * V_E) _ _ htrain (fun h τb => ?_) τ
  refine (CostedBatchProtocol.costedBind_transcriptCopies_le
    (C₁ := 2 * V_E) (C₂ := (if isFinal then 3 else 0) * V_E) _ _
    (fun τrep => (CostedBatchProtocol.costedRepeat_transcriptCopies_le V_E _ (C := 2)
      (fun τ1 => CompiledPairVerifCircuit.compiledBellCompareCosted_copies _ sk hα p_bits τ1) τrep).trans_eq (mul_comm _ _))
    (fun bellOuts τf => ?_) τb).trans_eq (by
      cases isFinal <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)
  cases isFinal
  · exact Nat.zero_le _
  · refine (CostedBatchProtocol.costedBind_transcriptCopies_le (C₁ := 2 * V_E) (C₂ := V_E) _ _
      (fun τtr => (CostedBatchProtocol.costedRepeat_transcriptCopies_le V_E _ (C := 2)
        (fun τ1 => CompiledPairTrainCircuit.compiledReadoutCosted_copies _ sk hα p_bits τ1) τtr).trans_eq (mul_comm _ _))
      (fun _ τv => (CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _
        (CostedBatchProtocol.costedRepeat_transcriptCopies_le V_E _ (C := 1)
          (fun τ1 => CompiledPairVerifCircuit.compiledReadoutCosted_copies _ sk hα p_bits τ1)) τv).trans_eq (mul_one _))
      τf).trans_eq (by simp only [↓reduceIte]; ring)

lemma compiledPairTransitionCosted_peakQubits (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ 2 * n + max m (Finset.univ.sup cbun.mGrp) := by
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let V_E := pauliV a E
  let Q_peak : ℕ := 2 * n + max m (Finset.univ.sup cbun.mGrp)
  have hq_2n : 2 * n ≤ Q_peak := by dsimp only [Q_peak]; omega
  have hq_2nm : 2 * n + m ≤ Q_peak := by dsimp only [Q_peak]; omega
  have hq_nm : n + m ≤ Q_peak := by dsimp only [Q_peak]; omega
  have hstep_qubits : ∀ (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k')
      (τs : (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev k' pref).Transcript),
      CostedBatchProtocol.transcriptPeakQubits τs ≤ Q_peak := by
    intro k' pref τs
    by_cases hk0 : k' = 0
    · refine costed_peakQubits_le_of_eq
        (by unfold compiledPairTransitionStepCosted; simp only [hk0, ↓reduceDIte]; rfl)
        (fun τ' => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _
          (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) (s * B) _ fun τ1 =>
            (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := 0) _ _
              (CostedBatchProtocol.costedDepSeq_transcriptPeakQubits_le G _ Q_peak fun g' τg => by
                have hg := (cbun.circ g').compiledReadoutCosted_peakQubits sk hα p_bits τg
                have hsup : cbun.mGrp g' ≤ Finset.univ.sup cbun.mGrp := Finset.le_sup (Finset.mem_univ g')
                dsimp only [Q_peak]; omega)
              (fun _ τoff => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m 0 _
                (compiledOffsetCellsCosted_peakQubits _ _ _ _) τoff).trans (max_le le_rfl le_rfl)) τ1).trans
              (max_le le_rfl (Nat.zero_le _))) τ').trans (max_le le_rfl (Nat.zero_le _))) τs
    · by_cases hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1
      · by_cases hks : k' ≤ rotStep (pauliR a) 1
        · refine costed_peakQubits_le_of_eq
            (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
            (fun τ' => by
              rw [CostedBatchProtocol.addEntryCost_transcriptPeakQubits]
              refine max_le (Nat.zero_le _) ?_
              exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _
                (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) B _ fun τ1 =>
                  (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := 0) _ _
                    (fun τw => (twoCopyCosted_peakQubits _ _ _ _ _ τw).le.trans hq_2nm)
                    (fun _ τoff => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m 0 _
                      (compiledOffsetCellsCosted_peakQubits _ _ _ _) τoff).trans (max_le le_rfl le_rfl)) τ1).trans
                    (max_le le_rfl (Nat.zero_le _))) _).trans (max_le le_rfl (Nat.zero_le _))) τs
        · refine costed_peakQubits_le_of_eq
            (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
            (fun τ' => by
              rw [CostedBatchProtocol.addEntryCost_transcriptPeakQubits]
              refine max_le (Nat.zero_le _) ?_
              exact (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _
                (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) B _ fun τ1 =>
                  (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := 0) _ _
                    (fun τw => (singleCopyCosted_peakQubits _ _ _ _ _ τw).le.trans hq_nm)
                    (fun _ τoff => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m 0 _
                      (compiledOffsetCellsCosted_peakQubits _ _ _ _) τoff).trans (max_le le_rfl le_rfl)) τ1).trans
                    (max_le le_rfl (Nat.zero_le _))) _).trans (max_le le_rfl (Nat.zero_le _))) τs
      · refine costed_peakQubits_le_of_eq
          (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, ↓reduceDIte]; rfl)
          (fun τ' => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ 0 0 _
            (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := 0) B _ fun τ1 =>
              (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ m 0 _
                (compiledOffsetCellsCosted_peakQubits _ _ _ _) τ1).trans (max_le le_rfl le_rfl)) τ').trans
            (max_le (Nat.zero_le _) (Nat.zero_le _))) τs
  unfold compiledPairTransitionCosted at τ ⊢
  have htrain := costedDepPathPair_transcriptPeakQubits_le (pairTransitionStepV a u cbun.toIdeal)
    (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev) Q_peak hstep_qubits (2 * s + 1)
  refine (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
    htrain (fun h τb => ?_) τ).trans (max_le le_rfl le_rfl)
  refine (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
    (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) V_E _
      (fun τ1 => (CompiledPairVerifCircuit.compiledBellCompareCosted_peakQubits _ sk hα p_bits τ1).trans hq_2n))
    (fun _ τf => ?_) τb).trans (max_le le_rfl le_rfl)
  cases isFinal
  · exact Nat.zero_le _
  · refine (CostedBatchProtocol.costedBind_transcriptPeakQubits_le (Q₁ := Q_peak) (Q₂ := Q_peak) _ _
      (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) V_E _
        (fun τ1 => (CompiledPairTrainCircuit.compiledReadoutCosted_peakQubits _ sk hα p_bits τ1).trans hq_2nm))
      (fun _ τv => (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
        (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le (Q := Q_peak) V_E _
          (fun τ1 => (CompiledPairVerifCircuit.compiledReadoutCosted_peakQubits _ sk hα p_bits τ1).trans hq_nm))
        τv).trans (max_le le_rfl (Nat.zero_le _))) τf).trans (max_le le_rfl le_rfl)

private lemma compiledPairTransitionStepCosted_work_le (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max) (hmGrp_le : ∀ g : Fin G, cbun.mGrp g ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u)
    (hu_bun : cbun.t ≤ u_max) (hu_u : u ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS a)
    (hcF_bun : ∀ (g : Fin G) (l : Fin (cbun.circ g).L_mix),
      ∑ i : Fin (cbun.mGrp g), |(cbun.circ g).cF l i| ≤ pairVerifFieldBound a m_max t_min u_max)
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k')
    (τs : (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev k' pref).Transcript)
    (hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1) :
    CostedBatchProtocol.transcriptWork τs ≤
      (if k' = 0 then G * (rotStep (pauliR a) 1 * pairB a)
        else if k' ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a) *
      pairWorkUnit sk n m_max a t_min u_max α_pulse p_bits := by
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let W_unit := pairWorkUnit sk n m_max a t_min u_max α_pulse p_bits
  let M_max := max 1 (Nat.ceil (1 / t_min))
  let D_v := pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2
  let cMax : ℝ := 4 * (pauliS a : ℝ) / t_min
  let D_tr : ℝ := (m_max : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
    16 * u_max ^ 2 * cMax + u_max / 2)
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hR2 : 2 ≤ pauliR a := by
    have hR : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
    have hge : (2 : ℝ) ≤ (pauliR a : ℝ) := by rw [hR, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast hge
  have hB_pos : 1 ≤ B := le_max_left 1 _
  have hG_pos : 1 ≤ G := cbun.hG_pos
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  have hDv_nn : 0 ≤ D_v := by dsimp only [D_v]; positivity
  have hDtr_nn : 0 ≤ D_tr := by dsimp only [D_tr, cMax]; positivity
  have hM_bun_le : max 1 (Nat.ceil (1 / cbun.t)) ≤ M_max :=
    max_le_max_left 1 (Nat.ceil_mono (div_le_div_of_nonneg_left zero_le_one ht_min_pos ht_bun))
  have hM_u_le : max 1 (Nat.ceil (1 / u)) ≤ M_max :=
    max_le_max_left 1 (Nat.ceil_mono (div_le_div_of_nonneg_left zero_le_one ht_min_pos ht_u))
  have hSk_eq : ∑ _i : Fin m, (1 : ℕ) = m := by simp
  by_cases hk0 : k' = 0
  · simp only [hk0, ↓reduceIte]
    refine costed_work_le_of_eq
      (by unfold compiledPairTransitionStepCosted; simp only [hk0, ↓reduceDIte]; rfl)
      (fun τ' => ?_) τs
    have hrep : CostedBatchProtocol.transcriptWork τ' ≤ (s * B) * (G * W_unit) :=
      (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _
        (CostedBatchProtocol.costedRepeat_transcriptWork_le (s * B) _ (C := G * W_unit) fun τ1 => by
          have hseq_w : ∀ g' : Fin G, ∀ τg,
              ((cbun.circ g').compiledReadoutCosted sk hα p_bits).transcriptWork τg ≤
                (pauliS a * p_bits + p_bits) + 3 * m_max +
                  pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse := fun g' τg => by
            have hw := (cbun.circ g').compiledReadoutCosted_work_le sk hα p_bits
              (D_f := pairVerifFieldBound a m_max t_min u_max) (u_max := u_max)
              (hcF_bun g') (by rw [cbun.ht_eq g']; exact hu_bun) τg
            have hL_g := hL_bun g'
            have hm_g := hmGrp_le g'
            have hmono := pauliPulseWorkBound_mono sk
              (D₁ := pairVerifFieldBound a m_max t_min u_max + (cbun.mGrp g' : ℝ) * u_max / 2)
              (D₂ := D_v) (show n + cbun.mGrp g' ≤ n + m_max by omega)
              (show 1 ≤ 2 * cbun.mGrp g' by have := (cbun.circ g').hm; omega)
              (show 2 * cbun.mGrp g' ≤ 2 * m_max by omega)
              (by positivity)
              (by
                dsimp only [D_v]
                have hmg_r : (cbun.mGrp g' : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm_g
                nlinarith [hu_max_pos]) hα
            have hmul_L : (cbun.circ g').L_mix * p_bits ≤ pauliS a * p_bits := Nat.mul_le_mul_right p_bits hL_g
            omega
          have htot := CostedBatchProtocol.costedBind_transcriptWork_le
            (C₁ := G * ((pauliS a * p_bits + p_bits) + 3 * m_max +
              pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse))
            (C₂ := m_max * (M_max * p_bits + p_bits) + m_max) _ _
            (fun τseq => (CostedBatchProtocol.costedDepSeq_transcriptWork_le G _
              (fun _ => (pauliS a * p_bits + p_bits) + 3 * m_max +
                pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) hseq_w τseq).trans_eq (by simp))
            (fun _ τo => by
              have h1 := CostedBatchProtocol.costedMap_transcriptWork_le _ m 0 _
                (compiledOffsetCellsCosted_work_le _ _ _ _) τo
              have hsum : ∑ _q : Fin (∑ _i : Fin m, (1 : ℕ)),
                  ((if k' = 0 then max 1 (Nat.ceil (1 / cbun.t)) else max 1 (Nat.ceil (1 / u))) * p_bits + p_bits) ≤
                  m_max * (M_max * p_bits + p_bits) := by
                simp only [hk0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, hSk_eq]
                exact Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right p_bits hM_bun_le) p_bits)
              omega) τ1
          have h1G : m_max * (M_max * p_bits + p_bits) + m_max ≤
              G * (m_max * (M_max * p_bits + p_bits) + m_max) :=
            Nat.le_mul_of_pos_left _ hG_pos
          have hW_ge : ((pauliS a * p_bits + p_bits) + 3 * m_max +
              pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max) ≤ W_unit := by
            dsimp only [W_unit, pairWorkUnit, D_v, M_max]; omega
          calc CostedBatchProtocol.transcriptWork τ1
              ≤ G * ((pauliS a * p_bits + p_bits) + 3 * m_max +
                  pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
                G * (m_max * (M_max * p_bits + p_bits) + m_max) := Nat.le_trans htot (Nat.add_le_add_left h1G _)
            _ = G * (((pauliS a * p_bits + p_bits) + 3 * m_max +
                  pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
                  (m_max * (M_max * p_bits + p_bits) + m_max)) := (Nat.mul_add G _ _).symm
            _ ≤ G * W_unit := Nat.mul_le_mul_left G hW_ge) τ').trans_eq (Nat.add_zero _)
    calc CostedBatchProtocol.transcriptWork τ' ≤ (s * B) * (G * W_unit) := hrep
      _ = G * (s * B) * W_unit := by ring
  · have hk'_pos : 0 < k' := Nat.pos_of_ne_zero hk0
    by_cases hks : k' ≤ rotStep (pauliR a) 1
    · simp only [hk0, hks, ↓reduceIte]
      refine costed_work_le_of_eq
        (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
        (fun τ' => ?_) τs
      rw [CostedBatchProtocol.addEntryCost_transcriptWork]
      let y_ext : Fin (2 * rotStep (pauliR a) 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then pairStepReading a u cbun.toIdeal p_pos z_prev j.val (depGet j.val hj pref) i else 0
      let cHat : Fin m → ℝ := pathPred (rotp (pauliR a) 2 1) y_ext ⟨k', hk_lt⟩
      have hcHat_le : ∀ i : Fin m, |cHat i| ≤ cMax := fun i =>
        pairFeedback_cHat_abs_le a u cbun.toIdeal p_pos z_prev hd0 hR2 ht_min_pos ht_bun ht_u
          k' hk'_pos hk_lt pref i
      have hD_tr_le : ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j| ≤ D_tr := by
        calc ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j|
            ≤ ∑ i : Fin m, (4 * u ^ 2 + 16 * u ^ 2 * (cHat i) ^ 2 +
                16 * u ^ 2 * |cHat i| + |u| / 2) := pairTrainPulse_l1_le u cHat
          _ ≤ ∑ _i : Fin m, (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
                16 * u_max ^ 2 * cMax + u_max / 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hci := hcHat_le i
              have hci0 : 0 ≤ |cHat i| := abs_nonneg _
              have hc0 : 0 ≤ cMax := le_trans hci0 hci
              have hcsq : (cHat i) ^ 2 ≤ cMax ^ 2 := by rw [← sq_abs]; nlinarith
              have husq : u ^ 2 ≤ u_max ^ 2 := by nlinarith [hu.le]
              rw [abs_of_pos hu]
              have h1 : u ^ 2 * (cHat i) ^ 2 ≤ u_max ^ 2 * cMax ^ 2 :=
                mul_le_mul husq hcsq (sq_nonneg _) (sq_nonneg _)
              have h2 : u ^ 2 * |cHat i| ≤ u_max ^ 2 * cMax :=
                mul_le_mul husq hci hci0 (sq_nonneg _)
              linarith
          _ = (m : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
                16 * u_max ^ 2 * cMax + u_max / 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ D_tr := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by dsimp only [cMax]; positivity)
      have hW_tr_le :
          let D_loc : ℝ := ∑ j : Fin (6 * m), |pairTrainPulseCoeff u cHat j|
          let R_loc : ℕ := max 1 (Nat.ceil (max D_loc (D_loc ^ 2 / α_pulse)))
          let p_loc : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R_loc : ℝ) * ((6 * m : ℕ) : ℝ) / α_pulse)))
          (compiledPairTrainPulseWord sk hm cbun.P_pos u cHat hα).length + 2 * m + 0 +
            (R_loc * (6 * m) * sk.bitOps 1 p_loc + m) ≤
          3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse := by
        intro D_loc R_loc p_loc
        have hw := compile_pauli_pulse_work_le sk (show 1 ≤ 6 * m by omega)
          (pairTrainPulsePauli cbun.P_pos) (pairTrainPulseCoeff u cHat) hα hD_tr_le
        have hmono := pauliPulseWorkBound_mono sk (show 2 * n + m ≤ 2 * n + m_max by omega)
          (show 1 ≤ 6 * m by omega) (show 6 * m ≤ 6 * m_max by omega) hDtr_nn le_rfl hα
        change (compiledPairTrainPulseWord sk hm cbun.P_pos u cHat hα).length +
          R_loc * (6 * m) * sk.bitOps 1 p_loc ≤ _ at hw
        omega
      have hrep : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ _ _ τ') ≤
          B * ((3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse) +
            (m_max * (M_max * p_bits + p_bits) + m_max)) :=
        (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _
          (CostedBatchProtocol.costedRepeat_transcriptWork_le B _
            (C := (3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max))
            (fun τ1 => CostedBatchProtocol.costedBind_transcriptWork_le
              (C₁ := 3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse)
              (C₂ := m_max * (M_max * p_bits + p_bits) + m_max) _ _
              (fun τw => by rw [twoCopyCosted_work]; exact hW_tr_le)
              (fun _ τo => by
                have h1 := CostedBatchProtocol.costedMap_transcriptWork_le _ m 0 _
                  (compiledOffsetCellsCosted_work_le _ _ _ _) τo
                have hsum : ∑ _q : Fin (∑ _i : Fin m, (1 : ℕ)),
                    ((if k' = 0 then max 1 (Nat.ceil (1 / cbun.t)) else max 1 (Nat.ceil (1 / u))) * p_bits + p_bits) ≤
                    m_max * (M_max * p_bits + p_bits) := by
                  simp only [hk0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul, hSk_eq]
                  exact Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right p_bits hM_u_le) p_bits)
                omega) τ1)) _).trans_eq (Nat.add_zero _)
      have hentry : (2 * pauliS a + 1) * m * p_bits ≤ B * ((2 * pauliS a + 1) * m_max * p_bits) := by
        have h1 : (2 * pauliS a + 1) * m * p_bits ≤ (2 * pauliS a + 1) * m_max * p_bits :=
          Nat.mul_le_mul_right p_bits (Nat.mul_le_mul_left _ hm_le)
        exact h1.trans (Nat.le_mul_of_pos_left _ hB_pos)
      have hW_ge : (2 * pauliS a + 1) * m_max * p_bits +
          ((3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse) +
            (m_max * (M_max * p_bits + p_bits) + m_max)) ≤ W_unit := by
        dsimp only [W_unit, pairWorkUnit, D_tr, cMax, M_max]; omega
      calc (2 * pauliS a + 1) * m * p_bits + _
          ≤ B * ((2 * pauliS a + 1) * m_max * p_bits) +
            B * ((3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max)) := Nat.add_le_add hentry hrep
        _ = B * ((2 * pauliS a + 1) * m_max * p_bits +
            ((3 * m_max + pauliPulseWorkBound sk (2 * n + m_max) (6 * m_max) D_tr α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max))) := (Nat.mul_add B _ _).symm
        _ ≤ B * W_unit := Nat.mul_le_mul_left B hW_ge
        _ ≤ 2 * B * W_unit := Nat.mul_le_mul_right W_unit (by omega)
    · simp only [hk0, hks, ↓reduceIte]
      refine costed_work_le_of_eq
        (by unfold compiledPairTransitionStepCosted; simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]; rfl)
        (fun τ' => ?_) τs
      rw [CostedBatchProtocol.addEntryCost_transcriptWork]
      let y_ext : Fin (2 * rotStep (pauliR a) 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then pairStepReading a u cbun.toIdeal p_pos z_prev j.val (depGet j.val hj pref) i else 0
      let cHat : Fin m → ℝ := pathPred (rotp (pauliR a) 2 1) y_ext ⟨k', hk_lt⟩
      let cF_s : Fin m → ℝ := fun i => 16 * u ^ 2 * cHat i
      have hD_v_le : ∑ j : Fin (2 * m), |singleVerifPulseCoeff u cF_s j| ≤ D_v := by
        rw [singleVerifPulse_l1_le, abs_of_pos hu]
        have hsum_cF : ∑ i : Fin m, |cF_s i| ≤ pairVerifFieldBound a m_max t_min u_max := by
          have hpt : ∀ i : Fin m, |cF_s i| ≤ 64 * u_max ^ 2 * (pauliS a : ℝ) / t_min := fun i => by
            dsimp only [cF_s]
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * u ^ 2)]
            have hc := pairFeedback_cHat_abs_le a u cbun.toIdeal p_pos z_prev hd0 hR2 ht_min_pos ht_bun ht_u
              k' hk'_pos hk_lt pref i
            have husq : u ^ 2 ≤ u_max ^ 2 := by nlinarith [hu.le]
            calc 16 * u ^ 2 * |cHat i|
                ≤ 16 * u_max ^ 2 * (4 * (pauliS a : ℝ) / t_min) :=
                  mul_le_mul (by linarith) hc (abs_nonneg _) (by positivity)
              _ = 64 * u_max ^ 2 * (pauliS a : ℝ) / t_min := by ring
          calc ∑ i : Fin m, |cF_s i|
              ≤ ∑ _i : Fin m, (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := Finset.sum_le_sum fun i _ => hpt i
            _ = (m : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := by simp
            _ ≤ (m_max : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by positivity)
            _ = pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; ring
        have hu_term : (m : ℝ) * u / 2 ≤ u_max * (m_max : ℝ) / 2 := by
          have hmr : (m : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm_le
          have hprod : (m : ℝ) * u ≤ (m_max : ℝ) * u_max :=
            mul_le_mul hmr hu_u hu.le (Nat.cast_nonneg _)
          linarith
        dsimp only [D_v]; linarith
      have hW_v_le :
          let D_loc : ℝ := ∑ j : Fin (2 * m), |singleVerifPulseCoeff u cF_s j|
          let R_loc : ℕ := max 1 (Nat.ceil (max D_loc (D_loc ^ 2 / α_pulse)))
          let p_loc : ℕ := max 1 (Nat.ceil (Real.logb 2 (2 * (R_loc : ℝ) * ((2 * m : ℕ) : ℝ) / α_pulse)))
          (compiledSingleVerifPulseWord sk hm cbun.P_pos u cF_s hα).length + 2 * m + 0 +
            (R_loc * (2 * m) * sk.bitOps 1 p_loc + m) ≤
          3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse := by
        intro D_loc R_loc p_loc
        have hw := compile_pauli_pulse_work_le sk (show 1 ≤ 2 * m by omega)
          (singleVerifPulsePauli cbun.P_pos) (singleVerifPulseCoeff u cF_s) hα hD_v_le
        have hmono := pauliPulseWorkBound_mono sk (show n + m ≤ n + m_max by omega)
          (show 1 ≤ 2 * m by omega) (show 2 * m ≤ 2 * m_max by omega) hDv_nn le_rfl hα
        change (compiledSingleVerifPulseWord sk hm cbun.P_pos u cF_s hα).length +
          R_loc * (2 * m) * sk.bitOps 1 p_loc ≤ _ at hw
        omega
      have hrep : CostedBatchProtocol.transcriptWork (CostedBatchProtocol.addEntryCostTranscriptEquiv _ _ _ τ') ≤
          B * ((3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
            (m_max * (M_max * p_bits + p_bits) + m_max)) :=
        (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _
          (CostedBatchProtocol.costedRepeat_transcriptWork_le B _
            (C := (3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max))
            (fun τ1 => CostedBatchProtocol.costedBind_transcriptWork_le
              (C₁ := 3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse)
              (C₂ := m_max * (M_max * p_bits + p_bits) + m_max) _ _
              (fun τw => by rw [singleCopyCosted_work]; exact hW_v_le)
              (fun _ τo => by
                have h1 := CostedBatchProtocol.costedMap_transcriptWork_le _ m 0 _
                  (compiledOffsetCellsCosted_work_le _ _ _ _) τo
                have hsum : ∑ _q : Fin (∑ _i : Fin m, (1 : ℕ)),
                    ((if k' = 0 then max 1 (Nat.ceil (1 / cbun.t)) else max 1 (Nat.ceil (1 / u))) * p_bits + p_bits) ≤
                    m_max * (M_max * p_bits + p_bits) := by
                  simp only [hk0, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    smul_eq_mul, hSk_eq]
                  exact Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_right p_bits hM_u_le) p_bits)
                omega) τ1)) _).trans_eq (Nat.add_zero _)
      have hentry : (2 * pauliS a + 1) * m * p_bits ≤ B * ((2 * pauliS a + 1) * m_max * p_bits) := by
        have h1 : (2 * pauliS a + 1) * m * p_bits ≤ (2 * pauliS a + 1) * m_max * p_bits :=
          Nat.mul_le_mul_right p_bits (Nat.mul_le_mul_left _ hm_le)
        exact h1.trans (Nat.le_mul_of_pos_left _ hB_pos)
      have hW_ge : (2 * pauliS a + 1) * m_max * p_bits +
          ((3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
            (m_max * (M_max * p_bits + p_bits) + m_max)) ≤ W_unit := by
        dsimp only [W_unit, pairWorkUnit, D_v, M_max]; omega
      calc (2 * pauliS a + 1) * m * p_bits + _
          ≤ B * ((2 * pauliS a + 1) * m_max * p_bits) +
            B * ((3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max)) := Nat.add_le_add hentry hrep
        _ = B * ((2 * pauliS a + 1) * m_max * p_bits +
            ((3 * m_max + pauliPulseWorkBound sk (n + m_max) (2 * m_max) D_v α_pulse) +
              (m_max * (M_max * p_bits + p_bits) + m_max))) := (Nat.mul_add B _ _).symm
        _ ≤ B * W_unit := Nat.mul_le_mul_left B hW_ge

lemma compiledPairTransitionCosted_work_le (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max) (hmGrp_le : ∀ g : Fin G, cbun.mGrp g ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u)
    (hu_bun : cbun.t ≤ u_max) (hu_u : u ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS a)
    (hcF_bun : ∀ (g : Fin G) (l : Fin (cbun.circ g).L_mix),
      ∑ i : Fin (cbun.mGrp g), |(cbun.circ g).cF l i| ≤ pairVerifFieldBound a m_max t_min u_max)
    (τ : (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      ((G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E) *
        pairWorkUnit sk n m_max a t_min u_max α_pulse p_bits := by
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let V_E := pauliV a E
  let W_unit := pairWorkUnit sk n m_max a t_min u_max α_pulse p_bits
  let D_v := pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2
  let cMax : ℝ := 4 * (pauliS a : ℝ) / t_min
  let D_tr : ℝ := (m_max : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 +
    16 * u_max ^ 2 * cMax + u_max / 2)
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  unfold compiledPairTransitionCosted at τ ⊢
  have htrain : ∀ τh, CostedBatchProtocol.transcriptWork τh ≤ ((G + 3) * pairN a) * W_unit := fun τh => by
    have h1 : ∀ (K : ℕ), K ≤ 2 * s + 1 → ∀ τK,
        (costedDepPathPair (pairTransitionStepV a u cbun.toIdeal)
          (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev) K).transcriptWork τK ≤
        ∑ k' ∈ Finset.range K, (if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B) * W_unit := by
      intro K
      induction K with
      | zero => intro _ ⟨⟩; exact Nat.zero_le _
      | succ K ih =>
          intro hK τK
          rw [Finset.sum_range_succ]
          exact CostedBatchProtocol.costedBind_transcriptWork_le _ _
            (ih (by omega))
            (fun pref τ' => (CostedBatchProtocol.costedMap_transcriptWork_le _ 0 0 _
              (fun τs => compiledPairTransitionStepCosted_work_le sk hm a u hu ha_pos ha_le ha_pow hα p_bits
                cbun p_pos z_prev hd0 hm_le hmGrp_le ht_min_pos ht_bun ht_u hu_bun hu_u hL_bun hcF_bun
                K pref τs (by omega)) τ').trans_eq (Nat.add_zero _)) τK
    have h2 := h1 (2 * s + 1) le_rfl τh
    rw [← Finset.sum_mul, pairTransition_step_sum_eval s G B] at h2
    exact h2
  have hbell_unit : ∀ (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * s + 1)) τ1,
      ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledBellCompareCosted sk hα p_bits).transcriptWork τ1 +
        (m * n + 3 * m * p_bits) ≤ W_unit := fun h τ1 => by
    have hbd := compiledPairTransitionBuildCircuits_bounds hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev hd0 hm_le ht_min_pos ht_bun ht_u hu_u h
    have hw := (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledBellCompareCosted_work_le
      sk hα p_bits (D_f := pairVerifFieldBound a m_max t_min u_max) (u_max := u_max) hbd.2 hu_u τ1
    have hmono := pauliPulseWorkBound_mono sk
      (D₁ := pairVerifFieldBound a m_max t_min u_max + u_max * (m : ℝ) / 2) (D₂ := D_v)
      (show n ≤ n from le_rfl) hm hm_le (by positivity)
      (by
        dsimp only [D_v]
        have hmr : (m : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm_le
        nlinarith [hu_max_pos]) hα
    have hmn : m * n ≤ m_max * n := Nat.mul_le_mul_right n hm_le
    have hmp : 3 * m * p_bits ≤ 3 * m_max * p_bits := Nat.mul_le_mul_right p_bits (by omega)
    have hL_eq : (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.L_mix = pauliS a := rfl
    rw [hL_eq] at hw
    dsimp only [W_unit, pairWorkUnit, D_v] at hmono ⊢
    omega
  have htr_unit : ∀ (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * s + 1)) τ1,
      ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).1.compiledReadoutCosted sk hα p_bits).transcriptWork τ1 ≤
        W_unit := fun h τ1 => by
    have hbd := compiledPairTransitionBuildCircuits_bounds hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev hd0 hm_le ht_min_pos ht_bun ht_u hu_u h
    have hw := (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).1.compiledReadoutCosted_work_le
      sk hα p_bits (u_max := u_max) (c_max := cMax) hu_u hbd.1 τ1
    have hmono := pauliPulseWorkBound_mono sk
      (D₁ := (m : ℝ) * (4 * u_max ^ 2 + 16 * u_max ^ 2 * cMax ^ 2 + 16 * u_max ^ 2 * cMax + u_max / 2))
      (D₂ := D_tr) (show 2 * n + m ≤ 2 * n + m_max by omega)
      (show 1 ≤ 6 * m by omega) (show 6 * m ≤ 6 * m_max by omega)
      (by dsimp only [cMax]; positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (by dsimp only [cMax]; positivity)) hα
    have hL_eq : (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).1.L_mix = pauliS a := rfl
    rw [hL_eq] at hw
    dsimp only [W_unit, pairWorkUnit, D_tr, cMax] at hmono hw ⊢
    omega
  have hv_unit : ∀ (h : DepPrefix (pairTransitionStepV a u cbun.toIdeal) (2 * s + 1)) τ1,
      ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledReadoutCosted sk hα p_bits).transcriptWork τ1 +
        (m * n + 3 * m * p_bits) ≤ W_unit := fun h τ1 => by
    have hbd := compiledPairTransitionBuildCircuits_bounds hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev hd0 hm_le ht_min_pos ht_bun ht_u hu_u h
    have hw := (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledReadoutCosted_work_le
      sk hα p_bits (D_f := pairVerifFieldBound a m_max t_min u_max) (u_max := u_max) hbd.2 hu_u τ1
    have hmono := pauliPulseWorkBound_mono sk
      (D₁ := pairVerifFieldBound a m_max t_min u_max + (m : ℝ) * u_max / 2) (D₂ := D_v)
      (show n + m ≤ n + m_max by omega)
      (show 1 ≤ 2 * m by omega) (show 2 * m ≤ 2 * m_max by omega) (by positivity)
      (by
        dsimp only [D_v]
        have hmr : (m : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm_le
        nlinarith [hu_max_pos]) hα
    have hmn : m * n ≤ m_max * n := Nat.mul_le_mul_right n hm_le
    have hmp : 3 * m * p_bits ≤ 3 * m_max * p_bits := Nat.mul_le_mul_right p_bits (by omega)
    have hL_eq : (compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.L_mix = pauliS a := rfl
    rw [hL_eq] at hw
    dsimp only [W_unit, pairWorkUnit, D_v] at hmono ⊢
    omega
  have hle_W : (W_unit - (m * n + 3 * m * p_bits)) + (m * n + 3 * m * p_bits) ≤ W_unit := by
    have hmn : m * n ≤ m_max * n := Nat.mul_le_mul_right n hm_le
    have hmp : 3 * m * p_bits ≤ 3 * m_max * p_bits := Nat.mul_le_mul_right p_bits (by omega)
    dsimp only [W_unit, pairWorkUnit]; omega
  refine (CostedBatchProtocol.costedBind_transcriptWork_le
    (C₁ := ((G + 3) * pairN a) * W_unit)
    (C₂ := ((if isFinal then 5 else 2) * V_E) * W_unit) _ _ htrain (fun h τb => ?_) τ).trans_eq (by dsimp only [V_E]; ring)
  cases isFinal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbell_only : ∀ τ1,
        ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledBellCompareCosted sk hα p_bits).transcriptWork τ1 ≤
          W_unit - (m * n + 3 * m * p_bits) := fun τ1 => by
      have := hbell_unit h τ1; omega
    have hbound := CostedBatchProtocol.costedBind_transcriptWork_le
      (C₁ := V_E * (W_unit - (m * n + 3 * m * p_bits)))
      (C₂ := V_E * (m * n + 3 * m * p_bits)) _ _
      (CostedBatchProtocol.costedRepeat_transcriptWork_le V_E _ hbell_only)
      (fun _ τf => (CostedBatchProtocol.transcriptWork_halt _ _ _ τf).le) τb
    calc CostedBatchProtocol.transcriptWork τb
        ≤ V_E * (W_unit - (m * n + 3 * m * p_bits)) + V_E * (m * n + 3 * m * p_bits) := hbound
      _ = V_E * ((W_unit - (m * n + 3 * m * p_bits)) + (m * n + 3 * m * p_bits)) := (Nat.mul_add V_E _ _).symm
      _ ≤ V_E * W_unit := Nat.mul_le_mul_left V_E hle_W
      _ ≤ 2 * V_E * W_unit := Nat.mul_le_mul_right W_unit (by omega)
  · simp only [↓reduceIte]
    have hbell_le : ∀ τ1,
        ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledBellCompareCosted sk hα p_bits).transcriptWork τ1 ≤
          W_unit := fun τ1 => by have := hbell_unit h τ1; omega
    have hv_only : ∀ τ1,
        ((compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h).2.compiledReadoutCosted sk hα p_bits).transcriptWork τ1 ≤
          W_unit - (m * n + 3 * m * p_bits) := fun τ1 => by
      have := hv_unit h τ1; omega
    refine (CostedBatchProtocol.costedBind_transcriptWork_le
      (C₁ := V_E * W_unit) (C₂ := V_E * W_unit + V_E * W_unit) _ _
      (CostedBatchProtocol.costedRepeat_transcriptWork_le V_E _ hbell_le)
      (fun _ τf => CostedBatchProtocol.costedBind_transcriptWork_le
        (C₁ := V_E * W_unit) (C₂ := V_E * W_unit) _ _
        (CostedBatchProtocol.costedRepeat_transcriptWork_le V_E _ (htr_unit h))
        (fun _ τv => by
          have h1 := CostedBatchProtocol.costedMap_transcriptWork_le _ (V_E * (m * n + 3 * m * p_bits)) 0 _
            (CostedBatchProtocol.costedRepeat_transcriptWork_le V_E _ hv_only) τv
          calc CostedBatchProtocol.transcriptWork τv
              ≤ V_E * (W_unit - (m * n + 3 * m * p_bits)) + V_E * (m * n + 3 * m * p_bits) := h1
            _ = V_E * ((W_unit - (m * n + 3 * m * p_bits)) + (m * n + 3 * m * p_bits)) := (Nat.mul_add V_E _ _).symm
            _ ≤ V_E * W_unit := Nat.mul_le_mul_left V_E hle_W) τf) τb).trans (by
      have : V_E * W_unit + (V_E * W_unit + V_E * W_unit) = 3 * V_E * W_unit := by ring
      rw [this]; exact Nat.mul_le_mul_right W_unit (by omega))

private lemma costedBind_transcriptOut_exists {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : CostedBatchProtocol d α B) (f : α → CostedBatchProtocol d β B)
    (τ : (CostedBatchProtocol.costedBind P f).Transcript) :
    ∃ (τ₁ : P.Transcript) (τ₂ : (f (CostedBatchProtocol.transcriptOut τ₁)).Transcript),
      CostedBatchProtocol.transcriptOut τ = CostedBatchProtocol.transcriptOut τ₂ :=
  ⟨(CostedBatchProtocol.costedBindTranscriptEquiv P f τ).1,
   (CostedBatchProtocol.costedBindTranscriptEquiv P f τ).2,
   CostedBatchProtocol.costedBind_transcriptOut P f τ⟩

private lemma costedMap_transcriptOut_exists {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (b q : ℕ) (P : CostedBatchProtocol d α B)
    (τ : (CostedBatchProtocol.costedMap g b q P).Transcript) :
    ∃ τ₁ : P.Transcript, CostedBatchProtocol.transcriptOut τ = g (CostedBatchProtocol.transcriptOut τ₁) := by
  obtain ⟨τ₁, _, h⟩ := costedBind_transcriptOut_exists P (fun a => .halt (g a) b q) τ
  exact ⟨τ₁, h⟩

lemma compiledPairTransitionCosted_out_fields (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_u : u ≤ u_max)
    (τ : (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).Transcript) :
    let out := CostedBatchProtocol.transcriptOut τ
    out.outVerif.u = u ∧
    out.outVerif.P_pos = cbun.P_pos ∧
    out.outVerif.L_mix ≤ pauliS a ∧
    (∀ l : Fin out.outVerif.L_mix,
      ∑ i : Fin m, |out.outVerif.cF l i| ≤ pairVerifFieldBound a m_max t_min u_max) ∧
    (isFinal = true → ∀ i : Fin m, (out.voteSign i).isSome ↔ out.passed i = true) ∧
    (∀ q : Fin m, out.passed q = true → p_pos q / 2 ≤ |out.zNew q|) ∧
    (∀ q₁ q₂ : Fin m, cbun.P_pos q₁ = cbun.P_pos q₂ → p_pos q₁ = p_pos q₂ →
      z_prev q₁ = z_prev q₂ → out.zNew q₁ = out.zNew q₂) := by
  unfold compiledPairTransitionCosted at τ ⊢
  obtain ⟨τh, τ1, h1⟩ := costedBind_transcriptOut_exists _ _ τ
  obtain ⟨τb, τ2, h2⟩ := costedBind_transcriptOut_exists _ _ τ1
  have hbd := compiledPairTransitionBuildCircuits_bounds hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev
    hd0 hm_le ht_min_pos ht_bun ht_u hu_u (CostedBatchProtocol.transcriptOut τh)
  cases isFinal
  · dsimp only; rw [h1, h2]
    refine ⟨rfl, rfl, le_rfl, hbd.2,
      fun hc => Bool.noConfusion hc,
      fun q hq => of_decide_eq_true hq,
      fun q₁ q₂ hP _ _ => by
        change (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
            bellPauliSign (cbun.P_pos q₁) (CostedBatchProtocol.transcriptOut τb r') / 4 =
          (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
            bellPauliSign (cbun.P_pos q₂) (CostedBatchProtocol.transcriptOut τb r') / 4
        rw [hP]⟩
  · obtain ⟨τtr, τv, h3⟩ := costedBind_transcriptOut_exists _ _ τ2
    obtain ⟨τvr, h4⟩ := costedMap_transcriptOut_exists _ _ _ _ τv
    dsimp only; rw [h1, h2, h3, h4]
    refine ⟨rfl, rfl, le_rfl, hbd.2,
      fun _ i => by
        dsimp only
        split_ifs with hp
        · exact ⟨fun _ => hp, fun _ => rfl⟩
        · exact ⟨fun hc => Bool.noConfusion hc, fun hp' => absurd hp' hp⟩,
      fun q hq => (of_decide_eq_true hq).1,
      fun q₁ q₂ hP _ _ => by
        change (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
            bellPauliSign (cbun.P_pos q₁) (CostedBatchProtocol.transcriptOut τb r') / 4 =
          (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
            bellPauliSign (cbun.P_pos q₂) (CostedBatchProtocol.transcriptOut τb r') / 4
        rw [hP]⟩

private lemma protoRepeat_id {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : ProtoOutTVLe id P₁ P₂ sup ε) (N : ℕ) :
    ProtoOutTVLe id (protoRepeat N P₁) (protoRepeat N P₂) sup ((N : ℝ) * ε) :=
  ProtoOutTVLe.protoRepeat h N

private lemma compiledPairTransitionStepCosted_tv (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u)
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    {m_max : ℕ} (hm_le : m ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_u : u ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS a)
    (ρ : MState (QubitVec n))
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k') :
    ProtoOutTVLe id
      (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev k' pref).toProtocol
      (pairTransitionStepProto a u cbun.toIdeal p_pos z_prev k' pref)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((if k' = 0 then G * (rotStep (pauliR a) 1 * pairB a)
        else if k' ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a : ℕ) : ℝ) *
        pairCopyTVErr a m_max t_min u_max α_pulse p_bits) := by
  let err_copy := pairCopyTVErr a m_max t_min u_max α_pulse p_bits
  let sup := AdaptiveBatchProtocol.iidSupply (B := 2) ρ
  have hG_pos : 1 ≤ G := cbun.hG_pos
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  have hM_bun_le : max 1 (Nat.ceil (1 / cbun.t)) ≤ max 1 (Nat.ceil (1 / t_min)) :=
    max_le_max_left 1 (Nat.ceil_mono (div_le_div_of_nonneg_left zero_le_one ht_min_pos ht_bun))
  have hM_u_le : max 1 (Nat.ceil (1 / u)) ≤ max 1 (Nat.ceil (1 / t_min)) :=
    max_le_max_left 1 (Nat.ceil_mono (div_le_div_of_nonneg_left zero_le_one ht_min_pos ht_u))
  have hM_bun_r : ((max 1 (Nat.ceil (1 / cbun.t)) : ℕ) : ℝ) ≤ (max 1 (Nat.ceil (1 / t_min)) : ℝ) :=
    calc ((max 1 (Nat.ceil (1 / cbun.t)) : ℕ) : ℝ)
        ≤ ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := Nat.cast_le.mpr hM_bun_le
      _ = (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by push_cast; rfl
  have hM_u_r : ((max 1 (Nat.ceil (1 / u)) : ℕ) : ℝ) ≤ (max 1 (Nat.ceil (1 / t_min)) : ℝ) :=
    calc ((max 1 (Nat.ceil (1 / u)) : ℕ) : ℝ)
        ≤ ((max 1 (Nat.ceil (1 / t_min)) : ℕ) : ℝ) := Nat.cast_le.mpr hM_u_le
      _ = (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by push_cast; rfl
  have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
  have hSk_eq : ∑ _i : Fin m, (1 : ℕ) = m := by simp
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / cbun.t)) else max 1 (Nat.ceil (1 / u))
  have hMk_le : (M_k : ℝ) ≤ (max 1 (Nat.ceil (1 / t_min)) : ℝ) := by
    dsimp only [M_k]; split_ifs
    · exact hM_bun_r
    · exact hM_u_r
  have hoff_le : (∑ _q : Fin (∑ _i : Fin m, (1 : ℕ)), (M_k : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ)) ≤
      (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hSk_eq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr hm_le) hMk_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h2p_nn
  dsimp only [M_k] at hoff_le
  unfold compiledPairTransitionStepCosted pairTransitionStepProto
  by_cases hk0 : k' = 0
  · simp only [hk0, ↓reduceDIte, ↓reduceIte]
    rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap,
      CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
    refine ProtoOutTVLe.mono
      (ε₁ := ((rotStep (pauliR a) 1 * pairB a : ℕ) : ℝ) * ((G : ℝ) * err_copy)) ?_
      (by push_cast; ring_nf; exact le_rfl)
    refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
    refine protoRepeat_id ?_ (rotStep (pauliR a) 1 * pairB a)
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind,
      CostedBatchProtocol.toProtocol_costedDepSeq, batchDepSeq_eq_protoDepSeq]
    refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
      (ProtoOutTVLe.protoDepSeq G (fun _ => id) _ _ sup
        (fun g' => ((cbun.circ g').L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse)
        (fun g' => (cbun.circ g').compiledReadoutCosted_tv sk hα p_bits ρ))
      (fun _ => by
        dsimp only [CompiledPairSavedBundle.toIdeal]
        rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap]
        exact ProtoOutTVLe.protoMap (π := id) (π' := id)
          (compiledOffsetCellsCosted_tv _ _ _ p_bits sup) (fun _ => rfl))).mono ?_
    have hdep_le : ∑ g' : Fin G, (((cbun.circ g').L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) ≤
        (G : ℝ) * ((pauliS a : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
      calc _ ≤ ∑ _g' : Fin G, ((pauliS a : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) :=
            Finset.sum_le_sum fun g' _ => by
              have hLg : ((cbun.circ g').L_mix : ℝ) ≤ (pauliS a : ℝ) := Nat.cast_le.mpr (hL_bun g')
              nlinarith
        _ = _ := by simp; ring
    have hG_ge1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG_pos
    dsimp only [err_copy, pairCopyTVErr]
    have hnn_off : 0 ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    have hnn_extra : 0 ≤ (pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
    nlinarith
  · by_cases hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1
    · by_cases hks : k' ≤ rotStep (pauliR a) 1
      · simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]
        rw [CostedBatchProtocol.toProtocol_addEntryCost,
          CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap,
          CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
        refine ProtoOutTVLe.mono (ε₁ := (pairB a : ℝ) * (2 * err_copy)) ?_
          (by push_cast; ring_nf; exact le_rfl)
        refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, twoCopyCosted_toProtocol]
        refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) (ε₁ := α_pulse) ?_ (fun _ => by
          rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap]
          exact ProtoOutTVLe.protoMap (π := id) (π' := id)
            (compiledOffsetCellsCosted_tv _ _ _ p_bits sup) (fun _ => rfl))).mono ?_
        · refine ProtoOutTVLe.of_tvDist ?_
          rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
          exact (compile_pairTrainingPulse_cliffordT sk hm cbun.P_pos u _ hα).2.2.2.2 (ρ ⊗ᴹ ρ)
        · dsimp only [M_k, err_copy, pairCopyTVErr]
          have hnn : 0 ≤ ((pauliS a : ℝ) + pairVerifFieldBound a m_max t_min u_max +
              u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          have herr_nn : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
              pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
          nlinarith
      · simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]
        rw [CostedBatchProtocol.toProtocol_addEntryCost,
          CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap,
          CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
        refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind, singleCopyCosted_toProtocol]
        refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) (ε₁ := α_pulse) ?_ (fun _ => by
          rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap]
          exact ProtoOutTVLe.protoMap (π := id) (π' := id)
            (compiledOffsetCellsCosted_tv _ _ _ p_bits sup) (fun _ => rfl))).mono ?_
        · refine ProtoOutTVLe.of_tvDist ?_
          rw [singleCopyStep_outputLaw, singleCopyStep_outputLaw, singleLossField_eq_const_add_lin]
          exact (compile_singleVerifPulse_cliffordT sk hm cbun.P_pos u _ hα).2.2.2.2 _ ρ
        · dsimp only [M_k, err_copy, pairCopyTVErr]
          have hnn : 0 ≤ ((pauliS a : ℝ) + pairVerifFieldBound a m_max t_min u_max +
              u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          nlinarith
    · simp only [hk0, hk_lt, ↓reduceDIte, ↓reduceIte]
      refine ProtoOutTVLe.of_proto_eq
        ((CostedBatchProtocol.toProtocol_costedMap (β := pairTransitionStepV a u cbun.toIdeal k') _ 0 0 _).trans
          (batchMap_eq_protoMap _ _)) rfl ?_
      rw [CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
      refine ProtoOutTVLe.mono (ε₁ := (pairB a : ℝ) * err_copy) ?_ ?_
      · refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap]
        refine ProtoOutTVLe.mono
          (ε₁ := (∑ _q : Fin (∑ _i : Fin m, (1 : ℕ)), (M_k : ℝ)) * (2 : ℝ) ^ (-(p_bits : ℝ))) ?_ ?_
        · exact ProtoOutTVLe.protoMap (π := id) (π' := id)
            (compiledOffsetCellsCosted_tv _ _ _ p_bits sup) (fun _ => rfl)
        · dsimp only [M_k, err_copy, pairCopyTVErr]
          have hnn : 0 ≤ ((pauliS a : ℝ) + pairVerifFieldBound a m_max t_min u_max +
              u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
          linarith
      · have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr]; positivity
        refine mul_le_mul_of_nonneg_right ?_ herr_nn
        split_ifs <;> exact_mod_cast (by omega : pairB a ≤ _)

lemma compiledPairTransitionCosted_tv (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u) (hu_u : u ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS a)
    (ρ : MState (QubitVec n)) :
    ProtoOutTVLe CompiledPairTransitionOut.toIdeal
      (compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev).toProtocol
      (pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev)
      (AdaptiveBatchProtocol.iidSupply ρ)
      ((((G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E : ℕ) : ℝ) *
        pairCopyTVErr a m_max t_min u_max α_pulse p_bits) := by
  let err_copy := pairCopyTVErr a m_max t_min u_max α_pulse p_bits
  let sup := AdaptiveBatchProtocol.iidSupply (B := 2) ρ
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  have hpath_tv : ProtoOutTVLe id
      (costedDepPathPair (pairTransitionStepV a u cbun.toIdeal)
        (compiledPairTransitionStepCosted sk hm a u hα p_bits cbun p_pos z_prev)
        (2 * rotStep (pauliR a) 1 + 1)).toProtocol
      (depPathBatchProto (pairTransitionStepV a u cbun.toIdeal)
        (pairTransitionStepProto a u cbun.toIdeal p_pos z_prev)
        (2 * rotStep (pauliR a) 1 + 1)) sup
      ((((G + 3) * pairN a : ℕ) : ℝ) * err_copy) := by
    rw [toProtocol_costedDepPathPair]
    refine (ProtoOutTVLe.depPathBatchProto (pairTransitionStepV a u cbun.toIdeal) _ _ sup
      (fun k' => (((if k' = 0 then G * (rotStep (pauliR a) 1 * pairB a)
        else if k' ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a : ℕ) : ℝ) * err_copy))
      (compiledPairTransitionStepCosted_tv sk hm a u hu hα p_bits cbun p_pos z_prev
        hm_le ht_min_pos ht_bun ht_u hu_u hL_bun ρ)
      (2 * rotStep (pauliR a) 1 + 1)).mono ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, pairTransition_step_sum_eval (rotStep (pauliR a) 1) G (pairB a)]
    rfl
  unfold compiledPairTransitionCosted pairTransitionProto
  dsimp only
  rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind]
  refine ProtoOutTVLe.mono
    (ε₁ := (((G + 3) * pairN a : ℕ) : ℝ) * err_copy +
      (((if isFinal then 5 else 2) * pauliV a E : ℕ) : ℝ) * err_copy)
    ?_ ?_
  · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := CompiledPairTransitionOut.toIdeal) hpath_tv (fun h => ?_)
    have hid := compiledPairTransitionBuildCircuits_toIdeal hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    have hbd := compiledPairTransitionBuildCircuits_bounds hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev
      hd0 hm_le ht_min_pos ht_bun ht_u hu_u h
    let cc := compiledPairTransitionBuildCircuits hm a u hu ha_pos ha_le ha_pow cbun p_pos z_prev h
    let idc := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev h
    rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind,
      CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
    have hbell_tv : ProtoOutTVLe id
        (protoRepeat (pauliV a E) (cc.2.compiledBellCompareCosted sk hα p_bits).toProtocol)
        (protoRepeat (pauliV a E) idc.2.bellCompareProto) sup (((2 * pauliV a E : ℕ) : ℝ) * err_copy) := by
      have h1 := cc.2.compiledBellCompareCosted_tv sk hα p_bits hbd.2 ρ
      rw [hid.2] at h1
      have h1' : ProtoOutTVLe id (cc.2.compiledBellCompareCosted sk hα p_bits).toProtocol
          idc.2.bellCompareProto sup (2 * err_copy) := by
        refine h1.mono ?_
        dsimp only [err_copy, pairCopyTVErr]
        have hL_eq : (cc.2.L_mix : ℝ) = (pauliS a : ℝ) := rfl
        have hu_eq : cc.2.u = u := rfl
        rw [hL_eq, hu_eq, abs_of_pos hu]
        have hmr : (m : ℝ) ≤ (m_max : ℝ) := Nat.cast_le.mpr hm_le
        have hum : u * (m : ℝ) / 2 ≤ u_max * (m_max : ℝ) / 2 := by
          have := mul_le_mul hu_u hmr (Nat.cast_nonneg _) hu_max_pos.le; linarith
        have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
        have hnn1 : 0 ≤ (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
        have herr_nn : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
            pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
        nlinarith
      refine (protoRepeat_id h1' (pauliV a E)).mono ?_
      push_cast; ring_nf; exact le_rfl
    refine ProtoOutTVLe.mono
      (ε₁ := ((2 * pauliV a E : ℕ) : ℝ) * err_copy +
        (((if isFinal then 3 * pauliV a E else 0 : ℕ) : ℝ) * err_copy))
      ?_ ?_
    · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := CompiledPairTransitionOut.toIdeal) hbell_tv (fun bellOuts => ?_)
      cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul]
        change ProtoOutTVLe CompiledPairTransitionOut.toIdeal (.halt _) (.halt _) sup 0
        intro f _ _
        rw [halt_probExpect (f := fun o : CompiledPairTransitionOut n m => f o.toIdeal), halt_probExpect]
        dsimp only [id]
        have hout_eq : CompiledPairTransitionOut.toIdeal
            { outVerif := cc.2, outTrain := cc.1,
              zNew := fun i => (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (cbun.P_pos i) (bellOuts r') / 4,
              passed := fun i => decide (p_pos i / 2 ≤ |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (cbun.P_pos i) (bellOuts r') / 4|),
              voteSign := fun _ => none } =
            { outVerif := idc.2, outTrain := idc.1,
              zNew := fun i => (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (cbun.toIdeal.P_pos i) (bellOuts r') / 4,
              passed := fun i => decide (p_pos i / 2 ≤ |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (cbun.toIdeal.P_pos i) (bellOuts r') / 4|),
              voteSign := fun _ => none } := by
          unfold CompiledPairTransitionOut.toIdeal; rw [hid.1, hid.2]; rfl
        dsimp only [cc, idc] at hout_eq
        rw [hout_eq]; simp
      · simp only [↓reduceIte]
        rw [CostedBatchProtocol.toProtocol_costedBind, batchBind_eq_protoBind,
          CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
        have htr_tv : ProtoOutTVLe id
            (protoRepeat (pauliV a E) (cc.1.compiledReadoutCosted sk hα p_bits).toProtocol)
            (protoRepeat (pauliV a E) idc.1.readoutProto) sup (((2 * pauliV a E : ℕ) : ℝ) * err_copy) := by
          have h1 := cc.1.compiledReadoutCosted_tv sk hα p_bits ρ
          rw [hid.1] at h1
          have h1' : ProtoOutTVLe id (cc.1.compiledReadoutCosted sk hα p_bits).toProtocol
              idc.1.readoutProto sup (2 * err_copy) := by
            refine h1.mono ?_
            dsimp only [err_copy, pairCopyTVErr]
            have hL_eq : (cc.1.L_mix : ℝ) = (pauliS a : ℝ) := rfl
            rw [hL_eq]
            have hnn : 0 ≤ ((m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
            have herr_nn : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
            nlinarith
          refine (protoRepeat_id h1' (pauliV a E)).mono ?_
          push_cast; ring_nf; exact le_rfl
        have hv_tv : ProtoOutTVLe id
            (protoRepeat (pauliV a E) (cc.2.compiledReadoutCosted sk hα p_bits).toProtocol)
            (protoRepeat (pauliV a E) idc.2.readoutProto) sup ((pauliV a E : ℝ) * err_copy) := by
          have h1 := cc.2.compiledReadoutCosted_tv sk hα p_bits ρ
          rw [hid.2] at h1
          have h1' : ProtoOutTVLe id (cc.2.compiledReadoutCosted sk hα p_bits).toProtocol
              idc.2.readoutProto sup err_copy := by
            refine h1.mono ?_
            dsimp only [err_copy, pairCopyTVErr]
            have hL_eq : (cc.2.L_mix : ℝ) = (pauliS a : ℝ) := rfl
            rw [hL_eq]
            have hnn : 0 ≤ ((m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
            nlinarith
          exact protoRepeat_id h1' (pauliV a E)
        refine ProtoOutTVLe.mono
          (ε₁ := ((2 * pauliV a E : ℕ) : ℝ) * err_copy + (pauliV a E : ℝ) * err_copy) ?_
          (by push_cast; ring_nf; exact le_rfl)
        refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := CompiledPairTransitionOut.toIdeal) htr_tv (fun trReads => ?_)
        rw [CostedBatchProtocol.toProtocol_costedMap, batchMap_eq_protoMap,
          CostedBatchProtocol.toProtocol_costedRepeat, batchRepeat_eq_protoRepeat]
        exact ProtoOutTVLe.protoMap (π := id) (π' := CompiledPairTransitionOut.toIdeal) hv_tv (fun vReads => by
          unfold CompiledPairTransitionOut.toIdeal; dsimp only; rw [hid.1, hid.2]; rfl)
    · cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]; exact le_rfl
      · simp only [↓reduceIte]; push_cast; ring_nf; exact le_rfl
  · dsimp only [err_copy]
    cases isFinal
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring_nf; exact le_rfl
    · simp only [↓reduceIte]; push_cast; ring_nf; exact le_rfl

/-- **Master compiled two-turn PairNoCap transition specification (`app_full_pair.tex:16–46`):**
    1. Exact copy cap `≤ (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E`,
    2. Peak live qubits `≤ 2 * n + max m (Finset.univ.sup cbun.mGrp)` (hence `≤ 2 * n + m_max`, `0` extra ancillas),
    3. Executed work (Clifford+T gates + SK bit-ops + classical bit-ops) `≤ copyCap * pairWorkUnit`,
    4. Exact preserved output invariants (`outVerif.u = u`, `outVerif.P_pos = cbun.P_pos`,
       `outVerif.L_mix ≤ pauliS a`, `∀ l, ∑ i, |outVerif.cF l i| ≤ pairVerifFieldBound`,
       final vote-support iff `passed`, `passed q → p_pos q / 2 ≤ |zNew q|`, and duplicate-coordinate agreement),
    5. Uniform state-independent `ProtoOutTVLe` `≤ copyCap * pairCopyTVErr` against ideal
       `pairTransitionProto ... cbun.toIdeal p_pos z_prev` for EVERY `ρ : MState (QubitVec n)`. -/
theorem compiledPairTransitionCosted_spec (sk : SolovayKitaevSpec)
    {n m G : ℕ} (hm : 1 ≤ m) (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    {α_pulse : ℝ} (hα : 0 < α_pulse) (p_bits : ℕ)
    (cbun : CompiledPairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max) (hmGrp_le : ∀ g : Fin G, cbun.mGrp g ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.t) (ht_u : t_min ≤ u)
    (hu_bun : cbun.t ≤ u_max) (hu_u : u ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS a)
    (hcF_bun : ∀ (g : Fin G) (l : Fin (cbun.circ g).L_mix),
      ∑ i : Fin (cbun.mGrp g), |(cbun.circ g).cF l i| ≤ pairVerifFieldBound a m_max t_min u_max) :
    let P := compiledPairTransitionCosted sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev
    let copyCap : ℕ := (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E
    (∀ τ : P.Transcript, P.transcriptCopies τ ≤ copyCap) ∧
    (∀ τ : P.Transcript, P.transcriptPeakQubits τ ≤ 2 * n + max m (Finset.univ.sup cbun.mGrp)) ∧
    (∀ τ : P.Transcript, P.transcriptWork τ ≤
      copyCap * pairWorkUnit sk n m_max a t_min u_max α_pulse p_bits) ∧
    (∀ τ : P.Transcript,
      let out := P.transcriptOut τ
      out.outVerif.u = u ∧
      out.outVerif.P_pos = cbun.P_pos ∧
      out.outVerif.L_mix ≤ pauliS a ∧
      (∀ l : Fin out.outVerif.L_mix,
        ∑ i : Fin m, |out.outVerif.cF l i| ≤ pairVerifFieldBound a m_max t_min u_max) ∧
      (isFinal = true → ∀ i : Fin m, (out.voteSign i).isSome ↔ out.passed i = true) ∧
      (∀ q : Fin m, out.passed q = true → p_pos q / 2 ≤ |out.zNew q|) ∧
      (∀ q₁ q₂ : Fin m, cbun.P_pos q₁ = cbun.P_pos q₂ → p_pos q₁ = p_pos q₂ →
        z_prev q₁ = z_prev q₂ → out.zNew q₁ = out.zNew q₂)) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe CompiledPairTransitionOut.toIdeal P.toProtocol
        (pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow cbun.toIdeal p_pos z_prev)
        (AdaptiveBatchProtocol.iidSupply ρ)
        ((copyCap : ℝ) * pairCopyTVErr a m_max t_min u_max α_pulse p_bits)) :=
  ⟨compiledPairTransitionCosted_copies sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev,
   compiledPairTransitionCosted_peakQubits sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev,
   compiledPairTransitionCosted_work_le sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev
     hd0 hm_le hmGrp_le ht_min_pos ht_bun ht_u hu_bun hu_u hL_bun hcF_bun,
   compiledPairTransitionCosted_out_fields sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev
     hd0 hm_le ht_min_pos ht_bun ht_u hu_u,
   compiledPairTransitionCosted_tv sk hm a u hu E isFinal ha_pos ha_le ha_pow hα p_bits cbun p_pos z_prev
     hd0 hm_le ht_min_pos ht_bun ht_u hu_u hL_bun⟩

end PairCompiledProtocol

end WUP.PauliTomography
