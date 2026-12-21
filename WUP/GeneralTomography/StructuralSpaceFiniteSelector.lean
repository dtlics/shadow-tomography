import WUP.GeneralTomography.StructuralSpaceH8Slot
import WUP.GeneralTomography.StructuralSynthesisWork

/-! Integer selector for the rounded feedback and probe coefficients.  The denominator
cancels out of PREPARE.  SELECT needs only the signed integer comparison and probe bit. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512

private lemma slotNatAbs (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl

theorem slotAlpha_eq_num {M : ℕ} (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) :
    (1/2:ℝ)*∑ i, (|(weights i:ℝ)/J| + |(l:ℝ)/J|) =
      ((∑ i, ((weights i).natAbs + l) : ℕ) : ℝ) / ((2*J : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_div, abs_div, abs_of_pos (show (0:ℝ) < J by exact_mod_cast hJ),
    abs_of_nonneg (show (0:ℝ) ≤ l by positivity), slotNatAbs]
  ring

def finiteSlotMass {M : ℕ} (q_M : ℕ) (weights : Fin M → ℤ) (l : ℕ)
    (s : QubitVec (q_M + 1)) : ℕ :=
  let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val+1, by omega⟩)).val
  if h : a < M then if s 0 = 0 then (weights ⟨a,h⟩).natAbs else l else 0

lemma finiteSlotMass_eq {M : ℕ} (q_M : ℕ) (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J)
    (w : Fin M → ℝ) (lam : ℝ) (hw : w = fun i => (weights i:ℝ)/J) (hlam : lam = (l:ℝ)/J)
    (hα : 0 < (1/2:ℝ) * ∑ i, (|w i| + |lam|)) (s : QubitVec (q_M+1)) :
    (finiteSlotMass q_M weights l s : ℝ) =
      (2 * ((1/2:ℝ) * ∑ i, (|w i| + |lam|)) * J) * (slotPrepVec M q_M w lam s)^2 := by
  let a := (1/2:ℝ) * ∑ i, (|w i| + |lam|)
  have ha : 0 < a := hα
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hp (v : ℝ) : 2*a*J * (Real.sqrt (|v| / (2*a)))^2 = |v| * J := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  dsimp only [finiteSlotMass, slotPrepVec]
  split_ifs
  · rw [hp, hw, slotNatAbs, abs_div, abs_of_pos hj, div_mul_cancel₀ _ hj.ne']
  · rw [hp, hlam, abs_div, abs_of_pos hj, abs_of_nonneg (show (0:ℝ) ≤ l by positivity), div_mul_cancel₀ _ hj.ne']
  · simp

def finiteSlotDiag {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (b : Fin M → Fin (4*k)) (g : QubitVec M) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  (List.finRange M).flatMap fun i =>
    (if weights i < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 0 i) else []) ++
    (if g i = 0 then [] else slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i)) ++
    slotCZOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) (b i)

lemma finiteSlotDiag_eq {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) (hl : 0 < l)
    (b : Fin M → Fin (4*k)) (g : QubitVec M) :
    finiteSlotDiag a_qeq d hqM weights b g =
      slotDiagWord a_qeq d hqM (fun i => (weights i:ℝ)/J) ((l:ℝ)/J) b g := by
  unfold finiteSlotDiag slotDiagWord
  apply congrArg (fun f => (List.finRange M).flatMap f)
  funext i
  have h₁ : (weights i:ℝ)/J < 0 ↔ weights i < 0 := by
    rw [div_lt_iff₀ (show (0:ℝ) < J by positivity), zero_mul]
    simp
  have h₂ : 0 < (l:ℝ)/J := by positivity
  by_cases hg : g i = 0 <;> simp [slotDiagItemWord, qubitSign, hg, h₁, h₂, h₂.not_gt]

private lemma ite_pos_sl {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg_sl {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma dite_pos_sl {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) :
    (if hp : p then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_neg_sl {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) :
    (if hp : p then a hp else b hp) = b h := by
  split_ifs; rfl

private lemma qbit_cases_sl (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

def finiteCompiledSlotHamEncWord {M a_qeq q_M k d : ℕ}
    (p_sel : ℕ) (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l : ℕ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  let w_prep := finitePrep p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (finiteSlotMass q_M weights l)
  adjointCliffordTWord w_prep ++
    finiteSlotDiag a_qeq d hqM weights b g ++
    embedCliffordTWord (slotHamQeqEmb a_qeq q_M k d) w_qeq ++
    w_prep

private theorem evalSelectorAux {M a_qeq q_M k d : ℕ}
    (p_sel : ℕ) (hp_sel : 1 ≤ p_sel) (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) (hl : 0 < l)
    (w : Fin M → ℝ) (lam : ℝ) (hwgt : w = fun i => (weights i:ℝ)/J) (hlam : lam = (l:ℝ)/J) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (hα : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|))
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d))))
    (QEQ : Fin M → HermitianMat (QubitVec d) ℂ)
    (hQEQ_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0) :
    let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
    let w_ham := finiteCompiledSlotHamEncWord p_sel hqM weights l b g w_qeq
    let H_flat : HermitianMat (QubitVec (4 * k + d)) ℂ :=
      ⟨reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat, by
        show (reindexMat (splitAddEquiv (4 * k) d).symm _ )ᴴ = _
        ext u v
        simp only [Matrix.conjTranspose_apply, reindexMat]
        have hH := congrFun₂ (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).H.eq
          ((splitAddEquiv (4 * k) d).symm u) ((splitAddEquiv (4 * k) d).symm v)
        exact hH⟩
    w_ham.length ≤
      w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12)) ∧
    ∃ U_A : Matrix (QubitVec (slotHamTotal a_qeq q_M k d)) (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ,
      U_A ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ ∧
      zeroBlock (fun p q : QubitVec (slotHamAncWidth a_qeq q_M) × QubitVec (4 * k + d) =>
        U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) p)
            (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) q)) = H_flat.mat ∧
      ‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
  intro α_slot w_ham H_flat
  let w_prep := finitePrep p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (finiteSlotMass q_M weights l)
  have hdiag : finiteSlotDiag a_qeq d hqM weights b g = slotDiagWord a_qeq d hqM w lam b g := by
    rw [hwgt, hlam, finiteSlotDiag_eq _ _ _ _ l J hJ hl]
  have hlen : w_ham.length ≤
      w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12)) := by
    dsimp only [w_ham, finiteCompiledSlotHamEncWord]
    rw [hdiag]
    simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
    have hd := slotDiagWord_length_le a_qeq d hqM w lam b g
    have hp := finitePrep_length_le p_sel
      (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
      (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
      (offsetEmb_disj _ _ (Or.inl (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (finiteSlotMass q_M weights l) hp_sel
    omega
  have hprep_spec := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_sel hp_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
    (slotPrepVec_nonneg M q_M w lam)
    (slotPrepVec_norm_sq hqM w lam hα)
  let U_prep_t := binaryTreePrepTarget unconditionalFiniteSynthSpec p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
  let D_mat := evalCliffordTWord (slotDiagWord a_qeq d hqM w lam b g)
  let Q_mat := evalCliffordTWord (embedCliffordTWord (slotHamQeqEmb a_qeq q_M k d) w_qeq)
  let M_mid := D_mat * Q_mat
  let U_A := U_prep_tᴴ * M_mid * U_prep_t
  have hM_u : M_mid ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ :=
    mul_mem (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)
  have hUp_u : U_prep_t ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := hprep_spec.1
  have hUpH_u : U_prep_tᴴ ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h1 := (Matrix.mem_unitaryGroup_iff').mp hUp_u
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hUA_u : U_A ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ :=
    mul_mem (mul_mem hUpH_u hM_u) hUp_u
  -- (A) Global-phase-free operator norm bound `‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * 2^{q_M+1} * 2^{-p_sel}`
  obtain ⟨φ_p, hφ_p⟩ := (finitePrep_spec p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (finiteSlotMass q_M weights l) hp_sel (slotPrepVec M q_M w lam)
    (Nat.log 2 (∑ x, finiteSlotMass q_M weights l x))
    ⟨2 * α_slot * J, by positivity, finiteSlotMass_eq q_M weights l J hJ w lam hwgt hlam hα, le_rfl⟩).2.2
  have herr : ‖evalCliffordTWord w_ham - U_A‖ ≤
      2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
    let Wp := Complex.exp (Complex.I * (φ_p : ℂ)) • evalCliffordTWord w_prep
    have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hWp_u : Wp ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := by
      have hu := evalCliffordTWord_mem_unitary w_prep
      rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hphase, one_smul]
      exact hu
    have hwham_eq : evalCliffordTWord w_ham = Wpᴴ * M_mid * Wp := by
      dsimp only [w_ham, finiteCompiledSlotHamEncWord, Wp, M_mid, D_mat, Q_mat, w_prep]
      rw [hdiag, evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
        evalCliffordTWord_adjoint, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hphase, one_smul]
      simp only [Matrix.mul_assoc]
    have hsplit : Wpᴴ * M_mid * Wp - U_prep_tᴴ * M_mid * U_prep_t =
        (Wp - U_prep_t)ᴴ * M_mid * Wp + U_prep_tᴴ * M_mid * (Wp - U_prep_t) := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    have hM1 : ‖M_mid‖ ≤ 1 := unitary_l2_opNorm_le_one hM_u
    have hWp1 : ‖Wp‖ ≤ 1 := unitary_l2_opNorm_le_one hWp_u
    have hUt1 : ‖U_prep_t‖ ≤ 1 := unitary_l2_opNorm_le_one hUp_u
    have ht1 : ‖(Wp - U_prep_t)ᴴ * M_mid * Wp‖ ≤ (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by
      calc ‖(Wp - U_prep_t)ᴴ * M_mid * Wp‖
          ≤ ‖(Wp - U_prep_t)ᴴ * M_mid‖ * ‖Wp‖ := norm_mul_le _ _
        _ ≤ (‖(Wp - U_prep_t)ᴴ‖ * ‖M_mid‖) * ‖Wp‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hφ_p hM1 (norm_nonneg _) (by positivity))
              hWp1 (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by ring
    have ht2 : ‖U_prep_tᴴ * M_mid * (Wp - U_prep_t)‖ ≤ (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by
      calc ‖U_prep_tᴴ * M_mid * (Wp - U_prep_t)‖
          ≤ ‖U_prep_tᴴ * M_mid‖ * ‖Wp - U_prep_t‖ := norm_mul_le _ _
        _ ≤ (‖U_prep_tᴴ‖ * ‖M_mid‖) * ‖Wp - U_prep_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hUt1 hM1 (norm_nonneg _) zero_le_one)
              hφ_p (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by ring
    rw [hwham_eq]
    change ‖Wpᴴ * M_mid * Wp - U_prep_tᴴ * M_mid * U_prep_t‖ ≤ _
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  -- (B) Exact zeroBlock of `U_A` equals `H_flat.mat`
  have hzb : zeroBlock (fun p q : QubitVec (slotHamAncWidth a_qeq q_M) × QubitVec (4 * k + d) =>
      U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) p)
          (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) q)) = H_flat.mat := by
    let mkState : QubitVec (q_M + 1) → QubitVec (4 * k) → QubitVec d →
        QubitVec (slotHamTotal a_qeq q_M k d) := fun s z x u =>
      if h1 : u.val < a_qeq then 0
      else if h2 : u.val < a_qeq + (q_M + 1) then s ⟨u.val - a_qeq, by omega⟩
      else if h3 : u.val < slotHamAncWidth a_qeq q_M then 0
      else if h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k then
        z ⟨u.val - slotHamAncWidth a_qeq q_M, by omega⟩
      else x ⟨u.val - (slotHamAncWidth a_qeq q_M + 4 * k), by have := u.isLt; unfold slotHamTotal at this; omega⟩
    have hmk_init : ∀ (z : QubitVec (4 * k)) (x : QubitVec d),
        splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, splitAddEquiv (4 * k) d (z, x)) =
          mkState 0 z x := fun z x => funext fun u => by
      dsimp only [splitAddEquiv, Equiv.coe_fn_mk, mkState]
      by_cases h1 : u.val < a_qeq
      · have hanc : u.val < slotHamAncWidth a_qeq q_M := by unfold slotHamAncWidth; omega
        rw [dite_pos_sl hanc, dite_pos_sl h1]; rfl
      · rw [dite_neg_sl h1]
        by_cases h2 : u.val < a_qeq + (q_M + 1)
        · have hanc : u.val < slotHamAncWidth a_qeq q_M := by unfold slotHamAncWidth; omega
          rw [dite_pos_sl hanc, dite_pos_sl h2]; rfl
        · rw [dite_neg_sl h2]
          by_cases h3 : u.val < slotHamAncWidth a_qeq q_M
          · rw [dite_pos_sl h3, dite_pos_sl h3]; rfl
          · rw [dite_neg_sl h3, dite_neg_sl h3]
            by_cases h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k
            · rw [dite_pos_sl h4, dite_pos_sl (show (⟨u.val - slotHamAncWidth a_qeq q_M, _⟩ : Fin (4 * k + d)).val < 4 * k by dsimp only; omega)]
            · rw [dite_neg_sl h4, dite_neg_sl (show ¬ (⟨u.val - slotHamAncWidth a_qeq q_M, _⟩ : Fin (4 * k + d)).val < 4 * k by dsimp only; omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_sel : ∀ s z x r, mkState s z x (slotHamSelEmb a_qeq q_M k d r) = s r := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamSelEmb a_qeq q_M k d r).val = a_qeq + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by omega), dite_pos_sl (by have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_bit : ∀ s z x, mkState s z x (slotHamSelBit a_qeq q_M k d) = s 0 := fun s z x => by
      have h0 : slotHamSelBit a_qeq q_M k d = slotHamSelEmb a_qeq q_M k d 0 :=
        Fin.ext (by simp [slotHamSelBit, slotHamSelEmb, offsetEmb_apply])
      rw [h0, hmk_sel]
    have hmk_addr : ∀ s z x (r : Fin q_M),
        mkState s z x (slotHamSelAddrEmb a_qeq q_M k d r) = s ⟨r.val + 1, by omega⟩ := fun s z x r => by
      have hr : slotHamSelAddrEmb a_qeq q_M k d r = slotHamSelEmb a_qeq q_M k d ⟨r.val + 1, by omega⟩ :=
        Fin.ext (by simp [slotHamSelAddrEmb, slotHamSelEmb, offsetEmb_apply]; omega)
      rw [hr, hmk_sel]
    have hmk_pa : ∀ s z x r, mkState s z x (slotHamPrepAncEmb a_qeq q_M k d r) = 0 := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamPrepAncEmb a_qeq q_M k d r).val = a_qeq + (q_M + 1) + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by omega), dite_neg_sl (by omega),
        dite_pos_sl (by unfold slotHamAncWidth; have := r.isLt; omega)]
    have hmk_pf : ∀ s z x, mkState s z x (slotHamPrepFlag a_qeq q_M k d) = 0 := fun s z x => by
      dsimp only [mkState]
      have hv : (slotHamPrepFlag a_qeq q_M k d).val = a_qeq + (q_M + 1) + (q_M + 1) := rfl
      rw [dite_neg_sl (by omega), dite_neg_sl (by omega),
        dite_pos_sl (by unfold slotHamAncWidth; omega)]
    have hmk_pr : ∀ s z x r, mkState s z x (slotHamProbeEmb a_qeq q_M k d r) = z r := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamProbeEmb a_qeq q_M k d r).val = slotHamAncWidth a_qeq q_M + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
        dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
        dite_neg_sl (by omega), dite_pos_sl (by have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_col0 : ∀ (z : QubitVec (4 * k)) (x : QubitVec d) (v : QubitVec (slotHamTotal a_qeq q_M k d)),
        U_prep_t v (mkState 0 z x) =
          if v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x then
            (slotPrepVec M q_M w lam (fun r => v (slotHamSelEmb a_qeq q_M k d r)) : ℂ)
          else 0 := fun z x v => by
      dsimp only [U_prep_t]
      rw [hprep_spec.2.2 (mkState 0 z x) v
        (fun r => hmk_sel 0 z x r) (fun r => hmk_pa 0 z x r) (hmk_pf 0 z x)]
      have hiff : (∀ u, u ∉ Set.range (slotHamSelEmb a_qeq q_M k d) → v u = mkState 0 z x u) ↔
          v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x := by
        constructor
        · intro h; funext u
          by_cases hu : u ∈ Set.range (slotHamSelEmb a_qeq q_M k d)
          · obtain ⟨r, rfl⟩ := hu
            exact (hmk_sel (fun r' => v (slotHamSelEmb a_qeq q_M k d r')) z x r).symm
          · rw [h u hu]; dsimp only [mkState]
            by_cases h1 : u.val < a_qeq
            · rw [dite_pos_sl h1, dite_pos_sl h1]
            · rw [dite_neg_sl h1, dite_neg_sl h1]
              have h2 : ¬ u.val < a_qeq + (q_M + 1) := fun hlt =>
                hu ⟨⟨u.val - a_qeq, by omega⟩, Fin.ext (by simp [slotHamSelEmb, offsetEmb_apply]; omega)⟩
              rw [dite_neg_sl h2, dite_neg_sl h2]
        · intro h u hu; rw [h]; dsimp only [mkState]
          by_cases h1 : u.val < a_qeq
          · rw [dite_pos_sl h1, dite_pos_sl h1]
          · rw [dite_neg_sl h1, dite_neg_sl h1]
            have h2 : ¬ u.val < a_qeq + (q_M + 1) := fun hlt =>
              hu ⟨⟨u.val - a_qeq, by omega⟩, Fin.ext (by simp [slotHamSelEmb, offsetEmb_apply]; omega)⟩
            rw [dite_neg_sl h2, dite_neg_sl h2]
      by_cases hc : v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x
      · rw [ite_pos_sl (hiff.mpr hc), ite_pos_sl hc]
      · rw [ite_neg_sl (mt hiff.mp hc), ite_neg_sl hc]
    have hQ_mk : ∀ (s₁ s₂ : QubitVec (q_M + 1)) (z₁ z₂ : QubitVec (4 * k)) (x₁ x₂ : QubitVec d),
        Q_mat (mkState s₁ z₁ x₁) (mkState s₂ z₂ x₂) =
          if s₁ = s₂ ∧ z₁ = z₂ then
            let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s₁ ⟨r.val + 1, by omega⟩)).val
            if h : a < M then (QEQ ⟨a, h⟩).mat x₁ x₂ else 0
          else 0 := fun s₁ s₂ z₁ z₂ x₁ x₂ => by
      dsimp only [Q_mat]
      rw [evalCliffordTWord_embed, liftSubsetMat]
      have hout_iff : (∀ u, u ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) →
            mkState s₁ z₁ x₁ u = mkState s₂ z₂ x₂ u) ↔ (s₁ 0 = s₂ 0 ∧ z₁ = z₂) := by
        constructor
        · intro h
          refine ⟨?_, funext fun r => ?_⟩
          · have hnot : slotHamSelBit a_qeq q_M k d ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) := by
              rintro ⟨t, ht⟩; rw [slotHamQeqEmb_apply] at ht; have hv := congrArg Fin.val ht
              by_cases h1 : t.val < a_qeq
              · rw [dite_pos_sl h1] at hv; simp [slotHamQeqAncEmb, slotHamSelBit, offsetEmb_apply] at hv; omega
              · rw [dite_neg_sl h1] at hv
                by_cases h2 : t.val < a_qeq + q_M
                · rw [dite_pos_sl h2] at hv; simp [slotHamSelAddrEmb, slotHamSelBit, offsetEmb_apply] at hv; omega
                · rw [dite_neg_sl h2] at hv; simp [slotHamDataEmb, slotHamSelBit, offsetEmb_apply] at hv
                  unfold slotHamAncWidth at hv; omega
            have heq := h _ hnot; rwa [hmk_bit, hmk_bit] at heq
          · have hnot : slotHamProbeEmb a_qeq q_M k d r ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) := by
              rintro ⟨t, ht⟩; rw [slotHamQeqEmb_apply] at ht; have hv := congrArg Fin.val ht
              by_cases h1 : t.val < a_qeq
              · rw [dite_pos_sl h1] at hv; simp [slotHamQeqAncEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                unfold slotHamAncWidth at hv; omega
              · rw [dite_neg_sl h1] at hv
                by_cases h2 : t.val < a_qeq + q_M
                · rw [dite_pos_sl h2] at hv; simp [slotHamSelAddrEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                  unfold slotHamAncWidth at hv; omega
                · rw [dite_neg_sl h2] at hv; simp [slotHamDataEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                  have := r.isLt; omega
            have heq := h _ hnot; rwa [hmk_pr, hmk_pr] at heq
        · rintro ⟨hb, rfl⟩ u hu
          dsimp only [mkState]
          by_cases h1 : u.val < a_qeq
          · rw [dite_pos_sl h1, dite_pos_sl h1]
          · rw [dite_neg_sl h1, dite_neg_sl h1]
            by_cases h2 : u.val < a_qeq + (q_M + 1)
            · rw [dite_pos_sl h2, dite_pos_sl h2]
              have h0 : u.val = a_qeq := by
                by_contra hne
                refine hu ⟨⟨a_qeq + (u.val - (a_qeq + 1)), by omega⟩, Fin.ext ?_⟩
                rw [slotHamQeqEmb_apply, dite_neg_sl (by dsimp only; omega), dite_pos_sl (by dsimp only; omega)]
                simp [slotHamSelAddrEmb, offsetEmb_apply]; omega
              have hfin : (⟨u.val - a_qeq, by omega⟩ : Fin (q_M + 1)) = 0 :=
                Fin.ext (by change u.val - a_qeq = 0; omega)
              rw [hfin]; exact hb
            · rw [dite_neg_sl h2, dite_neg_sl h2]
              by_cases h3 : u.val < slotHamAncWidth a_qeq q_M
              · rw [dite_pos_sl h3, dite_pos_sl h3]
              · rw [dite_neg_sl h3, dite_neg_sl h3]
                by_cases h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k
                · rw [dite_pos_sl h4, dite_pos_sl h4]
                · exfalso
                  have hu_lt : u.val < slotHamAncWidth a_qeq q_M + (4 * k + d) := u.isLt
                  refine hu ⟨⟨a_qeq + q_M + (u.val - (slotHamAncWidth a_qeq q_M + 4 * k)), by omega⟩, Fin.ext ?_⟩
                  rw [slotHamQeqEmb_apply, dite_neg_sl (by dsimp only; omega), dite_neg_sl (by dsimp only; omega)]
                  simp [slotHamDataEmb, offsetEmb_apply]; omega
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      have hproj : ∀ (s : QubitVec (q_M + 1)) (z : QubitVec (4 * k)) (x : QubitVec d),
          (fun r => mkState s z x (slotHamQeqEmb a_qeq q_M k d r)) =
            splitAddEquiv a_qeq (q_M + d) (0, eAD (qubitVecEquivFin q_M (fun t : Fin q_M => s ⟨t.val + 1, by omega⟩), x)) := by
        intro s z x; funext r
        rw [slotHamQeqEmb_apply]
        dsimp only [eAD, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
          splitAddEquiv, Equiv.coe_fn_mk]
        by_cases h1 : r.val < a_qeq
        · rw [dite_pos_sl h1, dite_pos_sl h1]
          dsimp only [mkState]
          have hv : (slotHamQeqAncEmb a_qeq q_M k d ⟨r.val, h1⟩).val = 0 + r.val := offsetEmb_apply _ _ _ _ _
          rw [dite_pos_sl (by omega)]; rfl
        · rw [dite_neg_sl h1, dite_neg_sl h1]
          by_cases h2 : r.val < a_qeq + q_M
          · rw [dite_pos_sl h2,
              dite_pos_sl (show (⟨r.val - a_qeq, by have := r.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega),
              hmk_addr]
            change s ⟨r.val - a_qeq + 1, _⟩ = ((qubitVecEquivFin q_M).symm (qubitVecEquivFin q_M (fun t : Fin q_M => s ⟨t.val + 1, by omega⟩))) _
            rw [(qubitVecEquivFin q_M).symm_apply_apply]
          · rw [dite_neg_sl h2,
              dite_neg_sl (show ¬ (⟨r.val - a_qeq, by have := r.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega)]
            dsimp only [mkState]
            have hv : (slotHamDataEmb a_qeq q_M k d ⟨r.val - (a_qeq + q_M), by have := r.isLt; omega⟩).val =
                slotHamAncWidth a_qeq q_M + 4 * k + (r.val - (a_qeq + q_M)) := offsetEmb_apply _ _ _ _ _
            rw [dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
              dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
              dite_neg_sl (by omega), dite_neg_sl (by omega)]
            change x _ = x _; congr 1; apply Fin.ext; dsimp only; omega
      by_cases hout : s₁ 0 = s₂ 0 ∧ z₁ = z₂
      · rw [ite_pos_sl (hout_iff.mpr hout), hproj, hproj]
        set a₁ := qubitVecEquivFin q_M (fun t : Fin q_M => s₁ ⟨t.val + 1, by omega⟩)
        set a₂ := qubitVecEquivFin q_M (fun t : Fin q_M => s₂ ⟨t.val + 1, by omega⟩)
        have hentry := congrFun₂ hQEQ_zb (a₁, x₁) (a₂, x₂)
        change evalCliffordTWord w_qeq (splitAddEquiv a_qeq (q_M + d) (0, eAD (a₁, x₁)))
            (splitAddEquiv a_qeq (q_M + d) (0, eAD (a₂, x₂))) =
          paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0 (a₁, x₁) (a₂, x₂) at hentry
        rw [hentry]
        dsimp only [paddedIndexedBlockDiag]
        by_cases ha : a₁ = a₂
        · have hs : s₁ = s₂ := funext fun r => by
            by_cases hr0 : r.val = 0
            · have : r = 0 := Fin.ext hr0; subst this; exact hout.1
            · have htail := congrArg (qubitVecEquivFin q_M).symm ha
              rw [(qubitVecEquivFin q_M).symm_apply_apply, (qubitVecEquivFin q_M).symm_apply_apply] at htail
              have hval := congrFun htail ⟨r.val - 1, by have := r.isLt; omega⟩
              exact (congrArg s₁ (Fin.ext (by dsimp only; omega))).symm.trans
                (hval.trans (congrArg s₂ (Fin.ext (by dsimp only; omega))))
          rw [ite_pos_sl ha, ite_pos_sl ⟨hs, hout.2⟩]; rfl
        · have hsne : s₁ ≠ s₂ := fun h => ha (by subst h; rfl)
          rw [ite_neg_sl ha, ite_neg_sl (fun h => hsne h.1)]
      · rw [ite_neg_sl (mt hout_iff.mp hout), ite_neg_sl (fun h => hout ⟨congrFun h.1 0, h.2⟩)]
    have hDrow_mk : ∀ (z₁ : QubitVec (4 * k)) (x₁ : QubitVec d) (s : QubitVec (q_M + 1))
        (v : QubitVec (slotHamTotal a_qeq q_M k d)),
        D_mat (mkState s z₁ x₁) v =
          if v = mkState s z₁ x₁ then
            slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)
          else 0 := by
      intro z₁ x₁ s v
      have hDu' : D_matᴴ * D_mat = 1 := by
        have hu := (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (slotDiagWord a_qeq d hqM w lam b g))
        rwa [Matrix.star_eq_conjTranspose] at hu
      have hcol_diag : ∀ u, D_mat u (mkState s z₁ x₁) =
          if u = mkState s z₁ x₁ then slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁) else 0 :=
        fun u => evalCliffordTWord_slotDiag_clean a_qeq d hqM w lam b g u (mkState s z₁ x₁)
          (hmk_pa s z₁ x₁) (hmk_pf s z₁ x₁)
      have hq_sq : ∀ q : Qubit, star (qubitSign q : ℂ) * (qubitSign q : ℂ) = 1 := fun q => by
        rcases qbit_cases_sl q with rfl | rfl <;> simp [qubitSign]
      have hsign_real : star (slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)) *
          slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁) = 1 := by
        dsimp only [slotDiagSign]
        by_cases ha : (qubitVecEquivFin q_M (fun r : Fin q_M => mkState s z₁ x₁ (slotHamSelAddrEmb a_qeq q_M k d r))).val < M
        · rw [dite_pos_sl ha]
          by_cases hb0 : mkState s z₁ x₁ (slotHamSelBit a_qeq q_M k d) = 0
          · rw [ite_pos_sl hb0]
            by_cases hw : w ⟨_, ha⟩ < 0
            · rw [ite_pos_sl hw]; simp
            · rw [ite_neg_sl hw]; simp
          · rw [ite_neg_sl hb0]
            by_cases hlg : lam * qubitSign (g ⟨_, ha⟩) < 0
            · rw [ite_pos_sl hlg, star_mul']
              have hst : star (qubitSign (mkState s z₁ x₁ (slotHamProbeEmb a_qeq q_M k d (b ⟨_, ha⟩))) : ℂ) =
                  (qubitSign (mkState s z₁ x₁ (slotHamProbeEmb a_qeq q_M k d (b ⟨_, ha⟩))) : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              have hq_sq' : ∀ q : Qubit, (qubitSign q : ℂ) * (qubitSign q : ℂ) = 1 := fun q => by
                rcases qbit_cases_sl q with rfl | rfl <;> simp [qubitSign]
              have hneg : star (-1 : ℂ) = -1 := by simp
              rw [hneg, hst]
              calc (-1 : ℂ) * (qubitSign _ : ℂ) * ((-1 : ℂ) * (qubitSign _ : ℂ))
                  = (qubitSign _ : ℂ) * (qubitSign _ : ℂ) := by ring
                _ = 1 := hq_sq' _
            · rw [ite_neg_sl hlg, one_mul, hq_sq]
        · rw [dite_neg_sl ha]; simp
      by_cases hv : v = mkState s z₁ x₁
      · subst hv; rw [ite_pos_sl rfl, hcol_diag, ite_pos_sl rfl]
      · rw [ite_neg_sl hv]
        have hzero := congrFun₂ hDu' (mkState s z₁ x₁) v
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ite_neg_sl (Ne.symm hv)] at hzero
        rw [Finset.sum_eq_single (mkState s z₁ x₁)] at hzero
        · rw [hcol_diag, ite_pos_sl rfl] at hzero
          have hne0 : star (slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hsign_real; exact zero_ne_one hsign_real
          exact (mul_eq_zero.mp hzero).resolve_left hne0
        · intro u _ hu; rw [hcol_diag u, ite_neg_sl hu, star_zero, zero_mul]
        · simp
    ext u₁ u₂
    let p₁ := (splitAddEquiv (4 * k) d).symm u₁
    let p₂ := (splitAddEquiv (4 * k) d).symm u₂
    have hu₁ : u₁ = splitAddEquiv (4 * k) d (p₁.1, p₁.2) := ((splitAddEquiv (4 * k) d).apply_symm_apply u₁).symm
    have hu₂ : u₂ = splitAddEquiv (4 * k) d (p₂.1, p₂.2) := ((splitAddEquiv (4 * k) d).apply_symm_apply u₂).symm
    change U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, u₁))
      (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, u₂)) =
      (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat p₁ p₂
    rw [hu₁, hu₂, hmk_init, hmk_init]
    dsimp only [U_A, M_mid]
    rw [Matrix.mul_apply]
    have hsum_v₂ : ∑ v₂ : QubitVec (slotHamTotal a_qeq q_M k d),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) v₂ * U_prep_t v₂ (mkState 0 p₂.1 p₂.2) =
        ∑ s : QubitVec (q_M + 1),
          (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) *
            (slotPrepVec M q_M w lam s : ℂ) := by
      let S : Finset (QubitVec (slotHamTotal a_qeq q_M k d)) :=
        Finset.univ.image (fun s : QubitVec (q_M + 1) => mkState s p₂.1 p₂.2)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [hmk_col0, show (fun r => mkState s p₂.1 p₂.2 (slotHamSelEmb a_qeq q_M k d r)) = s from
            funext (hmk_sel s p₂.1 p₂.2), ite_pos_sl rfl]
        · intro s₁ _ s₂ _ h; dsimp only at h; funext r; have := congrFun h (slotHamSelEmb a_qeq q_M k d r)
          rwa [hmk_sel, hmk_sel] at this
      · intro v₂ _ hv₂
        rw [hmk_col0]
        have hne : v₂ ≠ mkState (fun r => v₂ (slotHamSelEmb a_qeq q_M k d r)) p₂.1 p₂.2 := fun h =>
          hv₂ (Finset.mem_image.mpr ⟨fun r => v₂ (slotHamSelEmb a_qeq q_M k d r), Finset.mem_univ _, h.symm⟩)
        rw [ite_neg_sl hne, mul_zero]
    rw [hsum_v₂]
    have hinner : ∀ s : QubitVec (q_M + 1),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) =
          (slotPrepVec M q_M w lam s : ℂ) * slotDiagSign a_qeq d w lam b g (mkState s p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩)).val
              if h : a < M then (QEQ ⟨a, h⟩).mat p₁.2 p₂.2 else 0
            else 0) := by
      intro s
      rw [Matrix.mul_apply]
      let S₁ : Finset (QubitVec (slotHamTotal a_qeq q_M k d)) :=
        Finset.univ.image (fun t : QubitVec (q_M + 1) => mkState t p₁.1 p₁.2)
      rw [← Finset.sum_subset (Finset.subset_univ S₁)]
      · rw [Finset.sum_image]
        · rw [Finset.sum_eq_single s]
          · rw [Matrix.conjTranspose_apply, hmk_col0,
              show (fun r => mkState s p₁.1 p₁.2 (slotHamSelEmb a_qeq q_M k d r)) = s from
                funext (hmk_sel s p₁.1 p₁.2),
              ite_pos_sl rfl, Complex.star_def, Complex.conj_ofReal]
            rw [Matrix.mul_apply]
            rw [Finset.sum_eq_single (mkState s p₁.1 p₁.2)]
            · rw [hDrow_mk p₁.1 p₁.2 s, ite_pos_sl rfl, hQ_mk]
              by_cases hp12 : p₁.1 = p₂.1
              · rw [ite_pos_sl ⟨rfl, hp12⟩, ite_pos_sl hp12]; ring
              · rw [ite_neg_sl (fun h => hp12 h.2), ite_neg_sl hp12, mul_zero, mul_zero, mul_zero]
            · intro v _ hv; rw [hDrow_mk p₁.1 p₁.2 s v, ite_neg_sl hv, zero_mul]
            · simp
          · intro t _ hts
            rw [Matrix.mul_apply, Finset.sum_eq_single (mkState t p₁.1 p₁.2)]
            · rw [hDrow_mk p₁.1 p₁.2 t, ite_pos_sl rfl, hQ_mk, ite_neg_sl (fun h => hts h.1), mul_zero, mul_zero]
            · intro v _ hv; rw [hDrow_mk p₁.1 p₁.2 t v, ite_neg_sl hv, zero_mul]
            · simp
          · simp
        · intro t₁ _ t₂ _ h; dsimp only at h; funext r; have := congrFun h (slotHamSelEmb a_qeq q_M k d r)
          rwa [hmk_sel, hmk_sel] at this
      · intro v₁ _ hv₁
        rw [Matrix.conjTranspose_apply, hmk_col0]
        have hne : v₁ ≠ mkState (fun r => v₁ (slotHamSelEmb a_qeq q_M k d r)) p₁.1 p₁.2 := fun h =>
          hv₁ (Finset.mem_image.mpr ⟨fun r => v₁ (slotHamSelEmb a_qeq q_M k d r), Finset.mem_univ _, h.symm⟩)
        rw [ite_neg_sl hne, star_zero, zero_mul]
    have hsum_inner : ∑ s : QubitVec (q_M + 1),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) *
          (slotPrepVec M q_M w lam s : ℂ) =
        ∑ s : QubitVec (q_M + 1),
          ((slotPrepVec M q_M w lam s : ℂ) * slotDiagSign a_qeq d w lam b g (mkState s p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩)).val
              if h : a < M then (QEQ ⟨a, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam s : ℂ) :=
      Finset.sum_congr rfl fun s _ => by rw [hinner s]
    rw [hsum_inner]
    -- Re-index sum over `s : QubitVec (q_M + 1)` as `Qubit × Fin (2 ^ q_M)` and match `α_slot⁻¹ • hashedSlotShiftedHam`
    let eS : Qubit × Fin (2 ^ q_M) ≃ QubitVec (q_M + 1) :=
      { toFun := fun p r =>
          if h : r.val = 0 then p.1
          else (qubitVecEquivFin q_M).symm p.2 ⟨r.val - 1, by have := r.isLt; omega⟩
        invFun := fun s => (s 0, qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩))
        left_inv := fun ⟨bt, a⟩ => by
          apply Prod.ext
          · rfl
          · dsimp only
            refine (congrArg (qubitVecEquivFin q_M) (funext fun r => ?_)).trans
              ((qubitVecEquivFin q_M).apply_symm_apply a)
            rw [dite_neg_sl (by omega)]
            congr 1
        right_inv := fun s => funext fun r => by
          dsimp only
          by_cases h0 : r.val = 0
          · rw [dite_pos_sl h0]; exact congrArg s (Fin.ext h0.symm)
          · rw [dite_neg_sl h0, (qubitVecEquivFin q_M).symm_apply_apply]
            exact congrArg s (Fin.ext (by dsimp only; omega)) }
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib]
    have hRHS : (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat p₁ p₂ =
        ∑ i : Fin M,
          (((((w i / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0)) +
            (((lam * qubitSign (g i) / (2 * α_slot) : ℝ) : ℂ) *
              (probeZ (4 * k) (b i) p₁.1 p₂.1 * (QEQ i).mat p₁.2 p₂.2)))) := by
      rw [HermitianMat.mat_smul, Matrix.smul_apply]
      change ((α_slot⁻¹ : ℝ) : ℂ) * (∑ i : Fin M, _ : Matrix _ _ ℂ) p₁ p₂ = _
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast; ring
    rw [hRHS]
    have hterm_a : ∀ a : Fin (2 ^ q_M),
        ((slotPrepVec M q_M w lam (eS (0, a)) : ℂ) *
            slotDiagSign a_qeq d w lam b g (mkState (eS (0, a)) p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let av := (qubitVecEquivFin q_M (fun r : Fin q_M => eS (0, a) ⟨r.val + 1, by omega⟩)).val
              if h : av < M then (QEQ ⟨av, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam (eS (0, a)) : ℂ) +
        ((slotPrepVec M q_M w lam (eS (1, a)) : ℂ) *
            slotDiagSign a_qeq d w lam b g (mkState (eS (1, a)) p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let av := (qubitVecEquivFin q_M (fun r : Fin q_M => eS (1, a) ⟨r.val + 1, by omega⟩)).val
              if h : av < M then (QEQ ⟨av, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam (eS (1, a)) : ℂ) =
        if h : a.val < M then
          ((w ⟨a.val, h⟩ / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2 else 0) +
          ((lam * qubitSign (g ⟨a.val, h⟩) / (2 * α_slot) : ℝ) : ℂ) *
            (probeZ (4 * k) (b ⟨a.val, h⟩) p₁.1 p₂.1 * (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2)
        else 0 := fun a => by
      have he_tail : ∀ bt : Qubit,
          (fun r : Fin q_M => eS (bt, a) ⟨r.val + 1, by omega⟩) = (qubitVecEquivFin q_M).symm a := fun bt => by
        funext r
        have hne : ¬ (⟨r.val + 1, by omega⟩ : Fin (q_M + 1)).val = 0 := by dsimp only; omega
        simp only [eS, Equiv.coe_fn_mk, dite_neg_sl hne]
        congr 1
      have hmk_addr_a : ∀ bt : Qubit,
          (fun r : Fin q_M => mkState (eS (bt, a)) p₁.1 p₁.2 (slotHamSelAddrEmb a_qeq q_M k d r)) =
            (qubitVecEquivFin q_M).symm a := fun bt => funext fun r => by
        rw [hmk_addr]; exact congrFun (he_tail bt) r
      by_cases hlt : a.val < M
      · rw [dite_pos_sl hlt]
        set i : Fin M := ⟨a.val, hlt⟩
        have h1ne0 : (1 : Qubit) ≠ 0 := by decide
        have hsp0 : slotPrepVec M q_M w lam (eS (0, a)) = Real.sqrt (|w i| / (2 * α_slot)) := by
          dsimp only [slotPrepVec]; rw [he_tail 0, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt]; rfl
        have hsp1 : slotPrepVec M q_M w lam (eS (1, a)) = Real.sqrt (|lam| / (2 * α_slot)) := by
          dsimp only [slotPrepVec]; rw [he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt]
          change (if (1 : Qubit) = 0 then _ else _) = _; rw [ite_neg_sl h1ne0]
        have hdg0 : slotDiagSign a_qeq d w lam b g (mkState (eS (0, a)) p₁.1 p₁.2) =
            if w i < 0 then (-1 : ℂ) else 1 := by
          dsimp only [slotDiagSign]; rw [hmk_addr_a 0, (qubitVecEquivFin q_M).apply_symm_apply a,
            dite_pos_sl hlt, hmk_bit]; rfl
        have hdg1 : slotDiagSign a_qeq d w lam b g (mkState (eS (1, a)) p₁.1 p₁.2) =
            (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) * (qubitSign (p₁.1 (b i)) : ℂ) := by
          dsimp only [slotDiagSign]; rw [hmk_addr_a 1, (qubitVecEquivFin q_M).apply_symm_apply a,
            dite_pos_sl hlt, hmk_bit, hmk_pr]
          change (if (1 : Qubit) = 0 then _ else _) = _; rw [ite_neg_sl h1ne0]
        rw [he_tail 0, he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt,
          hsp0, hsp1, hdg0, hdg1]
        have hsq_w : ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) *
            (if w i < 0 then (-1 : ℂ) else 1) = ((w i / (2 * α_slot) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          by_cases hwn : w i < 0
          · rw [ite_pos_sl hwn, abs_of_neg hwn]; push_cast; ring
          · rw [ite_neg_sl hwn, abs_of_nonneg (not_lt.mp hwn), mul_one]
        have hgsign : |qubitSign (g i)| = 1 := by
          rcases qbit_cases_sl (g i) with hg | hg <;> simp [hg, qubitSign]
        have hsq_l : ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
            (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) =
            ((lam * qubitSign (g i) / (2 * α_slot) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          have habs : |lam| = |lam * qubitSign (g i)| := by rw [abs_mul, hgsign, mul_one]
          rw [habs]
          by_cases hln : lam * qubitSign (g i) < 0
          · rw [ite_pos_sl hln, abs_of_neg hln]; push_cast; ring
          · rw [ite_neg_sl hln, abs_of_nonneg (not_lt.mp hln), mul_one]
        congr 1
        · calc ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * (if w i < 0 then (-1 : ℂ) else 1) *
                (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ)
              = (((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) *
                  (if w i < 0 then (-1 : ℂ) else 1)) * (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0) := by ring
            _ = _ := by rw [hsq_w]
        · by_cases hp12 : p₁.1 = p₂.1
          · rw [ite_pos_sl hp12, probeZ_apply, ite_pos_sl hp12]
            calc ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
                  ((if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) * (qubitSign (p₁.1 (b i)) : ℂ)) *
                  (QEQ i).mat p₁.2 p₂.2 * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ)
                = (((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
                    (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1)) *
                    ((qubitSign (p₁.1 (b i)) : ℂ) * (QEQ i).mat p₁.2 p₂.2) := by ring
              _ = _ := by rw [hsq_l]
          · rw [ite_neg_sl hp12, probeZ_apply, ite_neg_sl hp12]; ring
      · rw [dite_neg_sl hlt]
        have hsp0 : slotPrepVec M q_M w lam (eS (0, a)) = 0 := by
          dsimp only [slotPrepVec]; rw [he_tail 0, (qubitVecEquivFin q_M).apply_symm_apply a, dite_neg_sl hlt]
        have hsp1 : slotPrepVec M q_M w lam (eS (1, a)) = 0 := by
          dsimp only [slotPrepVec]; rw [he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_neg_sl hlt]
        rw [hsp0, hsp1]; simp
    simp_rw [hterm_a]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (2 ^ q_M) => a.val < M)]
    have hrest : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ q_M) => ¬ a.val < M),
        (if h : a.val < M then
          ((w ⟨a.val, h⟩ / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2 else 0) +
          ((lam * qubitSign (g ⟨a.val, h⟩) / (2 * α_slot) : ℝ) : ℂ) *
            (probeZ (4 * k) (b ⟨a.val, h⟩) p₁.1 p₂.1 * (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2)
        else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => dite_neg_sl (Finset.mem_filter.mp ha).2 _ _
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hqM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun a ha => dite_pos_sl (Finset.mem_filter.mp ha).2 _ _)
  exact ⟨hlen, U_A, hUA_u, hzb, herr⟩

theorem eval_finiteCompiledSlotHamEnc {M a_qeq q_M k d : ℕ}
    (p_sel : ℕ) (hp_sel : 1 ≤ p_sel) (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) (hl : 0 < l)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (hα : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|))
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d))))
    (QEQ : Fin M → HermitianMat (QubitVec d) ℂ)
    (hQEQ_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0) :
    let w := fun i => (weights i:ℝ)/J
    let lam := (l:ℝ)/J
    let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|)
    let w_ham := finiteCompiledSlotHamEncWord p_sel hqM weights l b g w_qeq
    let H_flat : HermitianMat (QubitVec (4 * k + d)) ℂ :=
      ⟨reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat, by
        show (reindexMat (splitAddEquiv (4 * k) d).symm _ )ᴴ = _
        ext u v
        simp only [Matrix.conjTranspose_apply, reindexMat]
        have hH := congrFun₂ (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).H.eq
          ((splitAddEquiv (4 * k) d).symm u) ((splitAddEquiv (4 * k) d).symm v)
        exact hH⟩
    w_ham.length ≤
      w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12)) ∧
    ∃ U_A : Matrix (QubitVec (slotHamTotal a_qeq q_M k d)) (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ,
      U_A ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ ∧
      zeroBlock (fun p q : QubitVec (slotHamAncWidth a_qeq q_M) × QubitVec (4 * k + d) =>
        U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) p)
            (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) q)) = H_flat.mat ∧
      ‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
  exact evalSelectorAux p_sel hp_sel hqM weights l J hJ hl _ _ rfl rfl b g hα w_qeq QEQ hQEQ_zb

end WUP.GeneralTomography
end

