import WUP.GeneralTomography.StructuralSpaceFiniteSlotWord
import WUP.GeneralTomography.StructuralSpaceFiniteSelector
import WUP.GeneralTomography.StructuralSpaceDynamic

/-! Finite-weight slot simulation and sequential reset with rounded coefficients. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4000

private lemma ite_pos_sl {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg_sl {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

theorem eval_finiteCompiledSlotCleanSim {M a_qeq q_M k d : ℕ}
    (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hp_sel : 1 ≤ p_sel) (hp_ctrl : 1 ≤ p_ctrl) (hp_g : 1 ≤ p_g) (hr_sim : 1 ≤ r_sim)
    (hqM : M ≤ 2 ^ q_M)
    (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) (hl : 0 < l) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (hα_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|))
    (hα_step : ((1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|)) / (r_sim : ℝ) ≤ 1 / 2)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d))))
    (QEQ : Fin M → HermitianMat (QubitVec d) ℂ)
    (hQEQ_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0) :
    let w := fun i => (weights i:ℝ)/J
    let lam := (l:ℝ)/J
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_ham := w_qeq.length + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let w_sim := finiteCompiledSlotCleanSimWord p_sel p_ctrl p_g r_sim m_sim hqM weights l J b g w_qeq
    let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
    let V_sim := reindexMat e_sim (evalCliffordTWord w_sim)
    w_sim.length ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (finiteGateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) ∧
    V_sim ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ ∧
    ∃ φ : ℝ,
      ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
        (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × QubitVec d) × ref)), ‖χ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ ≤
          3 * (r_sim : ℝ) *
            ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
                2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
              2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ))) := by
  intro w lam a_ham q_work G_ham w_sim e_sim V_sim
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
  let w_ham := finiteCompiledSlotHamEncWord p_sel hqM weights l b g w_qeq
  let w_ctrl := compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  let w_raw := adjointCliffordTWord (finiteSim p_g (∑ i, ((weights i).natAbs + l)) (2*J) r_sim w_ctrl)
  have hham := eval_finiteCompiledSlotHamEnc p_sel hp_sel hqM weights l J hJ hl b g hα_pos w_qeq QEQ hQEQ_zb
  obtain ⟨hlen_ham, U_A, hUA_u, hUA_zb, hUA_err⟩ := hham
  have hctrl := evalCliffordTWord_compiledCtrlCliffordTWord unconditionalFiniteSynthSpec p_ctrl hp_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  obtain ⟨hlen_ctrl, φ_c, hφ_c⟩ := hctrl
  have hG_ctrl : w_ctrl.length ≤ G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl :=
    hlen_ctrl.trans (Nat.mul_le_mul_right _ hlen_ham)
  let δ_u : ℝ := (G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
    2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))
  have hδ_u_nn : 0 ≤ δ_u := by positivity
  have herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A‖ ≤ δ_u := by
    refine ⟨φ_c, ?_⟩
    have hsplit : Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A =
        (Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
          ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
            (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham)) +
        (ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham) -
         ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A) := by abel
    rw [hsplit]
    have h1 : ‖Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham)‖ ≤
        (G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) :=
      hφ_c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_ham) (by positivity))
    have h2 : ‖ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham) -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A‖ ≤
        2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) :=
      (ctrlEmbeddedMat_sub_l2_opNorm_le _ _ _ _).trans hUA_err
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let H_flat : HermitianMat (QubitVec (4 * k + d)) ℂ :=
    ⟨reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat, by
      show (reindexMat (splitAddEquiv (4 * k) d).symm _ )ᴴ = _
      ext u v
      simp only [Matrix.conjTranspose_apply, reindexMat]
      exact congrFun₂ (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).H.eq _ _⟩
  have hx_abs : |α_slot / (r_sim : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_pos (div_pos hα_pos (Nat.cast_pos.mpr (by omega)))]
    exact hα_step
  let num := ∑ i, ((weights i).natAbs + l)
  have heq : α_slot = (num:ℝ) / ((2*J:ℕ):ℝ) := slotAlpha_eq_num weights l J hJ
  have hn : 0 < num := by
    have hp : 0 < α_slot := hα_pos
    by_contra! hh
    rw [heq, Nat.eq_zero_of_le_zero hh] at hp
    simp at hp
  have hxneg : |(-(num:ℝ) / ((2*J:ℕ):ℝ)) / (r_sim:ℝ)| ≤ 1/2 := by
    rw [neg_div, neg_div, abs_neg, ← heq]
    exact hx_abs
  have hcs := eval_finiteSimAdj (m := m_sim) (a := a_ham) (d := 4 * k + d)
    p_g hp_g num (2*J) hn (by positivity) r_sim hr_sim hxneg w_ctrl U_A hUA_u H_flat hUA_zb
    (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl) hG_ctrl δ_u hδ_u_nn herr_u
  have hV_u : V_sim ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  obtain ⟨φ, hφ⟩ := hcs.2.2
  refine ⟨by dsimp only [w_sim, finiteCompiledSlotCleanSimWord]; rw [embedCliffordTWord_length]; exact hcs.1, hV_u, φ, ?_⟩
  intro ref _ _ χ hχ
  -- Transport `χ` along `eD := splitAddEquiv (4 * k) d` to match `hφ`!
  let eD : QubitVec (4 * k) × QubitVec d ≃ QubitVec (4 * k + d) := splitAddEquiv (4 * k) d
  let ψ : EuclideanSpace ℂ (QubitVec (4 * k + d) × ref) :=
    WithLp.toLp 2 (fun p => χ.ofLp (eD.symm p.1, p.2))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = ‖χ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp eD]
      refine Finset.sum_congr rfl fun sd _ => Finset.sum_congr rfl fun r _ => ?_
      simp [ψ]
    rw [hχ] at hsq
    nlinarith only [hsq, norm_nonneg ψ]
  -- Exact unitary transport: `unitaryEvol H_flat α_slot = reindexMat eD.symm (unitaryEvol (hashedSlotShiftedHam ...) 1)`
  have hev_re : unitaryEvol H_flat α_slot =
      reindexMat eD.symm (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1) := by
    have h1 : unitaryEvol (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) α_slot =
        unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1 := by
      rw [unitaryEvol_smul_eq, inv_mul_cancel₀ hα_pos.ne']
    rw [← h1]
    unfold unitaryEvol
    -- `H_flat.mat = permMat eD * H_s.mat * (permMat eD)ᴴ`!
    let P_e : Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k) × QubitVec d) ℂ :=
      Matrix.of fun u p => if eD.symm u = p then 1 else 0
    have hPe_inv : P_e * P_eᴴ = 1 := by
      ext u₁ u₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eD.symm u₁)]
      · by_cases h : u₁ = u₂
        · subst h; simp
        · have hne : eD.symm u₂ ≠ eD.symm u₁ := fun heq => h (eD.symm.injective heq.symm)
          simp [h, hne]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    have hPe_inv' : P_eᴴ * P_e = 1 := by
      ext p₁ p₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eD p₁)]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, star_one, one_mul]
      · intro u _ hu
        have hne : eD.symm u ≠ p₁ := fun heq => hu (eD.symm.injective (heq.trans (eD.symm_apply_apply p₁).symm))
        simp [hne]
      · simp
    have hH_conj : ∀ (M : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ),
        reindexMat eD.symm M = P_e * M * P_eᴴ := fun M => by
      ext u₁ u₂
      simp only [reindexMat, Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply]
      rw [Finset.sum_eq_single (eD.symm u₂)]
      · rw [Finset.sum_eq_single (eD.symm u₁)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · simp
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    have hpow_conj : ∀ (M : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ) (j : ℕ),
        (reindexMat eD.symm M) ^ j = reindexMat eD.symm (M ^ j) := fun M j => by
      induction j with
      | zero =>
          ext u₁ u₂; simp only [pow_zero, reindexMat, Matrix.one_apply]
          by_cases h : u₁ = u₂
          · subst h; simp
          · simp [h, eD.symm.injective.ne h]
      | succ j ih =>
          rw [pow_succ, pow_succ, ih, hH_conj, hH_conj, hH_conj]
          calc P_e * M ^ j * P_eᴴ * (P_e * M * P_eᴴ)
              = P_e * M ^ j * (P_eᴴ * P_e) * M * P_eᴴ := by simp only [Matrix.mul_assoc]
            _ = P_e * (M ^ j * M) * P_eᴴ := by rw [hPe_inv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hmat_eq : ((-Complex.I * (α_slot : ℂ)) • H_flat.mat) =
        reindexMat eD.symm ((-Complex.I * (α_slot : ℂ)) • (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat) := by
      ext u₁ u₂; rfl
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k + d))
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k + d))
    let _ : NormedAlgebra ℚ (Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k + d)) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec d)
    let _ : NormedAlgebra ℚ (Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let M0 : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ :=
      (-Complex.I * (α_slot : ℂ)) • (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat
    rw [hmat_eq, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    let L : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ →ₗ[ℂ]
        Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k + d)) ℂ :=
      { toFun := reindexMat eD.symm
        map_add' := fun A B => by ext u v; rfl
        map_smul' := fun c A => by ext u v; rfl }
    have hpow_le : ∀ j : ℕ, ‖M0 ^ j‖ ≤ ‖M0‖ ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [pow_succ, pow_succ]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hsumm : Summable (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • M0 ^ j) :=
      Summable.of_norm_bounded (g := fun j => ‖M0‖ ^ j / (j.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖M0‖) fun j => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hpow_le j) (by positivity)
    have hcont : Continuous L := L.continuous_of_finiteDimensional
    have hmap : HasSum (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • (reindexMat eD.symm M0) ^ j)
        (reindexMat eD.symm (∑' j : ℕ, ((j.factorial : ℂ)⁻¹) • M0 ^ j)) := by
      have hm := hsumm.hasSum.map L.toAddMonoidHom hcont
      refine hm.congr_fun fun j => ?_
      change ((j.factorial : ℂ)⁻¹) • (reindexMat eD.symm M0) ^ j = L (((j.factorial : ℂ)⁻¹) • M0 ^ j)
      rw [hpow_conj]; ext u v; rfl
    exact hmap.tsum_eq
  -- Match `V_sim` with `reindexMat (h7FullVecEquiv ...) (evalCliffordTWord w_raw)`!
  have hV_match : ∀ (w₁ w₂ : QubitVec q_work) (p₁ p₂ : QubitVec (4 * k) × QubitVec d),
      V_sim (w₁, p₁) (w₂, p₂) =
        reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d)) (evalCliffordTWord w_raw)
          (w₁, eD p₁) (w₂, eD p₂) := fun w₁ w₂ p₁ p₂ => by
    dsimp only [V_sim, e_sim, w_sim, finiteCompiledSlotCleanSimWord, reindexMat]
    rw [evalCliffordTWord_relabelEquiv]
    simp only [reindexMat, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    change evalCliffordTWord w_raw
        (wireRelabelEquiv (h7CanonWireEquiv m_sim a_ham (4 * k + d))
          (splitAddEquiv (h7AncCount m_sim a_ham) (4 * k + d) (w₁, eD p₁)))
        (wireRelabelEquiv (h7CanonWireEquiv m_sim a_ham (4 * k + d))
          (splitAddEquiv (h7AncCount m_sim a_ham) (4 * k + d) (w₂, eD p₂))) =
      evalCliffordTWord w_raw
        (h7FullVecEquiv m_sim a_ham (4 * k + d) (w₁, eD p₁))
        (h7FullVecEquiv m_sim a_ham (4 * k + d) (w₂, eD p₂))
    rw [wireRelabelEquiv_h7Canon, wireRelabelEquiv_h7Canon]
  -- Exact norm equality between our goal vector and `hφ ref ψ hψ_norm`!
  have hnorm_eq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d))
            (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_raw))) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol H_flat α_slot)) ψ)‖ := by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d))
              (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_raw))) (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol H_flat α_slot)) ψ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
      refine Finset.sum_congr rfl fun ⟨p, r⟩ _ => ?_
      simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
      congr 2
      simp only [PiLp.sub_apply]
      congr 1
      · simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftWorkRef, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
        refine Finset.sum_congr rfl fun ⟨p', r'⟩ _ => ?_
        simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
        have hemb : (embedClean (w := QubitVec q_work) ψ).ofLp (w', (eD p', r')) =
            (embedClean (w := QubitVec q_work) χ).ofLp (w', (p', r')) := by
          simp [embedClean, ψ]
        rw [hemb]
        by_cases hrr : r = r'
        · rw [ite_pos_sl hrr, ite_pos_sl hrr]
          congr 1
          simp only [Matrix.smul_apply, reindexMat, smul_eq_mul]
          rw [hV_match]; rfl
        · rw [ite_neg_sl hrr, ite_neg_sl hrr]
      · simp only [embedClean]
        by_cases hw0 : w₀ = 0
        · rw [ite_pos_sl hw0, ite_pos_sl hw0]
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef, Matrix.of_apply]
          rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
          refine Finset.sum_congr rfl fun ⟨p', r'⟩ _ => ?_
          simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, ψ, Equiv.symm_apply_apply,
            hev_re, reindexMat]
        · rw [ite_neg_sl hw0, ite_neg_sl hw0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_eq]
  rw [heq]
  exact hφ ref ψ hψ_norm

theorem eval_finiteCompiledSlotSeqReset {M j_t a_C a_E q_M k L d : ℕ}
    (p_sel p_ctrl p_g r_sim m_sim p_coin : ℕ)
    (hp_sel : 1 ≤ p_sel) (hp_ctrl : 1 ≤ p_ctrl) (hp_g : 1 ≤ p_g) (hr_sim : 1 ≤ r_sim)
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C) (hk : 1 ≤ k)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d))))
    (C_id : HermitianMat (QubitVec d) ℂ) (hC0 : 0 ≤ C_id) (hC1 : C_id ≤ 1)
    (E : Fin M → HermitianMat (QubitVec d) ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hUC_herm : (zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C))).IsHermitian)
    {δ_C : ℝ}
    (hUC_err : ‖zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)) - C_id.mat‖ ≤ δ_C)
    (hUE_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + d)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0)
    (F : HermitianMat (QubitVec d) ℂ) (R : Fin M → HermitianMat (QubitVec d) ℂ)
    (weights : Fin M → ℤ) (l J : ℕ) (hJ : 0 < J) (hl : 0 < l)
    (w : Fin M → ℝ) (lam c_glob : ℝ) {δ : ℝ}
    (hw : ∀ i, |(weights i:ℝ)/J - w i| ≤ δ) (hlam : |(l:ℝ)/J - lam| ≤ δ)
    (hα_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|))
    (hα_step : ((1 / 2 : ℝ) * ∑ i : Fin M, (|(weights i:ℝ)/J| + |(l:ℝ)/J|)) / (r_sim : ℝ) ≤ 1 / 2)
    (hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      let Q_id := hermPow C_id j_t
      let QEQ_id : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
        ⟨Q_id.mat * (E i).mat * Q_id.mat, by
          show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq, Matrix.mul_assoc]⟩
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_id + c_glob • 1)
    (ω : MState (QubitVec d)) :
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let w_qeq : List (CliffordTGate (a_qeq + (q_M + d))) :=
      embedCliffordTWord (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm.toEmbedding
        (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * w_C.length + w_E.length +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let w_slot := fun b g => finiteCompiledSlotCleanSimWord p_sel p_ctrl p_g r_sim m_sim hqM weights l J b g w_qeq
    let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
    let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
    have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
      fun b g => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    (∀ b g, (slotWrapCliffordTWord (w_slot b g)).length ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (finiteGateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k) ∧
    tvDist (seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * (ξ_sim + (M:ℝ)*δ + ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  intro a_qeq w_qeq a_ham q_work G_qeq G_ham w_slot e_sim V_slot hV_slot ξ_sim
  let U_C := reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)
  have hUC_u : U_C ∈ Matrix.unitaryGroup (QubitVec a_C × QubitVec d) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hpowH_all : ∀ t : ℕ, ((zeroBlock U_C) ^ t)ᴴ = (zeroBlock U_C) ^ t := fun t => by
    induction t with
    | zero => simp
    | succ m ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, hUC_herm.eq, ← pow_succ, ← pow_succ']
  have hpowH : ((zeroBlock U_C) ^ j_t)ᴴ = (zeroBlock U_C) ^ j_t := hpowH_all j_t
  let QEQ_ap : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
    ⟨(zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t, by
      show ((zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hpowH, (E i).H.eq, Matrix.mul_assoc]⟩
  let Q_id := hermPow C_id j_t
  let QEQ_id : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
    ⟨Q_id.mat * (E i).mat * Q_id.mat, by
      show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq, Matrix.mul_assoc]⟩
  have hqeq := evalCliffordTWord_compiledFilteredQEQ (j_t := j_t) hqM haEC w_C w_E E hUE_zb
  have hqeq_len : w_qeq.length ≤ G_qeq := by
    dsimp only [w_qeq]; rw [embedCliffordTWord_length]; exact hqeq.1
  have hqeq_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ_ap i).mat) 0 := by
    dsimp only [w_qeq]
    rw [evalCliffordTWord_relabelEquiv]
    have hre : reindexMat (splitAddEquiv a_qeq (q_M + d))
        (reindexMat (wireRelabelEquiv (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm).symm
          (evalCliffordTWord (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E))) =
        reindexMat (fixProdSplitEquiv (2 * j_t + 1) a_C (q_M + d))
          (evalCliffordTWord (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)) := by
      ext p q; rfl
    rw [hre]; exact hqeq.2.2
  have hsim_all := fun (b : Fin M → Fin (4 * k)) (g : QubitVec M) =>
    eval_finiteCompiledSlotCleanSim p_sel p_ctrl p_g r_sim m_sim
      hp_sel hp_ctrl hp_g hr_sim hqM weights l J hJ hl b g hα_pos hα_step w_qeq QEQ_ap hqeq_zb
  refine ⟨fun b g => ?_, ?_⟩
  · have h1 := slotWrapCliffordTWord_length_le (w_slot b g)
    have h2 := (hsim_all b g).1
    have hG_le : w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12)) ≤ G_ham := by
      dsimp only [G_ham]; omega
    have hmono : r_sim * (3 * (m_sim * ((w_qeq.length + M * (324 * (q_M + 1) + 47) +
          2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12))) *
            ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (finiteGateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (finiteGateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) := by
      gcongr
    exact h1.trans (Nat.add_le_add_right (h2.trans hmono) (16 * k))
  -- Pick the per-(b, g) global phase `φ b g` and eliminate it via `seqResetMultiSlotDist_smul_phase`!
  let φ : (Fin M → Fin (4 * k)) → QubitVec M → ℝ := fun b g => (hsim_all b g).2.2.choose
  have hφ : ∀ b g, ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × QubitVec d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam (fun i => (weights i:ℝ)/J) ((l:ℝ)/J) b g QEQ_ap) 1)) χ)‖ ≤ ξ_sim := by
    intro b g ref _ _ χ hχ
    have hbd := (hsim_all b g).2.2.choose_spec χ hχ
    have hG_leR : ((w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (finiteGateCount 2 p_sel + 108 * (q_M + 1) + 12)) : ℕ) : ℝ) ≤ (G_ham : ℝ) := by
      exact_mod_cast (show _ ≤ G_ham by dsimp only [G_ham]; omega)
    refine hbd.trans ?_
    dsimp only [ξ_sim]
    gcongr
  rw [seqResetMultiSlotDist_smul_phase hk p_coin V_slot hV_slot φ ω]
  -- Filtered effect perturbation bound on BOTH sides: `‖QEQ_ap i - QEQ_id i‖ ≤ 2 * j_t * δ_C`
  have hQEQ_err : ∀ i : Fin M, ‖(QEQ_ap i).mat - (QEQ_id i).mat‖ ≤ 2 * (j_t : ℝ) * δ_C := by
    intro i
    have hAc1 : ‖zeroBlock U_C‖ ≤ 1 := zeroBlock_norm_le_one hUC_u
    have hCnorm : ‖C_id.mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds C_id hC0 hC1
    have hEnorm : ‖(E i).mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds (E i) (hE0 i) (hE1 i)
    have hδC_nn : 0 ≤ δ_C := le_trans (norm_nonneg _) hUC_err
    have hpow_le_one : ∀ (Y : Matrix (QubitVec d) (QubitVec d) ℂ), ‖Y‖ ≤ 1 → ∀ t : ℕ, ‖Y ^ t‖ ≤ 1 := by
      intro Y hY t
      induction t with
      | zero =>
          rw [pow_zero, show (1 : Matrix (QubitVec d) (QubitVec d) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
            Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
          simp
      | succ m ih =>
          rw [pow_succ']
          exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Y, norm_nonneg (Y ^ m), ih])
    have hAct1 : ‖(zeroBlock U_C) ^ j_t‖ ≤ 1 := hpow_le_one _ hAc1 j_t
    have hCt1 : ‖C_id.mat ^ j_t‖ ≤ 1 := hpow_le_one _ hCnorm j_t
    have hpow_err : ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ ≤ (j_t : ℝ) * δ_C :=
      mat_pow_sub_norm_le (zeroBlock U_C) C_id.mat hAc1 hCnorm hUC_err j_t
    have hQid_mat : Q_id.mat = C_id.mat ^ j_t := rfl
    change ‖(zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t - Q_id.mat * (E i).mat * Q_id.mat‖ ≤ _
    rw [hQid_mat]
    have hsplit : (zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t - C_id.mat ^ j_t * (E i).mat * C_id.mat ^ j_t =
        ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t +
        C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) := by
      noncomm_ring
    rw [hsplit]
    have ht1 : ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t‖ ≤ (j_t : ℝ) * δ_C := by
      calc ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t‖
          ≤ ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat‖ * ‖(zeroBlock U_C) ^ j_t‖ := norm_mul_le _ _
        _ ≤ (‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ * ‖(E i).mat‖) * ‖(zeroBlock U_C) ^ j_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((j_t : ℝ) * δ_C) * 1) * 1 :=
            mul_le_mul (mul_le_mul hpow_err hEnorm (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδC_nn))
              hAct1 (norm_nonneg _) (by positivity)
        _ = (j_t : ℝ) * δ_C := by ring
    have ht2 : ‖C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t)‖ ≤ (j_t : ℝ) * δ_C := by
      calc ‖C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t)‖
          ≤ ‖C_id.mat ^ j_t * (E i).mat‖ * ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ := norm_mul_le _ _
        _ ≤ (‖C_id.mat ^ j_t‖ * ‖(E i).mat‖) * ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((j_t : ℝ) * δ_C) :=
            mul_le_mul (mul_le_mul hCt1 hEnorm (norm_nonneg _) zero_le_one)
              hpow_err (norm_nonneg _) (by positivity)
        _ = (j_t : ℝ) * δ_C := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_eq : (∑ i : Fin M, (|w i| + |lam|) / 2) = (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hV_ph : ∀ b g, Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g ∈
      Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ := fun b g => by
    have hu := (Matrix.mem_unitaryGroup_iff').mp (hV_slot b g)
    rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm]
    have hph : star (Complex.exp (Complex.I * (φ b g : ℂ))) * Complex.exp (Complex.I * (φ b g : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hph, one_smul, hu]
  have hAQ : ∀ i, ‖(QEQ_ap i).mat‖ ≤ 1 := by
    intro i
    have hA : ‖(zeroBlock U_C) ^ j_t‖ ≤ 1 :=
      (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (zeroBlock_norm_le_one hUC_u))
    have hE : ‖(E i).mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds (E i) (hE0 i) (hE1 i)
    change ‖(zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t‖ ≤ 1
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul ?_ hA (norm_nonneg _) zero_le_one).trans (by norm_num)
    exact (norm_mul_le _ _).trans ((mul_le_mul hA hE (norm_nonneg _) zero_le_one).trans (by norm_num))
  have htv := FeedbackWords.seqReset_with_rounded_coeffs (L := L) F R
    (fun i => (weights i:ℝ)/J) w hw ((l:ℝ)/J) lam c_glob hlam hk p_coin
    QEQ_id QEQ_ap hH_ideal hAQ hQEQ_err
    (fun b g => Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g) hV_ph
    (fun b g {ref} _ _ χ hχ => hφ b g χ hχ) ω
  rw [hsum_eq] at htv
  exact htv

end WUP.GeneralTomography


