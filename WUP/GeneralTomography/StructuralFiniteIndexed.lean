import WUP.GeneralTomography.StructuralFiniteSim

/-! Direct H.1 error and coupling proof for the finite weighted sampler. The
address and clean-workspace calculations follow CompiledPeelingRealized.
The words entering each of the three error bounds are the finite circuits. -/

noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Address-specialized sampler word for observable `i : Fin M`: wraps the ONE shared word
    `finiteIndexedSampler` in `≤ 12 * q_M` exact Pauli-X gates selecting address `i`! -/
def finiteAddressWrapper {M J q_b m_tay q_D a n S : ℕ}
     (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) (i : Fin M) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  let w_addr := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
  w_addr ++ finiteIndexedSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    p_g q_M hqM m_win c_win r_g C ++ w_addr

private lemma ite_pos3 {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg3 {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases3 (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma h1IdxSplitEquiv_outside_jReg (q_M J q_b m_tay q_D a n : ℕ)
    (av av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))
    (j j' : Fin (2 ^ q_D)) (xs xs' : Fin (J * 2 ^ q_b) → QubitVec n) :
    (∀ u : Fin (h1IdxTotal q_M J q_b m_tay q_D a n), u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) →
      h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av, j), xs) u =
        h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av', j'), xs') u) ↔ av = av' ∧ xs = xs' := by
  constructor
  · intro ho; constructor
    · funext r
      by_cases hr : r.val < h1IdxAnc q_M m_tay q_b q_D a
      · have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inl ⟨r.val, hr⟩) ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) :=
          fun ⟨k, hk⟩ => Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective hk)
        have h1 := ho _ hnot
        simpa [h1IdxSplitEquiv, h7FullVecEquiv, splitAddEquiv, hr] using h1
      · have hlt : r.val - h1IdxAnc q_M m_tay q_b q_D a < q_M := by have := r.isLt; omega
        have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩)) ∉
            Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
          have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
          exact offsetEmb_disj _ _ (Or.inr (by omega)) k ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩ h1
        have h1 := ho _ hnot
        simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
          Equiv.symm_apply_apply, splitAddEquiv, Equiv.coe_fn_symm_mk, offsetEmb_apply,
          zero_add, hlt, ↓reduceDIte] at h1
        have hr_eq : (⟨h1IdxAnc q_M m_tay q_b q_D a + (r.val - h1IdxAnc q_M m_tay q_b q_D a), by omega⟩ :
            Fin (h1IdxAnc q_M m_tay q_b q_D a + q_M)) = r := by
          apply Fin.ext; dsimp only; omega
        rw [hr_eq] at h1; exact h1
    · funext c q
      have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (.inr (idxDataCopyEmb q_M J q_b q_D n c q)) ∉
          Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
        have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
        exact offsetEmb_disj _ _ (Or.inl (by omega)) k q h1
      have h1 := ho _ hnot
      simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
        Equiv.symm_apply_apply, splitAddEquiv] at h1
      have hge : ¬ (idxDataCopyEmb q_M J q_b q_D n c q).val < q_M := by rw [offsetEmb_apply]; omega
      simp only [hge, ↓reduceDIte] at h1
      have hfin : (⟨(idxDataCopyEmb q_M J q_b q_D n c q).val - q_M, by
          have := (idxDataCopyEmb q_M J q_b q_D n c q).isLt; unfold idxDataWidth at this; omega⟩ :
          Fin (ccDataWidth J q_b q_D n)) = ccDataCopyEmb J q_b q_D n c q := by
        apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
      rw [hfin, ccDataEquiv_copy, ccDataEquiv_copy] at h1; exact h1
  · rintro ⟨rfl, rfl⟩ u hu
    simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
    cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
    | inl r => rfl
    | inr d =>
        simp only [splitAddEquiv, Equiv.coe_fn_mk]
        by_cases hd : d.val < q_M
        · simp [hd]
        · simp only [hd, ↓reduceDIte]
          have hnotj : ¬ (d.val - q_M < q_D) := fun hlt => by
            apply hu
            refine ⟨⟨d.val - q_M, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by
              rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv _ _ _ (.inr (idxDataJEmb q_M J q_b q_D n ⟨d.val - q_M, hlt⟩)) =
              h7FullWireEquiv _ _ _ (.inr d)
            congr 2; apply Fin.ext; dsimp only [idxDataJEmb]; rw [offsetEmb_apply]; dsimp only; omega
          simp [ccDataEquiv, hnotj]

private lemma list_finRange_reverse_flatMap_eval' {N : ℕ} :
    ∀ (t : ℕ) (w : Fin t → List (CliffordTGate N)) (φ : Fin t → ℝ),
      Complex.exp (Complex.I * ((∑ i : Fin t, φ i : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap w) =
        matFinProd t (fun i => Complex.exp (Complex.I * (φ i : ℂ)) • evalCliffordTWord (w i))
  | 0, _, _ => by simp [matFinProd, evalCliffordTWord]
  | t + 1, w, φ => by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, evalCliffordTWord_append, ← List.map_reverse, List.flatMap_map,
        Fin.sum_univ_castSucc, add_comm, Complex.ofReal_add, mul_add, Complex.exp_add,
        ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      change (Complex.exp (Complex.I * (φ (Fin.last t) : ℂ)) • evalCliffordTWord (w (Fin.last t))) *
        (Complex.exp (Complex.I * ((∑ i : Fin t, φ i.castSucc : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap (fun i => w i.castSucc))) = _
      rw [list_finRange_reverse_flatMap_eval' t (fun i => w i.castSucc) (fun i => φ i.castSucc)]
      rfl

private lemma clm_mulVec_norm_le'' {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖A‖ * ‖v‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v

private lemma three_stage_unitary_vec_err'' {α : Type} [Fintype α] [DecidableEq α]
    (U3 U2 U1 : Matrix α α ℂ)
    (hU3 : U3 ∈ Matrix.unitaryGroup α ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup α ℂ)
    (v0 v1 v2 v3 : EuclideanSpace ℂ α) (ε1 ε2 ε3 : ℝ)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1‖ ≤ ε1)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2‖ ≤ ε2)
    (h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3‖ ≤ ε3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3‖ ≤ ε1 + ε2 + ε3 := by
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0)) := by
    ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hdecomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3) := by
    have hU32_mul : ∀ w : EuclideanSpace ℂ α,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 w) := fun w => by
      ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [hmul, map_sub, map_sub, hU32_mul, hU32_mul]
    abel
  rw [hdecomp]
  have hU32 := Submonoid.mul_mem _ hU3 hU2
  have ht1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1)‖ ≤ ε1 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU32) (norm_nonneg _)).trans (by linarith)
  have ht2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2)‖ ≤ ε2 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU3) (norm_nonneg _)).trans (by linarith)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) h3)

/-- Helper for Stage 3 of `lem_finite_indexed_projective_phase`: ideal inverse QFT on the
    address-indexed group-evolved state equals the ideal Fejér-window phase-estimation output `v3`. -/
private lemma lem_finite_indexed_stage3_eq {M J q_b m_tay q_D a n : ℕ}
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (i : Fin M)
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) :
    let K : ℕ := J * 2 ^ q_b
    let a_i : QubitVec q_M := natToQubitVec q_M i.val
    let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
      splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
    let eD := ccDataEquiv J q_b q_D n
    let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
    let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      WithLp.toLp 2 (fun dv =>
        let pa := eA.symm dv
        let pd := eD.symm pa.2
        if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
        else 0)
    let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
        if sp.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
        else 0)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = av_i then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 := by
  intro K a_i av_i eS eA eD U_groups ψ_data v2 V_id_i v3 U_qft
  have hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
  ext ⟨⟨av, y⟩, xs⟩
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, reindexMat, Fintype.sum_prod_type]
  dsimp only [v2, v3]
  have hUqft_e : ∀ (av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M)) (j' : Fin (2 ^ q_D))
      (xs' : Fin K → QubitVec n),
      U_qft (eS ((av, y), xs)) (eS ((av', j'), xs')) =
      if av = av' ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0 := fun av' j' xs' => by
    dsimp only [U_qft, liftSubsetMat]
    by_cases hc : av = av' ∧ xs = xs'
    · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mpr hc),
        ite_pos3 hc, hqft1]
      have hy : (fun r => eS ((av, y), xs) (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm y :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av y xs r
      have hj' : (fun r => eS ((av', j'), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm j' :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av' j' xs' r
      rw [hy, hj', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [ite_neg3 (mt (h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mp hc), ite_neg3 hc]
  simp_rw [hUqft_e]
  rw [Finset.sum_eq_single av]
  swap
  · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav']
  swap
  · simp
  set sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av
  have ha_nat : qubitVecToNat a_i = i.val := by
    dsimp only [a_i]; rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hqM)]
  have hpad : padObs O (qubitVecToNat a_i) = O i := by
    simp only [padObs, ha_nat, i.isLt, ↓reduceDIte]
  have hUg_eval : ∀ j' : Fin (2 ^ q_D),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs))) =
      if sp.2 = a_i then
        ∑ xs' : Fin K → QubitVec n,
          unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            ((fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs')
      else 0 := fun j' => by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a_i]
    swap
    · intro ax _ hax; rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp only [ψ_data, Equiv.symm_apply_apply, hax, ↓reduceIte, mul_zero]
    swap
    · simp
    rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
    have hUg_blk : ∀ (j'' : Fin (2 ^ q_D)) (xs' : Fin K → QubitVec n),
        U_groups (eA (sp.2, eD (j', xs))) (eA (a_i, eD (j'', xs'))) =
        if sp.2 = a_i then
          if j' = j'' then unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' else 0
        else 0 := fun j'' xs' => by
      dsimp only [U_groups]
      rw [matFinProd_unitaryEvol_idxCommonClock hJ_pos O]
      simp only [reindexMat, Matrix.of_apply, eA, Equiv.symm_apply_apply]
      by_cases ha : sp.2 = a_i
      · rw [ite_pos3 ha, ite_pos3 ha, ha, hpad, matFinProd_unitaryEvol_commonClockGroupHerm hJ_pos (O i)]
        simp only [reindexMat, Matrix.of_apply, eD, Equiv.symm_apply_apply]
        rfl
      · rw [ite_neg3 ha, ite_neg3 ha]
    simp_rw [hUg_blk]
    by_cases ha : sp.2 = a_i
    · rw [ite_pos3 ha, Finset.sum_eq_single j']
      · refine Finset.sum_congr rfl fun xs' _ => by simp [ha, ψ_data]
      · intro j'' _ hj''; refine Finset.sum_eq_zero fun _ _ => by simp [ha, Ne.symm hj'']
      · simp
    · rw [ite_neg3 ha]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
  by_cases hav : av = av_i
  · rw [ite_pos3 hav]
    have hsp : sp = (0, a_i) := by simp [sp, hav, av_i]
    have hsp1 : sp.1 = 0 := by rw [hsp]
    have hsp2 : sp.2 = a_i := by rw [hsp]
    have hlhs : (∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin K → QubitVec n,
        (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
          if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
        ∑ xs' : Fin K → QubitVec n,
          (∑ j' : Fin (2 ^ q_D), (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ)) * ψ.ofLp xs' := by
      have hs1 : ∀ j' : Fin (2 ^ q_D),
          (∑ xs' : Fin K → QubitVec n,
            (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
              if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
          ∑ xs' : Fin K → QubitVec n, (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs' := fun j' => by
        rw [Finset.sum_eq_single xs]
        · rw [ite_pos3 ⟨rfl, rfl⟩, ite_pos3 hsp1, hUg_eval j', ite_pos3 hsp2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xs' _ => by ring
        · intro xs' _ hxs'; simp [Ne.symm hxs']
        · simp
      refine (Finset.sum_congr rfl fun j' _ => hs1 j').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs' _ => (Finset.sum_mul _ _ _).symm
    rw [hlhs]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ()]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · refine Finset.sum_congr rfl fun xs' _ => ?_
        simp only [↓reduceIte]; congr 1
        dsimp only [V_id_i, idealPhaseUnitary]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · refine Finset.sum_congr rfl fun j'' _ => ?_
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single ()]
            · rw [Finset.sum_eq_single j'']
              · simp only [↓reduceIte]
                rw [Finset.sum_eq_single xs']
                · simp only [↓reduceIte]
                  set Z : ℝ := ∑ k ∈ Finset.range (2 ^ q_D), (fejerConvCoeff m_win c_win k) ^ 2
                  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm_win_pos hc_win_pos hD_win)
                  let eFin : Fin (2 ^ q_D) ≃ Fin ((2 ^ q_D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
                  let v : Fin ((2 ^ q_D - 1) + 1) → ℝ := fun k => fejerConvCoeff m_win c_win (eFin.symm k).val / Real.sqrt Z
                  have hv_norm : ∑ k : Fin ((2 ^ q_D - 1) + 1), (v k) ^ 2 = 1 := by
                    rw [Equiv.sum_comp eFin.symm (fun k : Fin (2 ^ q_D) => (fejerConvCoeff m_win c_win k.val / Real.sqrt Z) ^ 2)]
                    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
                    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (fejerConvCoeff m_win c_win k) ^ 2) (2 ^ q_D)]
                    exact div_self hZ_pos.ne'
                  have hcol := householderPrep_col0 v hv_norm (eFin j'')
                  have he0 : eFin 0 = 0 := Fin.ext rfl
                  change (qftMat (2 ^ q_D))ᴴ y j'' *
                    unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                    (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j'') : ℂ) =
                    (qftMat (2 ^ q_D))ᴴ y j'' *
                      (unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                        householderPrep v (eFin j'') (eFin 0))
                  rw [he0, hcol]
                  have hnat : qubitVecToNat ((qubitVecEquivFin q_D).symm j'') = j''.val :=
                    congrArg Fin.val ((qubitVecEquivFin q_D).apply_symm_apply j'')
                  simp only [v, Equiv.symm_apply_apply, fejerWindowAmpVec, hnat]; ring
                · intro z _ hz; simp [hz]
                · simp
              · intro j3 _ hj3; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj3]
              · simp
            · intro u _ hu; cases u; exact (hu rfl).elim
            · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro u _ hu; cases u; exact (hu rfl).elim
    · simp
  · rw [ite_neg3 hav]
    have hne_sp : sp.1 ≠ 0 ∨ sp.2 ≠ a_i := by
      by_contra hall; push Not at hall
      apply hav
      have h1 := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).apply_symm_apply av
      change splitAddEquiv _ _ sp = av at h1
      rw [← h1]; dsimp only [av_i]; congr 1; exact Prod.ext hall.1 hall.2
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
    rcases hne_sp with h1 | h2
    · rw [ite_neg3 h1, mul_zero]
    · by_cases hxs : xs = xs'
      · subst hxs; by_cases hsp1 : sp.1 = 0
        · rw [ite_pos3 hsp1, hUg_eval j', ite_neg3 h2, mul_zero]
        · rw [ite_neg3 hsp1, mul_zero]
      · simp [hxs]

/-- 3-stage state-vector error bound for `finiteAddressWrapper ... i` vs `idealPhaseUnitary (O i)`. -/
private lemma lem_finite_indexed_vec_err {M J q_b m_tay q_D a n S : ℕ}
     (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (i : Fin M) (φ_prep φ_groups φ_qft η_g : ℝ)
    (hfejer_norm : ∑ v : QubitVec q_D, (fejerWindowAmpVec m_win c_win q_D v) ^ 2 = 1)
    (hU_prep_entry : ∀ x₀ y : QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n),
      (∀ r, x₀ (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) →
      (∀ r, x₀ (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) →
      x₀ (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 →
      binaryTreePrepTarget unconditionalFiniteSynthSpec p_g
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
        (fejerWindowAmpVec m_win c_win q_D) y x₀ =
      if (∀ u, u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) → y u = x₀ u) then
        (fejerWindowAmpVec m_win c_win q_D (fun r => y (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) : ℂ) else 0)
    (hφ_prep : ‖Complex.exp (Complex.I * (φ_prep : ℂ)) •
        evalCliffordTWord (finitePrep p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerPrepWeight m_win c_win q_D)) -
        binaryTreePrepTarget unconditionalFiniteSynthSpec p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerWindowAmpVec m_win c_win q_D)‖ ≤ (2 : ℝ) ^ q_D * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
        evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (finiteInv p_g q_D)) -
        liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hgroups_vec :
      let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
        finiteSim (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
          p_g (2 ^ q_D) J r_g
          (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) unconditionalFiniteSynthSpec p_g q_M hqM
            (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
      let w_groups := (List.finRange J).reverse.flatMap w_sim
      let U_groups := matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      ∀ φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) •
            evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g)
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) (hψ : ‖ψ‖ = 1) :
    let K : ℕ := J * 2 ^ q_b
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let w_at_i := finiteAddressWrapper (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C i
    let V_real_i := reindexMat eS (evalCliffordTWord w_at_i)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let c_tot : ℂ := Complex.exp (Complex.I * ((φ_qft + φ_groups + φ_prep : ℝ) : ℂ))
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real_i)
        (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
            (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
      WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
          (Fin K → QubitVec n) =>
        if p.1.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  intro K eS w_at_i V_real_i V_id_i c_tot
  let a_i : QubitVec q_M := natToQubitVec q_M i.val
  let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
  let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
  let eD := ccDataEquiv J q_b q_D n
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    finiteSim (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
      p_g (2 ^ q_D) J r_g
      (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) unconditionalFiniteSynthSpec p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
      (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  let π_x := xorPatternEquiv (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i
  have hw_x : evalCliffordTWord (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i) = permMat π_x :=
    evalCliffordTWord_xorPattern (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective a_i
  have hπ_inv : ∀ x, π_x (π_x x) = x := fun x => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
        xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      rcases qbit_cases3 (x (h1IdxAddrEmb q_M J q_b m_tay q_D a n r)) with hx | hx <;>
        rcases qbit_cases3 (a_i r) with ha | ha <;> simp [hx, ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu, xorPatternEquiv_apply_out _ _ _ hu]
  let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
    splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
  have hπ_eS : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((0, j), xs)) = eS ((av_i, j), xs) := fun j xs => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      have h0 : eS ((0, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = 0 := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = 0
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        rfl
      have hai : eS ((av_i, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = a_i r := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = a_i r
        dsimp only [av_i]
        rw [Equiv.symm_apply_apply]
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by rw [offsetEmb_apply]; omega)
      rw [h0, hai]; rcases qbit_cases3 (a_i r) with ha | ha <;> simp [ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu]
      change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs)))) u =
        (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs)))) u
      dsimp only [av_i]
      rw [Equiv.symm_apply_apply]
      simp only [h7FullVecEquiv, Equiv.coe_fn_mk]
      cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
      | inl r => rfl
      | inr d =>
          simp only [splitAddEquiv, Equiv.coe_fn_mk]
          have hge : ¬ d.val < q_M := fun hlt => by
            apply hu; refine ⟨⟨d.val, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨d.val, hlt⟩)) = _
            congr 2; exact Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)
          simp only [hge, ↓reduceDIte]
  have hπ_eS_inv : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((av_i, j), xs)) = eS ((0, j), xs) := fun j xs => by
    rw [← hπ_eS j xs, hπ_inv]
  let P_x := reindexMat eS (permMat π_x)
  have hPx_u : P_x ∈ Matrix.unitaryGroup _ ℂ :=
    reindexMat_mem_unitary eS (by rw [← hw_x]; exact evalCliffordTWord_mem_unitary _)
  let M_prp := reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) •
    evalCliffordTWord (finitePrep p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerPrepWeight m_win c_win q_D)))
  let M_grp := reindexMat eS (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups)
  let M_qft := reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) •
    evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (finiteInv p_g q_D)))
  have hphase_u : ∀ (φ : ℝ) (w : List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n))),
      reindexMat eS (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w) ∈ Matrix.unitaryGroup _ ℂ := by
    intro φ w; refine reindexMat_mem_unitary eS ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w)
  have hMgrp_u : M_grp ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_groups w_groups
  have hMqft_u : M_qft ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_qft _
  have hV_fac : c_tot • V_real_i = P_x * (M_qft * M_grp * M_prp) * P_x := by
    dsimp only [V_real_i, w_at_i, finiteAddressWrapper, finiteIndexedSampler,
      P_x, M_qft, M_grp, M_prp, c_tot, w_groups, w_sim]
    rw [← reindexMat_smul, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_append, hw_x]
    simp only [← reindexMat_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  let v_in0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
  let v0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (av_i, 0) then ψ.ofLp p.2 else 0)
  let v1 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2
      else 0)
  let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
    WithLp.toLp 2 (fun dv =>
      let pa := eA.symm dv
      let pd := eD.symm pa.2
      if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
      else 0)
  let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
      if sp.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
      else 0)
  let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  let v_out0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  have hPx_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v_in0 = v0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v_in0, v0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS 0 xs]
          have hiff : eS ((av, j), xs) = eS ((av_i, 0), xs) ↔ (av, j) = (av_i, 0) :=
            ⟨fun h => congrArg Prod.fst (eS.injective h), fun h => by rw [h]⟩
          by_cases h : (av, j) = (av_i, 0)
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS 0 xs']
          have hne : eS ((av, j), xs) ≠ eS ((av_i, 0), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
    · simp
  have hPx_v3 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v3 = v_out0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v3, v_out0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single av_i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS_inv j xs]
          have hiff : eS ((av, j), xs) = eS ((0, j), xs) ↔ av = 0 :=
            ⟨fun h => congrArg (fun p => p.1.1) (eS.injective h), fun h => by rw [h]⟩
          by_cases h : av = 0
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS_inv j xs']
          have hne : eS ((av, j), xs) ≠ eS ((0, j), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun xs' _ => ?_
        rw [ite_pos3 rfl, hπ_eS_inv j' xs']
        have hne : eS ((av, j), xs) ≠ eS ((0, j'), xs') := fun h =>
          hj' (congrArg (fun p => p.1.2) (eS.injective h)).symm
        rw [ite_neg3 hne, zero_mul]
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hav']
    · simp
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v0]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · refine Finset.sum_congr rfl fun xs _ => by simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← Real.sqrt_sq (norm_nonneg v0), hsq, hψ, one_pow, Real.sqrt_one]
  have hψ_data_norm : ‖ψ_data‖ = 1 := by
    have hsq : ‖ψ_data‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eA, Fintype.sum_prod_type]
      have hstep : ∀ a' : QubitVec q_M,
          (∑ dv' : QubitVec (ccDataWidth J q_b q_D n), ‖ψ_data.ofLp (eA (a', dv'))‖ ^ 2) =
          if a' = a_i then 1 else 0 := by
        intro a'
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        by_cases ha : a' = a_i
        · rw [ite_pos3 ha]
          have hinner : ∀ j' : Fin (2 ^ q_D),
              (∑ xs' : Fin K → QubitVec n, ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2) =
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 := by
            intro j'
            have h1 : ∀ xs', ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2 =
                (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 * ‖ψ.ofLp xs'‖ ^ 2 := by
              intro xs'
              simp only [ψ_data, Equiv.symm_apply_apply, ha, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
            simp_rw [h1, ← Finset.mul_sum]
            have hψsq : ∑ xs' : Fin K → QubitVec n, ‖ψ.ofLp xs'‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
            rw [hψsq, mul_one]
          refine (Finset.sum_congr rfl fun j' _ => hinner j').trans ?_
          rw [Equiv.sum_comp (qubitVecEquivFin q_D).symm (fun v => (fejerWindowAmpVec m_win c_win q_D v) ^ 2)]
          exact hfejer_norm
        · rw [ite_neg3 ha]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
          dsimp only [ψ_data]
          simp only [Equiv.symm_apply_apply]
          rw [ite_neg3 ha, norm_zero, zero_pow two_ne_zero]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg ψ_data), hsq, Real.sqrt_one]
  have hv2_norm : ‖v2‖ ≤ 1 := by
    have hUg_u : U_groups ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [U_groups]
      have hind_u : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (idxDataWidth q_M J q_b q_D n))
          (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ),
          (∀ k, F k ∈ Matrix.unitaryGroup _ ℂ) → matFinProd t F ∈ Matrix.unitaryGroup _ ℂ := by
        intro t; induction t with
        | zero => intro _ _; exact one_mem _
        | succ k ih => intro F hF; exact mul_mem (hF (Fin.last k)) (ih _ fun j => hF j.castSucc)
      exact hind_u J _ (fun g => unitaryEvol_unitary _ _)
    have hsq : ‖v2‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
      · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => by simp [v2]
      · intro av7 _ hav7
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [v2, hav7]
      · simp
    have hUle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ≤ 1 :=
      (clm_mulVec_norm_le'' U_groups ψ_data).trans <|
        (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hUg_u) (norm_nonneg _)).trans
          (by rw [hψ_data_norm, mul_one])
    rw [← Real.sqrt_sq (norm_nonneg v2), hsq, Real.sqrt_sq (norm_nonneg _)]
    exact hUle
  have hstage1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - v1‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_prep := binaryTreePrepTarget unconditionalFiniteSynthSpec p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hUprep_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 = v1 := by
      ext ⟨⟨av, j⟩, xs⟩
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindexMat, v0, v1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · have hclean_in : ∀ xs',
              (∀ r, eS ((av_i, 0), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              (∀ r, eS ((av_i, 0), xs') (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              eS ((av_i, 0), xs') (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 := fun xs' => by
            refine ⟨fun r => ?_, fun r => ?_, ?_⟩
            · rw [h1IdxSplitEquiv_jReg]
              have h0 : ∀ w (r : Fin w), natToQubitVec w 0 r = 0 := by
                intro w; induction w with
                | zero => intro r; exact Fin.elim0 r
                | succ w ih => intro r; cases r using Fin.cases with
                  | zero => simp [natToQubitVec]
                  | succ r' => simpa [natToQubitVec] using ih r'
              exact h0 q_D r
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨r.val, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨q_D, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            have hc := hclean_in xs
            dsimp only [U_prep]
            rw [hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2]
            by_cases hav : av = av_i
            · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mpr ⟨hav, rfl⟩),
                ite_pos3 hav]
              congr 3; funext r; exact h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av j xs r
            · rw [ite_neg3 (fun h => hav ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mp h).1),
                ite_neg3 hav, zero_mul]
          · intro xs' _ hxs'
            have hc := hclean_in xs'
            dsimp only [U_prep]
            rw [ite_pos3 rfl, hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2,
              ite_neg3 (fun h => hxs' ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs').mp h).2.symm),
              zero_mul]
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← hUprep_v0, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0‖
        ≤ ‖M_prp - reindexMat eS U_prep‖ * ‖v0‖ := clm_mulVec_norm_le'' _ _
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep)‖ := by
            rw [hv0_norm, mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hφ_prep
  have hstage2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ ≤ (J : ℝ) * η_g := by
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)‖ := by
      set uL := Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2
      set uR := Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)
      suffices hsq : ‖uL‖ ^ 2 = ‖uR‖ ^ 2 by
        rw [← Real.sqrt_sq (norm_nonneg uL), hsq, Real.sqrt_sq (norm_nonneg uR)]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun av7 _ => ?_
      rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => ?_
      congr 2
      have heS_e7 : ∀ (x7 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)) (ax : QubitVec q_M)
          (jx : Fin (2 ^ q_D)) (xsx : Fin K → QubitVec n),
          eS ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax), jx), xsx) =
            e7 (x7, eA (ax, eD (jx, xsx))) := fun _ _ _ _ => by simp [eS, e7, eA, eD, h1IdxSplitEquiv]
      have hv2_eq : v2.ofLp ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          if av7 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (a', eD (j', xs'))) else 0 := by
        simp only [v2, Equiv.symm_apply_apply]
      have hmv_eq : (Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1).ofLp
            ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0))).ofLp (av7, eA (a', eD (j', xs'))) := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M_grp, reindexMat, v1, heS_e7,
          Fintype.sum_prod_type]
        rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)),
            Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
        · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ax _ => ?_
          rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun jx _ => Finset.sum_congr rfl fun xsx _ => ?_
          simp only [heS_e7, Equiv.symm_apply_apply, ↓reduceIte, ψ_data]
          have hiff : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, ax) = av_i ↔ ax = a_i :=
            ⟨fun h => congrArg Prod.snd ((splitAddEquiv _ _).injective h), fun h => by rw [h]⟩
          by_cases ha : ax = a_i
          · rw [ite_pos3 (hiff.mpr ha), ite_pos3 ha]
          · rw [ite_neg3 (mt hiff.mp ha), ite_neg3 ha]
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun _ _ => by simp [hx7]
        · simp
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun ax _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            have hne : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax) ≠ av_i := fun h =>
              hx7 (congrArg Prod.fst ((splitAddEquiv _ _).injective h))
            simp [hne]
        · simp
      simp only [uL, uR, PiLp.sub_apply, hmv_eq, hv2_eq]
    rw [hnorm_eq]; exact hgroups_vec ψ_data hψ_data_norm
  have hstage3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - v3‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    have hUqft_v2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 :=
      lem_finite_indexed_stage3_eq q_M hqM m_win c_win hJ_pos hm_win_pos hc_win_pos hD_win O i hqft1 ψ
    rw [← hUqft_v2, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2‖
        ≤ ‖M_qft - reindexMat eS U_qft‖ * ‖v2‖ := clm_mulVec_norm_le'' _ _
      _ ≤ ‖M_qft - reindexMat eS U_qft‖ * 1 := mul_le_mul_of_nonneg_left hv2_norm (norm_nonneg _)
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft)‖ := by
            rw [mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_qft
  have h3 := three_stage_unitary_vec_err'' M_qft M_grp M_prp hMqft_u hMgrp_u v0 v1 v2 v3 _ _ _
    hstage1 hstage2 hstage3
  rw [hV_fac]
  have hmul_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_x * (M_qft * M_grp * M_prp) * P_x) v_in0 - v_out0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) P_x
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft * M_grp * M_prp) v0 - v3) := by
    have hcomp : ∀ (A B : Matrix ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))
        ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ)
        (w : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B w) := fun A B w => by
      ext u; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [← hPx_v3, ← hPx_v0, map_sub, hcomp, hcomp]
  rw [hmul_eq]
  exact (clm_mulVec_norm_le'' _ _).trans <|
    (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPx_u) (norm_nonneg _)).trans
      (by rw [one_mul]; exact h3)

/-- **Compiled Address-Indexed Lemma H.1 (`lem_finite_indexed_projective_phase`):**
    Given ANY family of `M` finite local-gate circuit descriptions `C : Fin M → LocalGateCircuitDesc a n S`
    (arbitrary non-power-of-two `M ≥ 1`!), compiles **ONE SHARED** Clifford+T word
    `w_idx = finiteIndexedSampler ... C` of length **`Õ(K n + √K M S)`** on
    `O(a + log(M K X))` clean ancillas, and proves for **EVERY `i : Fin M`** and **EVERY `ρ`**:
    1. Wrapping `w_idx` in `≤ 12 * q_M` Pauli-X gates (`w_at i`) realizes `V_real i` with
       **GENUINE realized-vs-ideal TV distance `≤ 1 / (2 * X)`** against `idealPhaseUnitary (O i)`,
    2. Coupling `ν` to `probProdPi (fun _ => spectralLaw (O i) ρ)` with tail `≤ 1 / X`! -/
theorem lem_finite_indexed_projective_phase {M a n S : ℕ}
    (kExp xExp : ℕ) (hxExp : 1 ≤ xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := finiteIndexedSampler (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => finiteAddressWrapper (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      p_g q_M hqM m_win c_win r_g C i
    let V_real := fun i : Fin M =>
      reindexMat (h1IdxSplitEquiv q_M J q_b m_tay q_D a n) (evalCliffordTWord (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    w_idx.length ≤
      (q_D ^ 2 * unconditionalFiniteSynthSpec.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrl2LocalGateCount unconditionalFiniteSynthSpec p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M) ∧
    compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
        unconditionalFiniteSynthSpec p_g m_win c_win r_g C ≤
      M * S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * unconditionalFiniteSynthSpec.bitOps 2 p_g ∧
    h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 ∧
    ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν =
          (samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at V_real V_id
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hm_win_pos : 0 < m_win := Nat.pow_pos Nat.zero_lt_two
  have hc_win_pos : 0 < c_win := by dsimp only [c_win]; omega
  have hD_win : c_win * m_win ≤ D := Nat.le_pow_clog (by norm_num) _
  have hr_g1 : 1 ≤ r_g := le_max_left 1 _
  have hp_g1 : 1 ≤ p_g := le_max_left 1 _
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hr_posR : (0 : ℝ) < (r_g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by dsimp only [X]; positivity
  have hx_step : |(-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * ((D : ℝ) / (J : ℝ)) ≤ (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [abs_div, neg_div, abs_neg, abs_of_pos (by positivity : 0 < ((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)),
      abs_of_pos hr_posR, div_le_iff₀ hr_posR]
    dsimp only [D] at hceil; linarith
  -- Per-group common-clock encoding & H.7 clean simulation
  let G_cc : ℕ := M * (S * ctrl2LocalGateCount unconditionalFiniteSynthSpec p_g + 108 * q_M + 12) +
    34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29
  let δ_cc : ℝ := (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  let η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    finiteSim p_g (2 ^ q_D) J r_g
      (idxCommonClockGroupEncWord unconditionalFiniteSynthSpec p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := by
    intro g
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      unconditionalFiniteSynthSpec p_g hp_g1 q_M hqM
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb
    obtain ⟨φ_g, hφ_g⟩ := (eval_finiteSim p_g hp_g1
      (2 ^ q_D) J hD_pos hJ_pos r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).2.2
    refine ⟨φ_g, fun φ hφ => ?_⟩
    let φU : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit) :=
      WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    let vL : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
    have hnorm_eq : ‖vL‖ = ‖vR‖ := by
      have hsq : ‖vL‖ ^ 2 = ‖vR‖ ^ 2 := by
        simp only [vL, vR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, embedClean, Matrix.of_apply, φU]
        refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun dv _ => ?_
        congr 2
      nlinarith [norm_nonneg vL, norm_nonneg vR]
    change ‖vL‖ ≤ η_g
    rw [hnorm_eq]; exact hspec
  choose φ_g hφ_g using hsim_each
  let φ_groups : ℝ := ∑ g : Fin J, φ_g g
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups := matFinProd J (fun g =>
    unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  -- Gate length of `w_idx`
  have hw_idx_len : w_idx.length ≤
      (q_D ^ 2 * unconditionalFiniteSynthSpec.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * q_D + 12) := by
    exact finiteIndexedSampler_length_le (J:=J) (q_b:=q_b) (m_tay:=m_tay) (q_D:=q_D)
      p_g q_M hqM m_win c_win r_g C hp_g1 O hO_zb
  -- Length of `w_at i`
  have hw_at_len : ∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M := fun i => by
    simp only [w_at, finiteAddressWrapper, List.length_append]
    have hxl := xorPatternWord_length_le (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
    change (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length +
        w_idx.length +
        (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length ≤
      w_idx.length + 12 * q_M
    omega
  -- Classical synthesis steps bound
  have hsteps : compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
      unconditionalFiniteSynthSpec p_g m_win c_win r_g C ≤
      M * S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * unconditionalFiniteSynthSpec.bitOps 2 p_g := by
    have h1 : ctrlSelectCircuitSteps unconditionalFiniteSynthSpec p_g C ≤ M * S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g := by
      dsimp only [ctrlSelectCircuitSteps]
      have hs : ∀ L : List (Fin M),
          (L.map fun i => compiledCtrl2CircuitSteps unconditionalFiniteSynthSpec p_g (C i)).sum ≤ L.length * (S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g) := by
        intro L; induction L with
        | nil => simp
        | cons i rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hc := (evalCliffordTWord_compiledCtrl2Circuit (d_full := a + n + 1) (N := a + n + 2)
              unconditionalFiniteSynthSpec p_g hp_g1 ⟨0, by omega⟩ (offsetEmb (a + n + 2) 1 (a + n + 1) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
              ⟨0, by omega⟩ (offsetEmb (a + n + 1) 1 (a + n) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega))) (C i)).2.1
            calc _ ≤ S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g + rest.length * (S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g) := Nat.add_le_add hc ih
              _ = (rest.length + 1) * (S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g) := by ring
      simpa [List.length_finRange, Nat.mul_assoc] using hs (List.finRange M)
    have h2 : binaryTreePrepSteps unconditionalFiniteSynthSpec p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) ≤
        2 * (m_tay + 2) * unconditionalFiniteSynthSpec.bitOps 2 p_g :=
      (binaryTreePrepSteps_le unconditionalFiniteSynthSpec p_g hp_g1 _).trans (Nat.mul_le_mul_right _ (h7QLen_pow_le m_tay))
    have h3 : binaryTreePrepSteps unconditionalFiniteSynthSpec p_g (fejerWindowAmpVec m_win c_win q_D) ≤ D * unconditionalFiniteSynthSpec.bitOps 2 p_g :=
      binaryTreePrepSteps_le unconditionalFiniteSynthSpec p_g hp_g1 _
    have h4 : compiledInvQFTSteps unconditionalFiniteSynthSpec p_g q_D ≤ q_D ^ 2 * unconditionalFiniteSynthSpec.bitOps 2 p_g :=
      compiledInvQFTSteps_le unconditionalFiniteSynthSpec p_g hp_g1 q_D
    dsimp only [compiledIndexedPhaseSamplerSteps]
    calc _ ≤ M * S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g + 2 * (m_tay + 2) * unconditionalFiniteSynthSpec.bitOps 2 p_g +
            D * unconditionalFiniteSynthSpec.bitOps 2 p_g + q_D ^ 2 * unconditionalFiniteSynthSpec.bitOps 2 p_g := by omega
      _ = M * S * ctrl2LocalBitOps unconditionalFiniteSynthSpec p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * unconditionalFiniteSynthSpec.bitOps 2 p_g := by ring
  -- Truncation & synthesis error bounds `≤ 1 / (4 * X)` each
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow_le : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        have hbase : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 =
            (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
          rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
        rw [hbase]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [Real.rpow_natCast] at hpow_le
      rw [_root_.zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
      have hsq : (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
          (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 = 16 := by
        field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']; ring
      calc (16 : ℝ) = (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
            (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 := hsq.symm
        _ ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 * (2 : ℝ) ^ m_tay :=
            mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hsqrt : Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))) ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))]
      exact Real.sqrt_le_sqrt h16
    calc (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
        ≤ (J : ℝ) * ((r_g : ℝ) * (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hr_posR.le) hJ_posR.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']
  have hsynth :
      (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by
      exact_mod_cast h7QLen_pow_le m_tay
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    set B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))
    have hB_pos : 0 < B := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      dsimp only [B]; push_cast; positivity
    have hpg_ge : Real.logb 2 (4 * (X : ℝ) * B) ≤ (p_g : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_pg : 4 * (X : ℝ) * B ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc 4 * (X : ℝ) * B = (2 : ℝ) ^ (Real.logb 2 (4 * (X : ℝ) * B)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ 1 / (4 * (X : ℝ) * B) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (by positivity) hpow_pg
    have hfac :
        (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
        B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hmid : (m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
          ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [δ_cc]; linarith only [mul_le_mul_of_nonneg_right h2q' h2p_pos.le]
      have h1 : (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) = B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [B, D]; ring
      linarith only [h1, hrew]
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  -- Telescope across the `J` groups via `clean_prod_vec_error`!
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n))
        (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      fun g => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [show Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups =
        matFinProd J (fun g => Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g)) from
        list_finRange_reverse_flatMap_eval' J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n))
          (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n)) ℂ),
          reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (matFinProd t F) =
            matFinProd t (fun i => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (F i)) := by
        intro t; induction t with
        | zero => intro _; ext p q; simp [matFinProd, reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih => intro F; simp only [matFinProd]; rw [reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  -- Stage 1 (Fejér prep) and Stage 3 (InvQFT) specs
  have hfejer_nn := fejerWindowAmpVec_nonneg m_win c_win q_D
  have hfejer_norm := fejerWindowAmpVec_sq_sum hm_win_pos hc_win_pos hD_win
  have hprep_spec := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_g hp_g1
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D) hfejer_nn hfejer_norm
  have hU_prep_entry := hprep_spec.2.2
  obtain ⟨φ_prep, hφ_prep⟩ := (finitePrep_spec p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerPrepWeight m_win c_win q_D) hp_g1 (fejerWindowAmpVec m_win c_win q_D) _
    (fejerPrepWeight_spec hm_win_pos hc_win_pos hD_win)).2.2
  have hqft_spec := (finiteInv_spec p_g q_D hp_g1).2
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
      evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (finiteInv p_g q_D)) -
      liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  -- TV bound + coupling for EVERY `i : Fin M` and EVERY `ρ`!
  have htv_all : ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := by
    intro i ρ
    set eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    set φ_tot : ℝ := φ_qft + φ_groups + φ_prep
    set c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
    have hV_real := reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    have hV_id : V_id i ∈ Matrix.unitaryGroup ((Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ :=
      idealPhaseUnitary_unitary (K := K) (O i) hm_win_pos hc_win_pos hD_win
    have hcV_real : c_tot • V_real i ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c_tot * c_tot = 1 := by
        dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp hV_real
    set ε_tot : ℝ := ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
    have hε_le : ε_tot ≤ 1 / (2 * (X : ℝ)) := by
      have hrew : ε_tot = (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) +
          (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) := by
        dsimp only [ε_tot, η_g]; push_cast; ring
      have h2 : 1 / (4 * (X : ℝ)) + 1 / (4 * (X : ℝ)) = 1 / (2 * (X : ℝ)) := by ring
      linarith only [hrew, htrunc, hsynth, h2]
    have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin K → QubitVec n), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real i)
            (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
                (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
              (Fin K → QubitVec n) =>
            if p.1.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_id i)
                (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
                  if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
            else 0)‖ ≤ ε_tot := fun ψ hψ =>
      lem_finite_indexed_vec_err p_g q_M hqM m_win c_win r_g hJ_pos hm_win_pos hc_win_pos hD_win
        C O i φ_prep φ_groups φ_qft η_g hfejer_norm hU_prep_entry hφ_prep (fun _ _ => rfl) hφ_qft hgroups_vec ψ hψ
    have hsame : (samplerPOVM (V_real i) hV_real).measure (ρ ⊗ᴹ^ K) =
        (samplerPOVM (c_tot • V_real i) hcV_real).measure (ρ ⊗ᴹ^ K) := by
      rw [samplerPOVM_smul_phase (V_real i) hV_real φ_tot]
    rw [hsame]
    exact (samplerPOVM_tvDist_le_vec_err hcV_real hV_id (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ K)).trans hε_le
  refine ⟨hK_eq, hw_idx_len, hw_at_len, hsteps, by rw [h1IdxAnc_formula]; ring, fun i ρ => ⟨htv_all i ρ, ?_⟩⟩
  have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge (O i) (hO_norm i) ρ).2
    ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
    (htv_all i ρ)

end WUP.GeneralTomography.SynthesisWork
