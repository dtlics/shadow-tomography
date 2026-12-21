import WUP.ADAPTGradients.StructuralSweepPhaseEncoder
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


open BigOperators Complex Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement WUP.GeneralTomography
open WUP.PauliTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

namespace WUP.ADAPTGradients

noncomputable section
theorem phaseSweepCoherent {R m n a_w : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp b_acc : ℕ) (hxExp : 1 ≤ xExp)
    (G_circ : Fin R → List (CliffordTGate (n + a_w)))
    (G_mat : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hG_u : ∀ r : Fin R, G_mat r ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (gap : Fin m → Fin R) (Q : Fin m → PauliString n)
    (U : Matrix (QubitVec (sweepTotalQubits m n a_w)) (QubitVec (sweepTotalQubits m n a_w)) ℂ)
    (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hact : IdealSweepAction (a_w := a_w) G_mat gap Q U) :
    let q_M : ℕ := Nat.clog 2 m
    let hqM : m ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) m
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
    let len : ℕ := (singleSweepFlagCircuitWord G_circ gap Q).length + 1
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledSweepPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q
    let w_at := fun l : Fin m => compiledSweepPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g G_circ gap Q l
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a_w (n + 1)
    let V_real := fun l : Fin m => WUP.GeneralTomography.reindexMat eS (evalCliffordTWord (w_at l))
    have hV_real : ∀ l, V_real l ∈ Matrix.unitaryGroup _ ℂ :=
      fun l => WUP.GeneralTomography.reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at l))
    let W : Fin R → Matrix (QubitVec n) (QubitVec n) ℂ := fun r => ((List.ofFn G_mat).take r.val).prod
    let O : Fin m → HermitianMat (QubitVec (n + 1)) ℂ := fun l =>
      liftFlagHerm (negYFlagOp (unitaryConjHerm (W (gap l)) (pauliHerm (Q l))))
    let V_id := fun l : Fin m =>
      idealPhaseUnitary (K := K) (O l) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    ‖evalCliffordTWord (singleSweepFlagCircuitWord G_circ gap Q) - U‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) →
    K = 2 ^ kExp ∧
    w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((len * ctrl1CliffordTGateCount fsk p_g +
          34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ (l : Fin m) (ρ : MState (QubitVec (n + 1))),
      tvDist ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id l) (idealPhaseUnitary_unitary (O l) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec (n + 1))),
        probMap Prod.fst ν = (samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O l) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O l) p.2|) ≤ 1 / (X : ℝ)) ∧
    (∀ (acc : Fin m → Fin (2 ^ q_D) → ℕ), (∀ l y, acc l y ≤ 2 ^ b_acc) → ∀ (flipOnReject : Bool),
      let w_coh := coherentIndexedEffectWord (b_acc := b_acc)
        (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
        w_idx (padAccTable m hqM acc) flipOnReject
      let U_coh := WUP.GeneralTomography.reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) eS) (evalCliffordTWord w_coh)
      let E_target := paddedIndexedBlockDiag m hqM
        (fun l => if flipOnReject then (compiledEffect (b := b_acc) V_real hV_real acc l).mat
          else 1 - (compiledEffect (b := b_acc) V_real hV_real acc l).mat)
        (if flipOnReject then 0 else 1)
      w_coh.length ≤ 2 * w_idx.length + 2 * q_M + 2 * b_acc +
          2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) ∧
      effExtraWidth (q_M + q_D) b_acc = 3 * b_acc + q_M + q_D + 6 ∧
      IsBlockEncoding U_coh E_target 1 0) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay len p_g w_idx w_at eS V_real hV_real W O V_id herrSw
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]; rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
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
  let O_ext := sweepExtObs G_mat gap Q
  let G_cc : ℕ := len * ctrl1CliffordTGateCount fsk p_g + 34 * (2 ^ q_b - 1) * (n + 1) + 98 * q_D + 2 * q_b + 29
  let δ_cc : ℝ := (len : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  let η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a_w (n + 1))) := fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxSweepCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ gap Q)
  have hsim_len : ∀ g : Fin J,
      (w_sim g).length ≤ r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16)) := fun g => by
    have hcc := phaseSweepEncoder (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ G_mat hG_u gap Q U hu hact herrSw
    exact (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).1
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := fun g => by
    have hcc := phaseSweepEncoder (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
      (h6En_ne_shData (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) g G_circ G_mat hG_u gap Q U hu hact herrSw
    obtain ⟨φ_g, hφ_g⟩ := (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).2.2
    refine ⟨φ_g, fun φ hφ => ?_⟩
    let φU : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) × Unit) := WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    let vL : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1))) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
    have hnorm_eq : ‖vL‖ = ‖vR‖ := by
      have hsq : ‖vL‖ ^ 2 = ‖vR‖ ^ 2 := by
        simp only [vL, vR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, embedClean, Matrix.of_apply, φU]
        refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun dv _ => ?_; congr 2
      nlinarith [norm_nonneg vL, norm_nonneg vR]
    change ‖vL‖ ≤ η_g; rw [hnorm_eq]; exact hspec
  choose φ_g hφ_g using hsim_each
  let φ_groups : ℝ := ∑ g : Fin J, φ_g g
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups := matFinProd J (fun g =>
    unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) (q_b := q_b) (q_D := q_D) g O_ext)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  have hw_idx_len : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by
    have hqft_len := WUP.GeneralTomography.compiledInvQFTWord_length_le fsk p_g hp_g1 q_D
    have hprep_len := binaryTreePrepWord_length_le fsk p_g hp_g1
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
      (fejerWindowAmpVec m_win c_win q_D)
    have hfl : ∀ L : List (Fin J), (L.flatMap w_sim).length ≤
        L.length * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a_w +
            31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a_w) + 16))) := by
      intro L; induction L with
      | nil => simp
      | cons g rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          calc (w_sim g).length + (rest.flatMap w_sim).length ≤ _ + _ := Nat.add_le_add (hsim_len g) ih
            _ = _ := by ring
    have hgroups_len := hfl (List.finRange J).reverse
    rw [List.length_reverse, List.length_finRange] at hgroups_len
    simp only [w_idx, compiledSweepPhaseSamplerWord, List.length_append, WUP.GeneralTomography.embedCliffordTWord_length]
    change (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D).length + ((List.finRange J).reverse.flatMap w_sim).length + _ ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) + _ + 2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12)
    exact Nat.add_le_add (Nat.add_le_add hqft_len hgroups_len) hprep_len
  -- Truncation & synthesis error `≤ 1 / (4 * X)` each
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        calc (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2
            = ((2 : ℝ) ^ Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ (2 : ℝ) := by
                rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]; norm_cast
          _ = (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
          _ ≤ (2 : ℝ) ^ (m_tay : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [_root_.zpow_neg, zpow_natCast, div_pow, one_pow]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m_tay := by positivity
      rw [mul_inv_le_iff₀ h2m]
      have hpow' : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m_tay := by
        simpa [Real.rpow_natCast] using hpow
      have h16_eq : 16 * (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 = (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 := by ring
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2)]
      linarith
    have hsq := Real.sqrt_le_sqrt h16
    rw [Real.sqrt_sq (by positivity)] at hsq
    calc (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
        ≤ (J : ℝ) * ((r_g : ℝ) * (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))) := by gcongr
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']
  have hsynth : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by exact_mod_cast h7QLen_pow_le m_tay
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    let B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) + 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2))
    have hB_pos : 0 < B := by dsimp only [B]; positivity
    have hpg_ge : Real.logb 2 (4 * (X : ℝ) * B) ≤ (p_g : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_pg : 4 * (X : ℝ) * B ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc 4 * (X : ℝ) * B = (2 : ℝ) ^ (Real.logb 2 (4 * (X : ℝ) * B)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ 1 / (4 * (X : ℝ) * B) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]; exact inv_anti₀ (by positivity) hpow_pg
    have hmid : (m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
        ((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      dsimp only [δ_cc]; nlinarith [h2q', h2p_pos]
    have hfac : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 3 * (r_g : ℝ))) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * (len : ℝ) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)))) =
          B * (2 : ℝ) ^ (-(p_g : ℝ)) := by dsimp only [B, D]; ring
      linarith
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D (n + 1)))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w) × QubitVec (idxDataWidth q_M J q_b q_D (n + 1)) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix _ _ ℂ := fun g =>
      WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine WUP.GeneralTomography.reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1)))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [sweep_list_finRange_reverse_flatMap_eval J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix _ _ ℂ),
          WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) (matFinProd t F) =
            matFinProd t (fun i => WUP.GeneralTomography.reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a_w) (idxDataWidth q_M J q_b q_D (n + 1))) (F i)) := by
        intro t; induction t with
        | zero => intro _; ext p q; simp [matFinProd, WUP.GeneralTomography.reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih => intro F; simp only [matFinProd]; rw [WUP.GeneralTomography.reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (idxCommonClockGroupHerm (M := 2 ^ q_M) (q_M := q_M) g O_ext) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  have hfejer_nn := fejerWindowAmpVec_nonneg m_win c_win q_D
  have hfejer_norm := fejerWindowAmpVec_sq_sum hm_win_pos hc_win_pos hD_win
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_g hp_g1
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a_w (n + 1)).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a_w (n + 1))
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a_w (n + 1))
    (fejerWindowAmpVec m_win c_win q_D) hfejer_nn hfejer_norm
  obtain ⟨_, ⟨φ_prep, hφ_prep⟩, hU_prep_entry⟩ := hprep_spec
  have hqft_spec := WUP.GeneralTomography.evalCliffordTWord_compiledInvQFT fsk p_g hp_g1 q_D
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
      evalCliffordTWord (WUP.GeneralTomography.embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (WUP.GeneralTomography.compiledInvQFTWord fsk p_g q_D)) -
      liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1)) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    rw [WUP.GeneralTomography.evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  have htv_all : ∀ (l : Fin m) (ρ : MState (QubitVec (n + 1))),
      tvDist ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id l) (idealPhaseUnitary_unitary (O l) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := by
    intro l ρ
    let l_ext : Fin (2 ^ q_M) := ⟨l.val, lt_of_lt_of_le l.isLt hqM⟩
    have hO_eq : O_ext l_ext = O l := by simp [O_ext, sweepExtObs, l_ext, l.isLt, O, W]
    set φ_tot : ℝ := φ_qft + φ_groups + φ_prep
    set c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
    have hcV_real : c_tot • V_real l ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c_tot * c_tot = 1 := by
        dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (hV_real l)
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
    have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin K → QubitVec (n + 1)), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real l)
            (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w + q_M) × Fin (2 ^ q_D)) ×
                (Fin K → QubitVec (n + 1)) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a_w + q_M) × Fin (2 ^ q_D)) ×
              (Fin K → QubitVec (n + 1)) =>
            if p.1.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_id l)
                (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec (n + 1)) =>
                  if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
            else 0)‖ ≤ ε_tot := fun ψ hψ => by
      have hv := sweep_indexed_vec_err_of_groups (M := 2 ^ q_M) fsk p_g q_M le_rfl m_win c_win
        hJ_pos hm_win_pos hc_win_pos hD_win w_groups O_ext l_ext φ_prep φ_groups φ_qft η_g
        (fun y x => hU_prep_entry x y) hφ_prep hqft_spec.1 hφ_qft hfejer_norm hgroups_vec ψ hψ
      simpa [V_real, V_id, hO_eq, w_at, w_idx, compiledSweepPhaseSamplerAtWord, compiledSweepPhaseSamplerWord,
        w_groups, w_sim, l_ext, eS, c_tot, φ_tot, ε_tot, List.append_assoc,
        WUP.GeneralTomography.reindexMat_smul, Complex.ofReal_add, mul_add] using hv
    have hsame : (samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K) =
        (samplerPOVM (c_tot • V_real l) hcV_real).measure (ρ ⊗ᴹ^ K) :=
      congrArg (fun M => M.measure (ρ ⊗ᴹ^ K)) (samplerPOVM_smul_phase (V_real l) (hV_real l) φ_tot).symm
    rw [hsame]
    exact (samplerPOVM_tvDist_le_vec_err hcV_real
      (idealPhaseUnitary_unitary (O l) hm_win_pos hc_win_pos hD_win)
      (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ K)).trans hε_le
  refine ⟨hK_eq, hw_idx_len, fun l ρ => ⟨htv_all l ρ, ?_⟩, fun acc hacc flipOnReject => ?_⟩
  · have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
    have hO_norm : ‖(O l).mat‖ ≤ 1 := by
      have := sweepExtObs_norm_le G_mat hG_u gap Q ⟨l.val, lt_of_lt_of_le l.isLt hqM⟩
      simpa [sweepExtObs, l.isLt, O, W] using this
    exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge (O l) hO_norm ρ).2
      ((samplerPOVM (V_real l) (hV_real l)).measure (ρ ⊗ᴹ^ K)) (htv_all l ρ)
  · have hcoh := evalCliffordTWord_coherentIndexedEffectWord hqM eS
      (h1IdxAddrEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxJRegEmb q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_xorAddr q_M J q_b m_tay q_D a_w (n + 1))
      (h1IdxSplitEquiv_addrZero q_M J q_b m_tay q_D a_w (n + 1))
      w_idx acc hacc flipOnReject
    exact ⟨hcoh.1, hcoh.2.1, hcoh.2.2.1⟩

end
end WUP.ADAPTGradients
