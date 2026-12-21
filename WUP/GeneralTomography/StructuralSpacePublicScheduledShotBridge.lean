import WUP.GeneralTomography.StructuralSpacePrecisionWork
import WUP.GeneralTomography.StructuralSpaceDynamic
import WUP.GeneralTomography.StructuralSpacePublicScheduledShotSpec

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 512

open FeedbackWords WUP.FeedbackInfo
set_option maxRecDepth 4096

theorem scheduledShotOfIntegerSlot (gen : IntegerSlotCompiler) (hgen : ScheduledIntegerSlotSpec gen)
    : PublicScheduledShotSpec gen dynamicPrec := by
  obtain ⟨D,hD⟩ := hgen
  obtain ⟨Dw,hDw⟩ := PublicSchedule.precisionWork_le
  refine ⟨max (D+10007) Dw + 1, ?_⟩
  intro n M k_q X K B a_C a_E q_M inst hM hkq hX hKB j_t ξ_stage hξ hξ1 den hden hqM haEC w_C w_E
    C hC0 hC1 E hE0 hE1 hUC hUE QEQ R' D' hQEQ hR_eq hD_eq hD_ge step_k R
    q W S Lk kk hδ hR hf hMR hqR hXR hξR hLR hkR hCR hER haR hmR hdR hpR
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  intro v prec hp a precs ps pc pg
  have hR1 : 1 ≤ R := by linarith
  have hW0 : 0 ≤ W := by dsimp only [W]; positivity
  have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
  have ha := dynamic_bounds_public hM hq2 hX j_t R' D' hD_ge step_k hξ hξ1 hR hMR hqR hXR
    ((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hξ.le).trans hξR)
  have hkk : 1 ≤ kk := hashedStepBins_pos n K M q X W step_k.val
  have hLk_le : (Lk : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) :=
    hashedStepSlots_le (n := n) (K := K) (W := W) hM hq2 hX hW0 hWM step_k.val
  let e := batchFlatEquiv K n
  have hpow : kk = 2 ^ Nat.clog 2 kk := by
    unfold kk hashedStepBins
    rw [Nat.clog_pow _ _ (by norm_num : 1 < 2)]
  have hall := hD (n := n) (K := K) (W := W) (ξ := ξ_stage/4) hM hkq hX
    (by positivity) (by linarith) j_t.isLt.le hLk_le hR hf hMR hqR hXR
    (by rw [show 1 / (ξ_stage/4) = 4 / ξ_stage by ring]; exact hξR)
    hLR hkR haR hmR hpow hqM haEC hkk w_C w_E hCR hER den (by rw [hden])
  have hdenR : (den:ℝ) ≤ R := by
    rw [hden] at hξR
    simp only [div_eq_mul_inv, one_mul, inv_inv] at hξR
    linarith [Nat.cast_nonneg (α:=ℝ) den]
  have hprecWork := hDw hR hf hMR hqR hXR hdenR hmR haR
    ((Nat.cast_le.mpr j_t.isLt.le).trans hXR) hCR hER
  intro hist y yp
  obtain ⟨hy,hw,hl,hlam,htvRound,hround⟩ := ha hist
  refine ⟨hy.trans (pow_le_pow_right₀ hR1 (by omega)), hw, ?_⟩
  have hyp : ∀ j i, |yp j i| ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3 :=
    fun j i => hashedStepReadout_abs_le (n:=n) (K:=K) (W:=W) hM hq2 hX hW0 hWM
      R' D' hD_ge ⟨j.val, lt_trans j.isLt step_k.isLt⟩ _ i
  have hM_pos : 0 < M := by omega
  let α_ub : ℝ := (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4
  let Y_max : ℝ := (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3
  let uk := hashedStepU n K M q X W step_k
  let lam : ℝ := 2 * uk / Real.sqrt (Lk : ℝ)
  have huk_pos : 0 < uk := S.hu_pos step_k
  have hLk_pos : 0 < (Lk : ℝ) := by exact_mod_cast hashedStepSlots_pos n K M q X W step_k.val
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) huk_pos) (Real.sqrt_pos.mpr hLk_pos)
  let yp_clamp : Fin step_k.val → Fin M → ℝ := fun j i => max (-Y_max) (min Y_max (yp j i))
  have hclamp_eq : yp_clamp = yp := by
    funext j i
    have hbd := abs_le.mp (hyp j i)
    dsimp only [yp_clamp]
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
    fun j i => if hj : j.val < step_k.val then yp_clamp ⟨j.val, hj⟩ i else 0
  let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext step_k
  let w : Fin M → ℝ := fun i => if step_k.val = 0 then 0 else 64 * uk ^ 2 * (cHat i - 1 / 4)
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam)
  have hα_pos : 0 < α_slot := by
    dsimp only [α_slot]
    have hsum_pos : 0 < ∑ i : Fin M, (|w i| + lam) :=
      Finset.sum_pos (fun i _ => lt_of_lt_of_le hlam_pos (le_add_of_nonneg_left (abs_nonneg _)))
        ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
    linarith
  have hyp_clamp : ∀ j i, |yp_clamp j i| ≤ Y_max := by rw [hclamp_eq]; exact hyp
  have hα_le : α_slot ≤ α_ub := hashedAlphaSlot_le (n := n) (K := K) (W := W) hM hq2 hX step_k yp_clamp hyp_clamp
  let tests : Fin M → QuantumTest (Fin K → QubitVec n) := fun i => mkQuantumTestOfRD (R' i) (D' i) (hD_ge i)
  let F_k : HermitianMat (Fin K → QubitVec n) ℂ :=
    if step_k.val = 0 then 0 else WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2) cHat
  let c_glob : ℝ := if step_k.val = 0 then 0 else -32 * uk ^ 2 * ∑ i : Fin M, (cHat i) ^ 2
  have hH_eq : ∀ (b : Fin M → Fin (4 * kk)) (g : QubitVec M),
      hashedSlotHam F_k R' lam b g = hashedSlotShiftedHam w lam b g QEQ + c_glob • 1 := by
    intro b g
    have htests_R : ∀ i, (tests i).R = (1 / 2 : ℝ) • QEQ i := fun i =>
      (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).1.trans (hR_eq i)
    have htests_D : ∀ i, (tests i).D = (1 / 4 : ℝ) • QEQ i := fun i =>
      (mkQuantumTestOfRD_R_D (R' i) (D' i) (hD_ge i)).2.trans (hD_eq i)
    have hmatch := hashedSlotHam_of_filteredEffects_eq QEQ tests htests_R htests_D uk lam b g
      (decide (step_k.val = 0)) cHat
    have hR_id : (fun i => (tests i).R) = R' := funext fun i => (mkQuantumTestOfRD_R_D _ _ _).1
    rw [hR_id] at hmatch
    by_cases hk0 : step_k.val = 0
    · simpa [F_k, w, c_glob, hk0] using hmatch
    · simpa [F_k, w, c_glob, hk0] using hmatch
  have hshotPOVM_eq : S.shotPOVM step_k yp = multiSlotPOVM F_k R' lam hkk Lk := by
    have hF : F_k =
        if step_k.val = 0 then 0
        else
          let y_ext' : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
            fun j i => if hj : j.val < step_k.val then yp ⟨j.val, hj⟩ i else 0
          WUP.FeedbackInfo.feedbackFieldOp tests uk (1 / 2)
            (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext' step_k) := by
      have hy : y_ext = fun j i => if hj : j.val < step_k.val then yp ⟨j.val, hj⟩ i else 0 := by
        funext j i; dsimp only [y_ext]; rw [hclamp_eq]
      dsimp only [F_k, cHat]
      split_ifs with h0
      · rfl
      · congr 1
        exact congrFun (congrArg (WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2))) hy) step_k
    rw [hF]
    rfl
  have hcc := shotFlatC e
    (reindexMat (splitAddEquiv a_C (K*n)) (evalCliffordTWord w_C)) C hUC hδ
  let eAD := (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl (QubitVec (K*n)))).trans
    (splitAddEquiv q_M (K*n))
  have hee := shotFlatE e hqM E (reindexMat eAD
    (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + K*n)) (evalCliffordTWord w_E)))) hUE
  have hα_pos' : 0 < (1/2:ℝ) * ∑ i, (|w i| + |lam|) := by rw [abs_of_pos hlam_pos]; exact hα_pos
  have hα_le' : (1/2:ℝ) * ∑ i, (|w i| + |lam|) ≤ α_ub := by rw [abs_of_pos hlam_pos]; exact hα_le
  let weights := fun i => intWordToInt (y.val i)
  let l := publicLam hp.r (publicExp hp.g hp.s step_k.val) Lk (frac v prec)
  let J := 2^frac v prec
  have hfB := (dynamic_size hξ hR hMR hqR hXR
    ((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) hξ.le).trans hξR)).2.2.1
  have hew : w = weight S step_k yp := by
    unfold w cHat y_ext
    rw [hclamp_eq]
    rfl
  have hwa : ∀ i, |(weights i:ℝ) / J - w i| ≤ 1/2^prec := by
    rw [hew]
    unfold J
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hw
  have hla : |(l:ℝ) / J - lam| ≤ 1/2^prec := by
    unfold J
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hlam
  have ha' : (1/2:ℝ) * ∑ i, (|(weights i:ℝ)/J| + |(l:ℝ)/J|) ≤ α_ub := by
    unfold J
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hround
  have hshot := hall (C.reindex e) (shotFlat0 e hC0) (shotFlat1 e hC1)
    (fun i => (E i).reindex e) (fun i => shotFlat0 e (hE0 i)) (fun i => shotFlat1 e (hE1 i))
    hcc.1 hcc.2 hee (F_k.reindex e) (fun i => (R' i).reindex e) weights l J (frac v prec) rfl hfB hl w lam c_glob hwa hla ha' hα_pos' hα_le'
  have hh : ∀ b g, hashedSlotHam (F_k.reindex e) (fun i => (R' i).reindex e) lam b g =
      hashedSlotShiftedHam w lam b g (fun i => (QEQ i).reindex e) + c_glob • 1 :=
    fun b g => slotHam_flat e F_k R' lam b g w QEQ c_glob (hH_eq b g)
  obtain ⟨P,G,Q,H,hword,cert,hG,hH,hQ,hTV⟩ := hshot (by
    intro b g Q_id QEQ_id
    have heq : (fun i => (QEQ i).reindex e) = QEQ_id :=
      funext fun i => Subtype.ext (shotFlatQEQ e (hQEQ i))
    rw [← heq]
    exact hh b g) le_rfl
  let Λ := slotUnflatten e P
  have cert' : ResetCert e Λ G Q H := cert.reindex e

  obtain ⟨T, ht, hl⟩ := WUP.PauliTomography.batch_resetTree (Y := S.RawOut step_k.val) hKB Λ e
    (batchFlat_wires e (fun _ _ _ => rfl)) cert' (slotOutcomeCard hpow)
  let bits := Lk * (M * (Nat.clog 2 kk + 4) + 4 * kk)
  have htR : T.BoundsR K G Q ((bits + H : ℕ) : ℝ) :=
    ⟨by simpa only [Nat.floor_natCast] using ht, by positivity, by positivity, by positivity, by positivity⟩
  have htv : ∀ ω, tvDist (Λ.measure ω) ((S.shotPOVM step_k yp).measure ω) ≤
      (ξ_stage/2) / (hashedBTotal n K M q X W : ℝ) := by
    intro ω
    rw [hshotPOVM_eq]
    refine (slotUnflatten_tv e F_k R' lam hkk Lk P _ hTV ω).trans ?_
    refine (add_le_add htvRound le_rfl).trans_eq ?_
    ring
  obtain ⟨U,hu,hlaw,hlU⟩ := structuralFiniteCellShot hM hkq hX j_t ξ_stage hξ hξ1 R' D' hD_ge
    step_k yp Λ T htR hl htv

  let depth := ((bits + H:ℕ):ℝ) + ((M*Lk*hashedPCell n K M q X W ξ_stage+1:ℕ):ℝ)
  have hd : depth ≤ R^(D+4) := shotWorkPoly hR hLR hMR hkR (by rw [Nat.cast_mul]; exact hdR) hH hpR
  have hsum : depth + y.steps ≤ R^(D+10006) := by
    have h1 : depth ≤ R^(D+10005) := hd.trans (pow_le_pow_right₀ hR1 (by omega))
    have h2 : (y.steps:ℝ) ≤ R^(D+10005) := hy.trans (pow_le_pow_right₀ hR1 (by omega))
    rw [show D+10006 = (D+10005)+1 by omega, pow_succ]
    exact (add_le_add h1 h2).trans ((mul_two _).symm.le.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  obtain ⟨hp,hwork⟩ := hword
  let synth := integerSlotWork j_t.val a_C q_M w_C.length w_E.length ps pc pg
    (hashedRSlot M q X) (hashedMSlot n K M q X W ((ξ_stage/4)/4)) weights l (frac v prec)
  have htotal : depth + y.steps + (Lk:ℝ)*synth ≤ R^(D+10007) := by
    have hw' : (Lk:ℝ)*synth ≤ R^(D+10006) := hwork.trans (pow_le_pow_right₀ hR1 (by omega))
    rw [show D+10007 = (D+10006)+1 by omega, pow_succ]
    exact (add_le_add hsum hw').trans ((mul_two _).symm.le.trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [Nat.cast_mul K n] at hQ
  have hu' := hu.mono le_rfl (hG.trans (pow_le_pow_right₀ hR1 (by omega : D ≤ max (D+10007) Dw + 1))) hQ le_rfl
  refine ⟨U, hu'.mono le_rfl le_rfl le_rfl (hd.trans (pow_le_pow_right₀ hR1 (by omega))),
    hlU, ?_, depth, ?_, hu'⟩
  · unfold Λ at hlaw
    subst P
    exact hlaw
  rw [pow_succ]
  exact (add_le_add (htotal.trans (pow_le_pow_right₀ hR1 (le_max_left _ _)))
    (hprecWork.trans (pow_le_pow_right₀ hR1 (le_max_right _ _)))).trans
    ((mul_two _).symm.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))


end WUP.GeneralTomography
