import WUP.GeneralTomography.StructuralSpaceController
import WUP.GeneralTomography.StructuralSpaceH8SignCost

noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement FeedbackWords WUP.FeedbackInfo
open scoped Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 6800000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 512

lemma doubleLog_le (x : ℝ) : paperLog (max 2 (2*x)) ≤ 2 * paperLog (max 2 x) := by
  have h : (1:ℝ) ≤ max 2 x := le_trans (by norm_num) (le_max_left _ _)
  have h2 : paperLog 2 = 1 := by simp [paperLog]
  calc
    _ ≤ paperLog (2 * max 2 x) := by
      apply max_le_max le_rfl
      apply Real.logb_le_logb_of_le one_lt_two (by positivity)
      exact max_le (by linarith) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    _ ≤ _ := by linarith [paperLog_mul_le_add (by norm_num : (1:ℝ) ≤ 2) h, paperLog_ge_one (max 2 x)]

theorem space_dynamic_plan (gen : IntegerSlotCompiler)
    (hshot : PublicScheduledShotSpec gen dynamicPrec) : SpaceStagePlan (spaceController gen dynamicPrec) := by
  unfold SpaceStagePlan
  intro fsk
  obtain ⟨d,hslot⟩ := hshot
  obtain ⟨e,hpil⟩ := pilotCost_synth_bounds fsk
  let u := 101+2*e
  let m := max d 10000
  let v := 100+u*m
  refine ⟨max 2048 (max (2*e) v + 1), ?_⟩
  intro n M a S k_q B ε hn hM hS hε0 hε1 hMeps2 hkq hkq_le C O hO j r hist step σ R
    l X K q ξ a_C _hr hKB hR hf hMR hqR hXR hiR hnR hKR haR hqMR hIR hξ1
  let p_mid := peelingMidAt j.val hist
  let Δ := peelingDelta M k_q j.val l
  let k := step.val
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
  have hX : 2^12*M^3 ≤ X := spaceTreeX_ge M l
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by norm_num)
  let : NeZero M := ⟨by omega⟩
  let : NeZero X := ⟨by omega⟩
  have hq : 2 ≤ q := Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ)) hkq
  have hξ : 0 < ξ := stageTVBudget_pos hM hkq hkq_le j
  have hR4 : 4096 ≤ R := by linarith only [hR]
  have hR1 : 1 ≤ R := by linarith only [hR4]
  have hR' : R ≤ R^u := le_self_pow₀ hR1 (by unfold u; omega)
  have hu := pow_le_pow_right₀ hR1 (show 100 ≤ u by unfold u; omega)
  let Y := spaceH8WidthCoeff * spaceWidthRate n M S q ε
  have hwidth := spaceH8Widths hn hM hS hε0 hε1 hMeps2 hkq hkq_le hO j r
  have hY : 0 ≤ Y := (Nat.cast_nonneg _).trans hwidth.1
  have hY2 : 0 ≤ 2*Y := by positivity
  have hBig : R^2048 ≤ R^(max 2048 (max (2*e) v + 1)) := pow_le_pow_right₀ hR1 (le_max_left _ _)
  have hU : R^(max (2*e) v + 1) ≤ R^(max 2048 (max (2*e) v + 1)) := pow_le_pow_right₀ hR1 (le_max_right _ _)
  let acc := stageAccTable r.base.z p_mid Δ k σ
  have hacc : ∀ i y, acc i y ≤ 2^0 := stageAccTable_le_one _ _ _ _ _
  let E := fun i => compiledEffect (b:=0) r.base.V_real r.base.hV_u acc i
  have hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds _ _ _ hacc i).1
  have hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds _ _ _ hacc i).2
  let P := ((M : ℝ)⁻¹) • ∑ i, E i
  have hM_pos : 0 < M := by omega
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hP0 : 0 ≤ P := by
    dsimp only [P]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))
  have hP1 : P ≤ 1 := by
    dsimp only [P]; rw [HermitianMat.le_iff]
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) =
          (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix (Fin K → QubitVec n) (Fin K → QubitVec n) ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMposR.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMposR.le)
  let den := PublicSchedule.stageDen M k_q (peelingLevels ε) j.val
  have hden : ξ/2 = 1/(den:ℝ) := PublicSchedule.stageDen_spec M k_q j
  let I := 2 * r.base.w_idx.length + 2 * r.base.q_M + 2 ^ r.base.q_M * 2 ^ r.base.q_D *
    (108 * (r.base.q_M + r.base.q_D) + 96)
  let rad := spacePilotRadius fsk M q X den n K a_C r.base.q_M I
  let p := pilotPrepPrec rad
  let c := pilotCtrlPrec rad fsk.polyDeg
  obtain ⟨hr,hf',hm,hq',hx,hi,hn',hk,ha,hm',hI,hr2⟩ :=
    spacePilotRadius_bounds (fsk:=fsk) hξ hden hR hf hMR hqR hXR hiR hnR hKR haR hqMR hIR
  have hrad : 1 ≤ (rad:ℝ) := (show (1:ℝ) ≤ 4096 by norm_num).trans hr
  have hrad' : (rad:ℝ)^e ≤ R^(2*e) := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hr2 _
  have getPilot := fun (W : ℝ) => hpil (W:=W) (I:=r.base.w_idx.length) (r:=rad)
    (q_M:=r.base.q_M) (q_D:=r.base.q_D) hM hkq hX (show 0 < ξ/2 by positivity) hr hf' hm hq' hx hi hn' hk ha hm' hI
    le_rfl (le_self_pow₀ hrad (by decide))
  obtain ⟨hp,hc,hpR,hcR,hcache,_,_,hcost⟩ := getPilot 0
  obtain ⟨w,hL,_,hz,hw⟩ := exists_finitePilotLCU r hM p hp acc hacc
  obtain ⟨T,hT,hTtv,hTsrc⟩ := exists_finitePilotTree hKB hX1 k_q c hc w P hP0 hP1 hz
  obtain ⟨hG,hD,hTV⟩ := hcost _ hL
  rw [Nat.cast_mul] at hG hD
  have hTb := hT.mono le_rfl (hG.trans hrad') (hwidth.1.trans (show Y ≤ 2*Y by linarith only [hY])) (hD.trans hrad')
  obtain ⟨w_E,hLE,hUEreal,hwE⟩ := exists_finitePilotE r acc hacc
  let A := hashedCHash * (q:ℝ)^2 * ((Nat.clog 2 (X^2):ℝ)+1)^3
  let R' := fun (t : Fin X) i => filteredEffect (hermPow (1-P) t.val) (E i)
  let D' := fun (t : Fin X) i => (1/2:ℝ) • R' t i
  let U_E := effectBlockEnc r.base.V_real acc true
  let U_Ec := effectBlockEnc r.base.V_real acc false
  have hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary r.base.V_real r.base.hV_u acc true i
  have hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup _ ℂ := fun i => effectBlockEnc_unitary r.base.V_real r.base.hV_u acc false i
  have hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat := fun i => effectBlockEnc_true_zeroBlock r.base.V_real r.base.hV_u acc hacc i
  have hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat := fun i => effectBlockEnc_false_zeroBlock r.base.V_real r.base.hV_u acc hacc i
  have hDge : ∀ t i, R' t i ^ 2 ≤ D' t i := fun t =>
    (filteredEffect_bounds_of_blockEnc (t := t.val) hM E hE0 hE1 U_E U_Ec hUE hUEc hUE_zb hUEc_zb).2
  let W := fun (t : Fin X) => (M:ℝ) / ((t.val+1:ℕ):ℝ)
  let F := fun t => hashedFeedbackSpec (W:=W t) hM hq hX (R' t) (D' t) (hDge t)
  let G := R^(max 2048 (max (2*e) v + 1))
  have hec : r.base.w_anc + r.base.q_D + effExtraWidth (r.base.q_M + r.base.q_D) 0 ≤ a_C :=
    by unfold a_C lcuAncWidth; omega
  let g := (R^u)^m
  have hslotG : (R^u)^d ≤ g := pow_le_pow_right₀ (hR1.trans hR') (le_max_left _ _)
  have hvG : R^v ≤ G := pow_le_pow_right₀ hR1 (by omega)
  let law := fun t (ρ : MState (QubitVec n)) =>
    (protoMapOut (nextPeelingSigns σ) ((F t).estProto (hashedUStar n K M q X (W t)))).protocolLaw (ρ ⊗ᴹ^ K)
  have hfb : ∀ t, ∃ U : ResetFreshTree n B (PeelingSigns M),
      (spaceFeedbackTrace gen dynamicPrec (W:=W t) hM hq hX t den (ξ/2) G (2*Y) r.hqM_le hec
        (finitePilotLCUWord r p acc) (finitePilotEWord r acc) (R' t) (D' t) (hDge t) σ U) ∧
      U.BoundsR (A*K) (R^v) (2*Y) (R^v) ∧ ∀ ρ, tvDist (U.law ρ) (law t ρ) ≤ ξ/2 := by
    intro t
    let N := hashedBTotal n K M q X (W t)
    have hW0 : 0 ≤ W t := by unfold W; positivity
    have hWM : W t ≤ M := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ t.val + 1 by omega))
    have hs := shotSize_bounds hn hK hM hkq hX hW0 hWM hξ hξ1 hR hMR hqR hXR hiR hnR hKR
    have htot := hashedTotalShots_bounds (n:=n) (K:=K) (W:=W t) hM hq hX
    have hnpos : 0 < (N:ℝ) := by exact_mod_cast htot.1
    obtain ⟨_,_,_,_,_,hδ,hG',_⟩ := getPilot (W t)
    obtain ⟨w_C,hLC,hUC,herr,hwC⟩ := exists_finitePilotLCU r hM p hp acc hacc
    let Q := hermPow (1-P) t.val
    let QEQ := fun i => conjHerm Q (E i)
    have hR_eq : ∀ i, R' t i = (1/2:ℝ) • QEQ i := fun _ => by apply Subtype.ext; rfl
    have hD_eq : ∀ i, D' t i = (1/4:ℝ) • QEQ i := by
      intro i
      dsimp only [D']
      rw [hR_eq, smul_smul]; norm_num
    have hLC' := (Nat.cast_le (α:=ℝ) |>.mpr hLC).trans (hG'.trans hrad')
    have hLE' := (Nat.cast_le (α:=ℝ) |>.mpr hLE).trans hIR
    have he : R^(2*e) ≤ R^u := pow_le_pow_right₀ hR1 (by unfold u; omega)
    rw [show ξ/2/2/2 = ξ/2/4 by ring] at hδ
    obtain ⟨hterm,hreport⟩ := SpaceSign.hashed_terminal hM hq hX hW0 hWM (R' t) (D' t)
      (hDge t) σ hR hMR hqR hXR
    let hp := mkHashedParams n K M q X (W t)
    have shot := fun (step : Fin (hp.g * hp.s + 1)) =>
      let aux := hs step.val
      have hprec : 4/(ξ/2) ≤ R^u := by
        rw [show 4/(ξ/2) = 2 * (2/(ξ/2)) by ring]
        refine (mul_le_mul (by linarith only [hR4] : (2:ℝ) ≤ R) aux.2.2.1 (by positivity) (by positivity)).trans ?_
        rw [← pow_succ']
        exact pow_le_pow_right₀ hR1 (by unfold u; omega)
      hslot hM hkq hX hKB t (ξ/2) (by positivity) (by linarith only [hξ1]) den hden
        r.hqM_le hec w_C w_E (1-P) (sub_nonneg.mpr hP1) (sub_le_self _ hP0) E hE0 hE1 hUC hUEreal
        QEQ (R' t) (D' t) (fun _ => rfl) hR_eq hD_eq (hDge t) step (R^u) (herr.trans hδ)
        ((show (1024:ℝ) ≤ R by linarith only [hR4]).trans hR') (hf.trans hR')
        (hMR.trans hR') (hqR.trans hR') (hXR.trans hR') hprec
        (aux.2.2.2.1.trans hu) (aux.2.2.2.2.1.trans hu) (hLC'.trans he) (hLE'.trans hR')
        (haR.trans hR') (hqMR.trans hR') (by rw [← Nat.cast_mul]; exact aux.2.1.trans hu)
        (aux.1.trans hu)
    let ps := PublicSchedule.publicPrecisions M q X den r.base.q_M a_C t.val w_C.length w_E.length
    let cert := fun i => spaceShotTrace (B:=B) gen dynamicPrec (W:=W t) hM hq hX t den (ξ/2) g (2*Y)
      r.hqM_le hec w_C w_E (R' t) (D' t) (hDge t) i ps.1 ps.2 ps.1
    have hfb' := resetTree_feedback_record (F t) (hashedUStar n K M q X (W t))
      (fun _ _ _ => false) (fun _ _ _ _ h => absurd h (by decide)) (nextPeelingSigns σ)
      (SpaceSign.run (F t) (SpaceSign.slots n K M q X (W t)) σ) (congrFun hreport) cert
      (Nat.cast_nonneg K) (show 0 ≤ (R^u)^d by positivity) hY2 (show 0 ≤ (R^u)^d by positivity)
      (fun _ => (ξ/2)/(N:ℝ)) (fun _ => by positivity) (R:=B)
      (fun i h _ => by
        obtain ⟨hy,hw',U,hU,hUTV,hlaw,D,hD,hUD⟩ := shot i h
        have hUY : (K:ℝ)*n + 4*(hashedStepBins n K M q X (W t) i.val:ℝ) +
            100*((a_C:ℝ) + r.base.q_M + counterBits (2*t.val+1) +
            paperLog (max 2 ((M:ℝ)*X*q/(((ξ/2)/4)/4)))) ≤ 2*Y := by
          have hb := hwidth.2 t (W t) i.val
          have hd := doubleLog_le ((M:ℝ)*X*q/(((ξ/2)/2)/4))
          rw [show (M:ℝ)*X*q/(((ξ/2)/4)/4) = 2*((M:ℝ)*X*q/(((ξ/2)/2)/4)) by ring]
          unfold Y
          linarith only [hd,hb,Nat.cast_nonneg (α:=ℝ) a_C, Nat.cast_nonneg (α:=ℝ) r.base.q_M,
            Nat.cast_nonneg (α:=ℝ) (counterBits (2*t.val+1)),Nat.cast_nonneg (α:=ℝ) (hashedStepBins n K M q X (W t) i.val),
            show 0 ≤ (K:ℝ)*n by positivity]
        exact ⟨U, ⟨hy.trans hslotG,hw',hlaw,D,hD.trans hslotG,hUD.mono le_rfl hslotG hUY le_rfl⟩,
          hU.mono le_rfl le_rfl hUY le_rfl,hUTV⟩)
    obtain ⟨U,⟨trees,htrees,hlaw⟩,hU,hUTV⟩ := hfb'
    have hsum : (∑ i : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1), (F t).B_nat i.val) = N := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (F t).B_nat k)]
      exact hashed_sum_B_nat_eq (n:=n) (K:=K) (W:=W t) hM hq hX (R' t) (D' t) (hDge t)
    have hsum' : (∑ i : Fin (hp.g * WUP.InfoGain.rotStep hp.r (1 / 2) + 1), ((F t).B_nat i.val:ℝ)) = (N:ℝ) := by
      exact_mod_cast hsum
    have hg : (N:ℝ)*g ≤ R^v := by
      unfold v g
      rw [pow_add R 100 (u*m), pow_mul R u m]
      exact mul_le_mul_of_nonneg_right (hs 0).2.2.2.2.2 (by positivity)
    have hg' : (N:ℝ)*(R^u)^d ≤ R^v :=
      (mul_le_mul_of_nonneg_left hslotG hnpos.le).trans hg
    have hgen : ∀ i : Fin (hp.g*hp.s+1),
        (generationWork i.val M (cap M q X)
          (frac (cap M q X) (dynamicPrec (cap M q X) (ξ/2))) : ℝ) ≤ g := by
      intro i
      have ht : i.val ≤ cap M q X := i.isLt.le.trans
        (hashed_fits hM hq hX t (R' t) (D' t) (hDge t)).steps
      have hi : 2/(ξ/2) ≤ R^u := (hs 0).2.2.1.trans hu
      exact (generationWork_bound (show 0 < ξ/2 by positivity)
        ((show (1024:ℝ) ≤ R by linarith only [hR4]).trans hR')
        (hMR.trans hR') (hqR.trans hR') (hXR.trans hR') hi ht).trans
          (pow_le_pow_right₀ (hR1.trans hR') (le_max_right _ _))
    have hna : (N:ℝ) ≤ A := htot.2.1
    rw [hsum] at hU
    obtain ⟨huc,hub,hus,hue⟩ := SpaceSign.hashed_uniform hM hq hX hW0 hWM (R' t) (D' t)
      (hDge t) hR hMR hqR hXR
    have hsrc : spaceFeedbackTrace gen dynamicPrec (W:=W t) hM hq hX t den (ξ/2) G (2*Y) r.hqM_le hec
        w_C w_E (R' t) (D' t) (hDge t) σ U :=
      ⟨⟨huc,hub.trans hBig,hus,hue⟩,fun h => ⟨(hterm h).1, (hterm h).2.trans hBig⟩, g,
        show 0 ≤ g by unfold g; positivity, hg.trans hvG, trees,
        fun i => ⟨hgen i, fun h => htrees i h rfl⟩, hlaw⟩
    rw [hwC,hwE] at hsrc
    refine ⟨U,hsrc,hU.mono (mul_le_mul_of_nonneg_right hna (by positivity)) hg' le_rfl hg', fun ρ => ?_⟩
    refine (hUTV ρ).trans_eq ?_
    have hab : ∀ {β : Type} [Fintype β] (μ : ProbDistribution β)
        (inst : DecidablePred (fun _ : β => false = true)),
        @probEvent β _ μ (fun _ => false = true) inst = 0 := fun _ _ => by unfold probEvent; simp
    rw [hab, zero_add, ← Finset.sum_mul, hsum']
    field_simp
  let cont := fun t => (hfb t).choose
  have hbound := hTb.bind (f:=cont) (fun t => (hfb t).choose_spec.2.1)
  have hsum : R^(2*e) + R^v ≤ R^(max (2*e) v+1) := by
    rw [pow_succ]
    have he := pow_le_pow_right₀ hR1 (le_max_left (2*e) v)
    have hv := pow_le_pow_right₀ hR1 (le_max_right (2*e) v)
    nlinarith only [he,hv,hR4,show 0 ≤ R ^ max (2*e) v by positivity]
  refine ⟨T.bind cont,?_,hbound.mono ?_ (hsum.trans hU) ?_ (hsum.trans hU), fun ρ => ?_⟩
  · have hpg : (rad:ℝ)^e ≤ G := hrad'.trans (pow_le_pow_right₀ hR1 (by omega))
    have hqR' : (2:ℝ)^k_q ≤ R := by simpa only [q, Nat.cast_pow, Nat.cast_ofNat] using hqR
    refine ⟨hM,hq,hKB,hX1,cont,
      (fun _ _ hp hd he => (PublicSchedule.levels_spec hp hd).trans (congrArg peelingLevels he.symm)),
      PublicSchedule.batchSize_spec ..,⟨R,hBig,pilotOrderReady hX1 hR hXR hqR'⟩,
      hpR.trans hpg,hcR.trans hpg,hcache.trans hpg,?_,fun t => ?_⟩
    · rw [hTsrc,hw]
    · exact ⟨hDge t,PublicSchedule.shotData hM hq hX t (R' t) (D' t) (hDge t) hden,
        (hfb t).choose_spec.1⟩
  · unfold spaceRunStageCopies A X K q
    push_cast
    exact le_of_eq (by ring)
  · unfold Y
    exact le_of_eq (mul_assoc _ _ _).symm
  · rw [ResetFreshTree.law_bind]
    unfold spaceTreeIdealK probeSpaceBlockStageProto
    change tvDist _ (AdaptiveBatchProtocol.outputLaw (protoBind _ _)
      (AdaptiveBatchProtocol.iidSupply (ρ ⊗ᴹ^ K))) ≤ ξ
    erw [outputLaw_protoBind]
    refine (tvDist_probBind_snd_le (fun t => (hfb t).choose_spec.2.2 ρ)).trans ?_
    exact (add_le_add ((hTtv ρ).trans (hTV.trans (by linarith only [hξ] : ξ/2/2 ≤ ξ/2))) le_rfl).trans_eq (add_halves ξ)

end WUP.GeneralTomography

