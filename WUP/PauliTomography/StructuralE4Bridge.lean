import WUP.PauliTomography.StructuralE4Arithmetic
import WUP.PauliTomography.StructuralE4Pulse

namespace WUP.PauliTomography

open BigOperators Set WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

structure DetPairSavedBundle (n m G : ℕ) where
  tExp : ℕ
  P_pos : Fin m → PauliString n
  mGrp : Fin G → ℕ
  circ : ∀ g : Fin G, DetPairVerifCircuit n (mGrp g)
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hP_eq : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  ht_eq : ∀ g : Fin G, (circ g).uExp = tExp
  hG_pos : 1 ≤ G
  hpos_inj : ∀ i₁ i₂ : Fin m, (hg : grp i₁ = grp i₂) →
    hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

/-- Exact erasure to the ideal `PairSavedBundle n m G`. -/
noncomputable def DetPairSavedBundle.toIdeal {n m G : ℕ} (cbun : DetPairSavedBundle n m G) :
    PairSavedBundle n m G where
  t := (2 : ℝ) ^ (-(cbun.tExp : ℤ))
  ht_pos := by positivity
  P_pos := cbun.P_pos
  mGrp := cbun.mGrp
  circ := fun g => (cbun.circ g).toIdeal
  grp := cbun.grp
  posInGrp := cbun.posInGrp
  hP_eq := cbun.hP_eq
  ht_eq := fun g => by change (2 : ℝ) ^ (-((cbun.circ g).uExp : ℤ)) = _; rw [cbun.ht_eq]
  hG_pos := cbun.hG_pos
  hpos_inj := cbun.hpos_inj

/-- Output of a compiled two-turn PairNoCap transition attempt (`app_full_pair.tex:16–45`). -/
structure DetPairTransitionOut (n m : ℕ) where
  outVerif : DetPairVerifCircuit n m
  outTrain : DetPairTrainCircuit n m
  zNew : Fin m → RatPair
  passed : Fin m → Bool
  voteSign : Fin m → Option Bool

/-- Exact erasure to the ideal `PairTransitionOut n m`. -/
noncomputable def DetPairTransitionOut.toIdeal {n m : ℕ} (out : DetPairTransitionOut n m) :
    PairTransitionOut n m where
  outVerif := out.outVerif.toIdeal
  outTrain := out.outTrain.toIdeal
  zNew := fun i => (out.zNew i).toReal
  passed := out.passed
  voteSign := out.voteSign

set_option maxHeartbeats 2000000

private lemma pairRank_two {a : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 8)
    (hp : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 2 ≤ pauliR a := by
  have hR : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := (pairParams_bounds ha ha_le hp).2.1
  have hge : (2 : ℝ) ≤ (pauliR a : ℝ) := by
    rw [hR, le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith [ha, ha_le]
  exact_mod_cast hge

noncomputable def detPairTransitionStepProto (synth : UniformFiniteSynth1)
    {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (db : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal) k') :
    AdaptiveBatchProtocol (QubitVec n) (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal k') 2 :=
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  let s := rotStep r 1
  let B := pairB a
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / db.toIdeal.t)) else max 1 (Nat.ceil (1 / u))
  let exp := if k' = 0 then db.tExp else uExp
  have hMk : M_k = 2 ^ exp := by
    dsimp only [M_k, exp, DetPairSavedBundle.toIdeal, u]
    split_ifs <;> exact pairOffsetCellCount_eq_pow2 _
  let S_k := ∑ _i : Fin m, (1 : ℕ)
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin S_k :=
    Fintype.equivFinOfCardEq (by simp [S_k, Fintype.card_sigma, Fintype.card_fin])
  if hk0 : k' = 0 then
    have hB_eq : (if k' = 0 then s * B else B) = s * B := ite_eq_left hk0
    protoMap (fun f l => f (Fin.cast hB_eq l))
      (protoRepeat (s * B)
        (protoBind (protoDepSeq G fun g' => (db.circ g').detPairVerifReadoutProto synth R_trot p_sk p_bits) fun trajs =>
          protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
              let i := (eS.symm q).1
              (WUP.FeedbackInfo.boolToQubit.symm (trajs (db.grp i) (db.posInGrp i)), cells q))
            (detOffsetCellsProto (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
  else if hk_lt : k' < 2 * s + 1 then
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    let y_ext : Fin (2 * s + 1) → Fin m → RatPair := fun j i =>
      if hj : j.val < k' then detPairReading a db.tExp uExp db.toIdeal p_pos z_prev j.val (depGet j.val hj pref) i else RatPair.ofNat 0
    let cHat : Fin m → RatPair := detPairPred y_ext ⟨k', hk_lt⟩
    if k' ≤ s then
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (twoCopyStep (detPairTrainPOVM synth db.P_pos uExp cHat R_trot p_sk)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (WUP.FeedbackInfo.boolToQubit.symm (y (eS.symm q).1), cells q))
              (detOffsetCellsProto (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
    else
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (singleCopyStep (detPairVerifPOVM synth db.P_pos uExp (fun i => fieldCoeffRat uExp (cHat i)) R_trot p_sk)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (WUP.FeedbackInfo.boolToQubit.symm (y (eS.symm q).1), cells q))
              (detOffsetCellsProto (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
  else
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    protoMap (fun f l => f (Fin.cast hB_eq l))
      (protoRepeat B
        (protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) => (false, cells q))
          (detOffsetCellsProto (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))

noncomputable def detPairTransitionBuildCircuits {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (hr : 2 ≤ pauliR a) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal)
      (2 * rotStep (pauliR a) 1 + 1)) : DetPairTrainCircuit n m × DetPairVerifCircuit n m :=
  let r := pauliR a
  let s := rotStep r 1
  let y : Fin (2 * s + 1) → Fin m → RatPair := fun k =>
    detPairReading a db.tExp uExp db.toIdeal p z k.val (depGet k.val k.isLt h)
  let tr := fun j : Fin (256 * r) =>
    detPairPred y ⟨j.val + 1, by have := j.isLt; have hs : s = 256 * r := rotStep_one_eq r; omega⟩
  let v := fun j : Fin (256 * r) =>
    detPairPred y ⟨s + j.val + 1, by have := j.isLt; have hs : s = 256 * r := rotStep_one_eq r; omega⟩
  (⟨db.P_pos, uExp, r, le_trans (by decide : 1 ≤ 2) hr, tr⟩,
   ⟨db.P_pos, uExp, false, r, hr, fun j => pairVerifC0Rat uExp (v j),
      fun j i => fieldCoeffRat uExp (v j i)⟩)

private lemma detPairField_bound {m m_max uExp : ℕ} {a t_min u_max : ℝ}
    (ht : 0 < t_min) (hm : m ≤ m_max) (hu : (2 : ℝ) ^ (-(uExp : ℤ)) ≤ u_max)
    (cHat : Fin m → RatPair) (hc : ∀ i, |(cHat i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min) :
    ∑ i : Fin m, |(fieldCoeffRat uExp (cHat i)).toReal| ≤ pairVerifFieldBound a m_max t_min u_max := by
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  have hu0 : 0 < u := by unfold u; positivity
  have husq : u ^ 2 ≤ u_max ^ 2 := pow_le_pow_left₀ hu0.le hu _
  calc _ ≤ ∑ _i : Fin m, (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [fieldCoeffRat_toReal, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16 * u ^ 2)]
          calc 16 * u ^ 2 * |(cHat i).toReal|
              ≤ 16 * u_max ^ 2 * (4 * (pauliS a : ℝ) / t_min) :=
                mul_le_mul (by linarith) (hc i) (abs_nonneg _) (by positivity)
            _ = _ := by ring
       _ = (m : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) := by simp
       _ ≤ (m_max : ℝ) * (64 * u_max ^ 2 * (pauliS a : ℝ) / t_min) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
       _ = pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; ring


def detPairGuard (p z : RatPair) : Bool :=
  (p.divSafe (RatPair.ofNat 2)).leCheck z.abs

lemma detPairGuard_eq (p z : RatPair) :
    detPairGuard p z = decide (p.toReal / 2 ≤ |z.toReal|) := by
  simp [detPairGuard, RatPair.leCheck_eq_decide, RatPair.toReal_divSafe_all, RatPair.toReal_ofNat,
    RatPair.toReal_abs]

def detPairPass (p z tr v : RatPair) : Bool :=
  detPairGuard p z && (RatPair.ofNat 0).ltCheck (tr.mul ((p.divSafe z).mul v))

lemma detPairPass_eq (p z tr v : RatPair) :
    detPairPass p z tr v = decide (p.toReal / 2 ≤ |z.toReal| ∧
      0 < tr.toReal * ((p.toReal / z.toReal) * v.toReal)) := by
  simp [detPairPass, detPairGuard_eq, RatPair.ltCheck_eq_decide, RatPair.toReal_divSafe_all,
    RatPair.toReal_ofNat, RatPair.toReal_mul]

noncomputable def detPairTransitionProto (synth : UniformFiniteSynth1) {n m G : ℕ}
    (_hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) : AdaptiveBatchProtocol (QubitVec n) (DetPairTransitionOut n m) 2 :=
  let a := (2 : ℝ) ^ (-(aExp : ℤ))
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  let s := rotStep (pauliR a) 1
  let V := pauliV a E
  have hr := pairRank_two (by positivity : 0 < a) ha_le ⟨aExp, rfl⟩
  protoBind (depPathBatchProto (pairTransitionStepV a u db.toIdeal)
    (detPairTransitionStepProto synth a uExp db p z R_trot p_sk p_bits) (2 * s + 1)) fun h =>
    let cc := detPairTransitionBuildCircuits a uExp hr db p z h
    protoBind (protoRepeat V (cc.2.detPairBellCompareProto synth R_trot p_sk p_bits)) fun bellOuts =>
      let zNew := fun i => bellTallyRat (le_max_left 1 _ : 0 < V) (db.P_pos i) bellOuts
      match isFinal with
      | true =>
        protoBind (protoRepeat V (cc.1.detPairTrainReadoutProto synth R_trot p_sk p_bits)) fun trReads =>
          protoMap (fun vReads : Fin V → QubitVec m =>
            let tr := fun i => pairVoteMeanRat uExp (fun j => trReads j i)
            let v := fun i => pairVoteMeanRat uExp (fun j => vReads j i)
            let pass := fun i => detPairPass (p i) (zNew i) (tr i) (v i)
            { outVerif := cc.2, outTrain := cc.1, zNew := zNew, passed := pass
              voteSign := fun i => if pass i then some ((RatPair.ofNat 0).leCheck (tr i)) else none })
            (protoRepeat V (cc.2.detPairVerifReadoutProto synth R_trot p_sk p_bits))
      | false =>
        .halt { outVerif := cc.2, outTrain := cc.1, zNew := zNew
                passed := fun i => detPairGuard (p i) (zNew i), voteSign := fun _ => none }

private lemma pairMkVal {α : Type} [Fintype α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a)
    (h1 : ∑ a, f a = 1) (a : α) : (ProbDistribution.mk' f h0 h1 a : ℝ) = f a := rfl

private lemma eqPairTrainCircuit {n m : ℕ} (P : Fin m → PauliString n) (u : ℝ) (hu : 0 < u)
    {l k : ℕ} (h : l = k) (w : ProbDistribution (Fin l)) (w' : ProbDistribution (Fin k))
    (F : Fin l → HermitianMat (QubitVec n × QubitVec n) ℂ)
    (F' : Fin k → HermitianMat (QubitVec n × QubitVec n) ℂ)
    (hw : ∀ j, (w j : ℝ) = (w' (Fin.cast h j) : ℝ))
    (hf : ∀ j, F j = F' (Fin.cast h j)) :
    (⟨P, u, hu, l, w, F⟩ : PairTrainCircuit n m) = ⟨P, u, hu, k, w', F'⟩ := by
  subst h
  congr 1
  · ext j; exact hw j
  · funext j; exact hf j

private lemma eqPairVerifCircuit {n m : ℕ} (P : Fin m → PauliString n) (u : ℝ) (hu : 0 < u)
    {l k : ℕ} (h : l = k) (w : ProbDistribution (Fin l)) (w' : ProbDistribution (Fin k))
    (F : Fin l → HermitianMat (QubitVec n) ℂ)
    (F' : Fin k → HermitianMat (QubitVec n) ℂ)
    (hw : ∀ j, (w j : ℝ) = (w' (Fin.cast h j) : ℝ))
    (hf : ∀ j, F j = F' (Fin.cast h j)) :
    (⟨P, u, hu, l, w, F⟩ : PairVerifCircuit n m) = ⟨P, u, hu, k, w', F'⟩ := by
  subst h
  congr 1
  · ext j; exact hw j
  · funext j; exact hf j

private lemma detPairBuild_spec {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (ha : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (hd0 : ∀ i : Fin m, |(p i).toReal / (z i).toReal| ≤ 2)
    {m_max : ℕ} (hm : m ≤ m_max) {t_min u_max : ℝ} (ht : 0 < t_min)
    (hb : t_min ≤ db.toIdeal.t) (hu : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (hu' : (2 : ℝ) ^ (-(uExp : ℤ)) ≤ u_max)
    (h : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal)
      (2 * rotStep (pauliR a) 1 + 1)) :
    let cc := detPairTransitionBuildCircuits a uExp (pairRank_two ha ha_le ha_pow) db p z h
    let ic := pairTransitionBuildCircuits a ((2 : ℝ) ^ (-(uExp : ℤ))) (by positivity) ha ha_le ha_pow
      db.toIdeal (fun i => (p i).toReal) (fun i => (z i).toReal) h
    (cc.1.toIdeal = ic.1 ∧ cc.2.toIdeal = ic.2) ∧
    (∀ j i, |(cc.1.cHat j i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min) ∧
    (∀ j, ∑ i : Fin m, |(cc.2.cF j i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max) := by
  intro cc ic
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  let s := rotStep r 1
  have hs : 256 * r = s := (rotStep_one_eq r).symm
  have hr : 2 ≤ r := pairRank_two ha ha_le ha_pow
  let Y : Fin (2 * s + 1) → Fin m → RatPair := fun k =>
    detPairReading a db.tExp uExp db.toIdeal p z k.val (depGet k.val k.isLt h)
  let y : Fin (2 * s + 1) → Fin m → ℝ := fun k =>
    pairStepReading a u db.toIdeal (fun i => (p i).toReal) (fun i => (z i).toReal)
      k.val (depGet k.val k.isLt h)
  have hpred := detPairPred_toReal hr Y y (fun k i => detPairReading_toReal a db.tExp uExp
    db.toIdeal rfl p z k.val (depGet k.val k.isLt h) i)
  have hbound : ∀ j : Fin (2 * s + 1), 0 < j.val → ∀ i,
      |(detPairPred Y j i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min := by
    intro j hj i
    rw [show (detPairPred Y j i).toReal = _ from congrFun (hpred j hj) i]
    exact pairFeedback_full_cHat_abs_le a u db.toIdeal _ _ hd0 hr ht hb hu h j hj i
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine eqPairTrainCircuit db.P_pos u (by unfold u; positivity) hs _ _ _ _ (fun j => ?_) (fun j => ?_)
    · rfl
    · exact congrArg (pairLossField db.P_pos u) (hpred ⟨j.val + 1, by omega⟩ (by simp))
  · refine eqPairVerifCircuit db.P_pos u (by unfold u; positivity) hs _ _ _ _ (fun j => ?_) (fun j => ?_)
    · change ((probMap (Fin.cast rfl) (wVIdealDist r hr)) j : ℝ) = _
      rw [probMap_apply]
      have hf : Finset.univ.filter (fun x : Fin (256 * r) => Fin.cast rfl x = j) = {j} := by
        ext x; simp
      rw [hf, Finset.sum_singleton]
      rfl
    · let k : Fin (2 * s + 1) := ⟨s + j.val + 1, by omega⟩
      change (pairVerifC0Rat uExp (detPairPred Y k)).toReal • (1 : HermitianMat (QubitVec n) ℂ) +
        (∑ i : Fin m, (fieldCoeffRat uExp (detPairPred Y k i)).toReal • pauliHerm (db.P_pos i)) =
          singleLossField db.P_pos u (pathPred (rotp r 2 1) y k)
      rw [← hpred k (by unfold k; simp), singleLossField_eq_const_add_lin, pairVerifC0Rat_toReal]
      simp only [fieldCoeffRat_toReal, u]
  · intro j i
    have hj : j.val < 256 * r := j.isLt
    exact hbound ⟨j.val + 1, by omega⟩ (by simp) i
  · intro j
    have hj : j.val < 256 * r := j.isLt
    exact detPairField_bound ht hm hu' _ (hbound ⟨s + j.val + 1, by omega⟩ (by simp))

theorem detPairTransitionProto_copies (synth : UniformFiniteSynth1)
    {n m G : ℕ} (hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha_le : ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ 1 / 8)
    (cbun : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let P := detPairTransitionProto synth hm aExp uExp E isFinal ha_le cbun p_pos z_prev R_trot p_sk p_bits
    let copyCap : ℕ := (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E
    (∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ copyCap) := by
  intro a P copyCap τ
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  unfold P at τ
  let s := rotStep (pauliR a) 1
  let B := pairB a
  have hstep_cap : ∀ (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u cbun.toIdeal) k')
      (τs : AdaptiveBatchProtocol.Transcript (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits k' pref)),
      AdaptiveBatchProtocol.transcriptCopies τs ≤
        if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B := by
    intro k' pref τs
    unfold detPairTransitionStepProto at τs
    by_cases hk0 : k' = 0
    · simp only [hk0, ↓reduceIte]
      have h1 : AdaptiveBatchProtocol.transcriptCopies τs ≤ (s * B) * G := by
        refine transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, ↓reduceDIte]; rfl) ((s * B) * G) (fun τ' => ?_) τs
        rw [protoMap_transcriptCopies]
        refine protoRepeat_copies_le (s * B) _ (C := G) (fun τ1 => ?_) _
        refine (protoBind_transcriptCopies_le _ _ (C₁ := G) (C₂ := 0) (fun τseq => ?_) (fun _ τoff => ?_) τ1).trans_eq (Nat.add_zero G)
        · exact (protoDepSeq_copies_le G (fun g' => (cbun.circ g').detPairVerifReadoutProto synth R_trot p_sk p_bits) (fun _ => 1)
            (fun g' τg => (cbun.circ g').detPairVerifReadoutProto_copies synth R_trot p_sk p_bits τg) τseq).trans_eq (by simp)
        · rw [protoMap_transcriptCopies]; exact (detOffsetCellsProto_copies _ _ _ _ _).le
      rw [mul_comm]; exact h1
    · by_cases hk_lt : k' < 2 * s + 1
      · by_cases hks : k' ≤ s
        · simp only [hk0, hks, ↓reduceIte]
          have hlt' : k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
          have hle' : k' ≤ rotStep (pauliR a) 1 := hks
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', hle', ↓reduceDIte, ↓reduceIte]; rfl) (B * 2) (fun τ' => ?_) τs).trans_eq (mul_comm B 2)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 2) (fun τ1 => ?_) _
          refine (protoBind_transcriptCopies_le _ _ (C₁ := 2) (C₂ := 0) (fun τw => (twoCopyStep_copies _ τw).le)
            (fun _ τoff => by rw [protoMap_transcriptCopies]; exact (detOffsetCellsProto_copies _ _ _ _ _).le) τ1).trans_eq (Nat.add_zero 2)
        · simp only [hk0, hks, ↓reduceIte]
          have hlt' : k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
          have hle' : ¬ k' ≤ rotStep (pauliR a) 1 := hks
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', hle', ↓reduceDIte, ↓reduceIte]; rfl) (B * 1) (fun τ' => ?_) τs).trans_eq (mul_one B)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 1) (fun τ1 => ?_) _
          refine (protoBind_transcriptCopies_le _ _ (C₁ := 1) (C₂ := 0) (fun τw => (singleCopyStep_copies _ τw).le)
            (fun _ τoff => by rw [protoMap_transcriptCopies]; exact (detOffsetCellsProto_copies _ _ _ _ _).le) τ1).trans_eq (Nat.add_zero 1)
      · simp only [hk0, ↓reduceIte]
        have hlt' : ¬ k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
        have h0 : AdaptiveBatchProtocol.transcriptCopies τs ≤ 0 := by
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', ↓reduceDIte]; rfl) (B * 0) (fun τ' => ?_) τs).trans_eq (mul_zero B)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 0) (fun τ1 => by
            rw [protoMap_transcriptCopies]; exact (detOffsetCellsProto_copies _ _ _ _ _).le) _
        exact h0.trans (Nat.zero_le _)
  have htrain_cap : ∀ τh : AdaptiveBatchProtocol.Transcript (depPathBatchProto (pairTransitionStepV a u cbun.toIdeal)
      (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits) (2 * s + 1)),
      AdaptiveBatchProtocol.transcriptCopies τh ≤ (G + 3) * pairN a := fun τh => by
    have hsum := depPathBatchProto_copies_le (pairTransitionStepV a u cbun.toIdeal)
      (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits)
      (fun k' => if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B) hstep_cap (2 * s + 1) τh
    have heval : ∑ k' : Fin (2 * s + 1), (if k'.val = 0 then G * (s * B) else if k'.val ≤ s then 2 * B else B) =
        (G + 3) * (s * B) := by
      rw [Fin.sum_univ_succ]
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
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum.trans_eq heval
  unfold detPairTransitionProto at τ
  refine (protoBind_transcriptCopies_le _ _ (C₁ := (G + 3) * pairN a) (C₂ := (if isFinal then 5 else 2) * pauliV a E) htrain_cap (fun _ τb => ?_) τ).trans_eq rfl
  refine (protoBind_transcriptCopies_le _ _ (C₁ := 2 * pauliV a E) (C₂ := (if isFinal then 3 else 0) * pauliV a E)
    (fun τrep => (protoRepeat_copies_le (pauliV a E) _ (C := 2) (fun τ1 => DetPairVerifCircuit.detPairBellCompareProto_copies synth _ R_trot p_sk p_bits τ1) τrep).trans_eq (mul_comm _ 2))
    (fun _ τf => ?_) τb).trans_eq (by
      cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte]; ring)
  cases isFinal
  · cases τf; exact Nat.zero_le _
  · refine (protoBind_transcriptCopies_le _ _ (C₁ := 2 * pauliV a E) (C₂ := pauliV a E)
      (fun τtr => (protoRepeat_copies_le (pauliV a E) _ (C := 2) (fun τ1 => DetPairTrainCircuit.detPairTrainReadoutProto_copies synth _ R_trot p_sk p_bits τ1) τtr).trans_eq (mul_comm _ 2))
      (fun _ τv => by
        rw [protoMap_transcriptCopies]
        exact (protoRepeat_copies_le (pauliV a E) _ (C := 1) (fun τ1 => DetPairVerifCircuit.detPairVerifReadoutProto_copies synth _ R_trot p_sk p_bits τ1) _).trans_eq (mul_one _))
      τf).trans_eq (by simp; ring)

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

private lemma protoRepeat_id {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    {P₁ P₂ : AdaptiveBatchProtocol d Out B}
    {sup : AdaptiveBatchProtocol.BatchSupply d B} {ε : ℝ}
    (h : ProtoOutTVLe id P₁ P₂ sup ε) (N : ℕ) :
    ProtoOutTVLe id (protoRepeat N P₁) (protoRepeat N P₂) sup ((N : ℝ) * ε) :=
  ProtoOutTVLe.protoRepeat h N

private lemma detPairTransitionStep_tv (synth : UniformFiniteSynth1)
    {n m G : ℕ} (aExp uExp : ℕ)
    (ha_le : ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ 1 / 8)
    (cbun : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {α_pulse : ℝ} (hα : 0 < α_pulse)
    (hd0 : ∀ i : Fin m, |(p_pos i).toReal / (z_prev i).toReal| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max) (hmGrp_le : ∀ g : Fin G, cbun.mGrp g ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.toIdeal.t) (ht_u : t_min ≤ ((2 : ℝ) ^ (-(uExp : ℤ))))
    (hu_bun : cbun.toIdeal.t ≤ u_max) (hu_u : ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hcF_bun : ∀ (g : Fin G) (l : Fin (cbun.circ g).L_mix),
      ∑ i : Fin (cbun.mGrp g), |((cbun.circ g).cF l i).toReal| ≤ pairVerifFieldBound ((2 : ℝ) ^ (-(aExp : ℤ))) m_max t_min u_max)
    (hD2 : (pairPulseD ((2 : ℝ) ^ (-(aExp : ℤ))) m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2)
    (ρ : MState (QubitVec n)) (k' : ℕ)
    (pref : DepPrefix (pairTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) cbun.toIdeal) k') :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := (2 : ℝ) ^ (-(uExp : ℤ))
    ProtoOutTVLe id
      (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits k' pref)
      (pairTransitionStepProto a u cbun.toIdeal (fun i => (p_pos i).toReal) (fun i => (z_prev i).toReal) k' pref)
      (AdaptiveBatchProtocol.iidSupply ρ)
      (((if k' = 0 then G * (rotStep (pauliR a) 1 * pairB a)
        else if k' ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a : ℕ) : ℝ) *
        pairCopyTVErr a m_max t_min u_max α_pulse p_bits) := by
  intro a u
  let err_copy := pairCopyTVErr a m_max t_min u_max α_pulse p_bits
  let sup := AdaptiveBatchProtocol.iidSupply (B := 2) ρ
  have hu : 0 < u := by unfold u; positivity
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  have hmix : (pauliS a : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse ≤ err_copy := by
    unfold err_copy pairCopyTVErr
    gcongr
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right hDf_nn)) (le_add_of_nonneg_right (by positivity))
  have hαc : α_pulse ≤ err_copy := le_trans (le_add_of_nonneg_left (by positivity)) hmix
  have herr : 0 ≤ err_copy := hα.le.trans hαc
  unfold detPairTransitionStepProto pairTransitionStepProto
  by_cases hk0 : k' = 0
  · simp only [hk0, ↓reduceDIte, ↓reduceIte]
    refine ProtoOutTVLe.mono
      (ε₁ := ((rotStep (pauliR a) 1 * pairB a : ℕ) : ℝ) * ((G : ℝ) * err_copy)) ?_
      (by push_cast; ring_nf; exact le_rfl)
    refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
    refine protoRepeat_id ?_ (rotStep (pauliR a) 1 * pairB a)
    refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id)
      (ProtoOutTVLe.protoDepSeq G (fun _ => id) _ _ sup
        (fun g' => ((cbun.circ g').L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse)
        (fun g' => (cbun.circ g').detPairVerifReadoutProto_tv synth R_trot p_sk p_bits hR hp ht_min_pos
          (hmGrp_le g') (by
            unfold DetPairVerifCircuit.u
            rw [cbun.ht_eq]
            exact hu_bun) (hcF_bun g') hD2 hsyn ρ))
      (fun _ => by
        exact ProtoOutTVLe.protoMap (π := id) (π' := id)
          (detOffsetCellsProto_tv_zero _ _ _ _ _ sup) (fun _ => rfl))).mono ?_
    have hdep_le : ∑ g' : Fin G, (((cbun.circ g').L_mix : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) ≤
        (G : ℝ) * ((pauliS a : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) := by
      calc _ ≤ ∑ _g' : Fin G, ((pauliS a : ℝ) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse) :=
            Finset.sum_le_sum fun g' _ => by
              have hLg : ((cbun.circ g').L_mix : ℝ) ≤ (pauliS a : ℝ) := Nat.cast_le.mpr (hL_bun g')
              exact add_le_add (mul_le_mul_of_nonneg_right hLg (by positivity)) le_rfl
        _ = _ := by simp; ring
    rw [add_zero]
    exact hdep_le.trans (mul_le_mul_of_nonneg_left hmix (by positivity))
  · by_cases hk_lt : k' < 2 * rotStep (pauliR a) 1 + 1
    · have hr := pairRank_two (by unfold a; positivity : 0 < a) ha_le ⟨aExp, rfl⟩
      let Y : Fin (2 * rotStep (pauliR a) 1 + 1) → Fin m → RatPair := fun j i =>
        if hj : j.val < k' then detPairReading a cbun.tExp uExp cbun.toIdeal p_pos z_prev j.val
          (depGet j.val hj pref) i else RatPair.ofNat 0
      let y : Fin (2 * rotStep (pauliR a) 1 + 1) → Fin m → ℝ := fun j i =>
        if hj : j.val < k' then pairStepReading a u cbun.toIdeal (fun i => (p_pos i).toReal)
          (fun i => (z_prev i).toReal) j.val (depGet j.val hj pref) i else 0
      let C := detPairPred Y ⟨k', hk_lt⟩
      have heq : (fun i => (C i).toReal) = pathPred (rotp (pauliR a) 2 1) y ⟨k', hk_lt⟩ := by
        refine detPairPred_toReal hr Y y ?_ _ (by dsimp; omega)
        intro j i
        dsimp only [Y, y]
        split_ifs
        · exact detPairReading_toReal _ _ _ _ rfl _ _ _ _ _
        · simp [RatPair.toReal_ofNat]
      have hc : ∀ i, |(C i).toReal| ≤ 4 * (pauliS a : ℝ) / t_min := fun i => by
        rw [show (C i).toReal = _ from congrFun heq i]
        exact pairFeedback_cHat_abs_le a u cbun.toIdeal _ _ hd0 hr ht_min_pos ht_bun ht_u
          k' (by omega) hk_lt pref i
      by_cases hks : k' ≤ rotStep (pauliR a) 1
      · simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]
        refine ProtoOutTVLe.mono (ε₁ := (pairB a : ℝ) * (2 * err_copy)) ?_
          (by push_cast; ring_nf; exact le_rfl)
        refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) (ε₁ := α_pulse) ?_ (fun _ => by
          exact ProtoOutTVLe.protoMap (π := id) (π' := id)
            (detOffsetCellsProto_tv_zero _ _ _ _ _ sup) (fun _ => rfl))).mono ?_
        · refine ProtoOutTVLe.of_tvDist ?_
          rw [twoCopyStep_outputLaw, twoCopyStep_outputLaw]
          rw [← heq]
          exact detPairTrainPOVM_tv synth cbun.P_pos uExp C R_trot p_sk hR hp ht_min_pos hm_le hu_u hc hD2 hsyn (ρ ⊗ᴹ ρ)
        · linarith
      · simp only [hk0, hk_lt, hks, ↓reduceDIte, ↓reduceIte]
        refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        refine (ProtoOutTVLe.protoBindVal (πα := id) (πβ := id) (ε₁ := α_pulse) ?_ (fun _ => by
          exact ProtoOutTVLe.protoMap (π := id) (π' := id)
            (detOffsetCellsProto_tv_zero _ _ _ _ _ sup) (fun _ => rfl))).mono ?_
        · refine ProtoOutTVLe.of_tvDist ?_
          rw [singleCopyStep_outputLaw, singleCopyStep_outputLaw, singleLossField_eq_const_add_lin]
          have htv := detPairVerifPOVM_tv synth cbun.P_pos uExp _ R_trot p_sk hR hp ht_min_pos hm_le hu_u
            (detPairField_bound ht_min_pos hm_le hu_u C hc) hD2 hsyn
          simp only [fieldCoeffRat_toReal] at htv
          rw [← heq]
          exact htv _ ρ
        · linarith
    · simp only [hk0, hk_lt, ↓reduceDIte, ↓reduceIte]
      refine ProtoOutTVLe.mono (ε₁ := (pairB a : ℝ) * err_copy) ?_ ?_
      · refine ProtoOutTVLe.protoMap (π := id) (π' := id) ?_ (fun _ => rfl)
        refine protoRepeat_id ?_ (pairB a)
        refine ProtoOutTVLe.mono ?_ herr
        exact ProtoOutTVLe.protoMap (π := id) (π' := id)
          (detOffsetCellsProto_tv_zero _ _ _ _ _ sup) (fun _ => rfl)
      · have herr_nn : 0 ≤ err_copy := by dsimp only [err_copy, pairCopyTVErr]; positivity
        refine mul_le_mul_of_nonneg_right ?_ herr_nn
        split_ifs <;> exact_mod_cast (by omega : pairB a ≤ _)

theorem detPairTransitionProto_spec (synth : UniformFiniteSynth1)
    {n m G : ℕ} (hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha_le : ((2 : ℝ) ^ (-(aExp : ℤ))) ≤ 1 / 8)
    (cbun : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {α_pulse : ℝ} (hα : 0 < α_pulse)
    (hd0 : ∀ i : Fin m, |(p_pos i).toReal / (z_prev i).toReal| ≤ 2)
    {m_max : ℕ} (hm_le : m ≤ m_max) (hmGrp_le : ∀ g : Fin G, cbun.mGrp g ≤ m_max)
    {t_min u_max : ℝ} (ht_min_pos : 0 < t_min)
    (ht_bun : t_min ≤ cbun.toIdeal.t) (ht_u : t_min ≤ ((2 : ℝ) ^ (-(uExp : ℤ))))
    (hu_bun : cbun.toIdeal.t ≤ u_max) (hu_u : ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ u_max)
    (hL_bun : ∀ g : Fin G, (cbun.circ g).L_mix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hcF_bun : ∀ (g : Fin G) (l : Fin (cbun.circ g).L_mix),
      ∑ i : Fin (cbun.mGrp g), |((cbun.circ g).cF l i).toReal| ≤ pairVerifFieldBound ((2 : ℝ) ^ (-(aExp : ℤ))) m_max t_min u_max)
    (hD2 : (pairPulseD ((2 : ℝ) ^ (-(aExp : ℤ))) m_max t_min u_max) ^ 2 / (2 * (R_trot : ℝ)) ≤ α_pulse / 2)
    (hsyn : (R_trot : ℝ) * ((6 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_pulse / 2) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let u := (2 : ℝ) ^ (-(uExp : ℤ))
    let P := detPairTransitionProto synth hm aExp uExp E isFinal ha_le cbun p_pos z_prev R_trot p_sk p_bits
    let copyCap : ℕ := (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E
    (∀ τ : P.Transcript, AdaptiveBatchProtocol.transcriptCopies τ ≤ copyCap) ∧
    (∀ τ : P.Transcript,
      let out := AdaptiveBatchProtocol.transcriptOut τ
      out.outVerif.uExp = uExp ∧
      out.outVerif.P_pos = cbun.P_pos ∧
      out.outVerif.L_mix ≤ pauliS a ∧
      (∀ l : Fin out.outVerif.L_mix,
        ∑ i : Fin m, |(out.outVerif.cF l i).toReal| ≤ pairVerifFieldBound a m_max t_min u_max) ∧
      (isFinal = true → ∀ i : Fin m, (out.voteSign i).isSome ↔ out.passed i = true) ∧
      (∀ q : Fin m, out.passed q = true → (p_pos q).toReal / 2 ≤ |(out.zNew q).toReal|) ∧
      (∀ q₁ q₂ : Fin m, cbun.P_pos q₁ = cbun.P_pos q₂ → out.zNew q₁ = out.zNew q₂)) ∧
    (∀ ρ : MState (QubitVec n),
      ProtoOutTVLe DetPairTransitionOut.toIdeal P
        (pairTransitionProto a u (by positivity) E isFinal (by positivity) ha_le ⟨aExp, rfl⟩ cbun.toIdeal (fun i => (p_pos i).toReal) (fun i => (z_prev i).toReal))
        (AdaptiveBatchProtocol.iidSupply ρ)
        ((copyCap : ℝ) * pairCopyTVErr a m_max t_min u_max α_pulse p_bits)) := by
  intro a u P copyCap
  have ha_pos : 0 < a := by unfold a; positivity
  have hu : 0 < u := by unfold u; positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
  have hs : 256 * pauliR a = pauliS a := (rotStep_one_eq _).symm
  refine ⟨detPairTransitionProto_copies synth hm aExp uExp E isFinal ha_le cbun p_pos z_prev
    R_trot p_sk p_bits, ?_, ?_⟩
  · intro τ
    unfold P detPairTransitionProto at τ ⊢
    obtain ⟨τh, τ1, h1⟩ := protoBind_transcriptOut_exists _ _ τ
    obtain ⟨τb, τ2, h2⟩ := protoBind_transcriptOut_exists _ _ τ1
    have hbd := (detPairBuild_spec a uExp ha_pos ha_le ha_pow cbun p_pos z_prev hd0
      hm_le ht_min_pos ht_bun ht_u hu_u (AdaptiveBatchProtocol.transcriptOut τh)).2.2
    cases isFinal
    · dsimp only; rw [h1, h2]; cases τ2
      refine ⟨rfl, rfl, hs.le, hbd, fun h => Bool.noConfusion h, ?_, ?_⟩
      · intro q h
        exact of_decide_eq_true ((detPairGuard_eq _ _).symm.trans h)
      · intro q₁ q₂ he
        dsimp only [AdaptiveBatchProtocol.transcriptOut]
        rw [he]
    · obtain ⟨τtr, τv, h3⟩ := protoBind_transcriptOut_exists _ _ τ2
      obtain ⟨τvr, h4⟩ := protoMap_transcriptOut_exists _ _ τv
      dsimp only; rw [h1, h2, h3, h4]
      refine ⟨rfl, rfl, hs.le, hbd, ?_, ?_, ?_⟩
      · intro _ i
        dsimp only
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => rfl⟩
        · exact ⟨fun hc => Bool.noConfusion hc, fun hh => absurd hh h⟩
      · intro q h
        dsimp only at h
        rw [detPairPass_eq, decide_eq_true_eq] at h
        exact h.1
      · intro q₁ q₂ he
        dsimp only
        rw [he]
  intro ρ
  unfold P copyCap
  let pR := fun i => (p_pos i).toReal
  let zR := fun i => (z_prev i).toReal
  let err_copy := pairCopyTVErr a m_max t_min u_max α_pulse p_bits
  let sup := AdaptiveBatchProtocol.iidSupply (B := 2) ρ
  have hu_max_pos : 0 < u_max := lt_of_lt_of_le hu hu_u
  have hDf_nn : 0 ≤ pairVerifFieldBound a m_max t_min u_max := by unfold pairVerifFieldBound; positivity
  have hpath_tv : ProtoOutTVLe id
      (depPathBatchProto (pairTransitionStepV a u cbun.toIdeal)
        (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits)
        (2 * rotStep (pauliR a) 1 + 1))
      (depPathBatchProto (pairTransitionStepV a u cbun.toIdeal)
        (pairTransitionStepProto a u cbun.toIdeal pR zR)
        (2 * rotStep (pauliR a) 1 + 1)) sup
      ((((G + 3) * pairN a : ℕ) : ℝ) * err_copy) := by
    refine (ProtoOutTVLe.depPathBatchProto (pairTransitionStepV a u cbun.toIdeal) _ _ sup
      (fun k' => (((if k' = 0 then G * (rotStep (pauliR a) 1 * pairB a)
        else if k' ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a : ℕ) : ℝ) * err_copy))
      (detPairTransitionStep_tv synth aExp uExp ha_le cbun p_pos z_prev R_trot p_sk p_bits hR hp hα hd0
        hm_le hmGrp_le ht_min_pos ht_bun ht_u hu_bun hu_u hL_bun hcF_bun hD2 hsyn ρ)
      (2 * rotStep (pauliR a) 1 + 1)).mono ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, pairTransition_step_sum_eval (rotStep (pauliR a) 1) G (pairB a)]
    rfl
  unfold detPairTransitionProto pairTransitionProto
  dsimp only
  refine ProtoOutTVLe.mono
    (ε₁ := (((G + 3) * pairN a : ℕ) : ℝ) * err_copy +
      (((if isFinal then 5 else 2) * pauliV a E : ℕ) : ℝ) * err_copy)
    ?_ ?_
  · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := DetPairTransitionOut.toIdeal) hpath_tv (fun h => ?_)
    have hspec := detPairBuild_spec a uExp ha_pos ha_le ha_pow cbun p_pos z_prev hd0
      hm_le ht_min_pos ht_bun ht_u hu_u h
    let cc := detPairTransitionBuildCircuits a uExp (pairRank_two ha_pos ha_le ha_pow) cbun p_pos z_prev h
    let idc := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow cbun.toIdeal pR zR h
    have hid : cc.1.toIdeal = idc.1 ∧ cc.2.toIdeal = idc.2 := hspec.1
    have hbd := hspec.2
    have hbell_tv : ProtoOutTVLe id
        (protoRepeat (pauliV a E) (cc.2.detPairBellCompareProto synth R_trot p_sk p_bits))
        (protoRepeat (pauliV a E) idc.2.bellCompareProto) sup (((2 * pauliV a E : ℕ) : ℝ) * err_copy) := by
      have h1 := cc.2.detPairBellCompareProto_tv synth R_trot p_sk p_bits hR hp ht_min_pos hm_le hu_u hbd.2 hD2 hsyn ρ
      rw [hid.2] at h1
      have h1' : ProtoOutTVLe id (cc.2.detPairBellCompareProto synth R_trot p_sk p_bits)
          idc.2.bellCompareProto sup (2 * err_copy) := by
        refine h1.mono ?_
        dsimp only [err_copy, pairCopyTVErr]
        have hL_eq : (cc.2.L_mix : ℝ) = (pauliS a : ℝ) := congrArg Nat.cast hs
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
    · refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := DetPairTransitionOut.toIdeal) hbell_tv (fun bellOuts => ?_)
      have hbell (i : Fin m) := bellTallyRat_toReal (le_max_left 1 _ : 0 < pauliV a E) (cbun.P_pos i) bellOuts
      cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul]
        change ProtoOutTVLe DetPairTransitionOut.toIdeal (.halt _) (.halt _) sup 0
        intro f _ _
        rw [halt_probExpect (f := fun o : DetPairTransitionOut n m => f o.toIdeal), halt_probExpect]
        dsimp only [id]
        simp only [DetPairTransitionOut.toIdeal, detPairGuard_eq, hbell]
        have h1 := hid.1
        have h2 := hid.2
        dsimp only [cc, idc] at h1 h2
        rw [h1, h2]
        simp [pR, zR, DetPairSavedBundle.toIdeal]
      · simp only [↓reduceIte]
        have htr_tv : ProtoOutTVLe id
            (protoRepeat (pauliV a E) (cc.1.detPairTrainReadoutProto synth R_trot p_sk p_bits))
            (protoRepeat (pauliV a E) idc.1.readoutProto) sup (((2 * pauliV a E : ℕ) : ℝ) * err_copy) := by
          have h1 := cc.1.detPairTrainReadoutProto_tv synth R_trot p_sk p_bits hR hp ht_min_pos hm_le hu_u hbd.1 hD2 hsyn ρ
          rw [hid.1] at h1
          have h1' : ProtoOutTVLe id (cc.1.detPairTrainReadoutProto synth R_trot p_sk p_bits)
              idc.1.readoutProto sup (2 * err_copy) := by
            refine h1.mono ?_
            dsimp only [err_copy, pairCopyTVErr]
            have hL_eq : (cc.1.L_mix : ℝ) = (pauliS a : ℝ) := congrArg Nat.cast hs
            rw [hL_eq]
            have hnn : 0 ≤ ((m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
            have herr_nn : 0 ≤ ((pauliS a : ℝ) + (m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) + α_pulse := by positivity
            nlinarith
          refine (protoRepeat_id h1' (pauliV a E)).mono ?_
          push_cast; ring_nf; exact le_rfl
        have hv_tv : ProtoOutTVLe id
            (protoRepeat (pauliV a E) (cc.2.detPairVerifReadoutProto synth R_trot p_sk p_bits))
            (protoRepeat (pauliV a E) idc.2.readoutProto) sup ((pauliV a E : ℝ) * err_copy) := by
          have h1 := cc.2.detPairVerifReadoutProto_tv synth R_trot p_sk p_bits hR hp ht_min_pos hm_le hu_u hbd.2 hD2 hsyn ρ
          rw [hid.2] at h1
          have h1' : ProtoOutTVLe id (cc.2.detPairVerifReadoutProto synth R_trot p_sk p_bits)
              idc.2.readoutProto sup err_copy := by
            refine h1.mono ?_
            dsimp only [err_copy, pairCopyTVErr]
            have hL_eq : (cc.2.L_mix : ℝ) = (pauliS a : ℝ) := congrArg Nat.cast hs
            rw [hL_eq]
            have hnn : 0 ≤ ((m_max : ℝ) * (max 1 (Nat.ceil (1 / t_min)) : ℝ) +
                pairVerifFieldBound a m_max t_min u_max + u_max * (m_max : ℝ) / 2) * (2 : ℝ) ^ (-(p_bits : ℝ)) := by positivity
            nlinarith
          exact protoRepeat_id h1' (pauliV a E)
        refine ProtoOutTVLe.mono
          (ε₁ := ((2 * pauliV a E : ℕ) : ℝ) * err_copy + (pauliV a E : ℝ) * err_copy) ?_
          (by push_cast; ring_nf; exact le_rfl)
        refine ProtoOutTVLe.protoBindVal (πα := id) (πβ := DetPairTransitionOut.toIdeal) htr_tv (fun trReads => ?_)
        exact ProtoOutTVLe.protoMap (π := id) (π' := DetPairTransitionOut.toIdeal) hv_tv (fun vReads => by
          simp only [DetPairTransitionOut.toIdeal, id, detPairPass_eq, hbell,
            pairVoteMeanRat_toReal, RatPair.leCheck_eq_decide, RatPair.toReal_ofNat, Nat.cast_zero]
          rw [hid.1, hid.2]
          rfl)
    · cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]; exact le_rfl
      · simp only [↓reduceIte]; push_cast; ring_nf; exact le_rfl
  · dsimp only [err_copy]
    cases isFinal
    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring_nf; exact le_rfl
    · simp only [↓reduceIte]; push_cast; ring_nf; exact le_rfl

end WUP.PauliTomography
