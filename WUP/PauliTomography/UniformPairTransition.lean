import WUP.PauliTomography.UniformPairDispatch
import WUP.PauliTomography.UniformPairOffsets
import WUP.PauliTomography.UniformPairPulse
import WUP.PauliTomography.UniformPairGuard

/-! Finite transition kernels used at both nodes of the retry recursion.
Only the integer rank, batch size and strength exponents are passed to
the observation and prediction programs. -/

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}

open WUP.WeakMeasurement WUP.GeneralTomography
set_option maxHeartbeats 2000000

lemma pairRank_two {a : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 8)
    (hp : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) : 2 ≤ pauliR a := by
  have hR : (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := (pairParams_bounds ha ha_le hp).2.1
  have hge : (2 : ℝ) ≤ (pauliR a : ℝ) := by
    rw [hR, le_div_iff₀ (sq_pos_of_pos ha)]
    nlinarith [ha, ha_le]
  exact_mod_cast hge

noncomputable def online (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (j : Fin (2*rotStep (pauliR a) 1+1))
    (h : Prefix a u db j.val) (k : Target m) := (request a u db p z h j k).result

lemma online_eq (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (j : Fin (2*rotStep (pauliR a) 1+1))
    (h : Prefix a u db j.val) (k : Target m) :
    online a u db p z j h k =
      targetValue u (detPairPred (pairExt a u db p z j h) j) k := by
  refine request_eq p z h (by exact j.isLt.le.trans (by rw [rotStep_one_eq]))
    le_rfl _ ?_ k
  intro l
  funext i
  dsimp only [pairExt, readings]
  rw [dite_eq_left l.isLt]

noncomputable def saved (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (h : Prefix a u db (2*rotStep (pauliR a) 1+1))
    (j : Fin (2*rotStep (pauliR a) 1+1)) (k : Target m) := (request a u db p z h j k).result

lemma saved_eq (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (h : Prefix a u db (2*rotStep (pauliR a) 1+1))
    (j : Fin (2*rotStep (pauliR a) 1+1)) (k : Target m) :
    saved a u db p z h j k =
      targetValue u (detPairPred (readings a u db p z h) j) k :=
  request_eq p z h (by rw [rotStep_one_eq]) j.isLt.le _ (fun _ => rfl) k

noncomputable def transitionStep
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
        (protoBind (protoDepSeq G fun g' => verifReadout (db.circ g') R_trot p_sk p_bits) fun trajs =>
          protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
              let i := (eS.symm q).1
              (WUP.FeedbackInfo.boolToQubit.symm (trajs (db.grp i) (db.posInGrp i)), cells q))
            (offsets (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
  else if hk_lt : k' < 2 * s + 1 then
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    let ask := online a uExp db p_pos z_prev ⟨k',hk_lt⟩ pref
    if k' ≤ s then
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (twoCopyStep (trainPOVM db.P_pos uExp (fun i => ask (.estimate i)) R_trot p_sk)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (WUP.FeedbackInfo.boolToQubit.symm (y (eS.symm q).1), cells q))
              (offsets (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
    else
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (singleCopyStep (verifPOVM db.P_pos uExp (fun i => ask (.field i)) R_trot p_sk)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (WUP.FeedbackInfo.boolToQubit.symm (y (eS.symm q).1), cells q))
              (offsets (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))
  else
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    protoMap (fun f l => f (Fin.cast hB_eq l))
      (protoRepeat B
        (protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) => (false, cells q))
          (offsets (B := 2) S_k (fun _ => exp) (fun _ => M_k) (fun _ => hMk))))

theorem transitionStep_eq
    {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (db : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal) k') :
    transitionStep a uExp db p_pos z_prev R_trot p_sk p_bits k' pref =
      detPairTransitionStepProto pulseSK a uExp db p_pos z_prev R_trot p_sk p_bits k' pref := by
  unfold transitionStep detPairTransitionStepProto
  simp only [offsets_eq, trainPOVM_eq, verifPOVM_eq, verifReadout_eq, online_eq,
    targetValue]
  rfl

noncomputable def build {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (hr : 2 ≤ pauliR a) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal)
      (2 * rotStep (pauliR a) 1 + 1)) : DetPairTrainCircuit n m × DetPairVerifCircuit n m :=
  let r := pauliR a
  let s := rotStep r 1
  let tr := fun j : Fin (256 * r) =>
    saved a uExp db p z h ⟨j.val+1, by have hj := j.isLt; have hs : rotStep (pauliR a) 1 = 256*r := rotStep_one_eq r; have hs' : s = 256*r := hs; omega⟩
  let v := fun j : Fin (256 * r) =>
    saved a uExp db p z h ⟨s+j.val+1, by have hj := j.isLt; have hs : rotStep (pauliR a) 1 = 256*r := rotStep_one_eq r; have hs' : s = 256*r := hs; omega⟩
  (⟨db.P_pos, uExp, r, le_trans (by decide : 1 ≤ 2) hr, fun j i => tr j (.estimate i)⟩,
   ⟨db.P_pos, uExp, false, r, hr, fun j => v j .scalar, fun j i => v j (.field i)⟩)

theorem build_eq {n m G : ℕ} (a : ℝ) (uExp : ℕ)
    (hr : 2 ≤ pauliR a) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal)
      (2 * rotStep (pauliR a) 1 + 1)) :
    build a uExp hr db p z h = detPairTransitionBuildCircuits a uExp hr db p z h := by
  simp only [build, saved_eq, targetValue]
  rfl

noncomputable def transition {n m G : ℕ}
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
    (transitionStep a uExp db p z R_trot p_sk p_bits) (2 * s + 1)) fun h =>
    let cc := build a uExp hr db p z h
    protoBind (protoRepeat V (bellCompare cc.2 R_trot p_sk p_bits)) fun bellOuts =>
      let zNew := fun i => tally (le_max_left 1 _ : 0 < V) (db.P_pos i) bellOuts
      match isFinal with
      | true =>
        protoBind (protoRepeat V (trainReadout cc.1 R_trot p_sk p_bits)) fun trReads =>
          protoMap (fun vReads : Fin V → QubitVec m =>
            let tr := fun i => vote uExp (fun j => trReads j i)
            let v := fun i => vote uExp (fun j => vReads j i)
            let pass := fun i => passed (p i) (zNew i) (tr i) (v i)
            { outVerif := cc.2, outTrain := cc.1, zNew := zNew, passed := pass
              voteSign := fun i => if pass i then some (sign (tr i)) else none })
            (protoRepeat V (verifReadout cc.2 R_trot p_sk p_bits))
      | false =>
        .halt { outVerif := cc.2, outTrain := cc.1, zNew := zNew
                passed := fun i => guard (p i) (zNew i), voteSign := fun _ => none }

theorem transition_eq {n m G : ℕ}
    (_hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) :
    transition _hm aExp uExp E isFinal ha_le db p z R_trot p_sk p_bits =
    detPairTransitionProto pulseSK _hm aExp uExp E isFinal ha_le db p z R_trot p_sk p_bits := by
  have he : ∀ (a : ℝ) (u : ℕ),
      transitionStep a u db p z R_trot p_sk p_bits =
      detPairTransitionStepProto pulseSK a u db p z R_trot p_sk p_bits :=
    fun _ _ => funext fun _ => funext fun _ => transitionStep_eq ..
  have ht : @tally = @bellTallyRat := by
    funext n V hV P ys
    exact tally_eq ..
  cases isFinal <;>
    simp only [transition, detPairTransitionProto, he, build_eq, bellCompare_eq,
      trainReadout_eq, verifReadout_eq, ht, vote_eq, passed_eq, guard_eq, sign_eq]

end WUP.PauliTomography.UniformPair
