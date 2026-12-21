import WUP.PauliTomography.UniformExtraRows


/-! Plug the finite measurements and shot controllers into both training branches.
The equality holds on the entire dependent prefix type, including histories of
zero probability. -/
noncomputable section
namespace WUP.PauliTomography.ExtraCoin
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

def blank (k p : ℕ) : State k p := sramInitState _ _ _ (fun _ => sramZero _)

def measuredFlag {m k : ℕ} (p : ℕ) (x : SlotOutcome m k) (i : Fin m) : Bool :=
  decide (val (sramFinalState (rawFlag k p) (fun _ => false) (flagState (blank k p) x i)) 10 ≠ 0)

lemma measuredFlag_eq {m k : ℕ} (p : ℕ) (x : SlotOutcome m k) (i : Fin m) :
    measuredFlag p x i = WUP.FeedbackInfo.boolToQubit.symm (slotSignBit x i) := by
  rw [measuredFlag, flagState_spec]
  cases WUP.FeedbackInfo.boolToQubit.symm (slotSignBit x i) <;> decide

def savedReadout (synth : UniformFiniteSynth1) {n m : ℕ} (C : DetPauliSavedCircuit n m)
    (hpow : C.k = 2^Nat.clog 2 C.k) (R q p : ℕ) :=
  readout synth C hpow R q (p:=p) (sramInitState _ _ _ (fun _ => sramZero _))
    (fun _ _ _ => blank C.k p)


def transitionStep (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (hpow : dbun.k = 2^Nat.clog 2 dbun.k)
    (R_trot p_sk p_bits : ℕ)
    (fieldFn : ∀ k' : ℕ, DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k' → Fin m → RatPair) :
    ∀ k' : ℕ, DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k' →
      AdaptiveBatchProtocol (QubitVec n)
        (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal k') 2 :=
  let : Nonempty (Fin (4 * dbun.k)) := ⟨⟨0, by have := dbun.hk; omega⟩⟩
  let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
  let u : ℝ := (2 : ℝ) ^ (-(uExp : ℤ))
  let r := pauliR a
  let s := 1 * rotStep r 1
  let B := pauliB a
  let slotExp_u := pauliSlotCountExp m dbun.k uExp
  let L_u := pauliSlotCount m dbun.k u
  have hL_u_eq : L_u = 4 ^ slotExp_u := pauliSlotCount_eq_pow_four_exp dbun.hk
  let cellExp : ∀ k' : ℕ, Fin (oneTransitionS u dbun.toIdeal k') → ℕ := fun k' q =>
    let i := ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1
    (if k' = 0 then (dbun.circ (dbun.grp i)).slotExp else slotExp_u) + (if k' = 0 then dbun.tExp else uExp)
  have hM_pow2 : ∀ k' q, oneTransitionM u dbun.toIdeal k' q = 2 ^ (cellExp k' q) := fun k' q => by
    let i := ((oneTransitionShotEquiv u dbun.toIdeal k').symm q).1
    dsimp only [oneTransitionM, oneTransitionN, cellExp, DetSavedGroupBundle.toIdeal,
      DetPauliSavedCircuit.toIdeal, DetPauliSavedCircuit.L, u]
    split_ifs
    · exact pauliOffsetCellCount_eq_pow2 (dbun.circ (dbun.grp i)).slotExp dbun.tExp
    · rw [pauliSlotCount_eq_pow_four_exp dbun.hk]
      exact pauliOffsetCellCount_eq_pow2 slotExp_u uExp
  let B_fn : ℕ → ℕ := fun k' => if k' = 0 then rotStep r 1 * B else B
  let ShotV : ℕ → Type := fun k' => ∀ q : Fin (oneTransitionS u dbun.toIdeal k'), Bool × Fin (oneTransitionM u dbun.toIdeal k' q)
  fun k' pref =>
    if hk0 : k' = 0 then
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (protoDepSeq G fun g => savedReadout synth (dbun.circ g) (by rw [dbun.hcirc_k]; exact hpow) R_trot p_sk p_bits) fun trajs =>
          protoMap (fun cells q =>
            let it := (oneTransitionShotEquiv u dbun.toIdeal k').symm q
            let slotIdx : Fin (dbun.circ (dbun.grp it.1)).L := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [oneTransitionN, hk0, ↓reduceIte] at hlt; exact hlt⟩
            (measuredFlag p_bits (trajs (dbun.grp it.1) slotIdx) (dbun.posInGrp it.1), cells q))
            (offsets (oneTransitionS u dbun.toIdeal k') (cellExp k')
              (oneTransitionM u dbun.toIdeal k') (hM_pow2 k'))
      protoRepeat (B_fn k') oneShot
    else if hk_lt : k' < s + 1 then
      let oneShot : AdaptiveBatchProtocol (QubitVec n) (ShotV k') 2 :=
        protoBind (singleCopyStep (uniformPOVM synth dbun.hk hpow dbun.P_pos (fieldFn k' pref)
            (pauliTwoLamRat uExp slotExp_u) R_trot p_sk (fun (_ : Fin (4^slotExp_u)) _ => blank dbun.k p_bits))) fun traj =>
          protoMap (fun cells q =>
            let it := (oneTransitionShotEquiv u dbun.toIdeal k').symm q
            let slotIdx : Fin (4 ^ slotExp_u) := ⟨it.2.val, by
              have hlt := it.2.isLt; simp only [oneTransitionN, hk0, ↓reduceIte] at hlt
              exact lt_of_lt_of_eq hlt hL_u_eq⟩
            (measuredFlag p_bits (traj slotIdx) it.1, cells q))
            (offsets (oneTransitionS u dbun.toIdeal k') (cellExp k')
              (oneTransitionM u dbun.toIdeal k') (hM_pow2 k'))
      protoRepeat (B_fn k') oneShot
    else
      protoRepeat (B_fn k') (protoMap (fun cells q => (false, cells q))
        (offsets (oneTransitionS u dbun.toIdeal k') (cellExp k')
          (oneTransitionM u dbun.toIdeal k') (hM_pow2 k')))
def mainRawField {n m G : ℕ} (aExp uExp : ℕ) (db : DetSavedGroupBundle n m G)
    (p z : Fin m → RatPair) (i : Fin m)
    (j : Fin (1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1))
    (pref : DepPrefix (oneTransitionStepV ((2:ℝ)^(-(aExp:ℤ))) ((2:ℝ)^(-(uExp:ℤ))) db.toIdeal) j.val) :
    RatPair :=
  let r := pauliR ((2:ℝ)^(-(aExp:ℤ)))
  let y : Fin (1*(256*r)+1) → RatPair := fun k =>
    if hk : k.val < j.val then
      detReadoutStepRat aExp uExp db p z k.val (depGet k.val hk pref) i
    else RatPair.ofNat 0
  fieldCoeffRat uExp (pathPredRat r 1 y j)

set_option maxHeartbeats 1800000 in
theorem transitionStep_eq (synth : UniformFiniteSynth1) {n m G : ℕ}
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G)
    (hpow : dbun.k = 2^Nat.clog 2 dbun.k) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    (fieldFn : ∀ k' : ℕ, DepPrefix (oneTransitionStepV ((2 : ℝ) ^ (-(aExp : ℤ))) ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal) k' → Fin m → RatPair)
    (hfield : ∀ k' pref i (hk : k' < 1*(256*pauliR ((2:ℝ)^(-(aExp:ℤ))))+1),
      fieldFn k' pref i = mainRawField aExp uExp dbun p_pos_rat z_prev_rat i ⟨k',hk⟩ pref) :
    transitionStep synth aExp uExp dbun hpow R_trot p_sk p_bits fieldFn =
      detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits := by
  funext j pref
  simp only [transitionStep,detOneTransitionStepProto,savedReadout,readout_eq,
    measuredFlag_eq,offsets_eq,uniformPOVM_eq]
  split_ifs with h0 hj
  · rfl
  · rw [show fieldFn j pref = fun i =>
        mainRawField aExp uExp dbun p_pos_rat z_prev_rat i
          ⟨j,by rw [rotStep_one_eq] at hj; exact hj⟩ pref from funext fun i => hfield _ _ i _]
    rfl
  · rfl

end WUP.PauliTomography.ExtraCoin

