import WUP.PauliTomography.StructuralE4Bridge
import WUP.PauliTomography.StructuralE4PulseReset
import WUP.PauliTomography.StructuralOffsetCert

/-! Physical reset certificate for the two-turn empirical-square transition.

The first block reads the saved verification groups and appends dyadic offsets.
The next two blocks train on two copies and verify on one copy. Fresh Bell
comparisons and optional sign readouts fit the same gate and randomness budgets.
-/

namespace WUP.PauliTomography
open BigOperators WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo

noncomputable section

def detPairGateUnit (synth : UniformFiniteSynth1) (n M R p : ℕ) : ℕ :=
  R * (6*M) * (8*(2*n+M) + synth.gateCount p) + 4*M + 2*n

def detPairReadUnit (n M b : ℕ) : ℕ := b + (M+b+(2*n+(2*n+M)))

def detPairDrawUnit (n M Emax b : ℕ) : ℕ := detPairReadUnit n M b + M * Emax

theorem detPairBellCompareProto_cert_unit (synth : UniformFiniteSynth1) {n m : ℕ}
    (C : DetPairVerifCircuit n m) (R p b : ℕ) {m_max Emax : ℕ}
    (hm : m ≤ m_max) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detPairBellCompareProto synth R p b) 2
      (2 * detPairGateUnit synth n m_max R p) (2*n+m_max) (2 * detPairDrawUnit n m_max Emax b) := by
  refine (C.detPairBellCompareProto_cert synth R p b hR hp).mono le_rfl ?_ (by omega) ?_
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    unfold detPairGateUnit
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.le_add_right _ _)
    gcongr <;> omega
  · unfold detPairDrawUnit detPairReadUnit
    omega


private lemma path_cert {n B g d q : ℕ}
    (α : ℕ → Type) (P : ∀ k, DepPrefix α k → AdaptiveBatchProtocol (QubitVec n) (α k) B)
    (C : ℕ → ℕ) (K : ℕ)
    (h : ∀ k, k < K → ∀ x, ResetTreeCert (P k x) (C k) (C k * g) q (C k * d)) :
    ResetTreeCert (depPathBatchProto α P K) (∑ i ∈ Finset.range K, C i)
      ((∑ i ∈ Finset.range K, C i)*g) q ((∑ i ∈ Finset.range K, C i)*d) := by
  induction K with
  | zero => rw [depPathBatchProto]; exact ResetTreeCert.halt _
  | succ K ih =>
    rw [depPathBatchProto,Finset.sum_range_succ,Nat.add_mul,Nat.add_mul]
    apply ResetTreeCert.bind (ih fun k hk => h k (by omega))
    intro x
    exact (h K (by omega) x).map _

private lemma dep_seq_cert {n B g d q G : ℕ} {α : Fin G → Type}
    {P : ∀ i, AdaptiveBatchProtocol (QubitVec n) (α i) B}
    (h : ∀ i, ResetTreeCert (P i) 1 g q d) :
    ResetTreeCert (protoDepSeq G P) G (G*g) q (G*d) := by
  induction G with
  | zero => rw [protoDepSeq]; exact ResetTreeCert.halt _
  | succ G ih =>
    rw [protoDepSeq,Nat.succ_mul,Nat.succ_mul]
    apply ResetTreeCert.bind (ih (α := fun i => α i.castSucc) (P := fun i => P i.castSucc)
      (fun i => h i.castSucc))
    intro x
    exact (h (Fin.last G)).map _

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


private lemma offsets_cert {n m M Emax b G g : ℕ} {α β : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) α 2}
    {f : α → AdaptiveBatchProtocol (QubitVec n) β 2}
    (hm : m ≤ M) (hG : 1 ≤ G)
    (h : ResetTreeCert P G (G*g) (2*n+M) (G*detPairReadUnit n M b))
    (h' : ∀ x, ResetTreeCert (f x) 0 0 (2*n+M) ((∑ _i : Fin m, (1 : ℕ))*Emax)) :
    ResetTreeCert (protoBind P f) G (G*g) (2*n+M) (G*detPairDrawUnit n M Emax b) := by
  refine (h.bind h').mono le_rfl le_rfl le_rfl ?_
  simp only [detPairDrawUnit, Nat.mul_add G (detPairReadUnit n M b), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hm).trans (Nat.le_mul_of_pos_left _ hG)) _

private lemma rep_cert {n W g d q C : ℕ} {α : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) α 2}
    (h : ResetTreeCert P C (C*g) q (C*d)) :
    ResetTreeCert (protoRepeat W P) (C*W) (C*W*g) q (C*W*d) := by
  rw [mul_comm C W, mul_assoc, mul_assoc]
  exact h.repeat W


private lemma rep_cert_one {n W g d q : ℕ} {α : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) α 2}
    (h : ResetTreeCert P 1 (1*g) q (1*d)) :
    ResetTreeCert (protoRepeat W P) W (W*g) q (W*d) := by
  simpa only [one_mul] using rep_cert (W := W) h

private lemma verif_cert_unit (synth : UniformFiniteSynth1) {n m M : ℕ}
    (C : DetPairVerifCircuit n m) (R p b : ℕ) (hm : m ≤ M) (hR : 1 ≤ R) (hp : 1 ≤ p) :
    ResetTreeCert (C.detPairVerifReadoutProto synth R p b) 1
      (detPairGateUnit synth n M R p) (2*n+M) (detPairReadUnit n M b) := by
  refine (C.detPairVerifReadoutProto_cert synth R p b hR hp).mono le_rfl ?_ (by omega) ?_
  · unfold detPairGateUnit
    apply le_trans _ (Nat.le_add_right _ _)
    gcongr <;> omega
  · unfold detPairReadUnit
    omega

private lemma step_cert (synth : UniformFiniteSynth1) {n m G : ℕ}
    (a : ℝ) (uExp : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (R sk b : ℕ) {M Emax : ℕ} (hm : m ≤ M) (hgrp : ∀ g, db.mGrp g ≤ M)
    (ht : db.tExp ≤ Emax) (hu : uExp ≤ Emax) (hR : 1 ≤ R) (hp : 1 ≤ sk)
    (k : ℕ) (hk : k < 2 * rotStep (pauliR a) 1 + 1)
    (pref : DepPrefix (pairTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) db.toIdeal) k) :
    let C := if k = 0 then G * (rotStep (pauliR a) 1 * pairB a)
      else if k ≤ rotStep (pauliR a) 1 then 2 * pairB a else pairB a
    ResetTreeCert (detPairTransitionStepProto synth a uExp db p z R sk b k pref)
      C (C * detPairGateUnit synth n M R sk) (2*n+M) (C * detPairDrawUnit n M Emax b) := by
  dsimp only [detPairTransitionStepProto]
  by_cases h0 : k = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    apply ResetTreeCert.map
    apply rep_cert
    apply offsets_cert hm db.hG_pos
    · exact dep_seq_cert fun i => verif_cert_unit synth (db.circ i) R sk b (hgrp i) hR hp
    · intro x
      apply ResetTreeCert.map
      exact detOffsetCellsProto_cert _ _ _ _ (fun _ => ht)
  · by_cases hs : k ≤ rotStep (pauliR a) 1
    · simp only [h0, hk, hs, ↓reduceDIte, ↓reduceIte]
      apply ResetTreeCert.map
      apply rep_cert
      apply offsets_cert hm (by decide : 1 ≤ 2)
      · refine (detPairTrainPOVM_cert synth _ _ _ R sk hR hp).mono le_rfl ?_ (by omega) ?_
        · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
          unfold detPairGateUnit
          apply le_trans _ (Nat.le_add_right _ _)
          gcongr
        · unfold detPairReadUnit
          omega
      · intro x
        apply ResetTreeCert.map
        exact detOffsetCellsProto_cert _ _ _ _ (fun _ => hu)
    · simp only [h0, hk, hs, ↓reduceDIte, ↓reduceIte]
      apply ResetTreeCert.map
      apply rep_cert_one
      apply offsets_cert hm (by decide : 1 ≤ 1)
      · refine (detPairVerifPOVM_cert synth _ _ _ R sk hR hp).mono le_rfl ?_ (by omega) ?_
        · rw [one_mul]
          unfold detPairGateUnit
          apply le_trans _ (Nat.le_add_right _ _)
          gcongr <;> omega
        · unfold detPairReadUnit
          omega
      · intro x
        apply ResetTreeCert.map
        exact detOffsetCellsProto_cert _ _ _ _ (fun _ => hu)


set_option maxHeartbeats 1600000 in
theorem detPairTransitionProto_cert (synth : UniformFiniteSynth1)
    {n m G : ℕ} (hm : 1 ≤ m) (aExp uExp E : ℕ) (isFinal : Bool)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (cbun : DetPairSavedBundle n m G) (p_pos z_prev : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ)
    {m_max Emax : ℕ} (hm_le : m ≤ m_max) (hmGrp : ∀ g, cbun.mGrp g ≤ m_max)
    (ht : cbun.tExp ≤ Emax) (hu : uExp ≤ Emax) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let P := detPairTransitionProto synth hm aExp uExp E isFinal ha_le cbun p_pos z_prev R_trot p_sk p_bits
    let copyCap : ℕ := (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E
    ResetTreeCert P copyCap (copyCap * detPairGateUnit synth n m_max R_trot p_sk)
      (2*n+m_max) (copyCap * detPairDrawUnit n m_max Emax p_bits) := by
  intro a P copyCap
  let u := (2 : ℝ) ^ (-(uExp : ℤ))
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let g := detPairGateUnit synth n m_max R_trot p_sk
  let d := detPairDrawUnit n m_max Emax p_bits
  have hpath := path_cert (g := g) (d := d) (q := 2*n+m_max)
    (pairTransitionStepV a u cbun.toIdeal)
    (detPairTransitionStepProto synth a uExp cbun p_pos z_prev R_trot p_sk p_bits)
    (fun k => if k = 0 then G * (s * B) else if k ≤ s then 2 * B else B)
    (2*s+1) (step_cert synth a uExp cbun p_pos z_prev R_trot p_sk p_bits hm_le hmGrp ht hu hR hp)
  rw [pairTransition_step_sum_eval] at hpath
  dsimp only [P, detPairTransitionProto, copyCap]
  rw [Nat.add_mul ((G+3) * pairN a) _ g, Nat.add_mul ((G+3) * pairN a) _ d]
  apply ResetTreeCert.bind hpath
  intro h
  have heq : (if isFinal then 5 else 2) * pauliV a E =
      2 * pauliV a E + (if isFinal then 2 * pauliV a E + pauliV a E else 0) := by
    cases isFinal <;> simp
    ring
  rw [heq, Nat.add_mul (2 * pauliV a E) _ g, Nat.add_mul (2 * pauliV a E) _ d]
  apply ResetTreeCert.bind
  · exact rep_cert (detPairBellCompareProto_cert_unit synth _ R_trot p_sk p_bits
      (Emax := Emax) hm_le hR hp)
  intro bell
  cases isFinal
  · exact ResetTreeCert.halt _
  · simp only [↓reduceIte, Nat.add_mul (2 * pauliV a E) (pauliV a E)]
    apply ResetTreeCert.bind
    · apply rep_cert
      refine (DetPairTrainCircuit.detPairTrainReadoutProto_cert synth _ R_trot p_sk p_bits hR hp).mono
        le_rfl ?_ (by omega) ?_
      · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
        unfold g detPairGateUnit
        apply le_trans _ (Nat.le_add_right _ _)
        gcongr
      · unfold d detPairDrawUnit detPairReadUnit
        omega
    intro tr
    apply ResetTreeCert.map
    apply rep_cert_one
    refine (verif_cert_unit synth _ R_trot p_sk p_bits hm_le hR hp).mono le_rfl ?_ le_rfl ?_
    · rw [one_mul]
    · rw [one_mul]
      exact Nat.le_add_right _ _

end
end WUP.PauliTomography
