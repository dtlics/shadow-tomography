import WUP.PauliTomography.StructuralOffsetCert
import WUP.PauliTomography.StructuralPauliReset

/-! Per-copy budgets for the exact dyadic transition protocol. -/
noncomputable section
namespace WUP.PauliTomography
open BigOperators WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

def detGUnit (synth : UniformFiniteSynth1) (n m L R p : ℕ) : ℕ :=
  L * (16*n + R*(m+m)*(8*(n+n)+synth.gateCount p)) +
    (L*(R*m*(8*n+synth.gateCount p))+2*n)

def detDRead (n m L b : ℕ) : ℕ :=
  b + (L*(m*(n+3)+n+m) + (L*(m*(n+3)+n+m*(b+1))+n))

/-- Per-copy depth including a full batch of offset cells. Each slot exponent is bounded by the slot count, and each strength exponent by eMax. -/
def detDUnit (n m L b eMax : ℕ) : ℕ :=
  detDRead n m L b + m*L*(L+eMax) + (b + (2*L + (L*m+b+(2*n+2*n))))

private lemma slot_le {e L : ℕ} (h : 4^e ≤ L) : e ≤ L :=
  Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) e).trans h)

private lemma read_le {n m k L R b M T : ℕ} (synth : UniformFiniteSynth1) (p : ℕ)
    (hm : m ≤ M) (hL : L ≤ T) (hk : 4*k ≤ n) :
    L * (16*k + R*(m+m)*(8*(4*k+n)+synth.gateCount p)) ≤ detGUnit synth n M T R p ∧
    b + (L*(m*(Nat.clog 2 k+3)+4*k+m) + (L*(m*(Nat.clog 2 k+3)+4*k+m*(b+1))+n))
      ≤ detDRead n M T b := by
  have hk' : k ≤ n := by omega
  have hc : Nat.clog 2 k ≤ n := (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans hk'
  constructor
  · unfold detGUnit
    apply le_trans _ (Nat.le_add_right _ _)
    gcongr
  · unfold detDRead
    gcongr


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


/-- The initial group sequence samples offsets once per batch. One group is enough to pay for those bits. -/
private lemma overhead_le {n m L b e G : ℕ} (hG : 1 ≤ G) :
    G * detDRead n m L b + m*L*(L+e) ≤ G * detDUnit n m L b e := by
  unfold detDUnit
  rw [Nat.mul_add G,Nat.mul_add G]
  have := Nat.mul_le_mul_right (m*L*(L+e)) hG
  rw [one_mul] at this
  omega

private lemma size_le {n m G M T : ℕ} (u : ℝ) (dbun : DetSavedGroupBundle n m G)
    (hm : m ≤ M) (hL : ∀ i, (dbun.circ i).L ≤ T) (hu : pauliSlotCount m dbun.k u ≤ T)
    (k : ℕ) : oneTransitionS u dbun.toIdeal k ≤ M*T := by
  calc
    _ ≤ ∑ _ : Fin m, T := by
      apply Finset.sum_le_sum
      intro i _
      unfold oneTransitionN
      split
      · exact hL (dbun.grp i)
      · exact hu
    _ = m*T := by simp
    _ ≤ M*T := Nat.mul_le_mul_right _ hm


private lemma offset_bind {n m L b e B G g : ℕ} {X Y : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) X B} {F : X → AdaptiveBatchProtocol (QubitVec n) Y B}
    (hG : 1 ≤ G)
    (hp : ResetTreeCert P G (G*g) (2*n) (G*detDRead n m L b))
    (hf : ∀ x, ResetTreeCert (F x) 0 0 (2*n) (m*L*(L+e))) :
    ResetTreeCert (protoBind P F) G (G*g) (2*n) (G*detDUnit n m L b e) :=
  (hp.bind hf).mono le_rfl le_rfl le_rfl (overhead_le hG)

private lemma repeat_cap {n B N G g d : ℕ} {X : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) X B}
    (h : ResetTreeCert P G (G*g) (2*n) (G*d)) :
    ResetTreeCert (protoRepeat N P) (N*G) (N*G*g) (2*n) (N*G*d) := by
  rw [Nat.mul_assoc N G g,Nat.mul_assoc N G d]
  exact h.repeat N

private lemma offset_le {n B S Q E U : ℕ} {cellExp M : Fin S → ℕ}
    {hM : ∀ q, M q = 2 ^ (cellExp q)} (hs : S ≤ U) (he : ∀ q, cellExp q ≤ E) :
    ResetTreeCert (detOffsetCellsProto (d := QubitVec n) (B := B) S cellExp M hM)
      0 0 Q (U*E) :=
  (detOffsetCellsProto_cert (Q := Q) S cellExp M hM he).mono le_rfl le_rfl le_rfl
    (Nat.mul_le_mul_right _ hs)



private theorem read_short (synth : UniformFiniteSynth1) {n m : ℕ} (C : DetPauliSavedCircuit n m)
    (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) {m_max L_max : ℕ}
    (hm : m ≤ m_max) (hL : C.L ≤ L_max) (hkn : 4*C.k ≤ n) (hkpow : C.k = 2^Nat.clog 2 C.k) :
    ResetTreeCert (C.detReadoutProto synth R p b) 1 (detGUnit synth n m_max L_max R p)
      (2*n) (detDRead n m_max L_max b) := by
  have h := read_le (R := R) (b := b) synth p hm hL hkn
  exact (DetPauliSavedCircuit.detReadoutProto_cert synth C R p b hR hp hkpow).mono
    le_rfl h.1 (by omega) h.2

theorem detReadoutProto_cert_mono (synth : UniformFiniteSynth1) {n m : ℕ} (C : DetPauliSavedCircuit n m)
    (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) {m_max L_max eMax : ℕ}
    (hm : m ≤ m_max) (hL : C.L ≤ L_max) (hkn : 4*C.k ≤ n) (hkpow : C.k = 2^Nat.clog 2 C.k) :
    ResetTreeCert (C.detReadoutProto synth R p b) 1 (detGUnit synth n m_max L_max R p)
      (2*n) (detDUnit n m_max L_max b eMax) :=
  (read_short synth C R p b hR hp hm hL hkn hkpow).mono le_rfl le_rfl le_rfl
    (by unfold detDUnit; omega)

theorem detBellCompareProto_cert_mono (synth : UniformFiniteSynth1) {n m : ℕ} (C : DetPauliSavedCircuit n m)
    (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p) {m_max L_max eMax : ℕ}
    (hm : m ≤ m_max) (hL : C.L ≤ L_max) :
    ResetTreeCert (C.detBellCompareProto synth R p b) 2 (2*detGUnit synth n m_max L_max R p)
      (2*n) (2*detDUnit n m_max L_max b eMax) := by
  refine (DetPauliSavedCircuit.detBellCompareProto_cert synth C R p b hR hp).mono le_rfl ?_ le_rfl ?_
  · unfold detGUnit
    apply le_trans _ ((show ∀ a b : ℕ, b ≤ 2*(a+b) by intros; omega) _ _)
    gcongr
  · have hslot := slot_le (e := C.slotExp) hL
    unfold detDUnit
    apply le_trans _ ((show ∀ a b : ℕ, b ≤ 2*(a+b) by intros; omega) _ _)
    gcongr



set_option maxHeartbeats 1800000 in
private theorem step_bound (synth : UniformFiniteSynth1) {n m G : ℕ} (hG : 1 ≤ G)
    (aExp uExp : ℕ) (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R p b : ℕ) (hR : 1 ≤ R) (hp : 1 ≤ p)
    {M L e : ℕ} (hm : m ≤ M) (hmG : ∀ g, dbun.mGrp g ≤ M)
    (hL : ∀ g, (dbun.circ g).L ≤ L)
    (hu : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L)
    (hkn : 4*dbun.k ≤ n) (hpow : dbun.k = 2^Nat.clog 2 dbun.k)
    (htE : dbun.tExp ≤ e) (huE : uExp ≤ e) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let g := detGUnit synth n M L R p
    let d := detDUnit n M L b e
    ∀ k, k < 1 * rotStep (pauliR a) 1 + 1 → ∀ pref,
      let C := if k = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a
      ResetTreeCert (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R p b k pref)
        C (C*g) (2*n) (C*d) := by
  intro a g d k hlt pref
  have hu' : 4 ^ pauliSlotCountExp m dbun.k uExp ≤ L := by
    rw [pauliSlotCount_eq_pow_four_exp dbun.hk] at hu
    exact hu
  have hS := size_le _ dbun hm hL hu k
  have hslot := slot_le hu'
  dsimp only [detOneTransitionStepProto]
  by_cases hk : k = 0
  · subst k
    rw [dite_eq_left rfl]
    simp only [↓reduceIte]
    apply repeat_cap
    apply offset_bind hG
    · apply dep_seq_cert
      intro i
      exact read_short synth (dbun.circ i) R p b hR hp (hmG i) (hL i)
        (by rw [dbun.hcirc_k]; exact hkn) (by rw [dbun.hcirc_k]; exact hpow)
    · intro trajs
      apply ResetTreeCert.map
      apply offset_le hS
      intro q
      exact Nat.add_le_add (slot_le (hL _)) htE

  · rw [dite_eq_right hk,dite_eq_left hlt]
    simp only [hk,↓reduceIte]
    apply ResetTreeCert.mono (repeat_cap (G := 1) (g := g) (d := d) _)
      (by simp [a,hk]) (by simp [a,hk]) le_rfl (by simp [a,hk])
    apply offset_bind (le_refl 1)
    · have hr := read_le (R := R) (b := b) synth p hm hu' hkn

      refine (detMultiSlotStep_cert synth dbun.hk dbun.P_pos _ _ R p b _ hR hp hpow).mono
        le_rfl (by rw [one_mul]; exact hr.1) (by omega) ?_
      rw [one_mul]; exact (Nat.le_add_left _ _).trans hr.2
    · intro traj
      apply ResetTreeCert.map
      apply offset_le hS
      intro q
      exact Nat.add_le_add hslot huE


/- The exact protocol uses the same schedules as the TV bound. The physical tree certificate only needs the size and precision bounds among those hypotheses. -/
set_option linter.unusedVariables false in
set_option maxHeartbeats 1800000 in
theorem detOneTransitionProto_cert (synth : UniformFiniteSynth1) {n m G : ℕ} (hG : 1 ≤ G)
    (aExp uExp E : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR : 1 ≤ R_trot) (hp : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm_le : m ≤ m_max) (hmG_le : ∀ g, dbun.mGrp g ≤ m_max)
    (hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (hnMix_bun : ∀ g, (dbun.circ g).nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (ht_bun : t_min ≤ dbun.toIdeal.t) (ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (hD_bun : ∀ g j, (∑ i : Fin (dbun.mGrp g), |((dbun.circ g).fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat (dbun.circ g).uExp (dbun.circ g).slotExp).toReal| * (dbun.mGrp g : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (hk2n : 4*dbun.k ≤ n) (hkpow : dbun.k = 2^Nat.clog 2 dbun.k)
    {eMax : ℕ} (htMax : dbun.tExp ≤ eMax) (huMax : uExp ≤ eMax) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))

    let cap := G * pauliN a + pauliN a + 2 * pauliV a E
    ResetTreeCert (detOneTransitionProto synth aExp uExp E dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      cap (cap * detGUnit synth n m_max L_max R_trot p_sk) (2*n)
        (cap * detDUnit n m_max L_max p_bits eMax) := by
  intro a
  let g := detGUnit synth n m_max L_max R_trot p_sk
  let d := detDUnit n m_max L_max p_bits eMax
  have hpath := path_cert (g := g) (d := d) (q := 2*n)
    (oneTransitionStepV a ((2 : ℝ) ^ (-(uExp : ℤ))) dbun.toIdeal)
    (detOneTransitionStepProto synth aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
    (fun k => if k = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a)
    (1 * rotStep (pauliR a) 1 + 1)
    (step_bound synth hG aExp uExp dbun p_pos_rat z_prev_rat R_trot p_sk p_bits hR hp
      hm_le hmG_le hL_bun hL_u hk2n hkpow htMax huMax)
  have hcalc : (∑ k ∈ Finset.range (1 * rotStep (pauliR a) 1 + 1),
      (if k = 0 then rotStep (pauliR a) 1 * pauliB a * G else pauliB a)) =
      G * pauliN a + pauliN a := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, Finset.sum_const, Finset.card_range, smul_eq_mul,
      one_mul, pauliN, pauliS]
    ring
  rw [hcalc] at hpath
  dsimp only [detOneTransitionProto]
  rw [Nat.add_mul _ (2 * pauliV a E),Nat.add_mul _ (2 * pauliV a E)]
  apply ResetTreeCert.bind hpath
  intro x
  apply ResetTreeCert.map
  rw [Nat.mul_comm 2 (pauliV a E)]
  apply repeat_cap
  apply detBellCompareProto_cert_mono synth _ _ _ _ hR hp hm_le
  rw [pauliSlotCount_eq_pow_four_exp dbun.hk] at hL_u
  exact hL_u

end WUP.PauliTomography





