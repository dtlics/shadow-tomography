import WUP.PauliTomography.StructuralE4Retry
import WUP.PauliTomography.StructuralE4BridgeReset
import WUP.PauliTomography.StructuralResetBindDep

/-!
# Reset-tree certificate for Proposition E.4

Every reachable quarter output carries bounded-width verification groups. This
permits the next quarter to use the same live space and the same gate and draw
allowances per copy. The confidence-dependent copy budget includes both attempts.
-/
set_option maxHeartbeats 4000000

namespace WUP.PauliTomography
open WUP.Foundations WUP.GeneralTomography WUP.InfoGain WUP.WeakMeasurement
open AdaptiveBatchProtocol

private def DetPairRetryState.Small {n m : ℕ} (cst : DetPairRetryState n m) (L M : ℕ) : Prop :=
  cst.groups.length ≤ L ∧ ∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ M

private lemma DetPairRetryState.Small.merge {n m L m_max : ℕ}
    {cst₁ cst₂ : DetPairRetryState n m} (h₁ : cst₁.Small L m_max) (h₂ : cst₂.Small L m_max) :
    (cst₁.merge cst₂).Small (2 * L) m_max := by
  constructor
  · change (cst₁.groups ++ cst₂.groups).length ≤ _
    rw [List.length_append, two_mul]; exact Nat.add_le_add h₁.1 h₂.1
  · intro g
    have hgis : g.val < (cst₁.groups ++ cst₂.groups).length := g.isLt
    change ((cst₁.groups ++ cst₂.groups)[g.val]'hgis).1 ≤ m_max
    by_cases hlt : g.val < cst₁.groups.length
    · rw [List.getElem_append_left hlt]; exact h₁.2 ⟨g.val, hlt⟩
    · have hge : cst₁.groups.length ≤ g.val := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      exact h₂.2 ⟨g.val - cst₁.groups.length, by rw [List.length_append] at hgis; omega⟩

private def RetryCert {n m : ℕ} (P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2)
    (M W D C L : ℕ) : Prop :=
  ResetTreeCert P C (C * W) (2 * n + M) (C * D) ∧
    ∀ τ : P.Transcript, (transcriptOut τ).passedState.Small L M

namespace RetryCert
variable {n m M W D C C' L L' : ℕ} {P : AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}

private lemma halt (o : DetPairRetryOut n m) (h : o.passedState.Small L M) :
    RetryCert (.halt o) M W D C L := ⟨ResetTreeCert.halt _, fun ⟨⟩ => h⟩

private lemma mono (h : RetryCert P M W D C L) (hc : C ≤ C') :
    RetryCert P M W D C' L :=
  ⟨h.1.mono hc (Nat.mul_le_mul_right _ hc) le_rfl (Nat.mul_le_mul_right _ hc), h.2⟩

private lemma map (h : RetryCert P M W D C L) (f : DetPairRetryOut n m → DetPairRetryOut n m)
    (hf : ∀ o : DetPairRetryOut n m, o.passedState.Small L M → (f o).passedState.Small L' M) :
    RetryCert (protoMap f P) M W D C L' := by
  refine ⟨h.1.map _, fun τ => ?_⟩
  obtain ⟨τ', he⟩ := protoMap_transcriptOut_exists _ _ τ
  rw [he]
  exact hf _ (h.2 τ')

private lemma bind (h : RetryCert P M W D C L)
    {f : DetPairRetryOut n m → AdaptiveBatchProtocol (QubitVec n) (DetPairRetryOut n m) 2}
    (hf : ∀ o : DetPairRetryOut n m, o.passedState.Small L M → RetryCert (f o) M W D C' L') :
    RetryCert (protoBind P f) M W D (C + C') L' := by
  let empty : DetPairRetryOut n m :=
    ⟨⟨∅, [], fun _ h => False.elim (Finset.notMem_empty _ h), fun _ => RatPair.ofNat 0⟩, ∅, fun _ => none⟩
  constructor
  · rw [Nat.add_mul, Nat.add_mul]
    exact ResetTreeCert.bindDep empty h.1 (fun τ => (hf _ (h.2 τ)).1)
  · intro τ
    obtain ⟨τ₁, τ₂, he⟩ := protoBind_transcriptOut_exists _ _ τ
    rw [he]
    exact (hf _ (h.2 τ₁)).2 τ₂

end RetryCert

private lemma detPairRetrySubProto_reset (synth : UniformFiniteSynth1)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let H := (2 ^ R) ^ 2
    let Emax := pauliStartStrengthExp H m_max aExp
    let W := detPairGateUnit synth n m_max R_trot p_sk
    let D := detPairDrawUnit n m_max Emax p_bits
    ∀ (r idx : ℕ) (isFinal : Bool) (E_end : ℕ), 1 ≤ E_end → ∀ (G_in : ℕ)
      (cst : DetPairRetryState n m₀),
      cst.Small G_in m_max →
      let subCap : ℕ :=
        2 ^ r * G_in * pairN a + (9 * (2 ^ r) ^ 3 - 6 * (2 ^ r) ^ 2) * pairN a +
          (if isFinal then 5 else 2) * 2 ^ r * E_end * pauliV a 1
      let P_sub := detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
        r idx isFinal E_end cst
      RetryCert P_sub m_max W D subCap (2 ^ r) := by
  intro a H Emax W D
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
  have hH1 : 1 ≤ H := Nat.one_le_pow 2 _ (Nat.one_le_pow R 2 (by norm_num))
  have hm_max_pos : 1 ≤ m_max := le_trans hm₀ hm₀_le
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have hsch : ∀ j, pauliScheduleStrengthExp H m₀ aExp j ≤ Emax := by
    intro j
    have hb := (detPairScheduleStrength_bounds hH1 hm₀ hm₀_le ha_pos ha_le j).1
    dsimp only [a] at hb
    rw [pauliStartStrength_eq_pow_neg_exp hm_max_pos, pauliScheduleStrength_eq_pow_neg_exp hm₀] at hb
    have he := (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).le_iff_le.mp hb
    dsimp only [Emax]; omega
  intro r; induction r with
  | zero =>
      intro idx isFinal E_end hE G_in cst hWF subCap P_sub
      have hG := hWF.1
      have hsubCap_eq : subCap = (G_in + 3) * pairN a + (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
        dsimp only [subCap]; simp only [pow_zero, one_pow, mul_one, one_mul]; ring
      have hV_le : pauliV a E_end ≤ E_end * pauliV a 1 := detPair_pauliV_le_mul_one E_end hE
      by_cases hne : cst.active.Nonempty
      · by_cases hwf : (∀ g : Fin cst.groups.length, (cst.groups.get g).2.uExp = pauliScheduleStrengthExp H m₀ aExp idx) ∧
            (∀ i (hi : i ∈ cst.active), (cst.groups.get (cst.assign i hi).1).2.P_pos (cst.assign i hi).2 = P_pos i) ∧
            (∀ i₁ (h₁ : i₁ ∈ cst.active) i₂ (h₂ : i₂ ∈ cst.active)
              (hg : (cst.assign i₁ h₁).1 = (cst.assign i₂ h₂).1),
              hg ▸ (cst.assign i₁ h₁).2 = (cst.assign i₂ h₂).2 → i₁ = i₂)
        · have hc_eq := detPairRetrySubProto_zero_pos synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
            idx isFinal E_end cst hne hwf
          let cbun := cst.toBundle P_pos (pauliScheduleStrengthExp H m₀ aExp idx) hne hwf.1 hwf.2.1 hwf.2.2
          have hm_act_le : cst.active.card ≤ m_max :=
            (cst.active.card_le_univ.trans_eq (Fintype.card_fin m₀)).trans hm₀_le
          have htr := detPairTransitionProto_cert synth (Finset.card_pos.mpr hne) aExp
            (pauliScheduleStrengthExp H m₀ aExp (idx + 1)) E_end isFinal ha_le cbun
            (fun q => p_pos_rat (cst.active.pauliActiveOrder.symm q).1)
            (fun q => cst.zPrev (cst.active.pauliActiveOrder.symm q).1)
            R_trot p_sk p_bits hm_act_le hWF.2 (hsch idx) (hsch (idx+1)) hR_trot hp_sk
          have hcap_le : (cst.groups.length + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E_end ≤ subCap := by
            rw [hsubCap_eq]
            have h1 : (cst.groups.length + 3) * pairN a ≤ (G_in + 3) * pairN a := Nat.mul_le_mul_right _ (by omega)
            have h2 : (if isFinal then 5 else 2) * pauliV a E_end ≤ (if isFinal then 5 else 2) * E_end * pauliV a 1 := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left _ hV_le
            omega
          dsimp only [P_sub]
          rw [hc_eq]
          constructor
          · exact (htr.map _).mono hcap_le (Nat.mul_le_mul_right _ hcap_le) le_rfl
              (Nat.mul_le_mul_right _ hcap_le)
          · intro τ
            obtain ⟨τ', he⟩ := protoMap_transcriptOut_exists _ _ τ
            rw [he]
            exact ⟨by simp, fun g => by fin_cases g; exact hm_act_le⟩
        · dsimp only [P_sub]
          rw [detPairRetrySubProto_zero_neg_wf synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
            idx isFinal E_end cst hne hwf]
          exact RetryCert.halt _ ⟨Nat.zero_le _, fun g => Fin.elim0 g⟩
      · dsimp only [P_sub]
        rw [detPairRetrySubProto_zero_neg_ne synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
          idx isFinal E_end cst hne]
        exact RetryCert.halt _ ⟨Nat.zero_le _, fun g => Fin.elim0 g⟩
  | succ r ih =>
      intro idx isFinal E_end hE G_in cst hWF subCap P_sub
      set k := 2 ^ r
      have hk1 : 1 ≤ k := Nat.one_le_pow r 2 (by norm_num)
      have h2k_eq : 2 ^ (r + 1) = 2 * k := pow_succ' 2 r
      have h2k_pos : 1 ≤ 2 ^ (r + 1) := by omega
      let cSub := detPairRetrySubProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits r
      let cQ := detPairRetryQuarter cSub
      have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE : ℕ), 1 ≤ qE → ∀ (G_q : ℕ)
          (curSt : DetPairRetryState n m₀),
          curSt.Small G_q m_max →
          let qCap : ℕ := 2 * (k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
            (if qFin then 5 else 2) * k * qE * pauliV a 1)
          RetryCert (cQ qIdx qFin qE curSt) m_max W D qCap (2 * k) := by
        intro qIdx qFin qE hqE G_q curSt hWFq qCap
        let cap1 : ℕ := k * G_q * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
          (if qFin then 5 else 2) * k * qE * pauliV a 1
        have hqCap_eq : qCap = cap1 + cap1 := by dsimp only [qCap, cap1]; omega
        by_cases hne : curSt.active.Nonempty
        · dsimp only [cQ]
          rw [detPairRetryQuarter_pos _ _ _ _ _ hne, hqCap_eq]
          refine RetryCert.bind (ih qIdx qFin qE hqE G_q curSt hWFq) (fun o₁ ho₁ => ?_)
          refine RetryCert.map (ih qIdx qFin qE hqE G_q _ ?_) _ (fun o₂ ho₂ => ho₁.merge ho₂)
          split
          · exact hWFq
          · exact ⟨Nat.zero_le _, fun g => Fin.elim0 g⟩
        · dsimp only [cQ]
          rw [detPairRetryQuarter_neg _ _ _ _ _ hne]
          exact RetryCert.halt _ ⟨Nat.zero_le _, fun g => Fin.elim0 g⟩
      let C₀ : ℕ := 2 * (k * G_in * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₁ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        2 * k * 2 ^ (r + 1) * pauliV a 1)
      let C₃ : ℕ := 2 * (k * (2 * k) * pairN a + (9 * k ^ 3 - 6 * k ^ 2) * pairN a +
        (if isFinal then 5 else 2) * k * E_end * pauliV a 1)
      have hsum_cap : C₀ + 2 * C₁ + C₃ ≤ subCap := by
        have h69 : 6 * k ^ 2 ≤ 9 * k ^ 3 := by nlinarith [hk1]
        have h69n : 6 * k ^ 2 * pairN a ≤ 9 * k ^ 3 * pairN a := Nat.mul_le_mul_right _ h69
        have h4kv : 2 * k * 2 ^ (r + 1) * pauliV a 1 ≤ 2 * k ^ 2 * pairN a := by
          rw [h2k_eq]; nlinarith [h2V]
        have hsub : (9 * k ^ 3 - 6 * k ^ 2) * pairN a = 9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a :=
          Nat.sub_mul _ _ _
        have h2kG : 2 * (k * G_in * pairN a) = 2 * k * G_in * pairN a := by ring
        have h2k2 : k * (2 * k) * pairN a = 2 * k ^ 2 * pairN a := by ring
        have h2_9 : 2 * (9 * k ^ 3 * pairN a) = 18 * k ^ 3 * pairN a := by ring
        have h2_6 : 2 * (6 * k ^ 2 * pairN a) = 12 * k ^ 2 * pairN a := by ring
        have h12 : 12 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 8 * k ^ 2 * pairN a := by ring
        have h8eq : 8 * k ^ 2 * pairN a = 4 * k ^ 2 * pairN a + 4 * k ^ 2 * pairN a := by ring
        have h2_2 : 2 * (2 * k ^ 2 * pairN a) = 4 * k ^ 2 * pairN a := by ring
        have hC₀_le : C₀ + 8 * k ^ 2 * pairN a ≤ 2 * k * G_in * pairN a + 18 * k ^ 3 * pairN a := by
          dsimp only [C₀]; rw [hsub]
          have hd : 2 * (k * G_in * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (k * G_in * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2kG, h2_9, h2_6]; omega
        have hC₁_le : C₁ + 4 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a := by
          dsimp only [C₁]; rw [hsub, h2k2]
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + 2 * k * 2 ^ (r + 1) * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * (2 * k * 2 ^ (r + 1) * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6]; omega
        have hC₃_le : C₃ + 8 * k ^ 2 * pairN a ≤ 18 * k ^ 3 * pairN a +
            (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [C₃]; rw [hsub, h2k2]
          have hfin : 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by ring
          have hd : 2 * (2 * k ^ 2 * pairN a + (9 * k ^ 3 * pairN a - 6 * k ^ 2 * pairN a) + (if isFinal then 5 else 2) * k * E_end * pauliV a 1) =
              2 * (2 * k ^ 2 * pairN a) + (2 * (9 * k ^ 3 * pairN a) - 2 * (6 * k ^ 2 * pairN a)) + 2 * ((if isFinal then 5 else 2) * k * E_end * pauliV a 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib]
          rw [hd, h2_2, h2_9, h2_6, hfin]; omega
        have hsubCap_2 : subCap + 24 * k ^ 2 * pairN a =
            2 * k * G_in * pairN a + 72 * k ^ 3 * pairN a +
              (if isFinal then 5 else 2) * (2 * k) * E_end * pauliV a 1 := by
          dsimp only [subCap]; rw [h2k_eq]
          have hsub2 : (9 * (2 * k) ^ 3 - 6 * (2 * k) ^ 2) * pairN a =
              72 * k ^ 3 * pairN a - 24 * k ^ 2 * pairN a := by
            rw [Nat.sub_mul]; congr 1 <;> ring
          have h2472 : 24 * k ^ 2 * pairN a ≤ 72 * k ^ 3 * pairN a :=
            Nat.mul_le_mul_right _ (by nlinarith [hk1])
          rw [hsub2]; omega
        have h24eq : 8 * k ^ 2 * pairN a + 2 * (4 * k ^ 2 * pairN a) + 8 * k ^ 2 * pairN a = 24 * k ^ 2 * pairN a := by ring
        have h72eq : 18 * k ^ 3 * pairN a + 2 * (18 * k ^ 3 * pairN a) + 18 * k ^ 3 * pairN a = 72 * k ^ 3 * pairN a := by ring
        omega
      have hsum : C₀ + (C₁ + (C₁ + C₃)) ≤ subCap := by omega
      refine RetryCert.mono ?_ hsum
      dsimp only [P_sub, detPairRetrySubProto]
      refine RetryCert.bind (C := C₀) (C' := C₁ + (C₁ + C₃))
        (hQ_all idx false (2 ^ (r+1)) h2k_pos G_in cst hWF) (fun o₀ ho₀ => ?_)
      refine RetryCert.bind (C := C₁) (C' := C₁ + C₃)
        (hQ_all (idx + 4 ^ r) false (2 ^ (r+1)) h2k_pos (2*k) _ ho₀) (fun o₁ ho₁ => ?_)
      refine RetryCert.bind (C := C₁) (C' := C₃)
        (hQ_all (idx + 2 * 4 ^ r) false (2 ^ (r+1)) h2k_pos (2*k) _ ho₁) (fun o₂ ho₂ => ?_)
      refine RetryCert.map (hQ_all (idx + 3 * 4 ^ r) isFinal E_end hE (2*k) _ ho₂) _ ?_
      intro o₃ ho₃
      rw [h2k_eq]
      exact ho₃

/-- One deterministic E.4 round, certified by a physical reset tree. -/
theorem detPairRoundProto_reset (synth : UniformFiniteSynth1)
    {n m₀ m_max : ℕ} (P_pos : Fin m₀ → PauliString n)
    (R : ℕ) (hR : 2 ≤ R) (aExp : ℕ) (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (hm₀_le : m₀ ≤ m_max)
    (p_pos_rat : Fin m₀ → RatPair)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk) :
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let H := ν ^ 2
    let Emax := pauliStartStrengthExp H m_max aExp
    let cap := 9 * pairN a * ν ^ 3
    let W := detPairGateUnit synth n m_max R_trot p_sk
    let D := detPairDrawUnit n m_max Emax p_bits
    let P_rd := detPairRoundProto synth P_pos R aExp ha_le hm₀ p_pos_rat R_trot p_sk p_bits
    ResetTreeCert P_rd cap (cap * W) (2 * n + m_max) (cap * D) := by
  intro a ν H Emax cap W D P_rd
  have ha_pos : 0 < a := by positivity
  have ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)) := ⟨aExp, rfl⟩
  have hν4 : 4 ≤ ν := by
    dsimp only [ν]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have h2V : 2 * pauliV a 1 ≤ pairN a := (pairParams_bounds ha_pos ha_le ha_pow).2.2.2.2.1
  have hVν_le : pauliV a ν ≤ ν * pauliV a 1 := detPair_pauliV_le_mul_one ν (by omega)
  let C₀ := detPairColdStartCircuit P_pos H aExp
  let subCapR : ℕ :=
    ν * 1 * pairN a + (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a + 5 * ν * ν * pauliV a 1
  have htot_cap : 2 * pauliV a ν + subCapR ≤ 9 * pairN a * ν ^ 3 := by
    have h1 : 2 * pauliV a ν ≤ 2 * (ν * pauliV a 1) := Nat.mul_le_mul_left 2 hVν_le
    have h2V_1 : 2 * (ν * pauliV a 1) ≤ ν * pairN a := by nlinarith [h2V]
    have h2V_2 : 5 * ν * ν * pauliV a 1 ≤ 3 * ν ^ 2 * pairN a := by nlinarith [h2V]
    have hν2 : 2 * ν * pairN a ≤ 3 * ν ^ 2 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    have hsub6 : (9 * ν ^ 3 - 6 * ν ^ 2) * pairN a = 9 * ν ^ 3 * pairN a - 6 * ν ^ 2 * pairN a :=
      Nat.sub_mul _ _ _
    have h69 : 6 * ν ^ 2 * pairN a ≤ 9 * ν ^ 3 * pairN a :=
      Nat.mul_le_mul_right _ (by nlinarith [hν4])
    dsimp only [subCapR]; rw [hsub6]
    have hcomm : 9 * pairN a * ν ^ 3 = 9 * ν ^ 3 * pairN a := by ring
    have h1m : ν * 1 * pairN a = ν * pairN a := by ring
    have h2v : ν * pairN a + ν * pairN a = 2 * ν * pairN a := by ring
    have h6eq : 3 * ν ^ 2 * pairN a + 3 * ν ^ 2 * pairN a = 6 * ν ^ 2 * pairN a := by ring
    rw [hcomm, h1m]; omega
  have hinit_wf : ∀ bellOuts : Fin (pauliV a ν) → (Fin n → Qubit × Qubit),
      let z₀ : Fin m₀ → RatPair := fun i => bellTallyRat (V := pauliV a ν) (le_max_left 1 _) (P_pos i) bellOuts
      let initActive : Finset (Fin m₀) := Finset.univ.filter fun i => detPairInitialPass (p_pos_rat i) (z₀ i) = true
      DetPairRetryState.Small
        ⟨initActive, [⟨m₀, C₀⟩], fun i _ => ⟨⟨0, by simp⟩, i⟩, z₀⟩ 1 m_max := fun _ =>
    ⟨le_rfl, fun g => by fin_cases g; exact hm₀_le⟩
  have hsub := fun bellOuts =>
    detPairRetrySubProto_reset synth P_pos R aExp ha_le hm₀ hm₀_le p_pos_rat R_trot p_sk p_bits hR_trot hp_sk
      R 0 true ν (by omega) 1 _ (hinit_wf bellOuts)
  have hcold := detPairBellCompareProto_cert_unit synth C₀ R_trot p_sk p_bits (Emax := Emax)
    hm₀_le hR_trot hp_sk
  have hcop : pauliV a ν * 2 + subCapR ≤ cap := by rw [mul_comm]; exact htot_cap
  refine ResetTreeCert.mono (C := pauliV a ν * 2 + subCapR)
    (G := pauliV a ν * (2 * W) + subCapR * W) (D := pauliV a ν * (2 * D) + subCapR * D)
    (Q := 2*n + m_max) ?_ hcop ?_ le_rfl ?_
  · dsimp only [P_rd, detPairRoundProto]
    exact ResetTreeCert.bind (hcold.repeat (pauliV a ν))
      (fun bellOuts => (hsub bellOuts).1.map _)
  · simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right W hcop
  · simpa only [Nat.add_mul, Nat.mul_assoc] using Nat.mul_le_mul_right D hcop

end WUP.PauliTomography
