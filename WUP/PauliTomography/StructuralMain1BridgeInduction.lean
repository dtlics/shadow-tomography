import WUP.PauliTomography.StructuralMain1Bridge
import WUP.PauliTomography.StructuralResetBindDep

noncomputable section
namespace WUP.PauliTomography
open BigOperators WUP.Foundations WUP.WeakMeasurement WUP.InfoGain
open WUP.FeedbackInfo WUP.GeneralTomography
open scoped Matrix ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

private lemma retry_bind {n m c c' g d : ℕ} {α : Type}
    {P : AdaptiveBatchProtocol (QubitVec n) α 2}
    {f : α → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m) 2}
    (st : DetRetryTreeState n m)
    (h : ResetTreeCert P c (c*g) (2*n) (c*d))
    (hf : ∀ τ : AdaptiveBatchProtocol.Transcript P,
      ResetTreeCert (f (AdaptiveBatchProtocol.transcriptOut τ)) c' (c'*g) (2*n) (c'*d)) :
    ResetTreeCert (protoBind P f) (c+c') ((c+c')*g) (2*n) ((c+c')*d) := by
  rw [Nat.add_mul, Nat.add_mul]
  exact ResetTreeCert.bindDep ⟨st, ∅, fun _ => none⟩ h hf

set_option maxHeartbeats 1200000 in
private lemma detRetryTreeSubProto_zero_cert (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (_hR : 2 ≤ R)
    (_ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (_hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (_hR_trot : 1 ≤ R_trot) (_hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (_hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (_hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (dst : DetRetryTreeState n m₀)
    (hG_in : dst.groups.length ≤ G_in)
    (hmG : ∀ g : Fin dst.groups.length, (dst.groups.get g).1 ≤ m_max)
    (hL_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.L ≤ L_max)
    (hnMix_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_g : ∀ (g : Fin dst.groups.length) (j : Fin (dst.groups.get g).2.nMix),
      (∑ i : Fin (dst.groups.get g).1, |((dst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat (dst.groups.get g).2.uExp (dst.groups.get g).2.slotExp).toReal| * ((dst.groups.get g).1 : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hd0_g : ∀ i ∈ dst.active, |(p_pos_rat i).toReal / (dst.zPrevRat i).toReal| ≤ 2)
    (hk2n : 4*k ≤ n) (hkpow : k = 2 ^ Nat.clog 2 k)
    {eMax : ℕ} (htMax : pauliStartStrengthExp ((2 ^ R) ^ 2) m₀ aExp ≤ eMax)
    (gUnit dUnit : ℕ)
    (htrans : ∀ {m G : ℕ} (_hG : 1 ≤ G) (uExp E : ℕ)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (_hm_le : m ≤ m_max) (_hmG_le : ∀ g, dbun.mGrp g ≤ m_max)
    (_hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (_hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (_hnMix_bun : ∀ g, (dbun.circ g).nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (_ht_bun : t_min ≤ dbun.toIdeal.t) (_ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (_hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (_hD_bun : ∀ g j, (∑ i : Fin (dbun.mGrp g), |((dbun.circ g).fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat (dbun.circ g).uExp (dbun.circ g).slotExp).toReal| * (dbun.mGrp g : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (_hkn : 4 * dbun.k ≤ n) (_hkp : dbun.k = 2 ^ Nat.clog 2 dbun.k)
    (_ht : dbun.tExp ≤ eMax) (_hu : uExp ≤ eMax),
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let c := G * pauliN a + pauliN a + 2 * pauliV a E
    ResetTreeCert (detOneTransitionProto synth aExp uExp E dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      c (c*gUnit) (2*n) (c*dUnit))
    (hread : ∀ {m : ℕ} (C : DetPauliSavedCircuit n m),
      m ≤ m_max → C.L ≤ L_max → 4*C.k ≤ n → C.k = 2 ^ Nat.clog 2 C.k →
      ResetTreeCert (C.detReadoutProto synth R_trot p_sk p_bits) 1 gUnit (2*n) dUnit) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let _D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let cap := G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0
    let prot := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits 0 idx isFinal E_end dst
    ResetTreeCert prot cap (cap * gUnit) (2*n)
      (cap * dUnit) := by
  intro a ν D_max cap prot
  have hH1 : 1 ≤ ν ^ 2 := Nat.one_le_pow 2 ν (Nat.one_le_pow R 2 (by norm_num))
  have ht_bds : ∀ j : ℕ, t_min ≤ pauliScheduleStrength (ν ^ 2) m₀ a j ∧
      pauliScheduleStrength (ν ^ 2) m₀ a j ≤ pauliC1 * a := fun j => by
    have ht0 := pauliStartStrength_spec hH1 hm₀ (by positivity : 0 < a)
    unfold pauliScheduleStrength; split_ifs with hlt
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1]
      · have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (ν ^ 2) := pow_le_pow_right₀ (by norm_num) hlt.le
        nlinarith [ht0.2.2.2.2.2, ht0.1]
    · exact ⟨ht_min_le.trans (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ν ^ 2) := one_le_pow₀ (by norm_num)
        nlinarith [ht0.1, ht0.2.2.2.2.2]), le_rfl⟩
  let tExp_cur := pauliScheduleStrengthExp (ν ^ 2) m₀ aExp idx
  let tExp_next := pauliScheduleStrengthExp (ν ^ 2) m₀ aExp (idx + 1)
  have ht_cur_eq : pauliScheduleStrength (ν ^ 2) m₀ a idx = (2 : ℝ) ^ (-(tExp_cur : ℤ)) :=
    pauliScheduleStrength_eq_pow_neg_exp hm₀ idx
  have ht_next_eq : pauliScheduleStrength (ν ^ 2) m₀ a (idx + 1) = (2 : ℝ) ^ (-(tExp_next : ℤ)) :=
    pauliScheduleStrength_eq_pow_neg_exp hm₀ (idx + 1)
  have hexp : ∀ j, pauliScheduleStrengthExp (ν ^ 2) m₀ aExp j ≤ eMax := by
    intro j
    have := pauliStartStrengthExp_ge_base (ν ^ 2) m₀ aExp
    unfold pauliScheduleStrengthExp
    apply le_trans _ htMax
    split
    · exact Nat.sub_le _ _
    · exact (Nat.le_add_right _ _).trans this
  by_cases hne : dst.active.Nonempty
  · by_cases hwf : (∀ g : Fin dst.groups.length, (dst.groups.get g).2.uExp = tExp_cur) ∧
        (∀ g : Fin dst.groups.length, (dst.groups.get g).2.k = k) ∧
        (∀ i (hi : i ∈ dst.active), (dst.groups.get (dst.assign i hi).1).2.P_pos (dst.assign i hi).2 = P_pos i) ∧
        (∀ i₁ (h₁ : i₁ ∈ dst.active) i₂ (h₂ : i₂ ∈ dst.active)
          (hg : (dst.assign i₁ h₁).1 = (dst.assign i₂ h₂).1),
          hg ▸ (dst.assign i₁ h₁).2 = (dst.assign i₂ h₂).2 → i₁ = i₂)
    · have hG_pos : 1 ≤ dst.groups.length := by
        obtain ⟨i₀, hi₀⟩ := hne; have := (dst.assign i₀ hi₀).1.isLt; omega
      have hm_act : 1 ≤ dst.active.card := Finset.Nonempty.card_pos hne
      have hm_act_le : dst.active.card ≤ m_max :=
        le_trans (Finset.card_le_univ _ |>.trans (by simp)) hm₀_le
      have hL_next : pauliSlotCount dst.active.card k ((2 : ℝ) ^ (-(tExp_next : ℤ))) ≤ L_max := by
        rw [← ht_next_eq]
        exact (pauliSlotCount_mono hk (Finset.card_le_univ _ |>.trans (by simp))
          (le_trans ht_min_pos.le (ht_bds (idx + 1)).1) (ht_bds (idx + 1)).2).trans hL_max
      let eA := dst.active.pauliActiveOrder
      let dbun := dst.toBundle P_pos tExp_cur k hk hwf.1 hwf.2.1 hwf.2.2.1 hwf.2.2.2
      let p_act_rat : Fin dst.active.card → RatPair := fun q => p_pos_rat (eA.symm q).1
      let z_act_rat : Fin dst.active.card → RatPair := fun q => dst.zPrevRat (eA.symm q).1
      have hd0_act : ∀ q : Fin dst.active.card, |(p_act_rat q).toReal / (z_act_rat q).toReal| ≤ 2 :=
        fun q => hd0_g (eA.symm q).1 (eA.symm q).2
      have ht_bun : t_min ≤ dbun.toIdeal.t := by
        change t_min ≤ (2 : ℝ) ^ (-(tExp_cur : ℤ)); rw [← ht_cur_eq]; exact (ht_bds idx).1
      have ht_next : t_min ≤ (2 : ℝ) ^ (-(tExp_next : ℤ)) := by rw [← ht_next_eq]; exact (ht_bds (idx + 1)).1
      have hprot_eq : prot =
          protoBind (detOneTransitionProto synth aExp tExp_next E_end dbun p_act_rat z_act_rat R_trot p_sk p_bits) fun out =>
            let passedSet : Finset (Fin m₀) :=
              dst.active.filter fun i => if hi : i ∈ dst.active then out.passed (eA ⟨i, hi⟩) = true else false
            let missedSet : Finset (Fin m₀) := dst.active \ passedSet
            let nextSt : DetRetryTreeState n m₀ :=
              { active := passedSet
                groups := [⟨dst.active.card, out.outCircuit⟩]
                hgrp_pos := fun g => by fin_cases g; exact hm_act
                assign := fun i hi => ⟨⟨0, by simp⟩, eA ⟨i, (Finset.mem_filter.mp hi).1⟩⟩
                zPrevRat := fun i => if hi : i ∈ dst.active then out.zNewRat (eA ⟨i, hi⟩) else dst.zPrevRat i }
            if isFinal then
              let V_ν := pauliV a ν
              protoMap (fun reads : Fin V_ν → (Fin out.outCircuit.L → SlotOutcome dst.active.card out.outCircuit.k) =>
                let voteFn : Fin m₀ → Option Bool := fun i =>
                  if hi : i ∈ passedSet then
                    let q := eA ⟨i, (Finset.mem_filter.mp hi).1⟩
                    some (detVoteSignBool (out.zNewRat q) reads q)
                  else none
                { passedState := nextSt, missed := missedSet, voteSign := voteFn })
                (protoRepeat V_ν (out.outCircuit.detReadoutProto synth R_trot p_sk p_bits))
            else
              .halt { passedState := nextSt, missed := missedSet, voteSign := fun _ => none } := by
        dsimp only [prot, detRetryTreeSubProto]; rw [dite_eq_left hne, dite_eq_left hwf]
      rw [hprot_eq]
      have htr := htrans hG_pos tExp_next E_end dbun p_act_rat z_act_rat hm_act_le hmG hL_g hL_next hnMix_g ht_bun ht_next
        hd0_act hD_g hk2n hkpow (hexp idx) (hexp (idx+1))
      let c := G_in * pauliN a + pauliN a + 2 * pauliV a E_end
      have hc : dst.groups.length * pauliN a + pauliN a + 2 * pauliV a E_end ≤ c :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hG_in) _) _
      have h := htr.mono hc (Nat.mul_le_mul_right _ hc) le_rfl (Nat.mul_le_mul_right _ hc)
      refine retry_bind (c' := if isFinal then pauliV a ν else 0) dst h ?_
      intro τ
      cases isFinal
      · exact ResetTreeCert.halt _
      · refine ResetTreeCert.map ?_ _
        have ho : (AdaptiveBatchProtocol.transcriptOut τ).outCircuit.L ≤ L_max ∧
            (AdaptiveBatchProtocol.transcriptOut τ).outCircuit.k = k := by
          obtain ⟨τh, τb, hEq⟩ := protoBind_transcriptOut_exists _ _ τ
          obtain ⟨τbell, hEqb⟩ := protoMap_transcriptOut_exists _ _ τb
          erw [hEq, hEqb]
          refine ⟨?_, rfl⟩
          change 4 ^ pauliSlotCountExp dst.active.card dbun.k tExp_next ≤ L_max
          rw [← pauliSlotCount_eq_pow_four_exp dbun.hk]; exact hL_next
        have hr := hread (AdaptiveBatchProtocol.transcriptOut τ).outCircuit hm_act_le ho.1 (by rw [ho.2]; exact hk2n)
          (by rw [ho.2]; exact hkpow)
        simpa only [Nat.mul_one, Nat.one_mul, ↓reduceIte] using hr.repeat (pauliV a ν)
    · dsimp only [prot, detRetryTreeSubProto]
      rw [dite_eq_left hne, dite_eq_right hwf]
      exact ResetTreeCert.halt _
  · dsimp only [prot, detRetryTreeSubProto]
    rw [dite_eq_right hne]
    exact ResetTreeCert.halt _

private lemma protoBind_transcriptCopies_dep_le {d α β : Type} [Fintype d] [DecidableEq d] {B C₁ C₂ : ℕ}
    (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (h₁ : ∀ τ, AdaptiveBatchProtocol.transcriptCopies (P := P) τ ≤ C₁)
    (h₂ : ∀ (τ₁ : AdaptiveBatchProtocol.Transcript P)
        (τ₂ : AdaptiveBatchProtocol.Transcript (f (AdaptiveBatchProtocol.transcriptOut τ₁))),
        AdaptiveBatchProtocol.transcriptCopies τ₂ ≤ C₂)
    (τ : AdaptiveBatchProtocol.Transcript (protoBind P f)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤ C₁ + C₂ := by
  rw [protoBind_transcriptCopies]
  exact Nat.add_le_add (h₁ _) (h₂ _ _)

set_option maxHeartbeats 700000 in
private lemma retry_cert_four {n m₀ : ℕ}
    (Q : ℕ → Bool → ℕ → DetRetryTreeState n m₀ → AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (P : AdaptiveBatchProtocol (QubitVec n) (DetRetryTreeOut n m₀) 2)
    (idx r E_end G_in : ℕ) (isFinal : Bool) (cst : DetRetryTreeState n m₀)
    (wf : ℕ → DetRetryTreeState n m₀ → Prop)
    (g d : ℕ) (cost : ℕ → Bool → ℕ → ℕ)
    (hP : P = protoBind (Q idx false (2 ^ (r + 1)) cst) fun o0 =>
      protoBind (Q (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
      protoBind (Q (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
      protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
        (Q (idx + 3 * 4 ^ r) isFinal E_end o2.passedState))
    (hq_wf : ∀ qIdx' qFin' qE' Gq' curSt', wf Gq' curSt' →
      ∀ τQ : AdaptiveBatchProtocol.Transcript (Q qIdx' qFin' qE' curSt'),
        wf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τQ).passedState)
    (hq_cert : ∀ i b e G s, wf G s → ResetTreeCert (Q i b e s) (cost G b e)
      (cost G b e * g) (2*n) (cost G b e * d))
    (hwf_st : wf G_in cst) :
    let A := cost G_in false (2^(r+1))
    let B := cost (2^(r+1)) false (2^(r+1))
    let C := cost (2^(r+1)) isFinal E_end
    let N := A + 2*B + C
    ResetTreeCert P N (N*g) (2*n) (N*d) := by
  intro A B C N
  rw [hP, show N = A + (B + (B + C)) by dsimp only [N]; omega]
  refine retry_bind cst (hq_cert _ _ _ _ _ hwf_st) ?_
  intro τ₀
  have h1 := hq_wf _ _ _ _ _ hwf_st τ₀
  refine retry_bind cst (hq_cert _ _ _ _ _ h1) ?_
  intro τ₁
  have h2 := hq_wf _ _ _ _ _ h1 τ₁
  refine retry_bind cst (hq_cert _ _ _ _ _ h2) ?_
  intro τ₂
  have h3 := hq_wf _ _ _ _ _ h2 τ₂
  exact (hq_cert _ _ _ _ _ h3).map _

set_option maxHeartbeats 2400000 in
lemma detRetryTreeSubProto_cert_of_step (synth : UniformFiniteSynth1) {n m₀ : ℕ}
    (P_pos : Fin m₀ → PauliString n) (R aExp : ℕ) (hR : 2 ≤ R)
    (ha_le : (2 : ℝ) ^ (-(aExp : ℤ)) ≤ 1 / 8)
    (hm₀ : 1 ≤ m₀) (k : ℕ) (hk : 1 ≤ k) (p_pos_rat : Fin m₀ → RatPair)
    (hp_pos : ∀ i : Fin m₀, 0 < (p_pos_rat i).toReal)
    (R_trot p_sk p_bits : ℕ) (hR_trot : 1 ≤ R_trot) (hp_sk : 1 ≤ p_sk)
    {m_max L_max : ℕ} {t_min α_step : ℝ} (ht_min_pos : 0 < t_min)
    (hm₀_le : m₀ ≤ m_max)
    (ht_min_le : t_min ≤ pauliStartStrength ((2 ^ R) ^ 2) m₀ ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hL_max : pauliSlotCount m₀ k (pauliC1 * (2 : ℝ) ^ (-(aExp : ℤ))) ≤ L_max)
    (hD2 : (64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)) ^ 2 /
        (2 * (R_trot : ℝ)) ≤ α_step / 2)
    (hsyn : (R_trot : ℝ) * ((2 * m_max : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_sk : ℝ)) ≤ α_step / 2)
    (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (dst : DetRetryTreeState n m₀)
    (hG_in : dst.groups.length ≤ G_in)
    (hmG : ∀ g : Fin dst.groups.length, (dst.groups.get g).1 ≤ m_max)
    (hL_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.L ≤ L_max)
    (hnMix_g : ∀ g : Fin dst.groups.length, (dst.groups.get g).2.nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (hD_g : ∀ (g : Fin dst.groups.length) (j : Fin (dst.groups.get g).2.nMix),
      (∑ i : Fin (dst.groups.get g).1, |((dst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
        |(pauliTwoLamRat (dst.groups.get g).2.uExp (dst.groups.get g).2.slotExp).toReal| * ((dst.groups.get g).1 : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (hd0_g : ∀ i ∈ dst.active, |(p_pos_rat i).toReal / (dst.zPrevRat i).toReal| ≤ 2)
    (hk2n : 4*k ≤ n) (hkpow : k = 2 ^ Nat.clog 2 k)
    {eMax : ℕ} (htMax : pauliStartStrengthExp ((2 ^ R) ^ 2) m₀ aExp ≤ eMax)
    (gUnit dUnit : ℕ)
    (htrans : ∀ {m G : ℕ} (_hG : 1 ≤ G) (uExp E : ℕ)
    (dbun : DetSavedGroupBundle n m G) (p_pos_rat z_prev_rat : Fin m → RatPair)
    (_hm_le : m ≤ m_max) (_hmG_le : ∀ g, dbun.mGrp g ≤ m_max)
    (_hL_bun : ∀ g, (dbun.circ g).L ≤ L_max)
    (_hL_u : pauliSlotCount m dbun.k ((2 : ℝ) ^ (-(uExp : ℤ))) ≤ L_max)
    (_hnMix_bun : ∀ g, (dbun.circ g).nMix ≤ pauliS ((2 : ℝ) ^ (-(aExp : ℤ))))
    (_ht_bun : t_min ≤ dbun.toIdeal.t) (_ht_u : t_min ≤ (2 : ℝ) ^ (-(uExp : ℤ)))
    (_hd0 : ∀ i : Fin m, |(p_pos_rat i).toReal / (z_prev_rat i).toReal| ≤ 2)
    (_hD_bun : ∀ g j, (∑ i : Fin (dbun.mGrp g), |((dbun.circ g).fieldCoeffsRat j i).toReal|) +
      |(pauliTwoLamRat (dbun.circ g).uExp (dbun.circ g).slotExp).toReal| * (dbun.mGrp g : ℝ) / 2 ≤
      64 * (m_max : ℝ) * (pauliS ((2 : ℝ) ^ (-(aExp : ℤ))) : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ))
    (_hkn : 4 * dbun.k ≤ n) (_hkp : dbun.k = 2 ^ Nat.clog 2 dbun.k)
    (_ht : dbun.tExp ≤ eMax) (_hu : uExp ≤ eMax),
    let a := (2 : ℝ) ^ (-(aExp : ℤ))
    let c := G * pauliN a + pauliN a + 2 * pauliV a E
    ResetTreeCert (detOneTransitionProto synth aExp uExp E dbun p_pos_rat z_prev_rat R_trot p_sk p_bits)
      c (c*gUnit) (2*n) (c*dUnit))
    (hread : ∀ {m : ℕ} (C : DetPauliSavedCircuit n m),
      m ≤ m_max → C.L ≤ L_max → 4*C.k ≤ n → C.k = 2 ^ Nat.clog 2 C.k →
      ResetTreeCert (C.detReadoutProto synth R_trot p_sk p_bits) 1 gUnit (2*n) dUnit) :
    let a : ℝ := (2 : ℝ) ^ (-(aExp : ℤ))
    let ν := 2 ^ R
    let _D_max : ℝ := 64 * (m_max : ℝ) * (pauliS a : ℝ) * Real.sqrt (L_max : ℝ) / t_min + 2 * (m_max : ℝ)
    let cap := detRetrySubCap a ν r G_in isFinal E_end
    let prot := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx isFinal E_end dst
    ResetTreeCert prot cap (cap * gUnit) (2*n)
      (cap * dUnit) := by
  intro a ν D_max cap prot
  let p_pos := fun i => (p_pos_rat i).toReal
  let subCap := detRetrySubCap a ν
  have hsubCap_zero : ∀ G_in isFinal E_end,
      subCap 0 G_in isFinal E_end = G_in * pauliN a + pauliN a + 2 * pauliV a E_end + if isFinal then pauliV a ν else 0 :=
    fun _ _ _ => rfl
  have hsubCap_succ : ∀ r G_in isFinal E_end,
      subCap (r + 1) G_in isFinal E_end =
        (subCap r G_in false (2 ^ (r + 1)) + subCap r G_in false (2 ^ (r + 1))) +
        2 * (subCap r (2 ^ (r + 1)) false (2 ^ (r + 1)) + subCap r (2 ^ (r + 1)) false (2 ^ (r + 1))) +
        (subCap r (2 ^ (r + 1)) isFinal E_end + subCap r (2 ^ (r + 1)) isFinal E_end) :=
    fun _ _ _ _ => rfl
  let cstWf : ℕ → DetRetryTreeState n m₀ → Prop := fun G_in cst =>
    cst.groups.length ≤ G_in ∧
    (∀ g : Fin cst.groups.length, (cst.groups.get g).1 ≤ m_max ∧
      (cst.groups.get g).2.L ≤ L_max ∧
      (cst.groups.get g).2.nMix ≤ pauliS a ∧
      (∀ j : Fin (cst.groups.get g).2.nMix,
        (∑ i : Fin (cst.groups.get g).1, |((cst.groups.get g).2.fieldCoeffsRat j i).toReal|) +
          |(pauliTwoLamRat (cst.groups.get g).2.uExp (cst.groups.get g).2.slotExp).toReal| *
            ((cst.groups.get g).1 : ℝ) / 2 ≤ D_max)) ∧
    (∀ i ∈ cst.active, |p_pos i / (cst.zPrevRat i).toReal| ≤ 2)
  have hcstWf_restrict : ∀ G_in cst S hS, cstWf G_in cst → cstWf G_in (cst.restrict S hS) :=
    fun _ _ _ hS h => ⟨h.1, h.2.1, fun i hi => h.2.2 i (hS hi)⟩
  have hcstWf_merge : ∀ G₁ G₂ cst₁ cst₂, cstWf G₁ cst₁ → cstWf G₂ cst₂ → cstWf (G₁ + G₂) (cst₁.merge cst₂) := by
    intro G₁ G₂ cst₁ cst₂ h₁ h₂
    refine ⟨by simp [DetRetryTreeState.merge]; omega, fun g => ?_, fun i hi => ?_⟩
    · by_cases hg : g.val < cst₁.groups.length
      · have hget : ((cst₁.merge cst₂).groups).get g = cst₁.groups.get ⟨g.val, hg⟩ := by
          dsimp only [DetRetryTreeState.merge]; exact List.getElem_append_left hg
        rw [hget]; exact h₁.2.1 ⟨g.val, hg⟩
      · have hg2 : g.val - cst₁.groups.length < cst₂.groups.length := by
          have hlen : (cst₁.merge cst₂).groups.length = cst₁.groups.length + cst₂.groups.length := List.length_append
          have hlt := g.isLt; omega
        have hget : ((cst₁.merge cst₂).groups).get g = cst₂.groups.get ⟨g.val - cst₁.groups.length, hg2⟩ := by
          dsimp only [DetRetryTreeState.merge]
          exact List.getElem_append_right (Nat.le_of_not_lt hg)
        rw [hget]; exact h₂.2.1 ⟨g.val - cst₁.groups.length, hg2⟩
    · dsimp only [DetRetryTreeState.merge] at hi ⊢
      by_cases hi1 : i ∈ cst₁.active
      · rw [ite_eq_left hi1]; exact h₁.2.2 i hi1
      · rw [ite_eq_right hi1]; exact h₂.2.2 i ((Finset.mem_union.mp hi).resolve_left hi1)
  have hcstWf_empty : ∀ G_in zP, cstWf G_in
      { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g,
        assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := zP } :=
    fun _ _ => ⟨Nat.zero_le _, fun g => Fin.elim0 g, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hsub_all : ∀ (r idx : ℕ) (isFinal : Bool) (E_end G_in : ℕ) (cst : DetRetryTreeState n m₀),
      cstWf G_in cst →
      let cP := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r idx isFinal E_end cst
      (∀ τ : AdaptiveBatchProtocol.Transcript cP,
        AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r G_in isFinal E_end ∧
        cstWf (2 ^ r) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
        (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ cst.active) ∧
      ResetTreeCert cP (subCap r G_in isFinal E_end)
        (subCap r G_in isFinal E_end * gUnit) (2*n) (subCap r G_in isFinal E_end * dUnit) := by
    intro r; induction r with
    | zero =>
        intro idx isFinal E_end G_in cst hwf_st

        have h0 := detRetryTreeSubProto_zero_copies_and_tv synth P_pos R aExp hR ha_le hm₀ k hk
          p_pos_rat hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
          idx isFinal E_end G_in cst hwf_st.1 (fun g => (hwf_st.2.1 g).1)
          (fun g => (hwf_st.2.1 g).2.1) (fun g => (hwf_st.2.1 g).2.2.1)
          (fun g => (hwf_st.2.1 g).2.2.2) hwf_st.2.2
        have hcert := detRetryTreeSubProto_zero_cert synth P_pos R aExp hR ha_le hm₀ k hk
          p_pos_rat hp_pos R_trot p_sk p_bits hR_trot hp_sk ht_min_pos hm₀_le ht_min_le hL_max hD2 hsyn
          idx isFinal E_end G_in cst hwf_st.1 (fun g => (hwf_st.2.1 g).1)
          (fun g => (hwf_st.2.1 g).2.1) (fun g => (hwf_st.2.1 g).2.2.1)
          (fun g => (hwf_st.2.1 g).2.2.2) hwf_st.2.2 hk2n hkpow htMax gUnit dUnit htrans hread
        refine ⟨fun τ => ?_, hcert⟩
        obtain ⟨hc, _, hm, hG, hM, hL, hN, hD, hz⟩ := h0.1 τ
        exact ⟨hc, ⟨hG, fun g => ⟨hM g, hL g, hN g, hD g⟩, hz⟩, hm⟩
    | succ r ih =>
        intro idx isFinal E_end G_in cst hwf_st
        -- Quarter helper from `ih`
        let cSub := detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r
        let cQ := detRetryTreeQuarter cSub
        have hQ_all : ∀ (qIdx : ℕ) (qFin : Bool) (qE Gq : ℕ) (qSt : DetRetryTreeState n m₀),
            cstWf Gq qSt →
            (∀ τ : AdaptiveBatchProtocol.Transcript (cQ qIdx qFin qE qSt),
              AdaptiveBatchProtocol.transcriptCopies τ ≤ subCap r Gq qFin qE + subCap r Gq qFin qE ∧
              cstWf (2 ^ (r + 1)) (AdaptiveBatchProtocol.transcriptOut τ).passedState ∧
              (AdaptiveBatchProtocol.transcriptOut τ).missed ⊆ qSt.active) ∧
            let c := subCap r Gq qFin qE + subCap r Gq qFin qE
            ResetTreeCert (cQ qIdx qFin qE qSt) c (c*gUnit) (2*n) (c*dUnit) := by
          intro qIdx qFin qE Gq qSt hqwf
          by_cases hne : qSt.active.Nonempty
          · have hcQ : cQ qIdx qFin qE qSt = protoBind (cSub qIdx qFin qE qSt) fun o₁ =>
                let missSt : DetRetryTreeState n m₀ :=
                  if hsub : o₁.missed ⊆ qSt.active then qSt.restrict o₁.missed hsub
                  else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }
                protoMap (fun o₂ =>
                  { passedState := o₁.passedState.merge o₂.passedState, missed := o₂.missed,
                    voteSign := fun i => match o₁.voteSign i with | some v => some v | none => o₂.voteSign i })
                  (cSub qIdx qFin qE missSt) := by dsimp only [cQ, detRetryTreeQuarter]; exact ite_eq_left hne
            have hih1 := ih qIdx qFin qE Gq qSt hqwf
            refine ⟨fun τ => ?_, ?_⟩
            · have hcop := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun τ' =>
                protoBind_transcriptCopies_dep_le _ _ (fun τ₁ => (hih1.1 τ₁).1) (fun τ₁ τ₂ => by
                  rw [protoMap_transcriptCopies]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  exact ((ih qIdx qFin qE Gq _ hmwf).1 _).1) τ') τ
              have hout := forall_transcriptOut_of_proto_eq hcQ
                (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active) (fun τ' => by
                  obtain ⟨τ₁, τ₂, heq⟩ := protoBind_transcriptOut_exists _ _ τ'
                  obtain ⟨τ₂', heq2⟩ := protoMap_transcriptOut_exists _ _ τ₂
                  rw [heq, heq2]
                  have hsub := (hih1.1 τ₁).2.2
                  have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                      qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                    else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                    rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
                  have h2 := (ih qIdx qFin qE Gq _ hmwf).1 τ₂'
                  refine ⟨?_, ?_⟩
                  · have hm := hcstWf_merge _ _ _ _ (hih1.1 τ₁).2.1 h2.2.1
                    rwa [show 2 ^ r + 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']; ring] at hm
                  · have hact_eq : (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                        qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                      else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }).active =
                        (AdaptiveBatchProtocol.transcriptOut τ₁).missed := by rw [dite_eq_left hsub]; rfl
                    have h2m := h2.2.2
                    rw [hact_eq] at h2m
                    exact h2m.trans hsub) τ
              exact ⟨hcop, hout.1, hout.2⟩
            · rw [hcQ]
              refine retry_bind qSt hih1.2 ?_
              intro τ₁
              refine ResetTreeCert.map ?_ _
              have hsub := (hih1.1 τ₁).2.2
              have hmwf : cstWf Gq (if h : (AdaptiveBatchProtocol.transcriptOut τ₁).missed ⊆ qSt.active then
                  qSt.restrict (AdaptiveBatchProtocol.transcriptOut τ₁).missed h
                else { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }) := by
                rw [dite_eq_left hsub]; exact hcstWf_restrict _ _ _ hsub hqwf
              exact (ih qIdx qFin qE Gq _ hmwf).2
          · have hcQ : cQ qIdx qFin qE qSt = .halt
                { passedState := { active := ∅, groups := [], hgrp_pos := fun g => Fin.elim0 g, assign := fun _ h => (Finset.notMem_empty _ h).elim, zPrevRat := qSt.zPrevRat }
                  missed := ∅, voteSign := fun _ => none } := by dsimp only [cQ, detRetryTreeQuarter]; exact ite_eq_right hne
            refine ⟨fun τ => ?_, ?_⟩
            · have h1 := transcriptCopies_le_nat_of_proto_eq hcQ (subCap r Gq qFin qE + subCap r Gq qFin qE) (fun _ => by simp [AdaptiveBatchProtocol.transcriptCopies]) τ
              have h2 := forall_transcriptOut_of_proto_eq hcQ (fun o => cstWf (2 ^ (r + 1)) o.passedState ∧ o.missed ⊆ qSt.active)
                (fun _ => ⟨hcstWf_empty _ _, Finset.empty_subset _⟩) τ
              exact ⟨h1, h2.1, h2.2⟩
            · rw [hcQ]
              exact ResetTreeCert.halt _
        have hc_succ : detRetryTreeSubProto synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits (r + 1) idx isFinal E_end cst =
            protoBind (cQ idx false (2 ^ (r + 1)) cst) fun o0 =>
            protoBind (cQ (idx + 4 ^ r) false (2 ^ (r + 1)) o0.passedState) fun o1 =>
            protoBind (cQ (idx + 2 * 4 ^ r) false (2 ^ (r + 1)) o1.passedState) fun o2 =>
            protoMap (fun o3 => DetRetryTreeOut.mk o3.passedState (o0.missed ∪ o1.missed ∪ o2.missed ∪ o3.missed) o3.voteSign)
              (cQ (idx + 3 * 4 ^ r) isFinal E_end o2.passedState) := rfl
        refine ⟨fun τ => ?_, ?_⟩
        · have hinv := detRetryTree_fourQuarters_inv cQ _ idx r E_end G_in isFinal cst cstWf
            (fun Gq qFin qE => subCap r Gq qFin qE + subCap r Gq qFin qE) hc_succ
            (fun qIdx' qFin' qE' Gq' curSt' hwf' => (hQ_all qIdx' qFin' qE' Gq' curSt' hwf').1)
            (fun qIdx' qFin' qE' curSt' τQ => detRetryTreeQuarter_active_sub cSub
              (fun qI qF qE'' qS t => detRetryTreeSubProto_active_sub synth P_pos R aExp hm₀ k hk p_pos_rat R_trot p_sk p_bits r qI qF qE'' qS t)
              qIdx' qFin' qE' curSt' τQ)
            hwf_st τ
          exact ⟨by rw [hsubCap_succ]; have := hinv.1; omega, hinv.2.1, hinv.2.2⟩
        · rw [hsubCap_succ]
          exact retry_cert_four cQ _ idx r E_end G_in isFinal cst cstWf gUnit dUnit
            (fun Gq qFin qE => subCap r Gq qFin qE + subCap r Gq qFin qE) hc_succ
            (fun i b e G s hw τ => ((hQ_all i b e G s hw).1 τ).2.1)
            (fun i b e G s hw => (hQ_all i b e G s hw).2) hwf_st

  have h := hsub_all r idx isFinal E_end G_in dst
    ⟨hG_in, fun g => ⟨hmG g, hL_g g, hnMix_g g, hD_g g⟩, hd0_g⟩
  exact h.2

end WUP.PauliTomography

