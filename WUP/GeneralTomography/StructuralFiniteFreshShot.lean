import WUP.GeneralTomography.StructuralSynthesisWork
import WUP.GeneralTomography.StructuralFreshH5Shot

/-! # Finite shared bit-plane preparation and positive-time Taylor simulation for H.5 -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def finiteShPrepWord (p_g a_coh q_M q_bit M d_batch b_v B_bits : ℕ) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch) ++
  finitePrep p_g
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitWeightNat b_v B_bits q_bit)


lemma bitWeight_spec (b B q : ℕ) (hB : B+1 ≤ 2^q) :
    ∃ Z : ℝ, 0 < Z ∧ (∀ x, (bitWeightNat b B q x : ℝ) = Z * (bitPrepAmp b B q x)^2) ∧
      Nat.log 2 (∑ x, bitWeightNat b B q x) ≤ b+B+1 := by
  have hz : (0:ℝ) < bitWeightTotal b B := Nat.cast_pos.mpr (bitWeightTotal_pos _ _)
  have he (x : QubitVec q) :
      (bitWeightNat b B q x : ℝ) = (bitWeightTotal b B : ℝ) * (bitPrepAmp b B q x)^2 := by
    rw [bitPrepAmp, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hz.ne']
  refine ⟨_,hz,he,?_⟩
  have hs : ∑ x, bitWeightNat b B q x = bitWeightTotal b B := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum]
    simp_rw [he]
    rw [← Finset.mul_sum, bitPrepAmp_sq_sum_eq_one _ _ _ hB, mul_one]
  rw [hs]
  refine (Nat.log_mono_right (b := 2) (show bitWeightTotal b B ≤ 2^(b+B+1) from ?_)).trans_eq
    (Nat.log_pow (by decide) _)
  unfold bitWeightTotal
  rw [pow_succ]
  have h1 : 2^b ≤ 2^(b+B) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^B ≤ 2^(b+B) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma finiteShPrepWord_length_le (p_g : ℕ) (hp : 1 ≤ p_g) (a_coh q_M q_bit M d_batch b_v B_bits : ℕ) :
    (finiteShPrepWord p_g a_coh q_M q_bit M d_batch b_v B_bits).length ≤
      q_M + 2^q_bit * (finiteGateCount 2 p_g + 108*q_bit + 12) := by
  rw [finiteShPrepWord,List.length_append,hadamardLayerWord_length]
  exact Nat.add_le_add_left (finitePrep_length_le p_g
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitWeightNat b_v B_bits q_bit) hp) _

lemma finiteShPrepWord_replaces (p_g : ℕ) (hp : 1 ≤ p_g) (a_coh q_M q_bit M d_batch b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2^q_bit) :
    Replaces (finiteShPrepWord p_g a_coh q_M q_bit M d_batch b_v B_bits)
      (shPrepWord unconditionalFiniteSynthSpec p_g a_coh q_M q_bit M d_batch b_v B_bits)
      (2 * ((2:ℝ)^q_bit * (2:ℝ)^(-(p_g:ℝ)))) := by
  have hv := finitePrep_spec p_g
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitWeightNat b_v B_bits q_bit) hp (bitPrepAmp b_v B_bits q_bit) _ (bitWeight_spec _ _ _ hB)
  have hw := evalCliffordTWord_binaryTreePrep unconditionalFiniteSynthSpec p_g hp
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitPrepAmp b_v B_bits q_bit) (bitPrepAmp_nonneg _ _ _) (bitPrepAmp_sq_sum_eq_one _ _ _ hB)
  have h := (Replaces.refl (hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch))).append
    (Replaces.approx hv.2.2 hw.2.1)
  simp only [zero_add] at h
  exact h

def finiteSharedCtrl {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) : List (CliffordTGate N_tot) :=
  let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
  let w_prep := embedCliffordTWord shEmb (finiteShPrepWord p_g a_coh q_M q_bit M (K * n) b_v B_bits)
  let cohEmb : Fin (cohEffTotal N_idx q_M q_D 0) ↪ Fin N_tot :=
    (shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb
  let w_selE := ctrlCoherentIndexedEffectWord (b_acc := 0) en cohEmb
    (fun r => hdisj _) addrEmb yEmb w_idx acc true
  let w_selZ := shCtrlZSelectWord en shEmb hdisj B_bits (by omega) hqM
  let w_selBS := shCtrlBitSignWord en shEmb hdisj B_bits hB hqM v_sgn v_mag
  adjointCliffordTWord w_prep ++ w_selE ++ w_selZ ++ w_selBS ++ w_prep

lemma finiteSharedCtrl_length_le {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    (finiteSharedCtrl p_g b_v B_bits hB hqM en shEmb hdisj e_s e_coh_wire
      addrEmb yEmb w_idx acc v_sgn v_mag).length ≤
      (2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)) +
      2 * (q_M + 2 ^ q_bit * (finiteGateCount 2 p_g + 108 * q_bit + 12)) +
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by
  dsimp only [finiteSharedCtrl]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have hp := finiteShPrepWord_length_le p_g hp_g (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n) b_v B_bits
  have he := ctrlCoherentIndexedEffectWord_length_le (b_acc := 0) en
    ((shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb) (fun r => hdisj _) addrEmb yEmb w_idx acc true
  have hz := shCtrlZSelectWord_length_le en shEmb hdisj B_bits (by omega) hqM
  have hbs := shCtrlBitSignWord_length_le en shEmb hdisj B_bits hB hqM v_sgn v_mag
  have hcomb : M * (108 * (q_bit + q_M) + 29) + M * B_bits * (108 * (q_bit + q_M) + 27) ≤
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by
    have h1 : M * B_bits * (108 * (q_bit + q_M) + 27) ≤ M * B_bits * (108 * (q_bit + q_M) + 29) :=
      Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ M * (108 * (q_bit + q_M) + 29) + M * B_bits * (108 * (q_bit + q_M) + 29) :=
          Nat.add_le_add_left h1 _
      _ = M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by ring
  simp only [Nat.mul_zero, Nat.add_zero] at he
  omega

lemma finiteSharedCtrl_replaces {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    Replaces (finiteSharedCtrl p_g b_v B_bits hB hqM en shEmb hdisj e_s e_coh_wire
      addrEmb yEmb w_idx acc v_sgn v_mag)
      (ctrlSharedQSVTBlockEncWord unconditionalFiniteSynthSpec p_g b_v B_bits hB hqM en shEmb hdisj
        e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag)
      (4 * ((2:ℝ)^q_bit * (2:ℝ)^(-(p_g:ℝ)))) := by
  have h := (finiteShPrepWord_replaces p_g hp_g (w_anc + q_D + effExtraWidth (q_M + q_D) 0)
    q_M q_bit M (K*n) b_v B_bits hB).embed shEmb
  rw [show (4:ℝ) * ((2:ℝ)^q_bit * (2:ℝ)^(-(p_g:ℝ))) =
    2 * ((2:ℝ)^q_bit * (2:ℝ)^(-(p_g:ℝ))) + 0 + 0 + 0 +
    2 * ((2:ℝ)^q_bit * (2:ℝ)^(-(p_g:ℝ))) by ring]
  unfold finiteSharedCtrl ctrlSharedQSVTBlockEncWord
  exact (((h.adj.append (.refl _)).append (.refl _)).append (.refl _)).append h

def positiveSignal {m a d : ℕ} (w : List (CliffordTGate (h6Total (h7QLen m) m a d))) :
    List (CliffordTGate (h7CoreTotal m a d)) :=
  embedCliffordTWord (h7CoreH6Emb m a d)
    (compiledCtrlReusableProdWord fun _ : Fin m =>
      [.Tdag (h6En (h7QLen m) m a d), .Tdag (h6En (h7QLen m) m a d)] ++ w)

def finitePositiveSim {m a d : ℕ} (p num J r : ℕ)
    (w : List (CliffordTGate (h6Total (h7QLen m) m a d))) : List (CliffordTGate (h7Total m a d)) :=
  let P := finiteTaylor p m a d num (J*r)
  let V := embedCliffordTWord (h7CoreEmb m a d)
    (adjointCliffordTWord P ++ positiveSignal w ++ h7JunkWord m a d ++ P)
  let R := h7ReflectWord m a d
  (List.replicate r (V ++ R ++ adjointCliffordTWord V ++ R ++ V)).flatten

lemma finitePositiveSim_length_le {m a d : ℕ} (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (num J : ℕ) (r : ℕ) (w_ctrl : List (CliffordTGate (h6Total (h7QLen m) m a d))) (G_ctrl : ℕ)
    (hG : w_ctrl.length ≤ G_ctrl) :
    (finitePositiveSim p_g num J r w_ctrl).length ≤
      r * (3 * (m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) +
        2 * (2 ^ h7QLen m * (finiteGateCount 2 p_g + 108 * h7QLen m + 12)) +
        54 * h7QLen m + 8) + 2 * (108 * h7CoreAncCount m a + 16)) := by

  let P := finiteTaylor p_g m a d num (J*r)
  have hP : P.length ≤ 2 ^ h7QLen m * (finiteGateCount 2 p_g + 108 * h7QLen m + 12) := by
    exact finitePrep_length_le p_g
      (h7CoreLenEmb m a d) (h7PrepAncEmb m a d) (h7PrepFlag m a d)
      (h7CoreLenEmb m a d).injective (h7PrepAncEmb m a d).injective
      (offsetEmb_disj _ _ (Or.inl (by unfold h6Total; omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold h6Total; omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (taylorPrepWeight m num (J*r)) hp_g
  have hjunk : (h7JunkWord m a d).length ≤ 54 * h7QLen m + 8 := by
    rw [h7JunkWord]; exact (mcxPatternWord_length_le _ _ _ _ _ _ _ _).trans (by omega)
  have hh6 : (positiveSignal w_ctrl).length ≤
      m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) := by
    rw [positiveSignal, embedCliffordTWord_length]
    exact compiledCtrlReusableProdWord_length_le _ (G_ctrl + 2) fun _ => by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hmul : m * ((G_ctrl + 2) + 120 * h7QLen m + 108 * a + 31 * counterBits m + 26) =
      m * (G_ctrl + 120 * h7QLen m + 108 * a + 31 * counterBits m + 28) := by ring

  have hR := h7ReflectWord_length_le m a d
  have hflat : ∀ (k : ℕ) (L : List (CliffordTGate (h7Total m a d))),
      (List.replicate k L).flatten.length = k * L.length := by
    intro k L; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ, ih]; ring

  unfold finitePositiveSim
  rw [hflat]
  apply Nat.mul_le_mul_left
  simp only [List.length_append, embedCliffordTWord_length, adjointCliffordTWord_length]
  unfold P at hP
  omega

lemma positiveSignal_replaces {m a d : ℕ}
    {v w : List (CliffordTGate (h6Total (h7QLen m) m a d))} {δ x : ℝ}
    (hx : 0 ≤ x) (h : Replaces v w δ) :
    Replaces (positiveSignal v) (h7H6Word x w) (m * δ) := by
  simp only [positiveSignal, h7H6Word, sgnPhaseWord, ite_eq_left hx, compiledCtrlReusableProdWord]
  apply Replaces.embed
  rw [show (m:ℝ) = ((List.finRange m).reverse.length : ℝ) by simp]
  apply Replaces.flatMap
  intro k
  unfold h6StepWord
  rw [show δ = 0 + (0 + δ) + 0 by ring]
  exact ((Replaces.refl _).append ((Replaces.refl _).append h)).append (.refl _)

lemma finitePositiveSim_replaces {m a d : ℕ} (p num den r : ℕ)
    (hp : 1 ≤ p) (hd : 0 < den) (hr : 0 < r)
    (hle : |((num:ℝ) / den) / r| ≤ 1/2)
    {v w : List (CliffordTGate (h6Total (h7QLen m) m a d))} {δ : ℝ}
    (h : Replaces v w δ) :
    Replaces (finitePositiveSim p num den r v)
      (compiledCleanSimWord unconditionalFiniteSynthSpec p ((num:ℝ) / den) r w)
      (3*r * (m * δ + 4 * ((2:ℝ)^h7QLen m * (2:ℝ)^(-(p:ℝ))))) := by
  let x := ((num:ℝ) / den) / r
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : |x| = (num:ℝ) / ((den*r:ℕ):ℝ) := by
    rw [abs_of_nonneg hx]; unfold x; rw [div_div, Nat.cast_mul]
  have hP := finiteTaylor_replaces p m a d num (den*r) hp (by positivity) hx' hle
  have hN := positiveSignal_replaces hx h
  have hV := (((hP.adj.append hN).append (.refl (h7JunkWord m a d))).append hP).embed (h7CoreEmb m a d)
  have hR := Replaces.refl (h7ReflectWord m a d)
  have hW := ((((hV.append hR).append hV.adj).append hR).append hV).repeatWord r
  convert hW using 1 <;> first | rfl | ring

def finiteFreshShotWord {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (num den : ℕ) (r_seg m_tay : ℕ)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    List (CliffordTGate (K * n + (M + h7AncCount m_tay
      (sharedAncWidth (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit)))) :=
  let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
  let a_H := sharedAncWidth a_coh q_M q_bit
  let w_ctrl := finiteSharedCtrl p_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  let w_sim := finitePositiveSim p_g num den r_seg w_ctrl
  probeYRotWord (freshShotProbeEmb K n M m_tay a_H) ++
    embedCliffordTWord (freshShotWireEquiv K n M m_tay a_H).toEmbedding w_sim ++
    hadamardLayerWord (freshShotProbeEmb K n M m_tay a_H)

lemma finiteFreshShotWord_length_le {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (num den : ℕ) (r_seg m_tay : ℕ)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let a_H := sharedAncWidth a_coh q_M q_bit
    let G_ctrl := (2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)) +
      2 * (q_M + 2 ^ q_bit * (finiteGateCount 2 p_g + 108 * q_bit + 12)) +
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29)
    (finiteFreshShotWord p_g b_v B_bits hB hqM num den r_seg m_tay
      e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag).length ≤
      4 * M +
        r_seg * (3 * (m_tay * (G_ctrl + 120 * h7QLen m_tay + 108 * a_H + 31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (finiteGateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay a_H + 16)) := by
  intro a_coh a_H G_ctrl
  dsimp only [finiteFreshShotWord]
  simp only [List.length_append, probeYRotWord_length, embedCliffordTWord_length, hadamardLayerWord_length]
  have hc := finiteSharedCtrl_length_le p_g hp_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  have hs := finitePositiveSim_length_le p_g hp_g num den r_seg _ G_ctrl hc
  dsimp only [a_H, a_coh] at hs ⊢
  omega

lemma finiteFreshShotWord_replaces {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (num den : ℕ) (r_seg m_tay : ℕ)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ)
    (hden : 0 < den) (hr : 0 < r_seg) (hle : |((num:ℝ)/den)/r_seg| ≤ 1/2) :
    Replaces (finiteFreshShotWord p_g b_v B_bits hB hqM num den r_seg m_tay
      e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag)
      (freshShotCircuitWord unconditionalFiniteSynthSpec p_g b_v B_bits hB hqM ((num:ℝ)/den) r_seg m_tay
        e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag)
      (12*r_seg*((m_tay:ℝ)*((2:ℝ)^q_bit*(2:ℝ)^(-(p_g:ℝ))) + (2:ℝ)^h7QLen m_tay*(2:ℝ)^(-(p_g:ℝ)))) := by
  let a_H := sharedAncWidth (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit
  have hc := finiteSharedCtrl_replaces p_g hp_g b_v B_bits hB hqM
    (h6En (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6ShDataEmb (h7QLen m_tay) m_tay a_H (M + K * n))
    (h6En_ne_shData (h7QLen m_tay) m_tay a_H (M + K * n))
    e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
  have h := finitePositiveSim_replaces p_g num den r_seg hp_g hden hr hle hc
  have hy := Replaces.refl (probeYRotWord (freshShotProbeEmb K n M m_tay a_H))
  have hh := Replaces.refl (hadamardLayerWord (freshShotProbeEmb K n M m_tay a_H))
  convert (hy.append (h.embed (freshShotWireEquiv K n M m_tay a_H).toEmbedding)).append hh using 1 <;>
    first | rfl | ring

end WUP.GeneralTomography.SynthesisWork

