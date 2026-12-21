import WUP.GeneralTomography.StructuralSpaceSlotWorkDef
import WUP.GeneralTomography.StructuralSpaceSimWork
import WUP.GeneralTomography.StructuralSpaceCost

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement SynthesisWork
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

theorem finiteSlotWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {M q X q_M L ps pc pg m G l f : ℕ} (weights : Fin M → ℤ) (R : ℝ),
      1024 ≤ R → (M:ℝ) ≤ R → (q:ℝ) ≤ R → (X:ℝ) ≤ R → (L:ℝ) ≤ R →
      (2:ℝ)^q_M ≤ R → M ≤ 2^q_M →
      1 ≤ ps → 1 ≤ pc → 1 ≤ pg →
      (ps:ℝ) ≤ R^A → (pc:ℝ) ≤ R^A → (pg:ℝ) ≤ R^A → (m:ℝ) ≤ R^A →
      (hashedRSlot M q X:ℝ) ≤ R^A → (G:ℝ) ≤ R^A → (f:ℝ) ≤ R^10000 →
      0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) →
      (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) ≤
        2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      (L:ℝ) * finiteSlotWork ps pc pg (hashedRSlot M q X) m q_M G weights l f ≤ R^D := by
  let B := A + 10001
  obtain ⟨E₁,h₁⟩ := finiteSlotPrepWork_le B
  obtain ⟨E₂,h₂⟩ := finiteCtrlWork_le A
  obtain ⟨E₃,h₃⟩ := finiteSimWork_le B
  let E := E₁ + A + E₂ + E₃
  refine ⟨E + 2, ?_⟩
  intro M q X q_M L ps pc pg m G l f weights R hR hM hq hX hL hqR hqM
    hps hpc hpg hps' hpc' hpg' hm hr hG hf ha ha'
  have hR1 : 1 ≤ R := by linarith
  have hR2 : 2 ≤ R := by linarith
  have hB : R^A ≤ R^B := pow_le_pow_right₀ hR1 (by unfold B; omega)
  have hα := (ha'.trans (show (2:ℝ)^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 ≤ R^B from by
    calc _ ≤ R^87 * R^2 * R^2 * R^4 := by gcongr
         _ = R^95 := by ring
         _ ≤ _ := pow_le_pow_right₀ hR1 (by unfold B; omega)))
  have hs := h₁ weights R hR hps (hps'.trans hB)
    (hf.trans (pow_le_pow_right₀ hR1 (by unfold B; omega))) hqR hqM ha hα
  have hc := mul_le_mul hG (h₂ R hR hpc hpc') (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at hc
  let den : ℕ := 2 * 2^f
  let num : ℕ := ∑ i, ((weights i).natAbs + l)
  let r := hashedRSlot M q X
  have hd : (Nat.clog 2 den:ℝ) ≤ R^B := by
    have h1 : Nat.clog 2 den ≤ 1+f := by
      apply (Nat.clog_le_iff_le_pow one_lt_two).mpr
      rw [pow_add, pow_one]
    have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
    push_cast at h2
    have h3 : 1 ≤ R^(10000:ℕ) := one_le_pow₀ hR1
    refine le_trans ?_ (pow_le_pow_right₀ hR1 (by unfold B; omega : 10000+1 ≤ B))
    rw [pow_succ]
    nlinarith only [hR2,hf,h2,h3]
  have hr0 : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hstep : |(-(num:ℝ)/den)/(r:ℝ)| ≤ 1/2 := by
    have he := slotAlpha_eq_num weights l (2^f) (by positivity)
    rw [Nat.cast_pow, Nat.cast_ofNat] at he
    have hceil : 2 * ((num:ℝ)/den) ≤ (r:ℝ) := by
      rw [← he]
      refine le_trans (mul_le_mul_of_nonneg_left ha' (by norm_num : (0:ℝ) ≤ 2)) ?_
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [neg_div, neg_div, abs_neg, abs_of_nonneg (by positivity),
      div_le_iff₀ (Nat.cast_pos.mpr hr0)]
    linarith
  have ht := h₃ R hR hpg (hpg'.trans hB) (hm.trans hB) (hr.trans hB) hd (by unfold den; positivity) hr0 hstep
  have hs' := hs.trans (pow_le_pow_right₀ hR1 (by unfold E; omega : E₁ ≤ E))
  have hc' := hc.trans (pow_le_pow_right₀ hR1 (by unfold E; omega : A+E₂ ≤ E))
  have ht' := ht.trans (pow_le_pow_right₀ hR1 (by unfold E; omega : E₃ ≤ E))
  unfold finiteSlotWork
  simp only [Nat.cast_add, Nat.cast_mul]
  have hab := add_le_add (add_le_add hs' hc') ht'
  calc _ ≤ R * (R^E + R^E + R^E) := mul_le_mul hL hab (by positivity) (by positivity)
       _ ≤ R * (R^E * R) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         nlinarith only [mul_le_mul_of_nonneg_left (by linarith : 3 ≤ R) (by positivity : 0 ≤ R^E)]
       _ = R^(E+2) := by ring

theorem finiteSlotCost_bounds_fixed :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C q_M L k G_C G_E : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ R → unconditionalFiniteSynthSpec.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (L : ℝ) ≤ R → (k : ℝ) ≤ R →
    (G_C : ℝ) ≤ R → (G_E : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R → M ≤ 2^q_M →
    ∃ p_sel p_ctrl p_g : ℕ,
    (p_sel,p_ctrl,p_g) = (let pp := slotPrecisions unconditionalFiniteSynthSpec M (2^k_q) X q_M a_C j_t G_C G_E (hashedMSlot n K M (2^k_q) X W (ξ/4)) (hashedXiSlot n K M (2^k_q) X W (ξ/4)); (pp.1,pp.2,pp.1)) ∧
    let q : ℕ := 2 ^ k_q
    let r_sim := hashedRSlot M q X
    let m_sim := hashedMSlot n K M q X W (ξ / 4)
    let p_coin := hashedPCoin n K M q X W (ξ / 4)
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (unconditionalFiniteSynthSpec.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    let G_slot := r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k
    1 ≤ p_sel ∧ 1 ≤ p_ctrl ∧ 1 ≤ p_g ∧
    (∀ {f l : ℕ} (weights : Fin M → ℤ), (f:ℝ) ≤ R^10000 →
      0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) →
      (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) ≤
        2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      (L:ℝ) * finiteSlotWork p_sel p_ctrl p_g r_sim m_sim q_M G_ham weights l f ≤ R^D) ∧
    (q_work : ℝ) ≤ 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
       paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))) ∧
    ((L * (G_slot + q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) : ℕ) : ℝ) ≤ R^D ∧
    ∀ α δ_C : ℝ, 0 ≤ α → α ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      δ_C ≤ slotCostDelta n K M q X W ξ →
      (L : ℝ) * (ξ_sim + α * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ / (hashedBTotal n K M q X W : ℝ) := by
  obtain ⟨A,hd⟩ := slotCost_bounds_plus_fixed unconditionalFiniteSynthSpec
  obtain ⟨D,hw⟩ := finiteSlotWork_le A
  refine ⟨max A D, ?_⟩
  intro n K M k_q X j_t a_C q_M L k G_C G_E W ξ R hM hkq hX hξ hξ1 hj hL
    hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2 hqM
  obtain ⟨p,c,g,hfix,hp,hc,hg,hp',hc',hg',hm,hr,hG,hwidth,hcost,htv⟩ := hd (n:=n) (K:=K) (W:=W)
    hM hkq hX hξ hξ1 hj hL hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2
  have hR1 : 1 ≤ R := by linarith
  refine ⟨p,c,g,hfix,hp,hc,hg,?_,hwidth,hcost.trans (pow_le_pow_right₀ hR1 (le_max_left _ _)),htv⟩
  intro f l weights hf' ha ha'
  exact (hw weights R hRbig hMR hqR hXR hLR hMR2 hqM hp hc hg hp' hc' hg' hm hr hG hf' ha ha').trans
    (pow_le_pow_right₀ hR1 (le_max_right _ _))

theorem finiteSlotCost_bounds :
    ∃ D : ℕ, ∀ {n K M k_q X j_t a_C q_M L k G_C G_E : ℕ} {W ξ R : ℝ},
    1 ≤ M → 1 ≤ k_q → 2 ^ 12 * M ^ 3 ≤ X → 0 < ξ → ξ < 1 →
    j_t ≤ X → (L : ℝ) ≤ 2^56 * (M : ℝ) →
    1024 ≤ R → unconditionalFiniteSynthSpec.constC ≤ R → (M : ℝ) ≤ R → ((2 ^ k_q : ℕ) : ℝ) ≤ R →
    (X : ℝ) ≤ R → 1 / ξ ≤ R → (L : ℝ) ≤ R → (k : ℝ) ≤ R →
    (G_C : ℝ) ≤ R → (G_E : ℝ) ≤ R → (a_C : ℝ) ≤ R → (2 : ℝ)^q_M ≤ R → M ≤ 2^q_M →
    ∃ p_sel p_ctrl p_g : ℕ,
    let q : ℕ := 2 ^ k_q
    let r_sim := hashedRSlot M q X
    let m_sim := hashedMSlot n K M q X W (ξ / 4)
    let p_coin := hashedPCoin n K M q X W (ξ / 4)
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * G_C + G_E +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (unconditionalFiniteSynthSpec.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    let G_slot := r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen unconditionalFiniteSynthSpec p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (unconditionalFiniteSynthSpec.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k
    1 ≤ p_sel ∧ 1 ≤ p_ctrl ∧ 1 ≤ p_g ∧
    (∀ {f l : ℕ} (weights : Fin M → ℤ), (f:ℝ) ≤ R^10000 →
      0 < (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) →
      (1/2:ℝ)*∑ i, (|(weights i:ℝ)/2^f| + |(l:ℝ)/2^f|) ≤
        2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      (L:ℝ) * finiteSlotWork p_sel p_ctrl p_g r_sim m_sim q_M G_ham weights l f ≤ R^D) ∧
    (q_work : ℝ) ≤ 100 * ((a_C : ℝ) + q_M + counterBits (2*j_t+1) +
       paperLog (max 2 ((M:ℝ)*X*q/(ξ/4)))) ∧
    ((L * (G_slot + q_work + 4*k) + L*M*(Nat.clog 2 k + 3 + p_coin) : ℕ) : ℝ) ≤ R^D ∧
    ∀ α δ_C : ℝ, 0 ≤ α → α ≤ 2^87 * (M:ℝ)^2 * (q:ℝ)^2 * (X:ℝ)^4 →
      δ_C ≤ slotCostDelta n K M q X W ξ →
      (L : ℝ) * (ξ_sim + α * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ / (hashedBTotal n K M q X W : ℝ) := by
  obtain ⟨D,hD⟩ := finiteSlotCost_bounds_fixed
  refine ⟨D, ?_⟩
  intro n K M k_q X j_t a_C q_M L k G_C G_E W ξ R hM hkq hX hξ hξ1 hj hL
    hRbig hf hMR hqR hXR hiR hLR hkR hCR hER haR hMR2 hqM
  obtain ⟨p,c,g,_,h⟩ := hD (n:=n) (K:=K) (W:=W) hM hkq hX hξ hξ1 hj hL hRbig hf
    hMR hqR hXR hiR hLR hkR hCR hER haR hMR2 hqM
  exact ⟨p,c,g,h⟩

end WUP.GeneralTomography
