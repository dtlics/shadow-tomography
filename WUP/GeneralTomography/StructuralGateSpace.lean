import WUP.GeneralTomography.StructuralGatePoly
import WUP.GeneralTomography.StructuralFiniteRetainedPoly
import WUP.GeneralTomography.StructuralSpaceFinite

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork WUP.PauliTomography.UniformPair
open WUP.Foundations.CostedBatchProtocol WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

open FeedbackWords

def sourceFreshTables {n M a S k_q : ℕ} {ε : ℝ} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (s : (j : Fin (peelingLevels ε)) → SpaceFiniteLevel (ε:=ε) C O k_q j) : ℕ :=
  ∑ j : Fin (peelingLevels ε),
    let l := peelingLevels ε - 1 - j.val
    levelCacheCost C k_q j + peelingStages M k_q l *
      finiteAccTotal M (2^(s j).base.q_D) k_q j.val l ((finiteAccR M n S ε)^2)

lemma sourceFreshTables_le {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hk : 1 ≤ k_q) (hq : 2^k_q ≤ max 2 M)
    {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (hO : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (s : (j : Fin (peelingLevels ε)) → SpaceFiniteLevel (ε:=ε) C O k_q j)
    (hs : ∀ j, SpaceFiniteTable j (s j)) :
    sourceFreshTables s ≤ h3TotalCap (h3Size M n S ε) := by
  have pub := h3PublicBound (n:=n) hM hS hε0 hε1
  obtain ⟨hl,ht⟩ := pub.levels hM hε0 hε1 hMeps2
  let R := h3Size M n S ε
  let U := budget (1000 * R^45) + 18 * R *
    ((1000 * R^45)^17 + h3GenerationStageCap (h3PulseBound unconditionalFiniteSynthSpec R))
  apply le_trans (b := h3GenerationCap R) _ (Nat.le_add_left _ _)
  refine le_trans (b := ∑ _ : Fin (peelingLevels ε), U) (Finset.sum_le_sum ?_) ?_
  · intro j _
    have hst : peelingStages M k_q (peelingLevels ε-1-j.val) ≤ 18*R := by
      refine le_trans ?_ (ht j)
      simp only [peelingStages, Nat.add_sub_cancel, Nat.div_one]
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hk).mpr
      rw [Nat.succ_mul]
      have hh := Nat.le_mul_of_pos_right (peelingAExp M (peelingLevels ε-1-j.val)) hk
      omega
    exact Nat.add_le_add
      (levelCache_le hM haS hS hε0 hε1 hMeps2 hk hq C O hO hO_zb j).1
      (Nat.mul_le_mul hst ((hs j).2.2.1.trans (Nat.le_add_right _ _)))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right U hl

private lemma h8Size {n M S : ℕ} {η : ℝ} (hM : 1 ≤ M) (hS : 1 ≤ S)
    (hη : 0 < η) (hη1 : η ≤ 1/2) :
    let X := ((n:ℝ)+1)*M*S/η
    2 ≤ X ∧ (h3Size M n S η : ℝ) + 1 ≤ 2 * X := by
  intro X
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hs : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hx : 2 ≤ X := by
    apply (le_div_iff₀ hη).mpr
    calc
      2 * η ≤ 1 := by linarith
      _ ≤ ((n:ℝ)+1)*M*S := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by simp) hm) hs
  refine ⟨hx,?_⟩
  have he : h3Size M n S η = ⌈X⌉₊ := by
    unfold h3Size
    rw [Nat.cast_add,Nat.cast_one,mul_comm (M:ℝ), max_eq_right hx]
  rw [he]
  linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]

/-- A fixed additional polynomial covers input generation once for all
amplification repetitions, retaining the full H.8 trace and controller. -/
theorem thm_source_space_H8 (model : InputModel) :
    ∃ (C : ℝ) (d : ℕ) (A : ℝ) (b : ℕ), 1 ≤ C ∧ 1 ≤ A ∧
    ∀ {n M S k_q : ℕ} {a : Fin M → ℕ} {ε δ : ℝ},
    ∀ (hn : 1 ≤ n) (hM : 1 ≤ M), 1 ≤ S →
    0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ (hk : 1 ≤ k_q), 2 ^ k_q ≤ max 2 M →
    ∀ (c : (i : Fin M) → SourceCircuit (a i) n S)
      (E : (i : Fin M) → LocalGateCircuitDesc (a i) n S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ),
    model.Supplies c E (min ε (1/2)) →
    (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
    let q : ℕ := 2 ^ k_q
    let η := min ε (1/2)
    let X := ((n:ℝ)+1)*M*S/η
    let F := fun i => (E i).padToBudget
    FiniteSpaceResult (spaceController finiteCompiledSlotCleanSimWord dynamicPrec)
      hn hM hk F O ε δ C d (4 * spaceBatchRate M q ε)
      (spaceAmplifiedCopies M q ε δ) (C * (4 * spaceWidthRate n M S q ε)) ∧
    (∀ j (s : SpaceFiniteLevel (ε:=η) F O k_q j),
      SpaceFiniteTable j s → IsSourceSampler model.machine (fun i => (c i).pad) j s) ∧
    ∀ s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) F O k_q j,
    (∀ j, SpaceFiniteTable j (s j)) →
    ∀ G : ℝ, G ≤ C * X^d →
      16 * G + ((sourceFreshTables s + model.work c k_q η : ℕ) : ℝ) ≤ A * X^b := by
  obtain ⟨C,d,hC,hspace⟩ := thm_probe_space_finite
  have hp : Poly h3TotalCap := h3TotalCap_poly
  obtain ⟨U,u,hu⟩ := hp.add model.cap_poly
  have hpos : 0 ≤ (U:ℝ)*2^u := by positivity
  refine ⟨C,d,16*C + (U:ℝ)*2^u,max d u,hC,by linarith,?_⟩
  intro n M S k_q a ε δ hn hM hS he he1 hd hd1 hk hk' c E O h hz q η X F
  refine ⟨hspace hn hM le_rfl hS he he1 hd hd1 hk hk' O
    (InputModel.norm_of_zero hz) F (fun i => (zeroBlock_padToBudget _).trans (hz i)),
    fun j s hs => h.samplers hs.1.1, ?_⟩
  have hη : 0 < η := lt_min he (by norm_num)
  have hη1 : η ≤ 1/2 := min_le_right _ _
  have hme : 2 ≤ (M:ℝ)/η := (le_div_iff₀ hη).mpr (by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  intro s hs
  have hc := sourceFreshTables_le hM le_rfl hS hη (by linarith) hme hk hk'
    (InputModel.norm_of_zero hz) (fun i => (zeroBlock_padToBudget _).trans (hz i)) s hs
  have hw := (Nat.add_le_add hc (h.work_le hM hS hη (by linarith) hme hk hk' hz)).trans (hu _)
  have hw' : ((sourceFreshTables s + model.work c k_q η : ℕ) : ℝ) ≤ (U:ℝ) * ((h3Size M n S η:ℝ) + 1)^u := by
    exact_mod_cast hw
  obtain ⟨hx,hR⟩ := h8Size (n:=n) hM hS hη hη1
  have hx1 : 1 ≤ X := by change 2 ≤ X at hx; linarith
  intro G hG
  rw [add_mul]
  refine add_le_add ?_ (hw'.trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx1 (le_max_left d u)) (by linarith))) (by norm_num)
  calc
    _ ≤ (U:ℝ)*(2*X)^u := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hR u) (by positivity)
    _ = (U:ℝ)*2^u*X^u := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_right d u)) (by positivity)

theorem thm_source_space_unpadded (model : InputModel) {C : ℝ} (hC : 1 ≤ C) (d : ℕ) :
    ∃ (A : ℝ) (b : ℕ), 1 ≤ A ∧
    ∀ {n M a S k_q : ℕ} {η : ℝ},
    1 ≤ M → 1 ≤ S → 0 < η → η ≤ 1/2 →
    1 ≤ k_q → 2 ^ k_q ≤ max 2 M →
    ∀ (c : Fin M → SourceCircuit a n S)
      (E : Fin M → LocalGateCircuitDesc a n S)
      (O : Fin M → HermitianMat (QubitVec n) ℂ),
    (∀ i, (c i).Supplies model.machine (model.limit (h3Size M n S η)) (E i)) →
    (∀ i, zeroBlock (evalLocalCircuit (E i)) = (O i).mat) →
    let X := ((n:ℝ)+1)*M*S/η
    ∀ s : (j : Fin (peelingLevels η)) → SpaceFiniteLevel (ε:=η) E O k_q j,
    (∀ j, SpaceFiniteTable j (s j)) →
    ∀ G : ℝ, G ≤ C * X^d →
      16 * G + ((sourceFreshTables s + model.machine.inputCost c k_q η : ℕ) : ℝ) ≤ A * X^b := by
  have hp : Poly h3TotalCap := h3TotalCap_poly
  obtain ⟨U,u,hu⟩ := hp.add model.cap_poly
  have hpos : 0 ≤ (U:ℝ)*2^u := by positivity
  refine ⟨16*C + (U:ℝ)*2^u,max d u,by linarith,?_⟩
  intro n M a S k_q η hM hS hη hη1 hk hk' c E O h hz X s hs
  have hme : 2 ≤ (M:ℝ)/η := (le_div_iff₀ hη).mpr (by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith)
  have hnorm : ∀ i, ‖(O i).mat‖ ≤ 1 := fun i => by
    rw [← hz i]
    exact zeroBlock_norm_le_one (evalLocalCircuit_mem_unitary (E i))
  have ha := (E ⟨0,hM⟩).haS
  have hc := sourceFreshTables_le hM ha hS hη (by linarith) hme hk hk' hnorm hz s hs
  have hi := InputModel.work_unpadded_le (model:=model) hM ha hS hη (by linarith) hme hk hk'
    E O hnorm hz h
  have hw := (Nat.add_le_add hc hi).trans (hu _)
  have hw' : ((sourceFreshTables s + model.machine.inputCost c k_q η : ℕ) : ℝ) ≤ (U:ℝ) * ((h3Size M n S η:ℝ) + 1)^u := by
    exact_mod_cast hw
  obtain ⟨hx,hR⟩ := h8Size (n:=n) hM hS hη hη1
  have hx1 : 1 ≤ X := by change 2 ≤ X at hx; linarith
  intro G hG
  rw [add_mul]
  refine add_le_add ?_ (hw'.trans ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hx1 (le_max_left d u)) (by linarith))) (by norm_num)
  calc
    _ ≤ (U:ℝ)*(2*X)^u := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hR u) (by positivity)
    _ = (U:ℝ)*2^u*X^u := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (le_max_right d u)) (by positivity)

end WUP.GeneralTomography
