import WUP.GeneralTomography.StructuralFiniteSamplerSpec
import WUP.GeneralTomography.StructuralFiniteRetainedBatch
import WUP.GeneralTomography.StructuralFreshBatchCost

/-! Generated controlled indexed effects and their two exact batch moments. -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private def transportSamplerWord {α β : Type} {x : α} {y : β} (h : HEq x y) : α :=
  cast (type_eq_of_heq h).symm y

private lemma transportSamplerWord_eq {α β : Type} {x : α} {y : β} (h : HEq x y) :
    transportSamplerWord h = x := by
  cases h
  rfl

private lemma finiteFlat_eq (K n : ℕ) (xs : Fin K → QubitVec n) :
    batchFlatEquiv K n xs = retainedFlatEquiv K n xs := by
  funext i
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst n; simp at i; exact Fin.elim0 i)
  simp [batchFlatEquiv, batchAncEquiv, hn, Equiv.piCongrLeft', retainedFlatEquiv,
    retainedDomEquiv, finProdFinEquiv]
  rfl

private theorem finiteBaseCtrl (p bw : ℕ) {N q d : ℕ}
    (addr : Fin q ↪ Fin N) (y : Fin d ↪ Fin N) (w : List (CliffordTGate N))
    (acc : Fin (2 ^ q) → Fin (2 ^ d) → ℕ) :
    FiniteRetainedCtrl p bw (2*w.length + 2*q + 2^q * 2^d * (108*(q+d)+96)) 0
      (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addr y w acc true)) where
  unitary := evalCliffordTWord_mem_unitary _
  word := by
    intro N' c e hd
    let word := ctrlCoherentIndexedEffectWord (b_acc := 0) c e hd addr y w acc true
    refine ⟨word, word.length, FiniteTrace.mono (FiniteTrace.exactCT ?_) ?_ le_rfl⟩
    · refine ⟨0, ?_⟩
      unfold word
      rw [evalCliffordTWord_ctrlCoherentIndexedEffect]
      simp
    · unfold word
      simpa using ctrlCoherentIndexedEffectWord_length_le (b_acc := 0) c e hd addr y w acc true

theorem FreshLevelSampler.finiteRetainedBE {n M a S : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val
      (peelingLevels ε - 1 - j.val))
    (hs : IsFiniteSampler j s) (p bw : ℕ)
    (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 1) :
    FiniteRetainedBE p bw (s.base.w_anc + s.base.q_D + effExtraWidth (s.base.q_M + s.base.q_D) 0)
      (2 * s.base.w_idx.length + 2 * s.base.q_M + 2 ^ s.base.q_M * 2 ^ s.base.q_D *
        (108 * (s.base.q_M + s.base.q_D) + 96)) 0
      (retainedIndexed s.base.q_M (retainedFlatEquiv (peelingK M 1 j.val (peelingLevels ε - 1 - j.val)) n) s.hqM_le
        (fun i => (compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i).mat)) := by
  let K := peelingK M 1 j.val (peelingLevels ε - 1 - j.val)
  let A := s.base.w_anc + s.base.q_D + effExtraWidth (s.base.q_M + s.base.q_D) 0
  let q := s.base.q_M
  let z : Fin (cohEffTotal s.base.N_idx q s.base.q_D 0) ≃ Fin (A + (q + K*n)) :=
    s.e_coh_wire.symm.trans ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)
  let e := ((splitAddEquiv q (K*n)).symm.trans
    (Equiv.prodCongr (qubitVecEquivFin q) (retainedFlatEquiv K n).symm))
  obtain ⟨eA, hA, hal⟩ := s.hAlign
  have hwire : ∀ x : QubitVec (q+K*n),
      (fun i => splitAddEquiv A (q+K*n) (0,x) (z i)) =
        cohEffSplitEquiv (q_M := q) (b_acc := 0) s.base.e_s (0,e x) := by
    intro x
    obtain ⟨⟨idx, xs⟩, rfl⟩ := e.symm.surjective x
    rw [Equiv.apply_symm_apply]
    funext i
    rw [hal, hA, finiteFlat_eq]
    obtain ⟨r,rfl⟩ := s.e_coh_wire.surjective i
    rcases r with (r|r|r) <;>
      simp [z, e, splitAddEquiv, r.isLt, q, K, A]
  -- Use the emitted indexed word and transport its register type to the sampler layout.
  have hctrl := finiteBaseCtrl p bw s.addrEmb s.base.yEmb (transportSamplerWord hs.1)
    (padAccTable M s.hqM_le acc)
  rw [transportSamplerWord_eq hs.1] at hctrl
  refine ⟨_, hctrl.lift z.toEmbedding, ?_⟩
  intro x y
  have hzero := (s.hcoh_effect 0 0 (Nat.zero_le _) acc hacc true).2.2.2
  rw [Complex.ofReal_one, one_smul, norm_le_zero_iff, sub_eq_zero] at hzero
  have hentry := congrFun (congrFun hzero.symm (e x)) (e y)
  unfold liftSubsetMat
  rw [ite_eq_left (fun j hj => False.elim (hj (z.surjective j)))]
  simp only [Equiv.toEmbedding_apply]
  erw [hwire x, hwire y]
  exact hentry

/-- Both moment encodings inherit the same precision and bit budget.
Averaging and multiplying the sampler effect add no synthesis error. -/
theorem FreshLevelSampler.finiteH3BatchEffects {n M a S : ℕ} {ε : ℝ}
    {C : Fin M → LocalGateCircuitDesc a n S} {O : Fin M → HermitianMat (QubitVec n) ℂ}
    {j : Fin (peelingLevels ε)}
    (s : FreshLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val
      (peelingLevels ε - 1 - j.val))
    (hs : IsFiniteSampler j s) (p bw : ℕ)
    (acc : Fin M → Fin (2 ^ s.base.q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 1)
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε : 0 < ε) (B h : ℕ) (hB : 1 ≤ B) (hh : 1 ≤ h)
    (hB' : (B:ℝ) ≤ 2^25 * paperLog ((M:ℝ)/ε))
    (hh' : (h:ℝ) ≤ 2^20 * paperLog ((M:ℝ)/ε)) :
    let K := peelingK M 1 j.val (peelingLevels ε - 1 - j.val)
    let R := fun i => avgRegisterOp h ((1/2:ℝ) • compiledEffect (b := 0) s.base.V_real s.base.hV_u acc i)
    let W := 2^160*((S:ℝ)+M+paperLog ((M:ℝ)/ε))
    let T := 2^285*h3GBase unconditionalFiniteSynthSpec n M K S (h3GateLog n M S ε)
    let cA : ℝ := ((B:ℝ)/2^(Nat.clog 2 B))*(2*h/2^(Nat.clog 2 h))
    let cD : ℝ := ((B:ℝ)/2^(Nat.clog 2 B))*(2*h/2^(Nat.clog 2 h))^2
    ∃ aA aD GA GD : ℕ, 1/2 ≤ cA ∧ 1/2 ≤ cD ∧
      (aA:ℝ) ≤ W ∧ (aD:ℝ) ≤ W ∧ (GA:ℝ) ≤ T ∧ (GD:ℝ) ≤ T ∧
      FiniteRetainedBE p bw aA GA 0 (retainedIndexed s.base.q_M (retainedBatchEquiv B h K n) s.hqM_le
        (fun i => (cA:ℂ) • (batchAvgA B R i).mat)) ∧
      FiniteRetainedBE p bw aD GD 0 (retainedIndexed s.base.q_M (retainedBatchEquiv B h K n) s.hqM_le
        (fun i => (cD:ℂ) • (batchAvgD B R i).mat)) := by
  intro K R W T cA cD
  have hK : 1 ≤ K := Nat.two_pow_pos _
  have ha := (s.hcoh_effect 0 0 (Nat.zero_le _) acc hacc true).2.1
  simp only [Nat.cast_zero, mul_zero, add_zero] at ha
  obtain ⟨haA,haD,hGA,hGD⟩ := h3BatchEffectCost unconditionalFiniteSynthSpec hM hK hS hB hh (paperLog_ge_one _)
    (paperLog_Meps_le_L_gate (n := n) hM hS hε) hB' hh' ha s.hgate_coh
  have hc : 1/2 ≤ (B:ℝ)/2^(Nat.clog 2 B) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
    exact_mod_cast pow_clog_two_le_two_mul hB
  have hd : 1 ≤ 2*(h:ℝ)/2^(Nat.clog 2 h) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast pow_clog_two_le_two_mul hh
  have hcA := hc.trans (le_mul_of_one_le_right (by positivity) hd)
  have hcD := hc.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd (n := 2)))
  exact ⟨_, _, _, _, hcA, hcD, haA, haD, hGA, hGD,
    FiniteRetainedBE.batch (E := compiledEffect (b := 0) s.base.V_real s.base.hV_u acc)
      (s.finiteRetainedBE hs p bw acc hacc) B h hB hh⟩

end WUP.GeneralTomography


