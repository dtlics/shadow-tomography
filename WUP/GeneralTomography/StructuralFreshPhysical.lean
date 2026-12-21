import WUP.GeneralTomography.StructuralFreshReadout
import WUP.GeneralTomography.StructuralFreshH5Shot
import WUP.GeneralTomography.StructuralFreshPrecision
import WUP.GeneralTomography.StructuralFreshH5Field

/-! # Physical, precision-selected shared shot with finite readout -/
noncomputable section
namespace WUP.GeneralTomography
open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
private lemma fresh_pow_clog_le_two_mul {M : ℕ} (hM : 1 ≤ M) : 2 ^ Nat.clog 2 M ≤ 2 * M := by
  by_cases h1 : M ≤ 1
  · have hMeq : M = 1 := by omega
    subst hMeq
    have hc : Nat.clog 2 1 = 0 := by decide
    rw [hc]; omega
  · have hM2 : 2 ≤ M := by omega
    have hpos : 1 ≤ Nat.clog 2 M := by
      by_contra h0
      have hc0 : Nat.clog 2 M = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) M
      rw [hc0, pow_zero] at hle; omega
    have hlt : 2 ^ (Nat.clog 2 M - 1) < M :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < M)
    have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
      conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ]
      ring
    omega

theorem freshTree_shot {N_idx w_anc q_M q_D K n M P B : ℕ}
    (fsk : FiniteSynthSpec) (hM : 1 ≤ M) (hqM : M ≤ 2 ^ q_M)
    (hqm : q_M = Nat.clog 2 M) (hK : K ≤ B)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (hAlign : CohWireAligned e_s e_coh_wire)
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hE_norm : ∀ i, ‖(E i).mat‖ ≤ 1)
    (tests : Fin M → QuantumTest (Fin K → QubitVec n))
    (hR : ∀ i, (tests i).R = (1 / 2 : ℝ) • E i)
    (hD : ∀ i, (tests i).D = (1 / 4 : ℝ) • E i)
    (hBE_coh : IsBlockEncoding
      (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true)))
      (paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0) 1 0)
    {u : ℝ} (hu : 0 < u) (isZero : Bool) (cHat : Fin M → ℝ)

    {V L ξ : ℝ} (hP : 1 ≤ P) (hu1 : u ≤ 1) (hV : 1 ≤ V) (hL : 1 ≤ L)
    (huV : u * (1 + V) ≤ L) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hPow : (M : ℝ) * V * L / ξ ≤ (2 : ℝ) ^ P)
    (hv : ∀ i, |if isZero then (0 : ℝ) else 32 * u * (cHat i - 1 / 4)| ≤ V) :
    let a := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let G := 2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)
    let Q := (K : ℝ) * n + M + 2000 * ((a : ℝ) + P)
    let F := if isZero then 0 else WUP.FeedbackInfo.feedbackFieldOp tests u 1 cHat
    ∃ t : FreshTree n B (QubitVec (M * 1)),
      t.BoundsR K (freshShotGateConst fsk * M * L * (P : ℝ) ^ (fsk.polyDeg + 3) *
        ((G : ℝ) + M + a)) Q Q ∧ ∀ ρ, tvDist (t.law ρ)
          ((weakMeas1CopyPOVM F (WUP.FeedbackInfo.repTestsR (N := 1) tests)
            (u / Real.sqrt (1 : ℕ))).measure (ρ ⊗ᴹ^ K)) ≤ ξ := by
  intro a G Q F
  have hq : 2 ^ q_M ≤ 2 * M := hqm ▸ fresh_pow_clog_le_two_mul hM
  have hqP : q_M ≤ P := by
    rw [hqm]
    refine Nat.clog_le_of_le_pow ?_
    have h : (M : ℝ) ≤ (2 : ℝ) ^ P := calc
      _ ≤ (M : ℝ) * V := le_mul_of_one_le_right (by positivity) hV
      _ ≤ (M : ℝ) * V * L := le_mul_of_one_le_right (by positivity) hL
      _ ≤ _ := ((div_le_iff₀ hξ).mp hPow).trans (mul_le_of_le_one_right (by positivity) hξ1)
    exact_mod_cast h
  obtain ⟨p,b,Bv,q,r,m,s,d,hp,hB,hr,hd,hx,hp',hB',hq',hr',hm,htv⟩ :=
    exists_fresh_precision hM hq hP hu hu1 hV hL huV hξ hξ1 hPow _ hv
  let t := sharedStaticScale q_M b Bv u
  let w := freshShotCircuitWord fsk p b Bv hB hqM t r m
    e_s e_coh_wire addrEmb yEmb w_idx acc s d
  let A := h7AncCount m (sharedAncWidth a q_M q)
  let step : RealizedQuantumStep n B := ⟨K,hK,M + A,w⟩
  obtain ⟨ha,hg⟩ := freshShotCost_bounds fsk M q_M q a G p Bv r m P L hM hqP hP hL hp hp' hB' hq' hr' hm
  have hlen := freshShotCircuitWord_length_le fsk p hp b Bv hB hqM t r m
    e_s e_coh_wire addrEmb yEmb w_idx acc s d
  refine freshTree_measure_rep step rfl (extractFreshProbeBits K n M A)
    (fun i => (tests i).R) F u _ _ _ ((Nat.cast_le.mpr hlen).trans hg) ?_ ?_ (Nat.mul_one M) _ ?_
  · change ((K * n + (M + A) : ℕ) : ℝ) ≤ Q
    have hA : (A : ℝ) ≤ 2000 * ((a : ℝ) + P) := by exact_mod_cast ha
    dsimp only [Q]
    push_cast
    linarith only [hA]
  · intro ρ
    exact (evalCliffordTWord_freshShotCircuit_tvLe fsk p hp b Bv hB hqM r m hr
      e_s e_coh_wire hAlign addrEmb yEmb w_idx acc E hE_norm tests hR hD hBE_coh
      hu isZero cHat s d hd hx (ρ ⊗ᴹ^ K)).trans htv
  · intro i
    dsimp only [WUP.FeedbackInfo.repTestsR]
    congr 2
    ext
    change i.val / 1 = i.val
    exact Nat.div_one i.val

end WUP.GeneralTomography
