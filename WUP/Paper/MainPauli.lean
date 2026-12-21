import WUP.PauliTomography.UniformPulseTracedTotal
import WUP.Paper.FullPauliRank

/-!
# Triply efficient Pauli tomography

Theorem 1 and the full-list specialization of Table 1 follow from the same
rank-sensitive algorithm. Only the numerical bound on its copy budget changes.
-/

namespace WUP.Paper
set_option maxHeartbeats 1000000
open WUP.Foundations WUP.InfoGain WUP.WeakMeasurement WUP.FeedbackInfo
  WUP.GeneralTomography AdaptiveBatchProtocol WUP.PauliTomography
  WUP.PauliTomography.UniformPublic WUP.PauliTomography.Schedule

private lemma log_shift {r x : ℝ} (hr : 0 ≤ r) (hx : 2 ≤ x) (hle : r ≤ x) :
    paperLog (2 + r) ≤ 2 * paperLog x := by
  have hx' : 1 ≤ x := by linarith
  calc
    _ ≤ paperLog (x * x) := paperLog_mono (by positivity) (by nlinarith)
    _ ≤ paperLog x + paperLog x := paperLog_mul_le hx' hx'
    _ = _ := (two_mul _).symm

/-- Theorem 1. The algorithm has batch size two. Its reset tree uses at most
`2*n` live qubits including workspace. The work bound holds on every transcript,
and the success event controls all requested expectations simultaneously. -/
theorem main_pauli :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
    ∀ {n M : ℕ}, 2 ≤ M → ∀ (P : Fin M → PauliString n) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1/2 →
      let E := bitsFor ε
      let F := bitsFor δ
      let st := memory P E F
      let Q := algorithm P E F
      let den := wordDen n M st
      ∃ C G D : ℕ,
        ResetTreeCert Q C G (2*n) D ∧
        (C : ℝ) ≤ K*ε⁻¹^4*paperLog (M:ℝ)*paperLog ((M:ℝ)/δ) ∧
        0 < den ∧
        (∃ a : ControllerPaid (envelope P E F) (ofInput P E F) M st,
          RunAudit a.limits M st (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)) ∧
        (∀ τ : Q.Transcript, ((G + D + den + PulseTrace.charge (transcriptCost P E F τ) : ℕ) : ℝ) ≤
          A * ((n:ℝ) + M + 2*ε⁻¹ + 2*paperLog (1/δ) + 1)^d) ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,d,hK,hA,h⟩ := main_uniform_total_traced
  refine ⟨2*K,A,d,by positivity,hA,?_⟩
  intro n M hM P ε δ he he' hd hd' E F st Q den
  obtain ⟨C,G,D,cert,hc,hden,audit,work,grid,acc⟩ := h hM P ε δ he he' hd hd'
  refine ⟨C,G,D,cert,hc.trans ?_,hden,audit,work,grid,acc⟩
  have hr : (pauliCommMatrix P).rank / 2 ≤ M :=
    (Nat.div_le_self _ _).trans ((pauliCommMatrix_rank_le P).trans (min_le_right _ _))
  have hl := log_shift (Nat.cast_nonneg (α := ℝ) ((pauliCommMatrix P).rank / 2))
    (show (2:ℝ) ≤ M by exact_mod_cast hM) (by exact_mod_cast hr)
  have hδ := paperLog_pos ((M:ℝ)/δ)
  calc
    _ ≤ K * ε⁻¹^4 * (2 * paperLog M) * paperLog ((M:ℝ)/δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity)) hδ.le
    _ = _ := by ring

private lemma log_full_list {n : ℕ} (hn : 1 ≤ n) :
    paperLog (((4^n : ℕ):ℝ) / (1/3)) ≤ 4 * n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : paperLog 4 = 2 := by
    rw [paperLog_eq_logb (by norm_num), show (4:ℝ) = 2^2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  have hp : paperLog ((4:ℝ)^n) ≤ 2 * n := by
    unfold paperLog
    refine max_le (by linarith) ?_
    rw [Real.logb_pow, ← paperLog_eq_logb (by norm_num : (2:ℝ) ≤ 4), h4]
    exact le_of_eq (mul_comm _ _)
  push_cast
  calc
    _ ≤ paperLog ((4:ℝ)^n * 4) := paperLog_mono (by positivity)
      (by linarith [show 0 < (4:ℝ)^n by positivity])
    _ ≤ paperLog ((4:ℝ)^n) + paperLog 4 :=
      paperLog_mul_le (one_le_pow₀ (by norm_num)) (by norm_num)
    _ ≤ _ := by linarith

/-- Table 1. For any enumeration of all Pauli strings, failure probability
at most one third costs at most `K * ε⁻¹^4 * n * paperLog (2*n)` copies. -/
theorem main_pauli_full_list :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧
    ∀ {n : ℕ}, 1 ≤ n → ∀ (P : Fin (4^n) ≃ PauliString n) (ε : ℝ),
      0 < ε → ε < 1 →
      let M := 4^n
      let δ : ℝ := 1/3
      let E := bitsFor ε
      let F := bitsFor δ
      let st := memory P E F
      let Q := algorithm P E F
      let den := wordDen n M st
      ∃ C G D : ℕ,
        ResetTreeCert Q C G (2*n) D ∧
        (C : ℝ) ≤ K*ε⁻¹^4*n*paperLog (2*(n:ℝ)) ∧
        0 < den ∧
        (∃ a : ControllerPaid (envelope P E F) (ofInput P E F) M st,
          RunAudit a.limits M st (runFromMemoryWords uniformFiniteSynth1_of_finiteSK n M st)) ∧
        (∀ τ : Q.Transcript, ((G + D + den + PulseTrace.charge (transcriptCost P E F τ) : ℕ) : ℝ) ≤
          A * ((n:ℝ) + M + 2*ε⁻¹ + 2*paperLog (1/δ) + 1)^d) ∧
        (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧ transcriptOut τ i = (z:ℝ)/(den:ℝ)) ∧
        ∀ ρ, 1 - δ ≤ probEvent (Q.transcriptLaw (iidSupply ρ))
          (fun τ => ∀ i, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨K,A,d,hK,hA,h⟩ := main_uniform_total_traced
  refine ⟨8*K,A,d,by positivity,hA,?_⟩
  intro n hn P ε he he' M δ E F st Q den
  have hM : 2 ≤ 4^n := by
    have h4 : 4^1 ≤ (4:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨C,G,D,cert,hc,hden,audit,work,grid,acc⟩ :=
    h hM P ε δ he he' (by unfold δ; norm_num) (by unfold δ; norm_num)
  refine ⟨C,G,D,cert,hc.trans ?_,hden,audit,work,grid,acc⟩
  rw [(FullPauliRank.full_list P).2]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_shift (Nat.cast_nonneg (α := ℝ) n)
    (show 2 ≤ 2*(n:ℝ) by linarith) (by linarith)
  have hu := log_full_list hn
  have hx := paperLog_pos (2 * (n:ℝ))
  have hy := paperLog_pos (((4^n : ℕ):ℝ) / δ)
  calc
    _ ≤ K * ε⁻¹^4 * (2 * paperLog (2*(n:ℝ))) * (4 * n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hu hy.le (by positivity)
    _ = _ := by ring

end WUP.Paper
