import WUP.ADAPTGradients.StructuralSweepFiniteShift
import WUP.ADAPTGradients.StructuralSweepPhase

/-! Finite classical data for the shared-suffix gradient algorithm.
    The input names give the normalized signed Hamiltonian coefficients and
    the scaled tied rows. Only the displayed finite rational values are used.
    The outer cost statement, as in Appendix J, counts quantum gates. -/
noncomputable section
namespace WUP.ADAPTGradients
open BigOperators Matrix WUP.Foundations WUP.GeneralTomography WUP.BlockEncoding
open scoped ComplexOrder Kronecker RealInnerProductSpace Matrix.Norms.L2Operator
open WUP.Foundations.CostedBatchProtocol
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option exponentiation.threshold 1024
namespace SweepFinite

def repeats (m : ℕ) (δ : ℝ) :=
  Nat.ceil (4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ))

lemma repeats_bound (m : ℕ) {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1 / 2) :
    ((2 * repeats m δ + 1 : ℕ) : ℝ) ≤ 11 + 8 * Real.logb 2 (1 / δ) / paperLog (m : ℝ) := by
  have hp := paperLog_ge_one (m : ℝ)
  have hp0 : 0 < paperLog (m : ℝ) := by linarith
  have hlog : Real.logb 2 (1 / (δ / 2)) = 1 + Real.logb 2 (1 / δ) := by
    rw [show 1 / (δ / 2) = 2 * (1 / δ) by field_simp,
      Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
  have hn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg one_lt_two ((one_le_div hd).mpr (by linarith))
  have hc : (repeats m δ : ℝ) < 4 * Real.logb 2 (1 / (δ / 2)) / paperLog (m : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by rw [hlog]; positivity)
  rw [hlog, ← sub_lt_iff_lt_add, lt_div_iff₀ hp0] at hc
  push_cast
  rw [← sub_le_iff_le_add', le_div_iff₀ hp0]
  linarith

def drawOps (T bits : ℕ) :=
  bits + 1 + 16 * Nat.clog 2 (max 2 T) * (bits + Nat.clog 2 (max 2 T) + 1)

def protocol {m n T B K J : ℕ} (hT : 0 < T) (P : Fin T → PauliString n)
    (q : Fin T → ℚ) (w : Fin K → Fin m → ℚ) (k bits : ℕ)
    (run : CostedBatchProtocol (QubitVec (n+1)) (Fin J → PeelingSigns m) B) :
    CostedBatchProtocol (QubitVec n) (Fin K → ℚ) B :=
  costedPullbackProtocol (joint hT q bits) (revShiftFlagIso (fun i => (q i : ℝ)) P)
    (revShiftFlagIso_isometry (fun i => (q i : ℝ)) P) (estimate (k := k) w)
    (8*n+5) (drawOps T bits) 0 (medianPostBitOps m J (2*k+1))
    (costedRepeat (2*k+1) run)

lemma protocol_resources {m n T B K J : ℕ} (hT : 0 < T) (P : Fin T → PauliString n)
    (q : Fin T → ℚ) (w : Fin K → Fin m → ℚ) (k bits : ℕ)
    (run : CostedBatchProtocol (QubitVec (n+1)) (Fin J → PeelingSigns m) B) {N G : ℝ}
    (hc : ∀ t : run.Transcript, (transcriptCopies t : ℝ) ≤ N)
    (hg : ∀ t : run.Transcript, (transcriptGates t : ℝ) ≤ G)
    (τ : (protocol hT P q w k bits run).Transcript) :
    (transcriptCopies τ : ℝ) ≤ ((2*k+1 : ℕ) : ℝ) * N ∧
    (transcriptGates τ : ℝ) ≤ ((2*k+1 : ℕ) : ℝ) * G +
      (transcriptCopies τ : ℝ) * ((8*n+5 : ℕ) : ℝ) := by
  unfold protocol at τ ⊢
  obtain ⟨τ₀, hcp, hgt, _, _, _⟩ :=
    costedPullbackProtocol_resources _ _ _ _ _ _ _ _ (costedRepeat (2*k+1) run) τ
  constructor
  · rw [hcp]
    exact costedRepeat_transcriptCopies_real_le _ run hc τ₀
  rw [hgt, hcp]
  simp only [Nat.cast_add, Nat.cast_mul]
  apply add_le_add_left
  have hG : 0 ≤ G := by
    obtain ⟨t⟩ := costed_transcript_nonempty run
    exact (Nat.cast_nonneg _).trans (hg t)
  have ht := costedRepeat_transcriptGates_le (2*k+1) run (C := ⌊G⌋₊)
    (fun t => Nat.le_floor (hg t)) τ₀
  simpa only [Nat.cast_add, Nat.cast_mul] using (show (transcriptGates τ₀ : ℝ) ≤ ((2*k+1 : ℕ) : ℝ) * (⌊G⌋₊ : ℝ) by
    exact_mod_cast ht).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hG) (Nat.cast_nonneg _))

lemma protocol_success {m n T B K J : ℕ} (hm : 2 ≤ m) (hT : 0 < T)
    (P : Fin T → PauliString n) (h0 : ℝ) (c : Fin T → ℝ) (hc : 0 < ∑ i, |c i|)
    (D : Fin m → HermitianMat (QubitVec n) ℂ)
    (ho : ∀ i, ‖(liftFlagHerm (negYFlagOp (D i))).mat‖ ≤ 1)
    (r : Fin K → Fin m → ℝ) {β η ε δ : ℝ} (hb : 0 < β)
    (hr : ∀ b, ∑ i, |r b i| ≤ β) (hε : 0 < ε) (hd : 0 < δ) (hd1 : δ < 1/2)
    (he : 0 < η) (he1 : η ≤ 1) (hη : η ≤ 1 / (2 * β * ((∑ i, |c i|) / ε)))
    (run : CostedBatchProtocol (QubitVec (n+1)) (Fin J → PeelingSigns m) B)
    (hfail : ∀ σ, probEvent (run.protocolLaw σ) (fun traj => ∃ i,
      η < |peelingMidAt J traj i - σ.exp_val (liftFlagHerm (negYFlagOp (D i)))|) ≤
      1 / (10 * (m : ℝ)^2))
    (q : Fin T → ℚ) (w : Fin K → Fin m → ℚ)
    (hq : ∑ i, |(q i : ℝ) - c i / (∑ j, |c j|)| ≤ η/8)
    (hw : ∀ b, ∑ i, |(w b i : ℝ) - r b i * (∑ j, |c j|)| ≤ ε/8)
    (ρ : MState (QubitVec n)) :
    let H : HermitianMat (QubitVec n) ℂ := h0 • 1 + ∑ i, c i • pauliHerm (P i)
    let F := protocol hT P q w (repeats m δ) (Trial.termPrecision T (η/2)) run
    1 - δ/2 ≤ probEvent (F.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ b, |(transcriptOut τ b : ℝ) - ∑ i, r b i * gradDir H ρ (D i)| ≤ ε) := by
  intro H F
  let O := fun i => liftFlagHerm (negYFlagOp (D i))
  let σ := isoMixtureState (joint hT q (Trial.termPrecision T (η/2)))
    (revShiftFlagIso (fun i => (q i : ℝ)) P) (revShiftFlagIso_isometry (fun i => (q i : ℝ)) P) ρ
  let z := fun i => σ.exp_val (O i)
  let E := fun out : Fin K → ℚ => ∀ b, |(out b : ℝ) - ∑ i, r b i * gradDir H ρ (D i)| ≤ ε
  unfold F protocol
  rw [costedPullbackProtocol_event_prob (E := E)]
  have hf := costedMedianAmp_fail_le_of_tv (ε := η) (ε' := η) (δ := δ/2)
    (by omega : 1 ≤ m) (by positivity) (by linarith) le_rfl run 0 σ z (run.protocolLaw σ)
    (hfail σ) (by simp only [tvDist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]; positivity)
  have hg := probEvent_compl_of_fail_le _ (fun τ => transcriptOut τ) z hf
  unfold costedMedianAmp at hg
  rw [costedMap_probEvent_out (E := fun x : Fin m → ℝ => ∀ i, |x i - z i| ≤ η)] at hg
  refine hg.trans (probEvent_mono _ fun t ht b => ?_)
  rw [estimate_eq]
  refine row_error (w b) (r b) _ z _ he he1 hb hc hε hη (hr b) (hw b) ht
    (fun i => (exp_val_abs_le_opNorm _ _).trans (ho i)) (fun i => ?_)
  have hs := shift_error hT c hc q he he1 hq P ρ (O i) (ho i)
  unfold O at hs
  rw [liftFlagState_exp_val, (direct_reverse_shift_identity h0 c P hc ρ).2.1] at hs
  exact hs

end SweepFinite
end WUP.ADAPTGradients
end