import WUP.PauliTomography.MainCore

/-!
# Pauli Shadow Tomography — Main Theorem 1 Ideal (WUP.PauliTomography.MainIdeal)

Proves **Section 5A (`thm_main_pauli_ideal`):** Main Theorem 1 — Ideal (`thm:main-pauli`,
`sec_intro.tex:97`), 100% unconditional, matching `WUP.ADAPTGradients.PauliTomoOracle`.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 5A: Main Theorem 1 — Ideal (`thm:main-pauli`, `sec_intro.tex:97`) -/

section MainTheorem1Ideal

/-- Helper: `log 2 ≥ 1 / 2` and `logb 2 x ≤ 2 * log x` for `x ≥ 1`. -/
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2) ≤ 2 := by
    have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have := Real.log_le_log (Real.exp_pos (1 / 2)) h1
  rwa [Real.log_exp] at this

lemma logb_two_le_two_log {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb]
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hlog2_pos]
  nlinarith [log_two_ge_half]

/-- **Main Theorem 1 — Ideal (`thm:main-pauli`, `sec_intro.tex:97`):**
    100% UNCONDITIONAL (zero oracles, zero `SolovayKitaevSpec`) exact match for
    `WUP.ADAPTGradients.PauliTomoOracle` with strict state-independent quantifier order
    `∃ B liveQubits prot, ... ∧ ∀ ρ`. -/
theorem thm_main_pauli_ideal :
    ∃ (constC : ℝ), 0 < constC ∧
    ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
      let d₀ : ℕ := (pauliCommMatrix P).rank / 2
      ∃ (B liveQubits : ℕ) (prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) B),
        (∀ τ : prot.Transcript,
          (AdaptiveBatchProtocol.transcriptCopies τ : ℝ) ≤
            constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
        B ≤ 2 ∧
        liveQubits ≤ 2 * n ∧
        ∀ (ρ : MState (QubitVec n)),
          1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C_run, hCrun_pos, hrun⟩ := prop_pauli_run
  refine ⟨52 * C_run, by positivity, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀
  let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
  let L := labelSet.card
  let M₀ := max 2 L
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
  let kMed : ℕ := (Fδ / prm.J) / 2 + 1
  let b : ℕ := 2 * kMed + 1
  let singleProt := pauliRunProto hM P ε hε0 hε1
  let prot : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2 :=
    protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) => realMedian (fun r : Fin b => xs r i))
      (protoRepeat b singleProt)
  have hrun_spec := hrun hM P hε0 hε1
  have hJ1 : 1 ≤ prm.J := by
    rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := by
    calc L ≤ (Finset.univ.image P).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := Fintype.card_fin M
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hM_div_δ_ge4 : (4 : ℝ) ≤ (M : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
          ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
        _ = 2 + Real.logb 2 (M : ℝ) := by
            congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]; norm_num
        _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith
    linarith [prm.hJ_lt]
  have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith))
    dsimp only [Fδ]; push_cast; linarith
  refine ⟨2, 2 * n, prot, ?_, le_rfl, le_rfl, ?_⟩
  · intro τ
    dsimp only [prot] at τ
    rw [protoMap_transcriptCopies]
    have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    have hcap_nat : ∃ C_s : ℕ, (C_s : ℝ) ≤ C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
        ∀ τs : AdaptiveBatchProtocol.Transcript singleProt, AdaptiveBatchProtocol.transcriptCopies τs ≤ C_s := by
      refine ⟨Nat.floor (C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))),
        Nat.floor_le (by positivity), fun τs => ?_⟩
      exact Nat.le_floor (hrun_spec.1 τs)
    obtain ⟨C_s, hCs_le, hCs_cap⟩ := hcap_nat
    have hrep := protoRepeat_copies_le b singleProt hCs_cap (protoBindTranscriptEquiv _ _ τ).1
    have hrep_r : ((AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℕ) : ℝ) ≤
        (b : ℝ) * (C_s : ℝ) := by exact_mod_cast hrep
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hmul : b * prm.J ≤ (Fδ / prm.J) * prm.J + 3 * prm.J := by
        calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
          _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        have := Nat.div_mul_le_self Fδ prm.J; omega
      have hr : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by exact_mod_cast hnat
      linarith
    have hfac_nn : 0 ≤ C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) := by positivity
    calc (AdaptiveBatchProtocol.transcriptCopies (protoBindTranscriptEquiv _ _ τ).1 : ℝ)
        ≤ (b : ℝ) * (C_s : ℝ) := hrep_r
      _ ≤ (b : ℝ) * (C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg b)
      _ = (C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ (C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_le hfac_nn
      _ = 52 * C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · intro ρ
    let truth : Fin M → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    have hsingle_out : probEvent (AdaptiveBatchProtocol.transcriptLaw singleProt (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) :=
      (hrun_spec.2 ρ).trans (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) by positivity])
    have hamp := (pauli_median_amplification hJ1 hδ0 hδ1
      (AdaptiveBatchProtocol.transcriptLaw singleProt (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ) truth hsingle_out).2.2
    have hbad_lt : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) < δ := by
      dsimp only [prot]
      rw [protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|),
        protoRepeat_probEvent_out b singleProt (AdaptiveBatchProtocol.iidSupply ρ)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - truth i|)]
      exact hamp
    have hcompl := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε)
    have hnot_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    rw [hnot_eq] at hcompl
    linarith

end MainTheorem1Ideal

end WUP.PauliTomography
