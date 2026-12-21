import WUP.LowerBounds.GeneralWeylBatch

/-!
# Proposition I.4: General Observables Batch-Size Lower Bound (app_batch.tex, prop:weyl)

Completes the faithful formalization of Proposition I.4 (prop:weyl, app_batch.tex:70–99, 193–226),
importing and re-exporting WUP.LowerBounds.GeneralWeylCore (Sections 1–3) and
WUP.LowerBounds.GeneralWeylBatch (Section 4):
- **Mixed-input batch lower bound (prop_weyl_mixed, app_batch.tex:70–99):**
  explicit M real symmetric traceless involutions on l ≤ 10 ln M qubits with explicit
  RealGate circuits of ≤ 40 ε⁻² (ln M)^3 gates forcing
  N ≥ (1 / 300000) ε⁻² R^{2/5} ln(1 / δ) for batches ≤ B = ⌊ln R / (360 ε²)⌋.
- **Real-pure-input transfer (prop_weyl_real_pure, app_batch.tex:193–226):**
  explicit real orthogonal eigenbases (
ealNullKet, 
ealAltKet with exact ⟨O_c⟩ = a),
  unitaryConjProtocol + 
ealBasis_sym_transfer (calling lem_sym_transfer),
  deterministic copy truncation truncateProtocol, exact 2 B-copy grouping groupProtocol,
  and N_null ≥ (1 / 40000000) ε⁻² R^{2/5} ln(1 / δ) for 1 / M ≤ δ ≤ 1 / 3.
- **Combined prop_weyl & fixed-ν polylog-copy corollary prop_weyl_polylog_batch_lb.**
-/

noncomputable section

namespace WUP.LowerBounds

open BigOperators Finset WUP.Foundations
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Matrix HermitianMat

/-! ## Section 5: Proposition I.4 (`prop:weyl`, `app_batch.tex:70–99, 193–226`) -/

section PropWeyl

local instance (l : ℕ) : DecidableEq (GaloisField 2 l) := Classical.decEq _

/-! ### 5.1 Joint-Event KL Lower Bounds & Mixed-Input Batch Lower Bound (`app_batch.tex:88–99`) -/

/-- Joint-event DPI and Pinsker lower bounds for an averaged KL divergence `E_{i ~ μ} D(p₀ ‖ q i)`. -/
lemma avg_klDiv_ge_binaryKL_and_pinsker {ι α : Type*} [Fintype ι] [Fintype α]
    (μ : ProbDistribution ι) (p₀ : ProbDistribution α) (q : ι → ProbDistribution α)
    (hac : ∀ i : ι, AbsCont p₀ (q i))
    (E : ι → α → Prop) [∀ i, DecidablePred (E i)] :
    let pE := probExpect μ (fun i => probEvent p₀ (E i))
    let qE := probExpect μ (fun i => probEvent (q i) (E i))
    (0 < pE → 0 < qE) ∧
    binaryKL pE qE ≤ probExpect μ (fun i => klDiv p₀ (q i)) ∧
    2 * (pE - qE) ^ 2 ≤ probExpect μ (fun i => klDiv p₀ (q i)) := by
  intro pE qE
  let P_j : ProbDistribution (ι × α) := probBind μ (fun _ => p₀)
  let Q_j : ProbDistribution (ι × α) := probBind μ q
  have hac_j : AbsCont P_j Q_j := by
    intro ⟨i, a⟩ hq0
    rw [probBind_apply] at hq0 ⊢
    rcases mul_eq_zero.mp hq0 with hμ | hqa
    · rw [hμ, zero_mul]
    · rw [hac i a hqa, mul_zero]
  have hkl_self : klDiv μ μ = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [div_self h, Real.log_one, mul_zero]
  have hkl_j : klDiv P_j Q_j = probExpect μ (fun i => klDiv p₀ (q i)) := by
    rw [kl_chain_rule μ μ (fun _ => p₀) q (absCont_refl μ) (fun i _ => hac i), hkl_self, zero_add]
  let Ej : ι × α → Prop := fun ia => E ia.1 ia.2
  have hP_ev : probEvent P_j Ej = pE := by
    rw [probEvent_eq_expect]
    unfold probExpect
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [P_j, Ej]
    simp_rw [probBind_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [probEvent_eq_expect]; rfl
  have hQ_ev : probEvent Q_j Ej = qE := by
    rw [probEvent_eq_expect]
    unfold probExpect
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Q_j, Ej]
    simp_rw [probBind_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [probEvent_eq_expect]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hp_pos
    have hq_nn : 0 ≤ qE := probExpect_nonneg μ fun i => probEvent_nonneg (q i) (E i)
    apply lt_of_le_of_ne hq_nn
    intro hq0
    have hQ0 : probEvent Q_j Ej = 0 := by rw [hQ_ev]; exact hq0.symm
    rw [probEvent] at hQ0
    have hall : ∀ x ∈ Finset.univ.filter Ej, (Q_j x : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => prob_nonneg Q_j x).mp hQ0
    have hP0 : probEvent P_j Ej = 0 := by
      rw [probEvent]
      exact Finset.sum_eq_zero fun x hx => hac_j x (hall x hx)
    rw [hP_ev] at hP0
    linarith only [hp_pos, hP0]
  · rw [← hkl_j, ← hP_ev, ← hQ_ev]
    exact binary_dpi_kl hac_j Ej
  · rw [← hkl_j]
    have htv : |pE - qE| ≤ tvDist P_j Q_j := by
      rw [← hP_ev, ← hQ_ev]
      exact abs_event_diff_le_tvDist P_j Q_j Ej
    have hsq : (pE - qE) ^ 2 ≤ (tvDist P_j Q_j) ^ 2 := by
      rw [← sq_abs (pE - qE)]
      exact pow_le_pow_left₀ (abs_nonneg _) htv 2
    have hpin := pinsker_ineq hac_j
    linarith only [hsq, hpin]

/-- Uniform average over `Fin M × Bool` splits into half of the `true` and `false` averages. -/
lemma probExpect_uniform_fin_bool {M : ℕ} (hM : 0 < M) (f : Fin M × Bool → ℝ) :
    letI : Nonempty (Fin M × Bool) := ⟨(⟨0, hM⟩, true)⟩
    probExpect (ProbDistribution.uniform (α := Fin M × Bool)) f =
      (1 / 2 : ℝ) * ((M : ℝ)⁻¹ * ∑ i : Fin M, f (i, true)) +
      (1 / 2 : ℝ) * ((M : ℝ)⁻¹ * ∑ i : Fin M, f (i, false)) := by
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM⟩, true)⟩
  unfold probExpect
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : Fin M,
      ∑ b : Bool, (ProbDistribution.uniform (α := Fin M × Bool) (i, b) : ℝ) * f (i, b) =
        (1 / 2 : ℝ) * (M : ℝ)⁻¹ * f (i, true) + (1 / 2 : ℝ) * (M : ℝ)⁻¹ * f (i, false) := by
    intro i
    simp only [ProbDistribution.uniform_def, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Fintype.sum_bool]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Absolute continuity for `k`-copy measurements between `MState.uniform` and `involutionAltState`. -/
lemma involutionAltState_absCont_npow {l k_poly k_meas : ℕ} (hl : 0 < l)
    (c : Fin (4 * k_poly) → GaloisField 2 l) {a : ℝ} (ha : |a| < 1)
    {m : ℕ} (Λ : POVM (Fin m) (Fin k_meas → GaloisField 2 l)) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    AbsCont (Λ.measure ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k_meas))
      (Λ.measure ((involutionAltState hl c a ha.le) ⊗ᴹ^ k_meas)) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  intro y hq0
  have hge := npow_smul_le (by linarith only [ha])
    (involutionAltState_ge_smul_uniform hl c a ha.le) k_meas
  have h := HermitianMat.inner_mono (Λ.nonneg y) hge
  rw [inner_smul_right] at h
  have hp_eq : (Λ.measure ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k_meas) y : ℝ) =
      ⟪Λ.mats y, ((MState.uniform (d := GaloisField 2 l)) ⊗ᴹ^ k_meas).M⟫_ℝ := rfl
  have hq_eq : (Λ.measure ((involutionAltState hl c a ha.le) ⊗ᴹ^ k_meas) y : ℝ) =
      ⟪Λ.mats y, ((involutionAltState hl c a ha.le) ⊗ᴹ^ k_meas).M⟫_ℝ := rfl
  rw [← hp_eq, ← hq_eq, hq0] at h
  have hpos : (0 : ℝ) < (1 - |a|) ^ k_meas := pow_pos (by linarith only [ha]) k_meas
  exact le_antisymm (by nlinarith only [h, hpos]) (prob_nonneg _ y)

/-- Absolute continuity for symmetric-batch measurements between `symState k uniform` and
    `symState k (involutionAltState ...)`. -/
lemma involutionAltState_absCont_sym {l k_poly k_meas : ℕ} (hl : 0 < l)
    (c : Fin (4 * k_poly) → GaloisField 2 l) {a : ℝ} (ha : |a| < 1)
    {m : ℕ} (Λ : POVM (Fin m) (Fin k_meas → GaloisField 2 l)) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    AbsCont (Λ.measure (symState k_meas (MState.uniform (d := GaloisField 2 l))))
      (Λ.measure (symState k_meas (involutionAltState hl c a ha.le))) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let ρ₁ := involutionAltState hl c a ha.le
  have hW_low : ((1 - |a|) ^ k_meas) • symWeight k_meas ρ₀ ≤ symWeight k_meas ρ₁ := by
    rw [symWeight_eq_conj_symProj ρ₀, symWeight_eq_conj_symProj ρ₁, smul_comm]
    refine smul_le_smul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := hermitian_conj_le (symProj k_meas).mat
      (npow_smul_le (by linarith only [ha]) (involutionAltState_ge_smul_uniform hl c a ha.le) k_meas)
    rwa [hermitian_conj_smul] at h1
  intro y hq0
  have h := HermitianMat.inner_mono (Λ.nonneg y) hW_low
  rw [inner_smul_right] at h
  have hp_eq : (Λ.measure (symState k_meas ρ₀) y : ℝ) =
      (symPartition k_meas ρ₀)⁻¹ * ⟪Λ.mats y, symWeight k_meas ρ₀⟫_ℝ := by
    change ⟪Λ.mats y, (symState k_meas ρ₀).M⟫_ℝ = _; simp [symState, inner_smul_right]
  have hq_eq : (Λ.measure (symState k_meas ρ₁) y : ℝ) =
      (symPartition k_meas ρ₁)⁻¹ * ⟪Λ.mats y, symWeight k_meas ρ₁⟫_ℝ := by
    change ⟪Λ.mats y, (symState k_meas ρ₁).M⟫_ℝ = _; simp [symState, inner_smul_right]
  have hZ1_pos : 0 < symPartition k_meas ρ₁ := by linarith only [(sym_cycle_count_bound k_meas ρ₁).1]
  have hW1_0 : ⟪Λ.mats y, symWeight k_meas ρ₁⟫_ℝ = 0 := by
    rw [hq_eq] at hq0
    exact (mul_eq_zero.mp hq0).resolve_left (inv_ne_zero hZ1_pos.ne')
  rw [hW1_0] at h
  have hW0_nn : 0 ≤ ⟪Λ.mats y, symWeight k_meas ρ₀⟫_ℝ :=
    HermitianMat.inner_ge_zero (Λ.nonneg y) (symWeight_nonneg k_meas ρ₀)
  have hW0_0 : ⟪Λ.mats y, symWeight k_meas ρ₀⟫_ℝ = 0 :=
    le_antisymm (by nlinarith only [h, pow_pos (show 0 < 1 - |a| by linarith only [ha]) k_meas]) hW0_nn
  rw [hp_eq, hW0_0, mul_zero]

/-- Mixed-input batch lower bound for any fixed good list `cs` satisfying the two-sign
    preconditioned Matrix Bernstein operator inequality (`app_batch.tex:88–125`). -/
theorem prop_weyl_mixed_for_list {M : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ))
    (wp : WeylParamBounds M ε)
    (cs : Fin M → Fin (4 * (2 * Nat.floor (Real.log ((M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) / (360 * ε ^ 2)))) →
      GaloisField 2 (Nat.clog 2 (M ^ 6)))
    (hgood_pos :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (3 * ε) T (cs i)) ≤
        phaseMomentOp wp.l_pos (3 * ε) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (3 * ε) / (1 + (3 * ε) ^ 2))))
    (hgood_neg :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (-(3 * ε)) T (cs i)) ≤
        phaseMomentOp wp.l_pos (-(3 * ε)) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (-(3 * ε)) / (1 + (-(3 * ε)) ^ 2)))) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
      (∀ (ρ : MState (GaloisField 2 l)),
        1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∀ i : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)) →
      (1 / 300000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
        AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := GaloisField 2 l)) := by
  intro R l B P hsucc
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hM_pos : 0 < M := by have := wp.M_ge_three; omega
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM_pos⟩, true)⟩
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le (by norm_num) wp.B_ge_4
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  set T : ℝ := R ^ (1 / 4 : ℝ)
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  have hlogR_pos : 0 < Real.log R := by linarith only [wp.logR_bounds.1]
  have ha_pos_lt : |3 * ε| < 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have ha_neg_lt : |-(3 * ε)| < 1 := by rwa [abs_neg]
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let signVal : Bool → ℝ := fun b => if b then 3 * ε else -(3 * ε)
  have hsign_lt : ∀ b : Bool, |signVal b| < 1 := fun b => by cases b <;> simpa [signVal] using ha_pos_lt
  let alt : Fin M × Bool → MState (GaloisField 2 l) := fun ib =>
    involutionAltState wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le
  let μ : ProbDistribution (Fin M × Bool) := ProbDistribution.uniform
  -- (1) Single-batch KL bound at `2 * B` copies averaged over `(i, b) ~ μ`:
  have h2B : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      probExpect μ (fun ib =>
        klDiv (Λ.measure (ρ₀ ⊗ᴹ^ (2 * B))) (Λ.measure (alt ib ⊗ᴹ^ (2 * B)))) ≤
      19 * η * Real.log R := by
    intro m Λ
    rw [probExpect_uniform_fin_bool hM_pos]
    have hpos := mixed_batch_kl_le wp.l_pos hM_pos hR ha_pos_lt hT_pos cs hgood_pos
      wp.contraction_le wp.gentle_restore_le wp.pow4_tail_le wp.inv_moment_le Λ
    have hneg_pow4 : (T ^ 3)⁻¹ * (1 + 6 * (-(3 * ε)) ^ 2 + (-(3 * ε)) ^ 4) ^ (2 * B) ≤ η := by
      have hsq : (-(3 * ε)) ^ 2 = (3 * ε) ^ 2 := neg_sq _
      have h4 : (-(3 * ε)) ^ 4 = (3 * ε) ^ 4 := by ring
      rw [hsq, h4]; exact wp.pow4_tail_le
    have hneg_inv : ((1 - (-(3 * ε)) ^ 2) ^ (2 * B))⁻¹ ≤ R := by
      rw [neg_sq]; exact wp.inv_moment_le
    have hneg := mixed_batch_kl_le wp.l_pos hM_pos hR ha_neg_lt hT_pos cs hgood_neg
      wp.contraction_le wp.gentle_restore_le hneg_pow4 hneg_inv Λ
    dsimp only [ρ₀, alt, signVal, η]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith only [hpos, hneg]
  have hac_step : ∀ (ib : Fin M × Bool) (k : ℕ) (_hk : k ≤ B) (m : ℕ)
      (Λ : POVM (Fin m) (Fin k → GaloisField 2 l)),
      AbsCont (Λ.measure (ρ₀ ⊗ᴹ^ k)) (Λ.measure (alt ib ⊗ᴹ^ k)) :=
    fun ib k _ m Λ => involutionAltState_absCont_npow wp.l_pos (cs ib.1) (hsign_lt ib.2) Λ
  have hkl_upper := adaptive_batch_kl_reduction hB_pos P ρ₀ μ alt hac_step (by positivity) h2B
  -- (2) Joint-event lower bound via sign-averaging (`app_batch.tex:91–95`):
  let E : (Fin M × Bool) → AdaptiveBatchProtocol.Transcript P → Prop := fun ib τ =>
    ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|
  have hac_tr : ∀ ib : Fin M × Bool,
      AbsCont (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
        (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) :=
    fun ib => AdaptiveBatchProtocol.transcriptLaw_absCont P _ _ (fun k hk m Λ => hac_step ib k hk m Λ)
  have hjoint := avg_klDiv_ge_binaryKL_and_pinsker μ
    (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
    (fun ib => AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))
    hac_tr E
  set pE : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E ib))
  set qE : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib))
  have hpE_ge : 1 - δ / 2 ≤ pE := by
    let succ0 : AdaptiveBatchProtocol.Transcript P → Prop := fun τ =>
      ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ₀.exp_val (realInvolution wp.l_pos (cs i))| ≤ ε
    have hpt : ∀ (i : Fin M) (τ : AdaptiveBatchProtocol.Transcript P),
        (1 : ℝ) + (if succ0 τ then 1 else 0) ≤
          (if E (i, true) τ then (1 : ℝ) else 0) + (if E (i, false) τ then 1 else 0) := by
      intro i τ
      set x := AdaptiveBatchProtocol.transcriptOut τ i
      have hnot_both : ¬ (|x - 3 * ε| ≤ ε ∧ |x - -(3 * ε)| ≤ ε) := by
        rintro ⟨h1, h2⟩
        have h1' := abs_le.mp h1
        have h2' := abs_le.mp h2
        linarith only [h1'.1, h2'.2, hε0]
      by_cases hs : succ0 τ
      · have h0 : |x| ≤ ε := by
          have := hs i
          rwa [uniform_exp_val_realInvolution wp.l_pos (cs i), sub_zero] at this
        have hx := abs_le.mp h0
        have ht : E (i, true) τ := by
          dsimp only [E, signVal]; rw [ite_eq_left rfl, lt_abs]; right; linarith only [hx.2, hε0]
        have hf : E (i, false) τ := by
          dsimp only [E, signVal]; rw [ite_eq_right Bool.false_ne_true, lt_abs]; left; linarith only [hx.1, hε0]
        simp [hs, ht, hf]
      · simp only [hs, ↓reduceIte, add_zero]
        by_cases ht : E (i, true) τ
        · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
        · have hf : E (i, false) τ := by
            by_contra hnf
            apply hnot_both
            exact ⟨not_lt.mp (by simpa [E, signVal] using ht),
              not_lt.mp (by simpa [E, signVal] using hnf)⟩
          simp [ht, hf]
    have havg_i : ∀ i : Fin M,
        1 - δ / 2 ≤
          (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, true)) +
          (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, false)) := by
      intro i
      have hexp := probExpect_mono (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (hpt i)
      rw [probExpect_add, probExpect_const, probExpect_add, ← probEvent_eq_expect,
        ← probEvent_eq_expect, ← probEvent_eq_expect] at hexp
      have hs0 := hsucc ρ₀
      linarith only [hexp, hs0]
    dsimp only [pE]
    rw [probExpect_uniform_fin_bool hM_pos]
    have hsum_le : (M : ℝ) * (1 - δ / 2) ≤
        ∑ i : Fin M,
          ((1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, true)) +
           (1 / 2 : ℝ) * probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀)) (E (i, false))) := by
      calc
        (M : ℝ) * (1 - δ / 2) = ∑ _i : Fin M, (1 - δ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => havg_i i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
    have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_posR.le)
    rw [← mul_assoc, inv_mul_cancel₀ hM_posR.ne', one_mul] at hmul
    linarith only [hmul]
  have hqE_le : qE ≤ δ := by
    have hper : ∀ ib : Fin M × Bool,
        probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib) ≤ δ := by
      intro ib
      have hs := hsucc (alt ib)
      have hcompl : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib))) (E ib) ≤
          1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))
            (fun τ => ∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j - (alt ib).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
        rw [← probEvent_compl]
        refine probEvent_mono _ fun τ hE hall => ?_
        have hi := hall ib.1
        rw [involutionAltState_exp_val wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le] at hi
        exact not_le.mpr hE hi
      linarith only [hs, hcompl]
    calc
      qE ≤ probExpect μ (fun _ => δ) := probExpect_mono μ hper
      _ = δ := probExpect_const μ δ
  have hpE_le1 : pE ≤ 1 := by
    calc pE ≤ probExpect μ (fun _ => (1 : ℝ)) := probExpect_mono μ fun _ => probEvent_le_one _ _
      _ = 1 := probExpect_const μ 1
  have hpE_pos : 0 < pE := by linarith only [hpE_ge, hδ1]
  have hqE_pos : 0 < qE := hjoint.1 hpE_pos
  have hkl_lower : (1 / 32 : ℝ) * Real.log (1 / δ) ≤
      probExpect μ (fun ib =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ₀))
              (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (alt ib)))) := by
    by_cases hδ16 : δ ≤ 1 / 16
    · have hbin := binaryKL_ge_mul_log_inv hpE_pos.le hpE_le1 hqE_pos (by linarith only [hqE_le, hδ1])
      have hlog_inv : Real.log (1 / δ) ≤ Real.log (1 / qE) :=
        Real.log_le_log (one_div_pos.mpr hδ0) (one_div_le_one_div_of_le hqE_pos hqE_le)
      have hlog16 : 4 * Real.log 2 ≤ Real.log (1 / δ) := by
        have h16 : (16 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ16]
        have hlog := Real.log_le_log (by norm_num) h16
        have h24 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h24]
      have hpE_31 : (31 / 32 : ℝ) ≤ pE := by linarith only [hpE_ge, hδ16]
      have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hδ1])
      have hmul : (31 / 32 : ℝ) * Real.log (1 / δ) ≤ pE * Real.log (1 / qE) :=
        mul_le_mul hpE_31 hlog_inv hlogδ_nn hpE_pos.le
      dsimp only at hjoint
      linarith only [hjoint.2.1, hbin, hmul, hlog16, hlogδ_nn]
    · push Not at hδ16
      have hdiff : (1 / 4 : ℝ) ≤ pE - qE := by linarith only [hpE_ge, hqE_le, hδ16, hδ1]
      have hsq : (1 / 8 : ℝ) ≤ 2 * (pE - qE) ^ 2 := by nlinarith only [hdiff]
      have hlog_lt : Real.log (1 / δ) < 4 := by
        have h16 : 1 / δ < 16 := by rw [div_lt_iff₀ hδ0]; linarith only [hδ16]
        have hlog := Real.log_lt_log (one_div_pos.mpr hδ0) h16
        have h24 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h24, log_two_lt_one]
      dsimp only at hjoint
      linarith only [hjoint.2.2, hsq, hlog_lt]
  -- (3) Combine `hkl_lower` and `hkl_upper`:
  have hrate_le : 19 * η * Real.log R / (B : ℝ) ≤ 9120 * ε ^ 2 * η := by
    have hB_lo := wp.B_bounds.1
    have hdiv_pos : 0 < Real.log R / (480 * ε ^ 2) := by positivity
    calc
      19 * η * Real.log R / (B : ℝ)
        ≤ 19 * η * Real.log R / (Real.log R / (480 * ε ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hdiv_pos hB_lo
      _ = 9120 * ε ^ 2 * η := by field_simp [hlogR_pos.ne', hε0.ne']; ring
  have hN_nn : 0 ≤ AdaptiveBatchProtocol.expectedCopies P ρ₀ :=
    probExpect_nonneg _ fun _ => Nat.cast_nonneg _
  have hcomb : (1 / 32 : ℝ) * Real.log (1 / δ) ≤
      9120 * ε ^ 2 * η * AdaptiveBatchProtocol.expectedCopies P ρ₀ := by
    have hstep := mul_le_mul_of_nonneg_right hrate_le hN_nn
    linarith only [hkl_lower, hkl_upper, hstep]
  have hη_inv : η⁻¹ = R ^ (2 / 5 : ℝ) := by
    dsimp only [η]
    rw [Real.rpow_def_of_pos hR_pos, Real.rpow_def_of_pos hR_pos, ← Real.exp_neg]
    congr 1; ring
  have hmul_inv := mul_le_mul_of_nonneg_left hcomb
    (by positivity : (0 : ℝ) ≤ (9120 * ε ^ 2 * η)⁻¹)
  have hrhs_eq : (9120 * ε ^ 2 * η)⁻¹ *
      (9120 * ε ^ 2 * η * AdaptiveBatchProtocol.expectedCopies P ρ₀) =
      AdaptiveBatchProtocol.expectedCopies P ρ₀ := by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hlhs_eq : (9120 * ε ^ 2 * η)⁻¹ * ((1 / 32 : ℝ) * Real.log (1 / δ)) =
      (1 / 291840 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by
    rw [mul_inv, mul_inv, hη_inv, inv_pow]; ring
  rw [hrhs_eq, hlhs_eq] at hmul_inv
  have hlogδ_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [one_le_div hδ0]; linarith only [hδ1])
  have hfactor_nn : 0 ≤ ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by positivity
  linarith only [hmul_inv, hfactor_nn]

/-- **Proposition I.4 (Mixed-Input Case, `prop:weyl`, `app_batch.tex:70–99`):**
    Explicit `M` real symmetric traceless involutions on `l ≤ 10 ln M` qubits with explicit
    `RealGate` circuits of `≤ 40 ε⁻² (ln M)^3` gates forcing
    `N ≥ (1 / 300000) ε⁻² R^{2/5} ln(1/δ)` for batches `≤ B = ⌊ln R / (360 ε²)⌋`. -/
theorem prop_weyl_mixed {M : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    let k := 2 * B
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ∃ (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l),
      (l : ℝ) ≤ 10 * Real.log (M : ℝ) ∧ M ^ 6 ≤ 2 ^ l ∧
      (∀ i : Fin M,
        (realInvolution hl (cs i)).mat = (realInvolution hl (cs i)).matᵀ ∧
        (realInvolution hl (cs i)).mat * (realInvolution hl (cs i)).mat = 1 ∧
        (realInvolution hl (cs i)).trace = 0 ∧
        (∀ x y, ((realInvolution hl (cs i)).mat x y).im = 0) ∧
        ((realInvolutionCircuit hl (cs i)).length : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 ∧
        (∀ x s', evalRealCircuit (realInvolutionCircuit hl (cs i)) s' (embedClean hl x) =
          if (∀ q : Fin (hornerQubits l k), l ≤ q.val → s' q = false) then
            (realInvolution hl (cs i)).mat ((galoisToBits hl).symm (fun r => s' (hqData l k r))) x
          else 0)) ∧
      (∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
        (∀ (ρ : MState (GaloisField 2 l)),
          1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τ => ∀ i : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (realInvolution hl (cs i))| ≤ ε)) →
        (1 / 300000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
          AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := GaloisField 2 l))) := by
  intro R l B k
  have wp := weylParams_bounds hε0 hε1 hR
  have hM_pos : 0 < M := by have := wp.M_ge_three; omega
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have ha_le : |3 * ε| ≤ 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  obtain ⟨cs, hgood⟩ := exists_good_involution_list wp.l_pos hM_pos ha_le
    (Real.rpow_pos_of_pos hR_pos (1 / 4 : ℝ)) (Real.rpow_pos_of_pos hR_pos (-(2 / 5 : ℝ)))
    wp.bernstein_lt_one
  have hgood_pos := hgood true
  dsimp only at hgood_pos
  simp only [↓reduceIte] at hgood_pos
  have hgood_neg := hgood false
  dsimp only at hgood_neg
  simp only [Bool.false_eq_true, ↓reduceIte] at hgood_neg
  refine ⟨wp.l_pos, cs, wp.l_le_10logM, wp.d_ge_M6, ?_, ?_⟩
  · intro i
    refine ⟨(realInvolution_transpose wp.l_pos (cs i)).symm, realInvolution_sq_one wp.l_pos (cs i),
      realInvolution_trace_zero wp.l_pos (cs i), realInvolution_real wp.l_pos (cs i), ?_,
      fun x s' => realInvolutionCircuit_correct wp.l_pos (cs i) x s'⟩
    have hlen : ((realInvolutionCircuit wp.l_pos (cs i)).length : ℝ) ≤
        ((64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 : ℕ) : ℝ) := by
      exact_mod_cast realInvolutionCircuit_length_le wp.l_pos (cs i)
    exact hlen.trans wp.gate_bound
  · exact prop_weyl_mixed_for_list hε0 hε1 hδ0 hδ1 hR wp cs hgood_pos hgood_neg

/-! ### 5.2 Real Pure States, Real Eigenbases & Unitary-Conjugated Protocols (`app_batch.tex:193–209`) -/

/-- A pure quantum state `ψ : Ket d` is real-valued if every computational-basis amplitude has
    zero imaginary part (`app_batch.tex:82, 193`). -/
def IsRealKet {d : Type*} [Fintype d] (ψ : Ket d) : Prop :=
  ∀ x : d, (ψ.vec x).im = 0

/-- Random-sign real pure state `|ψ_s⟩ = d^{-1/2} ∑_x s_x |x⟩` in the computational basis,
    corresponding to the null state `I / d` (`app_batch.tex:194–197`). -/
def realNullKet {l : ℕ} (hl : 0 < l) (s : GaloisField 2 l → Bool) : Ket (GaloisField 2 l) where
  vec x := ((boolSign (s x) * Real.sqrt (((2 ^ l : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)
  normalized' := by
    have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
    have hterm : ∀ x : GaloisField 2 l,
        ‖((boolSign (s x) * Real.sqrt (((2 ^ l : ℕ) : ℝ)⁻¹) : ℝ) : ℂ)‖ ^ 2 =
          (((2 ^ l : ℕ) : ℝ)⁻¹) := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, boolSign_sq, one_mul,
        Real.sq_sqrt (inv_nonneg.mpr hd_pos.le)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, galoisCard hl, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne']

lemma realNullKet_isReal {l : ℕ} (hl : 0 < l) (s : GaloisField 2 l → Bool) :
    IsRealKet (realNullKet hl s) :=
  fun _ => Complex.ofReal_im _

/-- Algebraic cosine/sine of `π/8` (without trigonometry) giving an exact real orthogonal
    eigenbasis of the single-qubit Hadamard `H₁`. -/
private def cH : ℝ := Real.sqrt ((2 + Real.sqrt 2) / 4)
private def sH : ℝ := Real.sqrt ((2 - Real.sqrt 2) / 4)

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma cH_sq : cH ^ 2 = (2 + Real.sqrt 2) / 4 :=
  Real.sq_sqrt (by positivity)

private lemma sH_sq : sH ^ 2 = (2 - Real.sqrt 2) / 4 :=
  Real.sq_sqrt (by linarith only [sqrt_two_lt_two])

private lemma cH_sq_add_sH_sq : cH ^ 2 + sH ^ 2 = 1 := by
  rw [cH_sq, sH_sq]; ring

private lemma cH_mul_sH : cH * sH = Real.sqrt 2 / 4 := by
  have h1 : cH * sH = Real.sqrt (((2 + Real.sqrt 2) / 4) * ((2 - Real.sqrt 2) / 4)) := by
    dsimp only [cH, sH]; exact (Real.sqrt_mul (by positivity) _).symm
  have h2 : ((2 + Real.sqrt 2) / 4) * ((2 - Real.sqrt 2) / 4) = 2 / 16 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hs]
  rw [h1, h2, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma cH_add_sH : (Real.sqrt 2)⁻¹ * (cH + sH) = cH := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos : 0 < cH := Real.sqrt_pos.mpr (by positivity)
  have hs_nn : 0 ≤ sH := Real.sqrt_nonneg _
  have hsq : (cH + sH) ^ 2 = (Real.sqrt 2 * cH) ^ 2 := by
    rw [add_sq, mul_pow, Real.sq_sqrt (by norm_num), cH_sq, sH_sq, mul_assoc, cH_mul_sH]; ring
  have hfac : (cH + sH - Real.sqrt 2 * cH) * (cH + sH + Real.sqrt 2 * cH) = 0 := by
    linarith only [hsq,
      show (cH + sH - Real.sqrt 2 * cH) * (cH + sH + Real.sqrt 2 * cH) =
        (cH + sH) ^ 2 - (Real.sqrt 2 * cH) ^ 2 by ring]
  have heq : cH + sH = Real.sqrt 2 * cH := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith only [h]
    · nlinarith only [h, hc_pos, hs_nn, hpos]
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma cH_sub_sH : (Real.sqrt 2)⁻¹ * (cH - sH) = sH := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_ge_s : sH ≤ cH := Real.sqrt_le_sqrt (by linarith only [hpos])
  have hs_pos : 0 < sH := Real.sqrt_pos.mpr (by linarith only [sqrt_two_lt_two])
  have hsq : (cH - sH) ^ 2 = (Real.sqrt 2 * sH) ^ 2 := by
    rw [sub_sq, mul_pow, Real.sq_sqrt (by norm_num), cH_sq, sH_sq, mul_assoc, cH_mul_sH]; ring
  have hfac : (cH - sH - Real.sqrt 2 * sH) * (cH - sH + Real.sqrt 2 * sH) = 0 := by
    linarith only [hsq,
      show (cH - sH - Real.sqrt 2 * sH) * (cH - sH + Real.sqrt 2 * sH) =
        (cH - sH) ^ 2 - (Real.sqrt 2 * sH) ^ 2 by ring]
  have heq : cH - sH = Real.sqrt 2 * sH := by
    rcases mul_eq_zero.mp hfac with h | h
    · linarith only [h]
    · nlinarith only [h, hc_ge_s, hs_pos, hpos]
  rw [heq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Exact real orthogonal eigenbasis matrix `E₁` of single-qubit Hadamard `H₁`:
    column `false` has eigenvalue `+1`, column `true` has eigenvalue `-1`. -/
def hadamardEigen1 : Bool → Bool → ℝ
  | false, false => cH
  | true, false => sH
  | false, true => -sH
  | true, true => cH

lemma hadamardEigen1_ortho_col (b₁ b₂ : Bool) :
    ∑ a : Bool, hadamardEigen1 a b₁ * hadamardEigen1 a b₂ = if b₁ = b₂ then 1 else 0 := by
  cases b₁ <;> cases b₂ <;> simp [hadamardEigen1] <;>
    linarith only [cH_sq_add_sH_sq, show cH * cH = cH ^ 2 by ring, show sH * sH = sH ^ 2 by ring]

lemma hadamardEigen1_ortho_row (a₁ a₂ : Bool) :
    ∑ b : Bool, hadamardEigen1 a₁ b * hadamardEigen1 a₂ b = if a₁ = a₂ then 1 else 0 := by
  cases a₁ <;> cases a₂ <;> simp [hadamardEigen1] <;>
    linarith only [cH_sq_add_sH_sq, show cH * cH = cH ^ 2 by ring, show sH * sH = sH ^ 2 by ring]

lemma hadamardEigen1_eigen (a b : Bool) :
    ∑ z : Bool, (Real.sqrt 2)⁻¹ * bitPairSign a z * hadamardEigen1 z b =
      (if b then (-1 : ℝ) else 1) * hadamardEigen1 a b := by
  cases a <;> cases b <;> simp [hadamardEigen1, bitPairSign]
  · linarith only [cH_add_sH]
  · linarith only [cH_sub_sH]
  · linarith only [cH_sub_sH]
  · linarith only [cH_add_sH]

/-- `l`-qubit real orthogonal Hadamard eigenbasis `E_l = E₁^{⊗ l}` on `GaloisField 2 l`. -/
def hadamardEigenL {l : ℕ} (hl : 0 < l) (x y : GaloisField 2 l) : ℝ :=
  ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y r)

/-- Exact eigenvalue `±1` of `O_c = U_c H^{⊗ l} U_c` on eigenbasis index `y`. -/
def eigSignL {l : ℕ} (hl : 0 < l) (y : GaloisField 2 l) : ℝ :=
  ∏ r : Fin l, if galoisToBits hl y r then (-1 : ℝ) else 1

lemma eigSignL_sq {l : ℕ} (hl : 0 < l) (y : GaloisField 2 l) : (eigSignL hl y) ^ 2 = 1 := by
  dsimp only [eigSignL]
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun r _ => ?_
  cases galoisToBits hl y r <;> norm_num

lemma eigSignL_eq_pos_or_neg {l : ℕ} (hl : 0 < l) (y : GaloisField 2 l) :
    eigSignL hl y = 1 ∨ eigSignL hl y = -1 := by
  have h := eigSignL_sq hl y
  have h0 : (eigSignL hl y - 1) * (eigSignL hl y + 1) = 0 := by linarith only [h]
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact Or.inl (by linarith only [h1])
  · exact Or.inr (by linarith only [h2])

lemma eigSignL_sum_zero {l : ℕ} (hl : 0 < l) :
    ∑ y : GaloisField 2 l, eigSignL hl y = 0 := by
  dsimp only [eigSignL]
  rw [← Equiv.sum_comp (galoisToBits hl).symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin l) (b : Bool) => if b then (-1 : ℝ) else 1)]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl⟩ : Fin l)) (by simp)

lemma eigSignL_card_pos_eq_neg {l : ℕ} (hl : 0 < l) :
    (Finset.univ.filter (fun y : GaloisField 2 l => eigSignL hl y = 1)).card =
      (Finset.univ.filter (fun y : GaloisField 2 l => eigSignL hl y = -1)).card := by
  let flip0 : (Fin l → Bool) ≃ (Fin l → Bool) :=
    { toFun := fun f r => if r = ⟨0, hl⟩ then !(f r) else f r
      invFun := fun f r => if r = ⟨0, hl⟩ then !(f r) else f r
      left_inv := fun f => by funext r; dsimp only; split_ifs <;> simp
      right_inv := fun f => by funext r; dsimp only; split_ifs <;> simp }
  let φ : GaloisField 2 l ≃ GaloisField 2 l := (galoisToBits hl).trans (flip0.trans (galoisToBits hl).symm)
  have hneg : ∀ y : GaloisField 2 l, eigSignL hl (φ y) = -eigSignL hl y := by
    intro y
    dsimp only [eigSignL, φ, flip0, Equiv.trans_apply, Equiv.coe_fn_mk]
    simp_rw [Equiv.apply_symm_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hl⟩ : Fin l)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hl⟩ : Fin l))]
    have hrest : (∏ r ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l),
        if (if r = ⟨0, hl⟩ then !(galoisToBits hl y r) else galoisToBits hl y r) then (-1 : ℝ) else 1) =
        ∏ r ∈ Finset.univ.erase (⟨0, hl⟩ : Fin l), if galoisToBits hl y r then (-1 : ℝ) else 1 :=
      Finset.prod_congr rfl fun r hr => by rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
    rw [hrest, ite_eq_left rfl]
    cases galoisToBits hl y ⟨0, hl⟩ <;> simp
  refine Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hneg, hy]
  · intro y₁ _ y₂ _ h; exact φ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hneg (φ.symm y)
    rw [φ.apply_symm_apply, hy] at this
    linarith only [this]

/-- Real orthogonal eigenbasis matrix `V_c = U_c E_l` diagonalizing `O_c = U_c H^{⊗ l} U_c`. -/
def involutionEigenMat {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x y : GaloisField 2 l) : ℝ :=
  polySign hl c x * hadamardEigenL hl x y

lemma involutionEigenMat_ortho_col {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (y₁ y₂ : GaloisField 2 l) :
    ∑ x : GaloisField 2 l, involutionEigenMat hl c x y₁ * involutionEigenMat hl c x y₂ =
      if y₁ = y₂ then 1 else 0 := by
  have hterm : ∀ x : GaloisField 2 l,
      involutionEigenMat hl c x y₁ * involutionEigenMat hl c x y₂ =
        ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₁ r) *
          hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₂ r) := fun x => by
    dsimp only [involutionEigenMat, hadamardEigenL]
    calc
      (polySign hl c x * ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₁ r)) *
          (polySign hl c x * ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₂ r))
        = (polySign hl c x) ^ 2 *
          ((∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₁ r)) *
           (∏ r : Fin l, hadamardEigen1 (galoisToBits hl x r) (galoisToBits hl y₂ r))) := by ring
      _ = _ := by rw [polySign_sq, one_mul, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (galoisToBits hl).symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun r a =>
    hadamardEigen1 a (galoisToBits hl y₁ r) * hadamardEigen1 a (galoisToBits hl y₂ r))]
  simp_rw [hadamardEigen1_ortho_col]
  by_cases h : y₁ = y₂
  · subst h; simp
  · rw [ite_eq_right h]
    have hne : galoisToBits hl y₁ ≠ galoisToBits hl y₂ := fun heq => h ((galoisToBits hl).injective heq)
    obtain ⟨r, hr⟩ : ∃ r, galoisToBits hl y₁ r ≠ galoisToBits hl y₂ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

lemma involutionEigenMat_ortho_row {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (x₁ x₂ : GaloisField 2 l) :
    ∑ y : GaloisField 2 l, involutionEigenMat hl c x₁ y * involutionEigenMat hl c x₂ y =
      if x₁ = x₂ then 1 else 0 := by
  have hterm : ∀ y : GaloisField 2 l,
      involutionEigenMat hl c x₁ y * involutionEigenMat hl c x₂ y =
        (polySign hl c x₁ * polySign hl c x₂) *
          ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x₁ r) (galoisToBits hl y r) *
            hadamardEigen1 (galoisToBits hl x₂ r) (galoisToBits hl y r) := fun y => by
    dsimp only [involutionEigenMat, hadamardEigenL]
    calc
      (polySign hl c x₁ * ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x₁ r) (galoisToBits hl y r)) *
          (polySign hl c x₂ * ∏ r : Fin l, hadamardEigen1 (galoisToBits hl x₂ r) (galoisToBits hl y r))
        = (polySign hl c x₁ * polySign hl c x₂) *
          ((∏ r : Fin l, hadamardEigen1 (galoisToBits hl x₁ r) (galoisToBits hl y r)) *
           (∏ r : Fin l, hadamardEigen1 (galoisToBits hl x₂ r) (galoisToBits hl y r))) := by ring
      _ = _ := by rw [← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (galoisToBits hl).symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun r b =>
    hadamardEigen1 (galoisToBits hl x₁ r) b * hadamardEigen1 (galoisToBits hl x₂ r) b)]
  simp_rw [hadamardEigen1_ortho_row]
  by_cases h : x₁ = x₂
  · subst h
    simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    have hsq := polySign_sq hl c x₁; nlinarith only [hsq]
  · rw [ite_eq_right h]
    have hne : galoisToBits hl x₁ ≠ galoisToBits hl x₂ := fun heq => h ((galoisToBits hl).injective heq)
    obtain ⟨r, hr⟩ : ∃ r, galoisToBits hl x₁ r ≠ galoisToBits hl x₂ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr), mul_zero]

/-- Complex-cast real orthogonal matrix `V_c` as a member of `Matrix.unitaryGroup`. -/
def involutionEigenUnitary {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l) :
    Matrix.unitaryGroup (GaloisField 2 l) ℂ :=
  ⟨Matrix.of (fun x y => ((involutionEigenMat hl c x y : ℝ) : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      involutionEigenMat_ortho_col, Matrix.one_apply]
    split_ifs <;> simp⟩

/-- Exact spectral equation `O_c * V_c = V_c * diag(eigSignL hl)` (`app_batch.tex:194–196`). -/
lemma realInvolution_mul_eigenUnitary {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) :
    (realInvolution hl c).mat * (involutionEigenUnitary hl c).val =
      (involutionEigenUnitary hl c).val * Matrix.diagonal (fun y => (eigSignL hl y : ℂ)) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [involutionEigenUnitary, Matrix.of_apply, realInvolution_entry, hadamardLMat,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hsqrt_l : ∀ m : ℕ, Real.sqrt ((2 ^ m : ℕ) : ℝ) = (Real.sqrt 2) ^ m := fun m => by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    induction m with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hsqrt_pow : (Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ = ∏ _r : Fin l, (Real.sqrt 2)⁻¹ := by
    rw [hsqrt_l l, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  have hterm : ∀ z : GaloisField 2 l,
      polySign hl c x *
        ((Real.sqrt ((2 ^ l : ℕ) : ℝ))⁻¹ *
          ∏ r : Fin l, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
        polySign hl c z * involutionEigenMat hl c z y =
      polySign hl c x * ∏ r : Fin l,
        (Real.sqrt 2)⁻¹ * bitPairSign (galoisToBits hl x r) (galoisToBits hl z r) *
          hadamardEigen1 (galoisToBits hl z r) (galoisToBits hl y r) := fun z => by
    dsimp only [involutionEigenMat, hadamardEigenL]
    have hsq := polySign_sq hl c z
    rw [hsqrt_pow]
    have hmul : polySign hl c z * polySign hl c z = 1 := by nlinarith only [hsq]
    calc
      polySign hl c x *
          ((∏ _r : Fin l, (Real.sqrt 2)⁻¹) * ∏ r, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
          polySign hl c z *
          (polySign hl c z * ∏ r, hadamardEigen1 (galoisToBits hl z r) (galoisToBits hl y r))
        = polySign hl c x * (polySign hl c z * polySign hl c z) *
          (((∏ _r : Fin l, (Real.sqrt 2)⁻¹) * ∏ r, bitPairSign (galoisToBits hl x r) (galoisToBits hl z r)) *
            ∏ r, hadamardEigen1 (galoisToBits hl z r) (galoisToBits hl y r)) := by ring
      _ = _ := by rw [hmul, mul_one, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Equiv.sum_comp (galoisToBits hl).symm]
  simp_rw [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun r b =>
    (Real.sqrt 2)⁻¹ * bitPairSign (galoisToBits hl x r) b * hadamardEigen1 b (galoisToBits hl y r))]
  simp_rw [hadamardEigen1_eigen, Finset.prod_mul_distrib]
  dsimp only [involutionEigenMat, hadamardEigenL, eigSignL]
  ring

/-- Random-sign real pure state `|ψ_{c, a, s}⟩ = V_c (fun y => s_y √((1 + a λ_y) / d))`
    in the real orthogonal eigenbasis `V_c` of `O_c` (`app_batch.tex:194–196`). -/
def realAltKet {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) (s : GaloisField 2 l → Bool) : Ket (GaloisField 2 l) where
  vec x :=
    ((∑ y : GaloisField 2 l,
      involutionEigenMat hl c x y * boolSign (s y) *
        Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ)
  normalized' := by
    have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
    have hlam_nn : ∀ y : GaloisField 2 l, 0 ≤ (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ) := by
      intro y
      refine div_nonneg ?_ hd_pos.le
      rcases eigSignL_eq_pos_or_neg hl y with h | h <;> rw [h] <;>
        linarith only [abs_le.mp ha]
    let amp (y : GaloisField 2 l) : ℝ :=
      boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))
    have hnorm : ∀ x : GaloisField 2 l,
        ‖((∑ y : GaloisField 2 l, involutionEigenMat hl c x y * boolSign (s y) *
          Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ)‖ ^ 2 =
        ∑ y₁ : GaloisField 2 l, ∑ y₂ : GaloisField 2 l,
          (involutionEigenMat hl c x y₁ * involutionEigenMat hl c x y₂) * (amp y₁ * amp y₂) := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
      have hrew : (∑ y : GaloisField 2 l, involutionEigenMat hl c x y * boolSign (s y) *
          Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))) =
          ∑ y : GaloisField 2 l, involutionEigenMat hl c x y * amp y :=
        Finset.sum_congr rfl fun y _ => by dsimp only [amp]; ring
      rw [hrew, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hinner : ∀ y₁ : GaloisField 2 l,
        ∑ x : GaloisField 2 l, ∑ y₂ : GaloisField 2 l,
          (involutionEigenMat hl c x y₁ * involutionEigenMat hl c x y₂) * (amp y₁ * amp y₂) =
        (amp y₁) ^ 2 := by
      intro y₁
      rw [Finset.sum_comm]
      have hy2 : ∀ y₂ : GaloisField 2 l,
          ∑ x : GaloisField 2 l,
            (involutionEigenMat hl c x y₁ * involutionEigenMat hl c x y₂) * (amp y₁ * amp y₂) =
          if y₁ = y₂ then (amp y₁) ^ 2 else 0 := by
        intro y₂
        rw [← Finset.sum_mul, involutionEigenMat_ortho_col hl c y₁ y₂]
        by_cases h : y₁ = y₂
        · subst h; simp [sq]
        · simp [h]
      simp_rw [hy2]
      rw [Finset.sum_eq_single y₁]
      · simp
      · intro y₂ _ hne; simp [Ne.symm hne]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp_rw [hinner]
    have hamp_sq : ∀ y : GaloisField 2 l, (amp y) ^ 2 = (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ) := fun y => by
      dsimp only [amp]
      rw [mul_pow, boolSign_sq, one_mul, Real.sq_sqrt (hlam_nn y)]
    simp_rw [hamp_sq, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
      eigSignL_sum_zero hl, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, galoisCard hl,
      nsmul_eq_mul, mul_one, div_self hd_pos.ne']

lemma realAltKet_isReal {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) (s : GaloisField 2 l → Bool) :
    IsRealKet (realAltKet hl c a ha s) :=
  fun _ => Complex.ofReal_im _

/-- Under every random-sign draw `s`, the real pure state `realAltKet hl c a ha s` has
    EXACT expectation `⟨O_c⟩ = a` (`app_batch.tex:195–196`). -/
lemma realAltKet_exp_val {l k : ℕ} (hl : 0 < l) (c : Fin (4 * k) → GaloisField 2 l)
    (a : ℝ) (ha : |a| ≤ 1) (s : GaloisField 2 l → Bool) :
    (MState.pure (realAltKet hl c a ha s)).exp_val (realInvolution hl c) = a := by
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  have hlam_nn : ∀ y : GaloisField 2 l, 0 ≤ (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ) := by
    intro y; refine div_nonneg ?_ hd_pos.le
    rcases eigSignL_eq_pos_or_neg hl y with h | h <;> rw [h] <;> linarith only [abs_le.mp ha]
  let V := involutionEigenUnitary hl c
  let v : GaloisField 2 l → ℂ := fun y =>
    ((boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ)
  have hvec : (realAltKet hl c a ha s).vec = V.val.mulVec v := by
    funext x
    simp only [realAltKet, V, involutionEigenUnitary, Matrix.of_apply, v, Matrix.mulVec, dotProduct,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ => by ring
  have hV_left : V.valᴴ * V.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hdiag : V.valᴴ * (realInvolution hl c).mat * V.val =
      Matrix.diagonal (fun y => (eigSignL hl y : ℂ)) := by
    rw [Matrix.mul_assoc, realInvolution_mul_eigenUnitary hl c, ← Matrix.mul_assoc, hV_left,
      Matrix.one_mul]
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
  have hpure : (MState.pure (realAltKet hl c a ha s)).m =
      Matrix.of (fun x y => (V.val.mulVec v) x * star ((V.val.mulVec v) y)) := by
    ext x y; rw [← hvec]; rfl
  have htr : ((MState.pure (realAltKet hl c a ha s)).m * (realInvolution hl c).mat).trace =
      star (V.val.mulVec v) ⬝ᵥ (realInvolution hl c).mat.mulVec (V.val.mulVec v) := by
    rw [hpure]
    set w := V.val.mulVec v
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hquad : star (V.val.mulVec v) ⬝ᵥ (realInvolution hl c).mat.mulVec (V.val.mulVec v) =
      star v ⬝ᵥ (Matrix.diagonal (fun y => (eigSignL hl y : ℂ))).mulVec v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hdiag]
  change ((MState.pure (realAltKet hl c a ha s)).m * (realInvolution hl c).mat).trace.re = a
  rw [htr, hquad]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  have hterm : ∀ y : GaloisField 2 l,
      (star (v y) * ((eigSignL hl y : ℂ) * v y)).re =
        eigSignL hl y * ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) := fun y => by
    dsimp only [v]
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    have hsq : (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))) *
        (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))) =
        (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ) := by
      have : (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))) ^ 2 =
          (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ) := by
        rw [mul_pow, boolSign_sq, one_mul, Real.sq_sqrt (hlam_nn y)]
      linarith only [this, sq (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)))]
    calc
      boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) *
          (eigSignL hl y * (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))))
        = eigSignL hl y * ((boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ))) *
            (boolSign (s y) * Real.sqrt ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)))) := by ring
      _ = eigSignL hl y * ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) := by rw [hsq]
  simp_rw [hterm]
  have hsimp : ∀ y : GaloisField 2 l,
      eigSignL hl y * ((1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)) =
        (eigSignL hl y + a) / ((2 ^ l : ℕ) : ℝ) := fun y => by
    have hsq := eigSignL_sq hl y
    have h1 : eigSignL hl y * (1 + a * eigSignL hl y) = eigSignL hl y + a := by
      calc eigSignL hl y * (1 + a * eigSignL hl y) = eigSignL hl y + a * (eigSignL hl y) ^ 2 := by ring
        _ = eigSignL hl y + a := by rw [hsq, mul_one]
    rw [← mul_div_assoc, h1]
  simp_rw [hsimp, ← Finset.sum_div, Finset.sum_add_distrib, eigSignL_sum_zero hl, zero_add,
    Finset.sum_const, Finset.card_univ, galoisCard hl, nsmul_eq_mul, mul_div_cancel_left₀ _ hd_pos.ne']

/-- Exact unitary intertwiner connecting `randPhaseKet (MState.uniform)` to `realNullKet`. -/
lemma exists_realNull_intertwiner {l : ℕ} (hl : 0 < l) :
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    let ρ₀ := MState.uniform (d := GaloisField 2 l)
    ∃ W : Matrix.unitaryGroup (GaloisField 2 l) ℂ,
      W.val * ρ₀.m * W.valᴴ = ρ₀.m ∧
      ∀ s : GaloisField 2 l → Bool,
        W.val.mulVec (randPhaseKet ρ₀ s).vec = (realNullKet hl s).vec := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  intro ρ₀
  let U := ρ₀.Hermitian.eigenvectorUnitary
  have hU_left : U.valᴴ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hU_right : U.val * U.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2
    rwa [Matrix.star_eq_conjTranspose] at h
  have hW_mem : U.valᴴ ∈ Matrix.unitaryGroup (GaloisField 2 l) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hU_right
  let W : Matrix.unitaryGroup (GaloisField 2 l) ℂ := ⟨U.valᴴ, hW_mem⟩
  have hρ₀_mat : ρ₀.m = (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) •
      (1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) := by
    ext x y
    have h := congrFun₂ (congrArg HermitianMat.mat (uniform_M_galois hl)) x y
    change ρ₀.M.mat x y = _
    rw [h, HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_apply, Matrix.smul_apply,
      Complex.real_smul, smul_eq_mul]
  have hev : ∀ i : GaloisField 2 l, ρ₀.Hermitian.eigenvalues i = ((2 ^ l : ℕ) : ℝ)⁻¹ := by
    intro i
    have hspec := ρ₀.Hermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hspec' : ρ₀.m = U.val * Matrix.diagonal (fun j => (ρ₀.Hermitian.eigenvalues j : ℂ)) * U.valᴴ := by
      simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U] using hspec
    have hdiag : Matrix.diagonal (fun j => (ρ₀.Hermitian.eigenvalues j : ℂ)) =
        (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1 := by
      calc
        Matrix.diagonal (fun j => (ρ₀.Hermitian.eigenvalues j : ℂ))
          = (U.valᴴ * U.val) * Matrix.diagonal (fun j => (ρ₀.Hermitian.eigenvalues j : ℂ)) *
              (U.valᴴ * U.val) := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
        _ = U.valᴴ * (U.val * Matrix.diagonal (fun j => (ρ₀.Hermitian.eigenvalues j : ℂ)) * U.valᴴ) * U.val := by
              simp only [Matrix.mul_assoc]
        _ = U.valᴴ * ρ₀.m * U.val := by rw [← hspec']
        _ = (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1 := by
              rw [hρ₀_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_left]
    have hii := congrFun₂ hdiag i i
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hii
    exact Complex.ofReal_injective hii
  refine ⟨W, ?_, ?_⟩
  · change U.valᴴ * ρ₀.m * U.valᴴᴴ = ρ₀.m
    rw [Matrix.conjTranspose_conjTranspose, hρ₀_mat, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_left]
  · intro s
    funext x
    change (U.valᴴ.mulVec (U.val.mulVec _)) x = _
    rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec]
    simp only [realNullKet, hev]

/-- Chebyshev concentration for `|⟨O_c⟩_{ψ_s}|` under random real pure null states `realNullKet`
    (`app_batch.tex:196–197`). -/
lemma realNullKet_exp_val_tail {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) {t : ℝ} (ht : 0 < t) :
    probEvent (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
      (fun s => t < |(MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)|) ≤
      2 / (((2 ^ l : ℕ) : ℝ) * t ^ 2) := by
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  obtain ⟨W, hW_comm, hW_ket⟩ := exists_realNull_intertwiner hl
  let A : HermitianMat (GaloisField 2 l) ℂ := (realInvolution hl c).conj W.valᴴ
  have hW_norm : ‖W.val‖ ≤ 1 := by
    have hsq : ‖W.val‖ * ‖W.val‖ = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff'.mp W.2
      rw [Matrix.star_eq_conjTranspose] at hU
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self W.val, hU, norm_one]
    nlinarith only [hsq, norm_nonneg W.val]
  have hWH_norm : ‖W.valᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hW_norm
  have hA_norm : ‖A.mat‖ ≤ 1 := by
    have h1 : A.mat = W.valᴴ * (realInvolution hl c).mat * W.val := by
      simp [A, HermitianMat.conj_apply_mat]
    rw [h1]
    calc
      ‖W.valᴴ * (realInvolution hl c).mat * W.val‖
        ≤ ‖W.valᴴ * (realInvolution hl c).mat‖ * ‖W.val‖ := norm_mul_le _ _
      _ ≤ (‖W.valᴴ‖ * ‖(realInvolution hl c).mat‖) * ‖W.val‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by
          have h12 := mul_le_mul hWH_norm (realInvolution_opNorm_le_one hl c) (norm_nonneg _) zero_le_one
          exact mul_le_mul h12 hW_norm (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hA_mean : ρ₀.exp_val A = 0 := by
    rw [MState.exp_val, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex]
    have htr : (ρ₀.m * A.mat).trace = (ρ₀.m * (realInvolution hl c).mat).trace := by
      simp only [A, HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
      calc
        (ρ₀.m * (W.valᴴ * (realInvolution hl c).mat * W.val)).trace
          = ((W.val * ρ₀.m * W.valᴴ) * (realInvolution hl c).mat).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
        _ = (ρ₀.m * (realInvolution hl c).mat).trace := by rw [hW_comm]
    change (ρ₀.m * A.mat).trace.re = 0
    rw [htr]
    exact uniform_exp_val_realInvolution hl c
  have hexp_eq : ∀ s : GaloisField 2 l → Bool,
      (MState.pure (realNullKet hl s)).exp_val (realInvolution hl c) =
        (randPhaseState ρ₀ s).exp_val A := by
    intro s
    rw [MState.exp_val, MState.exp_val, HermitianMat.inner_eq_re_trace,
      HermitianMat.inner_eq_re_trace, RCLike.re_to_complex, RCLike.re_to_complex]
    have hm : (MState.pure (realNullKet hl s)).m = W.val * (randPhaseState ρ₀ s).m * W.valᴴ := by
      ext x y
      change (realNullKet hl s).vec x * star ((realNullKet hl s).vec y) = _
      rw [← hW_ket s]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum, RCLike.star_def, map_sum, map_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      change W.val x a * (randPhaseKet ρ₀ s).vec a *
          ((starRingEnd ℂ) (W.val y b) * (starRingEnd ℂ) ((randPhaseKet ρ₀ s).vec b)) =
        W.val x a * ((randPhaseKet ρ₀ s).vec a * (starRingEnd ℂ) ((randPhaseKet ρ₀ s).vec b)) *
          (starRingEnd ℂ) (W.val y b)
      ring
    change ((MState.pure (realNullKet hl s)).m * (realInvolution hl c).mat).trace.re =
      ((randPhaseState ρ₀ s).m * A.mat).trace.re
    rw [hm]
    congr 1
    simp only [A, HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc W.val, Matrix.mul_assoc W.val, Matrix.trace_mul_comm W.val]
    simp only [Matrix.mul_assoc]
  have hvar := randPhase_variance_le ρ₀ A hA_norm
  rw [hA_mean] at hvar
  simp_rw [sub_zero, ← hexp_eq] at hvar
  have hcheb : probEvent (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
      (fun s => t < |(MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)|) * t ^ 2 ≤
      probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
        (fun s => ((MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)) ^ 2) := by
    rw [probEvent_eq_expect, mul_comm, ← probExpect_smul]
    refine probExpect_mono _ fun s => ?_
    split_ifs with h
    · rw [mul_one, ← sq_abs ((MState.pure (realNullKet hl s)).exp_val (realInvolution hl c))]
      exact pow_le_pow_left₀ ht.le h.le 2
    · rw [mul_zero]; exact sq_nonneg _
  have hle2 : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
      (fun s => ((MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)) ^ 2) ≤
      2 * ((2 ^ l : ℕ) : ℝ)⁻¹ :=
    hvar.trans (mul_le_mul_of_nonneg_left (uniform_opNorm_galois_le hl) (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hcheb.trans hle2) hd_pos.le
  have hrhs2 : ((2 ^ l : ℕ) : ℝ) * (2 * ((2 ^ l : ℕ) : ℝ)⁻¹) = 2 := by
    field_simp [hd_pos.ne']
  rw [hrhs2] at hmul
  linarith only [hmul, show probEvent (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
      (fun s => t < |(MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)|) *
        (((2 ^ l : ℕ) : ℝ) * t ^ 2) =
      ((2 ^ l : ℕ) : ℝ) * (probEvent (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
        (fun s => t < |(MState.pure (realNullKet hl s)).exp_val (realInvolution hl c)|) * t ^ 2) by ring]

/-- Exact unitary intertwiner connecting `randPhaseKet (involutionAltState ...)` to
    `realAltKet` (`app_batch.tex:194–196`). -/
lemma exists_realAlt_intertwiner {l k : ℕ} (hl : 0 < l)
    (c : Fin (4 * k) → GaloisField 2 l) {a : ℝ} (ha : |a| ≤ 1) (ha0 : a ≠ 0) :
    let ρ := involutionAltState hl c a ha
    ∃ (W : Matrix.unitaryGroup (GaloisField 2 l) ℂ) (σ : Equiv.Perm (GaloisField 2 l)),
      W.val * ρ.m * W.valᴴ = ρ.m ∧
      ∀ s : GaloisField 2 l → Bool,
        W.val.mulVec (randPhaseKet ρ (s ∘ σ.symm)).vec = (realAltKet hl c a ha s).vec := by
  intro ρ
  have hd_pos : (0 : ℝ) < (2 ^ l : ℕ) := by positivity
  let U := ρ.Hermitian.eigenvectorUnitary
  let ev := ρ.Hermitian.eigenvalues
  let V := involutionEigenUnitary hl c
  let lam (y : GaloisField 2 l) : ℝ := (1 + a * eigSignL hl y) / ((2 ^ l : ℕ) : ℝ)
  have hU_left : U.valᴴ * U.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2; rwa [Matrix.star_eq_conjTranspose] at h
  have hU_right : U.val * U.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp U.2; rwa [Matrix.star_eq_conjTranspose] at h
  have hV_left : V.valᴴ * V.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp V.2; rwa [Matrix.star_eq_conjTranspose] at h
  have hV_right : V.val * V.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp V.2; rwa [Matrix.star_eq_conjTranspose] at h
  have hspec_U : ρ.m = U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ := by
    have h := ρ.Hermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose, U, ev] using h
  have hspec_V : ρ.m = V.val * Matrix.diagonal (fun y => (lam y : ℂ)) * V.valᴴ := by
    have hO : (realInvolution hl c).mat = V.val * Matrix.diagonal (fun y => (eigSignL hl y : ℂ)) * V.valᴴ := by
      calc
        (realInvolution hl c).mat = (realInvolution hl c).mat * (V.val * V.valᴴ) := by rw [hV_right, Matrix.mul_one]
        _ = ((realInvolution hl c).mat * V.val) * V.valᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = V.val * Matrix.diagonal (fun y => (eigSignL hl y : ℂ)) * V.valᴴ := by rw [realInvolution_mul_eigenUnitary hl c]
    have h1 : (1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) = V.val * 1 * V.valᴴ := by
      rw [Matrix.mul_one, hV_right]
    have hmat : ρ.m = (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) •
        ((1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) +
          (Complex.ofReal a) • (realInvolution hl c).mat) := by
      ext x y
      simp only [ρ, involutionAltState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
        HermitianMat.mat_one, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
    rw [hmat, hO]
    nth_rw 1 [h1]
    have hV1 : V.val * (1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) * V.valᴴ +
        (Complex.ofReal a) • (V.val * Matrix.diagonal (fun y => (eigSignL hl y : ℂ)) * V.valᴴ) =
        V.val * ((1 : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ) +
          (Complex.ofReal a) • Matrix.diagonal (fun y => (eigSignL hl y : ℂ))) * V.valᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hV1, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext x y
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, lam]
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · simp [hxy]
  -- Every eigenvalue `ev i` of `ρ` equals `(1 + a)/d` or `(1 - a)/d`:
  have hev_vals : ∀ i : GaloisField 2 l,
      ev i = (1 + a) / ((2 ^ l : ℕ) : ℝ) ∨ ev i = (1 - a) / ((2 ^ l : ℕ) : ℝ) := by
    intro i
    have hshift_sq : (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) *
        (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) =
        (Complex.ofReal ((a / ((2 ^ l : ℕ) : ℝ)) ^ 2)) • 1 := by
      have hdiff : ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1 =
          (Complex.ofReal (a / ((2 ^ l : ℕ) : ℝ))) • (realInvolution hl c).mat := by
        ext x y
        simp only [ρ, involutionAltState, MState.m, HermitianMat.mat_smul, HermitianMat.mat_add,
          HermitianMat.mat_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
          Complex.real_smul, smul_eq_mul]
        push_cast; ring
      rw [hdiff, Matrix.smul_mul, Matrix.mul_smul, smul_smul, realInvolution_sq_one hl c,
        ← Complex.ofReal_mul, ← sq]
    have hdiag_sq : Matrix.diagonal (fun j => ((ev j - ((2 ^ l : ℕ) : ℝ)⁻¹) ^ 2 : ℂ)) =
        (Complex.ofReal ((a / ((2 ^ l : ℕ) : ℝ)) ^ 2)) • 1 := by
      have hconj_shift : U.valᴴ * (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) * U.val =
          Matrix.diagonal (fun j => ((ev j - ((2 ^ l : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) := by
        rw [hspec_U, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU_left]
        have h1 : U.valᴴ * (U.val * Matrix.diagonal (fun j => (ev j : ℂ)) * U.valᴴ) * U.val =
            Matrix.diagonal (fun j => (ev j : ℂ)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U.valᴴ U.val, hU_left, Matrix.one_mul, Matrix.mul_one]
        rw [h1]
        ext x y
        simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      calc
        Matrix.diagonal (fun j => ((ev j - ((2 ^ l : ℕ) : ℝ)⁻¹) ^ 2 : ℂ))
          = Matrix.diagonal (fun j => ((ev j - ((2 ^ l : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) *
              Matrix.diagonal (fun j => ((ev j - ((2 ^ l : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) := by
              rw [Matrix.diagonal_mul_diagonal]; congr 1; funext j; push_cast; ring
        _ = (U.valᴴ * (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) * U.val) *
              (U.valᴴ * (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) * U.val) := by
              rw [hconj_shift]
        _ = U.valᴴ * ((ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1) *
              (ρ.m - (Complex.ofReal (((2 ^ l : ℕ) : ℝ)⁻¹)) • 1)) * U.val := by
              simp only [Matrix.mul_assoc]
              congr 2; rw [← Matrix.mul_assoc U.val, hU_right, Matrix.one_mul]
        _ = (Complex.ofReal ((a / ((2 ^ l : ℕ) : ℝ)) ^ 2)) • 1 := by
              rw [hshift_sq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_left]
    have hii := congrFun₂ hdiag_sq i i
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hii
    have hreal : (ev i - ((2 ^ l : ℕ) : ℝ)⁻¹) ^ 2 = (a / ((2 ^ l : ℕ) : ℝ)) ^ 2 := by
      have hre := congrArg Complex.re hii
      rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    have hfac : (ev i - (1 + a) / ((2 ^ l : ℕ) : ℝ)) * (ev i - (1 - a) / ((2 ^ l : ℕ) : ℝ)) = 0 := by
      have h1 : (ev i - ((2 ^ l : ℕ) : ℝ)⁻¹) ^ 2 - (a / ((2 ^ l : ℕ) : ℝ)) ^ 2 =
          (ev i - (1 + a) / ((2 ^ l : ℕ) : ℝ)) * (ev i - (1 - a) / ((2 ^ l : ℕ) : ℝ)) := by
        field_simp [hd_pos.ne']; ring
      linarith only [hreal, h1]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  -- Match cardinalities of the `+` and `-` eigenspaces:
  let Sp : Finset (GaloisField 2 l) := Finset.univ.filter (fun i => ev i = (1 + a) / ((2 ^ l : ℕ) : ℝ))
  let Sm : Finset (GaloisField 2 l) := Finset.univ.filter (fun i => ev i = (1 - a) / ((2 ^ l : ℕ) : ℝ))
  let Tp : Finset (GaloisField 2 l) := Finset.univ.filter (fun y => eigSignL hl y = 1)
  let Tm : Finset (GaloisField 2 l) := Finset.univ.filter (fun y => eigSignL hl y = -1)
  have hne_val : (1 + a) / ((2 ^ l : ℕ) : ℝ) ≠ (1 - a) / ((2 ^ l : ℕ) : ℝ) := by
    intro h
    have h1 := (div_left_inj' hd_pos.ne').mp h
    exact ha0 (by linarith only [h1])
  have hS_disj : Disjoint Sp Sm := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Sp, Sm, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne_val (h1.symm.trans h2)
  have hS_union : Sp ∪ Sm = Finset.univ := by
    ext i; simp only [Sp, Sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hev_vals i
  have hT_disj : Disjoint Tp Tm := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Tp, Tm, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith only [h1, h2]
  have hT_union : Tp ∪ Tm = Finset.univ := by
    ext y; simp only [Tp, Tm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eigSignL_eq_pos_or_neg hl y
  have hS_sum_card : Sp.card + Sm.card = 2 ^ l := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, Finset.card_univ, galoisCard hl]
  have hT_sum_card : Tp.card + Tm.card = 2 ^ l := by
    rw [← Finset.card_union_of_disjoint hT_disj, hT_union, Finset.card_univ, galoisCard hl]
  have htr_ev : ∑ i : GaloisField 2 l, ev i = 1 := by
    have h := ρ.Hermitian.sum_eigenvalues_eq_trace
    rw [ρ.tr'] at h
    exact Complex.ofReal_injective (by simpa [RCLike.ofReal_real_eq_id] using h)
  have hS_eq : Sp.card = Sm.card := by
    have hsum : (Sp.card : ℝ) * ((1 + a) / ((2 ^ l : ℕ) : ℝ)) +
        (Sm.card : ℝ) * ((1 - a) / ((2 ^ l : ℕ) : ℝ)) = 1 := by
      calc
        (Sp.card : ℝ) * ((1 + a) / ((2 ^ l : ℕ) : ℝ)) +
            (Sm.card : ℝ) * ((1 - a) / ((2 ^ l : ℕ) : ℝ))
          = (∑ i ∈ Sp, ev i) + (∑ i ∈ Sm, ev i) := by
              congr 1
              · rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
              · rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ Sp ∪ Sm, ev i := (Finset.sum_union hS_disj).symm
        _ = ∑ i : GaloisField 2 l, ev i := by rw [hS_union]
        _ = 1 := htr_ev
    have hsum_c : (Sp.card : ℝ) + (Sm.card : ℝ) = ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast hS_sum_card
    have hmul : a * ((Sp.card : ℝ) - (Sm.card : ℝ)) = 0 := by
      have h1 : ((Sp.card : ℝ) * (1 + a) + (Sm.card : ℝ) * (1 - a)) / ((2 ^ l : ℕ) : ℝ) = 1 := by
        linarith only [hsum, show (Sp.card : ℝ) * ((1 + a) / ((2 ^ l : ℕ) : ℝ)) +
          (Sm.card : ℝ) * ((1 - a) / ((2 ^ l : ℕ) : ℝ)) =
          ((Sp.card : ℝ) * (1 + a) + (Sm.card : ℝ) * (1 - a)) / ((2 ^ l : ℕ) : ℝ) by ring]
      have h2 := (div_eq_one_iff_eq hd_pos.ne').mp h1
      linarith only [h2, hsum_c]
    have hsub0 : (Sp.card : ℝ) - (Sm.card : ℝ) = 0 := (mul_eq_zero.mp hmul).resolve_left ha0
    exact Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hsub0)
  have hT_eq : Tp.card = Tm.card := eigSignL_card_pos_eq_neg hl
  have hcard_p : Tp.card = Sp.card := by omega
  have hcard_m : Tm.card = Sm.card := by omega
  let ep : {y // y ∈ Tp} ≃ {i // i ∈ Sp} := Fintype.equivOfCardEq (by simp [hcard_p])
  let em : {y // y ∈ Tm} ≃ {i // i ∈ Sm} := Fintype.equivOfCardEq (by simp [hcard_m])
  let σ : Equiv.Perm (GaloisField 2 l) :=
    { toFun := fun y =>
        if h : y ∈ Tp then (ep ⟨y, h⟩).1
        else (em ⟨y, by
          have hm : y ∈ Tp ∪ Tm := by rw [hT_union]; exact Finset.mem_univ y
          exact (Finset.mem_union.mp hm).resolve_left h⟩).1
      invFun := fun i =>
        if h : i ∈ Sp then (ep.symm ⟨i, h⟩).1
        else (em.symm ⟨i, by
          have hm : i ∈ Sp ∪ Sm := by rw [hS_union]; exact Finset.mem_univ i
          exact (Finset.mem_union.mp hm).resolve_left h⟩).1
      left_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ Tp
        · rw [dite_eq_left hy, dite_eq_left (ep ⟨y, hy⟩).2]
          exact congrArg Subtype.val (ep.symm_apply_apply ⟨y, hy⟩)
        · have hym : y ∈ Tm := (Finset.mem_union.mp (by rw [hT_union]; exact Finset.mem_univ y)).resolve_left hy
          have hnot : (em ⟨y, hym⟩).1 ∉ Sp := Finset.disjoint_right.mp hS_disj (em ⟨y, hym⟩).2
          rw [dite_eq_right hy, dite_eq_right hnot]
          exact congrArg Subtype.val (em.symm_apply_apply ⟨y, hym⟩)
      right_inv := fun i => by
        dsimp only
        by_cases hi : i ∈ Sp
        · rw [dite_eq_left hi, dite_eq_left (ep.symm ⟨i, hi⟩).2]
          exact congrArg Subtype.val (ep.apply_symm_apply ⟨i, hi⟩)
        · have him : i ∈ Sm := (Finset.mem_union.mp (by rw [hS_union]; exact Finset.mem_univ i)).resolve_left hi
          have hnot : (em.symm ⟨i, him⟩).1 ∉ Tp := Finset.disjoint_right.mp hT_disj (em.symm ⟨i, him⟩).2
          rw [dite_eq_right hi, dite_eq_right hnot]
          exact congrArg Subtype.val (em.apply_symm_apply ⟨i, him⟩) }
  have hσ_ev : ∀ y : GaloisField 2 l, ev (σ y) = lam y := by
    intro y
    by_cases hy : y ∈ Tp
    · have h1 : σ y = (ep ⟨y, hy⟩).1 := dite_eq_left hy
      rw [h1]
      have hsp := (Finset.mem_filter.mp (ep ⟨y, hy⟩).2).2
      have htp := (Finset.mem_filter.mp hy).2
      simp only [hsp, lam, htp, mul_one]
    · have hym : y ∈ Tm := (Finset.mem_union.mp (by rw [hT_union]; exact Finset.mem_univ y)).resolve_left hy
      have h1 : σ y = (em ⟨y, hym⟩).1 := dite_eq_right hy
      rw [h1]
      have hsm := (Finset.mem_filter.mp (em ⟨y, hym⟩).2).2
      have htm := (Finset.mem_filter.mp hym).2
      simp only [hsm, lam, htm, mul_neg, mul_one, ← sub_eq_add_neg]
  -- Define permutation unitary `PσT y i := if i = σ y then 1 else 0` and `W := V * PσT * Uᴴ`:
  let PσT_mat : Matrix (GaloisField 2 l) (GaloisField 2 l) ℂ :=
    Matrix.of (fun y i => if i = σ y then 1 else 0)
  have hPσT_mem : PσT_mat ∈ Matrix.unitaryGroup (GaloisField 2 l) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply]
    simp only [PσT_mat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro y _ hy
      have hne : i ≠ σ y := fun h => hy (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  let PσT : Matrix.unitaryGroup (GaloisField 2 l) ℂ := ⟨PσT_mat, hPσT_mem⟩
  have hU_conj_mem : U.valᴴ ∈ Matrix.unitaryGroup (GaloisField 2 l) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hU_right
  let W : Matrix.unitaryGroup (GaloisField 2 l) ℂ :=
    V * PσT * ⟨U.valᴴ, hU_conj_mem⟩
  have hW_val : W.val = V.val * PσT_mat * U.valᴴ := rfl
  have hP_diag : PσT_mat * Matrix.diagonal (fun i => (ev i : ℂ)) * PσT_matᴴ =
      Matrix.diagonal (fun y => (lam y : ℂ)) := by
    ext y₁ y₂
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [PσT_mat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ y₂)]
    · simp only [↓reduceIte, star_one, mul_one, Matrix.diagonal_apply]
      by_cases h : y₁ = y₂
      · subst h; simp [hσ_ev]
      · have hne : σ y₂ ≠ σ y₁ := fun heq => h (σ.injective heq).symm
        simp [h, hne]
    · intro j _ hj; simp [hj]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  refine ⟨W, σ, ?_, ?_⟩
  · rw [hW_val, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    conv_lhs => rw [hspec_U]
    conv_rhs => rw [hspec_V]
    calc
      V.val * PσT_mat * U.valᴴ * (U.val * Matrix.diagonal (fun i => (ev i : ℂ)) * U.valᴴ) *
          (U.val * (PσT_matᴴ * V.valᴴ))
        = V.val * (PσT_mat * ((U.valᴴ * U.val) * Matrix.diagonal (fun i => (ev i : ℂ)) *
            (U.valᴴ * U.val)) * PσT_matᴴ) * V.valᴴ := by simp only [Matrix.mul_assoc]
      _ = V.val * (PσT_mat * Matrix.diagonal (fun i => (ev i : ℂ)) * PσT_matᴴ) * V.valᴴ := by
            rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      _ = V.val * Matrix.diagonal (fun y => (lam y : ℂ)) * V.valᴴ := by rw [hP_diag]
  · intro s
    rw [hW_val]
    let v_rand : GaloisField 2 l → ℂ := fun i =>
      ((boolSign (s (σ.symm i)) * Real.sqrt (ev i) : ℝ) : ℂ)
    change (V.val * PσT_mat * U.valᴴ).mulVec (U.val.mulVec v_rand) = (realAltKet hl c a ha s).vec
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    have hPmul : PσT_mat.mulVec v_rand = fun y =>
        ((boolSign (s y) * Real.sqrt (lam y) : ℝ) : ℂ) := by
      funext y
      simp only [Matrix.mulVec, dotProduct, PσT_mat, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ y)]
      · simp only [↓reduceIte, one_mul, v_rand, Equiv.symm_apply_apply, hσ_ev]
      · intro i _ hi; simp [hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hPmul]
    funext x
    simp only [V, involutionEigenUnitary, Matrix.of_apply, Matrix.mulVec, dotProduct, realAltKet,
      lam, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun y _ => by ring

/-- Tensor power `W^{⊗ k}` of a unitary matrix `W` on `d`. -/
def unitaryTensor {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (W : Matrix.unitaryGroup d ℂ) : Matrix (Fin k → d) (Fin k → d) ℂ :=
  Matrix.piProd (fun _ : Fin k => W.val)

lemma unitaryTensor_conjTranspose {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (W : Matrix.unitaryGroup d ℂ) :
    (unitaryTensor k W)ᴴ = Matrix.piProd (fun _ : Fin k => W.valᴴ) := by
  ext x y; simp [unitaryTensor, Matrix.piProd, Matrix.conjTranspose_apply, RCLike.star_def]

lemma unitaryTensor_left_inv {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (W : Matrix.unitaryGroup d ℂ) :
    (unitaryTensor k W)ᴴ * unitaryTensor k W = 1 := by
  have hW : W.valᴴ * W.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp W.2; rwa [Matrix.star_eq_conjTranspose] at h
  ext x y
  rw [unitaryTensor_conjTranspose, Matrix.mul_apply]
  change ∑ z : Fin k → d, (∏ r, W.valᴴ (x r) (z r)) * (∏ r, W.val (z r) (y r)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r a => W.valᴴ (x r) a * W.val a (y r))]
  have hcoord : ∀ r : Fin k, (∑ a : d, W.valᴴ (x r) a * W.val a (y r)) =
      (1 : Matrix d d ℂ) (x r) (y r) := fun r => by
    simpa [Matrix.mul_apply] using congrFun₂ hW (x r) (y r)
  simp_rw [hcoord, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

lemma unitaryTensor_right_inv {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (W : Matrix.unitaryGroup d ℂ) :
    unitaryTensor k W * (unitaryTensor k W)ᴴ = 1 := by
  have hW : W.val * W.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp W.2; rwa [Matrix.star_eq_conjTranspose] at h
  ext x y
  rw [unitaryTensor_conjTranspose, Matrix.mul_apply]
  change ∑ z : Fin k → d, (∏ r, W.val (x r) (z r)) * (∏ r, W.valᴴ (z r) (y r)) = _
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun r a => W.val (x r) a * W.valᴴ a (y r))]
  have hcoord : ∀ r : Fin k, (∑ a : d, W.val (x r) a * W.valᴴ a (y r)) =
      (1 : Matrix d d ℂ) (x r) (y r) := fun r => by
    simpa [Matrix.mul_apply] using congrFun₂ hW (x r) (y r)
  simp_rw [hcoord, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

/-- Unitary conjugation of a `k`-copy POVM `Λ`: `E_y ↦ (W^{⊗ k})ᴴ E_y W^{⊗ k}`. -/
def unitaryConjPOVM {d : Type*} [Fintype d] [DecidableEq d] {k m : ℕ}
    (W : Matrix.unitaryGroup d ℂ) (Λ : POVM (Fin m) (Fin k → d)) :
    POVM (Fin m) (Fin k → d) where
  mats y := (Λ.mats y).conj (unitaryTensor k W)ᴴ
  nonneg y := HermitianMat.conj_nonneg _ (Λ.nonneg y)
  normalized := by
    ext1
    rw [HermitianMat.mat_finset_sum]
    have hsum : (∑ y : Fin m, ((Λ.mats y).conj (unitaryTensor k W)ᴴ).mat) =
        (unitaryTensor k W)ᴴ * (∑ y : Fin m, (Λ.mats y).mat) * unitaryTensor k W := by
      simp only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum, ← HermitianMat.mat_finset_sum, Λ.normalized, HermitianMat.mat_one, Matrix.mul_one,
      unitaryTensor_left_inv]

/-- Unitary conjugation of a single mixed state `σ ↦ W σ Wᴴ`. -/
def conjMState {d : Type*} [Fintype d] [DecidableEq d]
    (W : Matrix.unitaryGroup d ℂ) (σ : MState d) : MState d where
  M := σ.M.conj W.val
  nonneg := HermitianMat.conj_nonneg _ σ.nonneg
  tr := by
    have hW : W.valᴴ * W.val = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp W.2; rwa [Matrix.star_eq_conjTranspose] at h
    rw [HermitianMat.trace_eq_re_trace]
    simp only [HermitianMat.conj_apply_mat]
    rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul]
    change RCLike.re σ.m.trace = 1
    rw [σ.tr', RCLike.one_re]

lemma unitaryConjPOVM_measure_iid {d : Type*} [Fintype d] [DecidableEq d] {k m : ℕ}
    (W : Matrix.unitaryGroup d ℂ) (Λ : POVM (Fin m) (Fin k → d)) (σ : MState d) (y : Fin m) :
    ((unitaryConjPOVM W Λ).measure (σ ⊗ᴹ^ k) y : ℝ) =
      (Λ.measure ((conjMState W σ) ⊗ᴹ^ k) y : ℝ) := by
  have hprod : (unitaryTensor k W) * (σ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ =
      ((conjMState W σ) ⊗ᴹ^ k).m := by
    ext x z
    rw [unitaryTensor_conjTranspose]
    have hm2 : ∀ A B : Matrix d d ℂ,
        Matrix.piProd (fun _ : Fin k => A) * Matrix.piProd (fun _ : Fin k => B) =
          Matrix.piProd (fun _ : Fin k => A * B) := fun A B => by
      ext u v; simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun r w => A (u r) w * B w (v r))).symm
    change ((Matrix.piProd (fun _ : Fin k => W.val) * Matrix.piProd (fun _ : Fin k => σ.m)) *
      Matrix.piProd (fun _ : Fin k => W.valᴴ)) x z =
      Matrix.piProd (fun _ : Fin k => W.val * σ.m * W.valᴴ) x z
    rw [hm2, hm2]
  change ⟪(Λ.mats y).conj (unitaryTensor k W)ᴴ, (σ ⊗ᴹ^ k).M⟫_ℝ =
    ⟪Λ.mats y, ((conjMState W σ) ⊗ᴹ^ k).M⟫_ℝ
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    RCLike.re_to_complex]
  congr 1
  simp only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
  calc
    ((unitaryTensor k W)ᴴ * (Λ.mats y).mat * unitaryTensor k W * (σ ⊗ᴹ^ k).m).trace
      = ((Λ.mats y).mat * (unitaryTensor k W * (σ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ)).trace := by
          rw [Matrix.mul_assoc (unitaryTensor k W)ᴴ, Matrix.mul_assoc (unitaryTensor k W)ᴴ,
            Matrix.trace_mul_comm (unitaryTensor k W)ᴴ]
          simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * ((conjMState W σ) ⊗ᴹ^ k).m).trace := by rw [hprod]

lemma unitaryConjPOVM_measure_sym {d : Type*} [Fintype d] [DecidableEq d] {k m : ℕ}
    (W : Matrix.unitaryGroup d ℂ) (Λ : POVM (Fin m) (Fin k → d)) (ρ : MState d)
    (hcomm : W.val * ρ.m * W.valᴴ = ρ.m) (y : Fin m) :
    ((unitaryConjPOVM W Λ).measure (symState k ρ) y : ℝ) =
      (Λ.measure (symState k ρ) y : ℝ) := by
  have hprod : unitaryTensor k W * (ρ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ = (ρ ⊗ᴹ^ k).m := by
    have hm2 : ∀ A B : Matrix d d ℂ,
        Matrix.piProd (fun _ : Fin k => A) * Matrix.piProd (fun _ : Fin k => B) =
          Matrix.piProd (fun _ : Fin k => A * B) := fun A B => by
      ext u v; simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply]
      simp_rw [← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun r w => A (u r) w * B w (v r))).symm
    rw [unitaryTensor_conjTranspose]
    change (Matrix.piProd (fun _ : Fin k => W.val) * Matrix.piProd (fun _ : Fin k => ρ.m)) *
      Matrix.piProd (fun _ : Fin k => W.valᴴ) = Matrix.piProd (fun _ : Fin k => ρ.m)
    rw [hm2, hm2, hcomm]
  have hsym_inv : unitaryTensor k W * (symState k ρ).m * (unitaryTensor k W)ᴴ = (symState k ρ).m := by
    simp only [symState, MState.m, HermitianMat.mat_smul, symWeight_mat, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    have hcp := symProj_comm_piProd k W.val
    calc
      unitaryTensor k W * ((symProj k).mat * (ρ ⊗ᴹ^ k).m) * (unitaryTensor k W)ᴴ
        = (unitaryTensor k W * (symProj k).mat) * (ρ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = ((symProj k).mat * unitaryTensor k W) * (ρ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ := by
            dsimp only [unitaryTensor]; rw [← hcp]
      _ = (symProj k).mat * (unitaryTensor k W * (ρ ⊗ᴹ^ k).m * (unitaryTensor k W)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = (symProj k).mat * (ρ ⊗ᴹ^ k).m := by rw [hprod]
  change ⟪(Λ.mats y).conj (unitaryTensor k W)ᴴ, (symState k ρ).M⟫_ℝ = ⟪Λ.mats y, (symState k ρ).M⟫_ℝ
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace, RCLike.re_to_complex,
    RCLike.re_to_complex]
  congr 1
  simp only [HermitianMat.conj_apply_mat, Matrix.conjTranspose_conjTranspose]
  calc
    ((unitaryTensor k W)ᴴ * (Λ.mats y).mat * unitaryTensor k W * (symState k ρ).m).trace
      = ((Λ.mats y).mat * (unitaryTensor k W * (symState k ρ).m * (unitaryTensor k W)ᴴ)).trace := by
          rw [Matrix.mul_assoc (unitaryTensor k W)ᴴ, Matrix.mul_assoc (unitaryTensor k W)ᴴ,
            Matrix.trace_mul_comm (unitaryTensor k W)ᴴ]
          simp only [Matrix.mul_assoc]
    _ = ((Λ.mats y).mat * (symState k ρ).m).trace := by rw [hsym_inv]

/-- Conjugate every batch POVM of an adaptive protocol by `W^{⊗ k}`, preserving the transcript
    tree, copy counts, and outputs identically. -/
def unitaryConjProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) :
    AdaptiveBatchProtocol d Out B → AdaptiveBatchProtocol d Out B
  | .halt out => .halt out
  | .step k hk m hm Λ next =>
      .step k hk m hm (unitaryConjPOVM W Λ) (fun y => unitaryConjProtocol W (next y))

/-- Canonical equivalence between transcripts of `P` and `unitaryConjProtocol W P`. -/
def unitaryConjTranscriptEquiv {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) :
    (P : AdaptiveBatchProtocol d Out B) →
    AdaptiveBatchProtocol.Transcript P ≃ AdaptiveBatchProtocol.Transcript (unitaryConjProtocol W P)
  | .halt _ => Equiv.refl PUnit
  | .step _ _ _ _ _ next =>
      Equiv.sigmaCongrRight (fun y => unitaryConjTranscriptEquiv W (next y))

lemma unitaryConjProtocol_copies {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptCopies (unitaryConjTranscriptEquiv W P τ) =
        AdaptiveBatchProtocol.transcriptCopies τ
  | .halt _, PUnit.unit => rfl
  | .step k _ _ _ _ next, ⟨y, τ'⟩ => by
      change k + AdaptiveBatchProtocol.transcriptCopies (unitaryConjTranscriptEquiv W (next y) τ') =
        k + AdaptiveBatchProtocol.transcriptCopies τ'
      rw [unitaryConjProtocol_copies W (next y) τ']

lemma unitaryConjProtocol_out {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      AdaptiveBatchProtocol.transcriptOut (unitaryConjTranscriptEquiv W P τ) =
        AdaptiveBatchProtocol.transcriptOut τ
  | .halt _, PUnit.unit => rfl
  | .step _ _ _ _ _ next, ⟨y, τ'⟩ => unitaryConjProtocol_out W (next y) τ'

lemma unitaryConjProtocol_law_iid {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (σ : MState d) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw (unitaryConjProtocol W P) (AdaptiveBatchProtocol.iidSupply σ)
          (unitaryConjTranscriptEquiv W P τ) : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (conjMState W σ)) τ : ℝ)
  | .halt _, _, PUnit.unit => rfl
  | .step k _ _ _ Λ next, σ, ⟨y, τ'⟩ => by
      change ((unitaryConjPOVM W Λ).measure (σ ⊗ᴹ^ k) y : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (unitaryConjProtocol W (next y))
          (AdaptiveBatchProtocol.iidSupply σ) (unitaryConjTranscriptEquiv W (next y) τ') : ℝ) =
        (Λ.measure ((conjMState W σ) ⊗ᴹ^ k) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y)
            (AdaptiveBatchProtocol.iidSupply (conjMState W σ)) τ' : ℝ)
      rw [unitaryConjPOVM_measure_iid, unitaryConjProtocol_law_iid W (next y) σ τ']

lemma unitaryConjProtocol_law_sym {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (W : Matrix.unitaryGroup d ℂ) (ρ : MState d) (hcomm : W.val * ρ.m * W.valᴴ = ρ.m) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (τ : AdaptiveBatchProtocol.Transcript P),
      (AdaptiveBatchProtocol.transcriptLaw (unitaryConjProtocol W P) (symSupply ρ)
          (unitaryConjTranscriptEquiv W P τ) : ℝ) =
        (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ) τ : ℝ)
  | .halt _, PUnit.unit => rfl
  | .step k _ _ _ Λ next, ⟨y, τ'⟩ => by
      change ((unitaryConjPOVM W Λ).measure (symState k ρ) y : ℝ) *
        (AdaptiveBatchProtocol.transcriptLaw (unitaryConjProtocol W (next y)) (symSupply ρ)
          (unitaryConjTranscriptEquiv W (next y) τ') : ℝ) =
        (Λ.measure (symState k ρ) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y) (symSupply ρ) τ' : ℝ)
      rw [unitaryConjPOVM_measure_sym W Λ ρ hcomm, unitaryConjProtocol_law_sym W ρ hcomm (next y) τ']

/-- **Real-Basis Symmetric Transfer (`lem:sym-transfer` in any eigenbasis `W` commuting with `ρ`):**
    If `W ρ Wᴴ = ρ` and `ψ s = W |randPhaseKet ρ (s ∘ σ⁻¹)⟩`, then for any event `E` on transcripts
    of a `≤ m`-copy protocol `P`, the `s`-averaged event probability under `ψ s` differs from the
    fresh-symmetric-batch probability under `symSupply ρ` by at most
    `(1/2) m^2 ‖ρ.m‖ + (exp(m^2 ‖ρ.m‖ / 2) - 1)`. -/
theorem realBasis_sym_transfer {d Out : Type} [Fintype d] [DecidableEq d] {B m : ℕ}
    (ρ : MState d) (W : Matrix.unitaryGroup d ℂ) (σ : Equiv.Perm d)
    (hcomm : W.val * ρ.m * W.valᴴ = ρ.m)
    (ψ : (d → Bool) → Ket d)
    (hψ : ∀ s : d → Bool, W.val.mulVec (randPhaseKet ρ (s ∘ σ.symm)).vec = (ψ s).vec)
    (P : AdaptiveBatchProtocol d Out B)
    (hle : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ m)
    (E : AdaptiveBatchProtocol.Transcript P → Prop) [DecidablePred E] :
    |probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => probEvent (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ s)))) E) -
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)) E| ≤
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 * ‖ρ.m‖ + (Real.exp ((m : ℝ) ^ 2 * ‖ρ.m‖ / 2) - 1) := by
  let PW := unitaryConjProtocol W P
  let e := unitaryConjTranscriptEquiv W P
  have hleW : ∀ τW : AdaptiveBatchProtocol.Transcript PW,
      AdaptiveBatchProtocol.transcriptCopies τW ≤ m := fun τW => by
    have h := unitaryConjProtocol_copies W P (e.symm τW)
    rw [e.apply_symm_apply] at h
    rw [h]; exact hle (e.symm τW)
  have htr := (lem_sym_transfer ρ PW hleW).2
  let EW : AdaptiveBatchProtocol.Transcript PW → Prop := fun τW => E (e.symm τW)
  have hdiff := (abs_event_diff_le_tvDist (randPhaseTranscriptLaw PW ρ)
    (AdaptiveBatchProtocol.transcriptLaw PW (symSupply ρ)) EW).trans htr
  -- Match `probEvent (transcriptLaw PW (symSupply ρ)) EW = probEvent (transcriptLaw P (symSupply ρ)) E`:
  have hsym_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw PW (symSupply ρ)) EW =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P (symSupply ρ)) E := by
    rw [probEvent_eq_expect, probEvent_eq_expect]
    unfold probExpect
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [EW, e.symm_apply_apply]
    rw [unitaryConjProtocol_law_sym W ρ hcomm P τ]
  -- Match `probEvent (randPhaseTranscriptLaw PW ρ) EW = E_s[probEvent (transcriptLaw P (ψ s)) E]`:
  have hpure_conj : ∀ s : d → Bool,
      conjMState W (randPhaseState ρ (s ∘ σ.symm)) = MState.pure (ψ s) := fun s => by
    ext1; ext1; ext x y
    change (W.val * (randPhaseState ρ (s ∘ σ.symm)).m * W.valᴴ) x y = (ψ s).vec x * star ((ψ s).vec y)
    rw [← hψ s]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum, RCLike.star_def, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    change W.val x a * ((randPhaseKet ρ (s ∘ σ.symm)).vec a *
        (starRingEnd ℂ) ((randPhaseKet ρ (s ∘ σ.symm)).vec b)) * (starRingEnd ℂ) (W.val y b) =
      W.val x a * (randPhaseKet ρ (s ∘ σ.symm)).vec a *
        ((starRingEnd ℂ) (W.val y b) * (starRingEnd ℂ) ((randPhaseKet ρ (s ∘ σ.symm)).vec b))
    ring
  have hpure_eq : probEvent (randPhaseTranscriptLaw PW ρ) EW =
      probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s => probEvent (AdaptiveBatchProtocol.transcriptLaw P
          (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ s)))) E) := by
    rw [probEvent_eq_expect]
    unfold probExpect
    rw [← Equiv.sum_comp e]
    have hterm : ∀ τ : AdaptiveBatchProtocol.Transcript P,
        (randPhaseTranscriptLaw PW ρ (e τ) : ℝ) * (if EW (e τ) then (1 : ℝ) else 0) =
          ∑ s : d → Bool, (ProbDistribution.uniform (α := d → Bool) s : ℝ) *
            ((AdaptiveBatchProtocol.transcriptLaw P
                (AdaptiveBatchProtocol.iidSupply (MState.pure (ψ s))) τ : ℝ) *
              (if E τ then (1 : ℝ) else 0)) := by
      intro τ
      simp only [EW, e.symm_apply_apply]
      change (probExpect (ProbDistribution.uniform (α := d → Bool))
        (fun s' => (AdaptiveBatchProtocol.transcriptLaw PW
          (AdaptiveBatchProtocol.iidSupply (randPhaseState ρ s')) (e τ) : ℝ))) *
          (if E τ then (1 : ℝ) else 0) = _
      let permS : (d → Bool) ≃ (d → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
      unfold probExpect
      rw [← Equiv.sum_comp permS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hperm_eq : permS s = s ∘ σ.symm := rfl
      have hu_eq : (ProbDistribution.uniform (α := d → Bool) (permS s) : ℝ) =
          (ProbDistribution.uniform (α := d → Bool) s : ℝ) := by
        simp [ProbDistribution.uniform_def]
      rw [hu_eq, hperm_eq]
      dsimp only [PW, e]
      rw [unitaryConjProtocol_law_iid W P _ τ, hpure_conj s, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, probEvent_eq_expect]
    rfl
  rwa [hpure_eq, hsym_eq] at hdiff

/-! ### 5.2b Protocol Truncation & Exact `2 B`-Copy Batch Grouping (`app_batch.tex:198–203`) -/

/-- Local helper: reindexing commutes with finite sums of `HermitianMat`. -/
private lemma hermitian_reindex_sum_local {α β ι : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (s : Finset ι) (f : ι → HermitianMat α ℂ) :
    (∑ i ∈ s, f i).reindex e = ∑ i ∈ s, (f i).reindex e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, HermitianMat.reindex_add]

/-- Local helper: reindexing preserves PSD order on `HermitianMat`. -/
private lemma hermitian_reindex_nonneg_local {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {A : HermitianMat α ℂ} (hA : 0 ≤ A) : 0 ≤ A.reindex e := by
  rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex]
  exact (HermitianMat.zero_le_iff.mp hA).submatrix e.symm

/-- Truncate an adaptive batch protocol `P` at deterministic copy budget `cap`:
    any step that would exceed the remaining copy budget aborts with `none` (`app_batch.tex:199`). -/
def truncateProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    AdaptiveBatchProtocol d Out B → ℕ → AdaptiveBatchProtocol d (Option Out) B
  | .halt out, _ => .halt (some out)
  | .step k hk m hm Λ next, rem =>
      if k ≤ rem then
        .step k hk m hm Λ (fun y => truncateProtocol (next y) (rem - k))
      else
        .halt none

lemma truncateProtocol_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    ∀ (P : AdaptiveBatchProtocol d Out B) (cap : ℕ)
      (τ : AdaptiveBatchProtocol.Transcript (truncateProtocol P cap)),
      AdaptiveBatchProtocol.transcriptCopies τ ≤ cap
  | .halt _, _ => fun _ => Nat.zero_le _
  | .step k hk m hm Λ next, cap => by
      by_cases hle : k ≤ cap
      · have hdef : truncateProtocol (.step k hk m hm Λ next) cap =
            .step k hk m hm Λ (fun y => truncateProtocol (next y) (cap - k)) := by
          simp [truncateProtocol, hle]
        rw [hdef]
        rintro ⟨y, τ'⟩
        have hih := truncateProtocol_copies_le (next y) (cap - k) τ'
        change k + AdaptiveBatchProtocol.transcriptCopies τ' ≤ cap
        omega
      · have hdef : truncateProtocol (.step k hk m hm Λ next) cap = .halt none := by
          simp [truncateProtocol, hle]
        rw [hdef]
        rintro ⟨⟩
        exact Nat.zero_le _

/-- Exact agreement between non-aborting output events of `truncateProtocol P cap` and
    within-budget events of `P` under ANY `BatchSupply`. -/
lemma truncateProtocol_some_event_eq {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (s : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    ∀ (P : AdaptiveBatchProtocol d Out B) (cap : ℕ),
      probEvent (AdaptiveBatchProtocol.transcriptLaw (truncateProtocol P cap) s)
        (fun τ => ∃ out : Out, AdaptiveBatchProtocol.transcriptOut τ = some out ∧ E out) =
      probEvent (AdaptiveBatchProtocol.transcriptLaw P s)
        (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
          E (AdaptiveBatchProtocol.transcriptOut τ))
  | .halt out, cap => by
      rw [probEvent_eq_expect, probEvent_eq_expect]
      unfold probExpect
      simp only [truncateProtocol, AdaptiveBatchProtocol.transcriptLaw,
        AdaptiveBatchProtocol.transcriptOut, AdaptiveBatchProtocol.transcriptCopies,
        Nat.zero_le, true_and]
      refine Finset.sum_congr rfl fun _ _ => ?_
      have hiff : (∃ o : Out, some out = some o ∧ E o) ↔ E out :=
        ⟨fun ⟨o, ho, hE⟩ => Option.some.inj ho ▸ hE, fun hE => ⟨out, rfl, hE⟩⟩
      simp only [hiff]
      by_cases hE : E out
      · simp only [hE, ↓reduceIte, mul_one]; rfl
      · simp only [hE, ↓reduceIte, mul_zero]
  | .step k hk m hm Λ next, cap => by
      by_cases hle : k ≤ cap
      · have hdef : truncateProtocol (.step k hk m hm Λ next) cap =
            .step k hk m hm Λ (fun y => truncateProtocol (next y) (cap - k)) := by
          simp [truncateProtocol, hle]
        rw [hdef, probEvent_eq_expect, probEvent_eq_expect]
        unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step, AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hlhs : ∑ t : AdaptiveBatchProtocol.Transcript (truncateProtocol (next y) (cap - k)),
            (AdaptiveBatchProtocol.transcriptLaw
              (.step k hk m hm Λ (fun y' => truncateProtocol (next y') (cap - k))) s ⟨y, t⟩ : ℝ) *
            (if ∃ out : Out, AdaptiveBatchProtocol.transcriptOut
                (P := .step k hk m hm Λ (fun y' => truncateProtocol (next y') (cap - k))) ⟨y, t⟩ =
                some out ∧ E out then (1 : ℝ) else 0) =
            (Λ.measure (s k hk) y : ℝ) *
              probEvent (AdaptiveBatchProtocol.transcriptLaw (truncateProtocol (next y) (cap - k)) s)
                (fun t => ∃ out : Out, AdaptiveBatchProtocol.transcriptOut t = some out ∧ E out) := by
          rw [probEvent_eq_expect]; unfold probExpect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by
            change ((Λ.measure (s k hk) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (truncateProtocol (next y) (cap - k)) s t : ℝ)) * _ = _
            rw [mul_assoc]; rfl
        have hrhs : ∑ t : AdaptiveBatchProtocol.Transcript (next y),
            (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s ⟨y, t⟩ : ℝ) *
            (if AdaptiveBatchProtocol.transcriptCopies (P := .step k hk m hm Λ next) ⟨y, t⟩ ≤ cap ∧
                E (AdaptiveBatchProtocol.transcriptOut (P := .step k hk m hm Λ next) ⟨y, t⟩)
              then (1 : ℝ) else 0) =
            (Λ.measure (s k hk) y : ℝ) *
              probEvent (AdaptiveBatchProtocol.transcriptLaw (next y) s)
                (fun t => AdaptiveBatchProtocol.transcriptCopies t ≤ cap - k ∧
                  E (AdaptiveBatchProtocol.transcriptOut t)) := by
          rw [probEvent_eq_expect]; unfold probExpect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by
            change ((Λ.measure (s k hk) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) s t : ℝ)) *
              (if k + AdaptiveBatchProtocol.transcriptCopies t ≤ cap ∧
                  E (AdaptiveBatchProtocol.transcriptOut t) then (1 : ℝ) else 0) = _
            have hiff : (k + AdaptiveBatchProtocol.transcriptCopies t ≤ cap) ↔
                (AdaptiveBatchProtocol.transcriptCopies t ≤ cap - k) := by omega
            simp only [hiff, mul_assoc]
        rw [hlhs, hrhs, truncateProtocol_some_event_eq s E (next y) (cap - k)]
      · have hdef : truncateProtocol (.step k hk m hm Λ next) cap = .halt none := by
          simp [truncateProtocol, hle]
        rw [hdef, probEvent_eq_expect, probEvent_eq_expect]
        unfold probExpect
        simp only [AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut]
        calc
          (∑ x : PUnit, ((ProbDistribution.constant PUnit.unit) x : ℝ) *
              if ∃ out : Out, (none : Option Out) = some out ∧ E out then (1 : ℝ) else 0) = 0 := by
            simp
          _ = _ := by
            symm
            refine Finset.sum_eq_zero fun τ _ => ?_
            rcases τ with ⟨y, t⟩
            have hgt : ¬ (AdaptiveBatchProtocol.transcriptCopies
                (P := .step k hk m hm Λ next) ⟨y, t⟩ ≤ cap) := by
              change ¬ (k + AdaptiveBatchProtocol.transcriptCopies t ≤ cap); omega
            simp [hgt]

/-- Markov's inequality for protocol copy count: `Pr(copies > cap) ≤ expectedCopies / cap`. -/
lemma protocol_copies_markov {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (P : AdaptiveBatchProtocol d Out B) (σ : MState d) {cap : ℕ} (hcap : 0 < cap) :
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
      (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) ≤
      AdaptiveBatchProtocol.expectedCopies P σ / (cap : ℝ) := by
  have hcapR : (0 : ℝ) < cap := Nat.cast_pos.mpr hcap
  rw [le_div_iff₀ hcapR, probEvent_eq_expect, mul_comm, ← probExpect_smul]
  refine probExpect_mono _ fun τ => ?_
  split_ifs with h
  · rw [mul_zero]; exact Nat.cast_nonneg _
  · rw [mul_one]
    have hlt : cap < AdaptiveBatchProtocol.transcriptCopies τ := Nat.lt_of_not_le h
    exact_mod_cast hlt.le

/-- Factoring `⟪(tensorEffect E₁ E₂).reindex e_cast, (σ ⊗ᴹ^ n).M⟫` on i.i.d. tensor states. -/
lemma inner_tensorEffect_reindex_npow {d : Type*} [Fintype d] [DecidableEq d]
    {k n' n : ℕ} (hkn : k + n' = n)
    (E₁ : HermitianMat (Fin k → d) ℂ) (E₂ : HermitianMat (Fin n' → d) ℂ) (σ : MState d) :
    let e_cast : (Fin (k + n') → d) ≃ (Fin n → d) :=
      Equiv.arrowCongr (finCongr hkn) (Equiv.refl d)
    ⟪(tensorEffect E₁ E₂).reindex e_cast, (σ ⊗ᴹ^ n).M⟫_ℝ =
      ⟪E₁, (σ ⊗ᴹ^ k).M⟫_ℝ * ⟪E₂, (σ ⊗ᴹ^ n').M⟫_ℝ := by
  intro e_cast
  let e_ab : (Fin (k + n') → d) ≃ (Fin k → d) × (Fin n' → d) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl d)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin n') d)
  have hstate : (((σ ⊗ᴹ^ n).M).reindex e_cast.symm).reindex e_ab =
      (σ ⊗ᴹ^ k).M ⊗ₖ (σ ⊗ᴹ^ n').M := by
    apply HermitianMat.ext; ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
    change ∏ t : Fin n, σ.m ((e_cast (e_ab.symm (u₁, v₁))) t) ((e_cast (e_ab.symm (u₂, v₂))) t) =
      (∏ r : Fin k, σ.m (u₁ r) (u₂ r)) * (∏ s : Fin n', σ.m (v₁ s) (v₂ s))
    rw [← Equiv.prod_comp (finCongr hkn), Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun r _ => ?_
      have h1 : (e_cast (e_ab.symm (u₁, v₁))) (finCongr hkn (Fin.castAdd n' r)) = u₁ r := by
        simp [e_cast, e_ab]
      have h2 : (e_cast (e_ab.symm (u₂, v₂))) (finCongr hkn (Fin.castAdd n' r)) = u₂ r := by
        simp [e_cast, e_ab]
      rw [h1, h2]
    · refine Finset.prod_congr rfl fun s _ => ?_
      have h1 : (e_cast (e_ab.symm (u₁, v₁))) (finCongr hkn (Fin.natAdd k s)) = v₁ s := by
        simp [e_cast, e_ab]
      have h2 : (e_cast (e_ab.symm (u₂, v₂))) (finCongr hkn (Fin.natAdd k s)) = v₂ s := by
        simp [e_cast, e_ab]
      rw [h1, h2]
  have h1 : ⟪(tensorEffect E₁ E₂).reindex e_cast, (σ ⊗ᴹ^ n).M⟫_ℝ =
      ⟪tensorEffect E₁ E₂, ((σ ⊗ᴹ^ n).M).reindex e_cast.symm⟫_ℝ := by
    rw [HermitianMat.reindex_inner]
  have h2 : ⟪tensorEffect E₁ E₂, ((σ ⊗ᴹ^ n).M).reindex e_cast.symm⟫_ℝ =
      ⟪E₁ ⊗ₖ E₂, (((σ ⊗ᴹ^ n).M).reindex e_cast.symm).reindex e_ab⟫_ℝ := by
    dsimp only [tensorEffect]
    rw [HermitianMat.reindex_inner, Equiv.symm_symm]
  rw [h1, h2, hstate]
  exact hermitian_kronecker_inner E₁ (σ ⊗ᴹ^ k).M E₂ (σ ⊗ᴹ^ n').M

/-- Maximum tree depth of an `AdaptiveBatchProtocol`. -/
def protoDepth {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    AdaptiveBatchProtocol d Out B → ℕ
  | .halt _ => 0
  | .step _ _ m _ _ next => 1 + Finset.univ.sup (fun y : Fin m => protoDepth (next y))

/-- A single peeled batch chunk acting on `n` quantum copies, whose finite measurement outcomes
    either halt with `Out` or pause with a strict sub-protocol `Q : AdaptiveBatchProtocol d Out B`
    (`app_batch.tex:199–201`). -/
structure PeeledChunk (d Out : Type) [Fintype d] [DecidableEq d] (B n : ℕ) : Type 1 where
  numOut : ℕ
  numOut_pos : 0 < numOut
  povm : POVM (Fin numOut) (Fin n → d)
  leaf : Fin numOut → Out ⊕ AdaptiveBatchProtocol d Out B

/-- Helper: `tensorEffect 1 1 = 1` on `Fin (a + b) → d`. -/
private lemma tensorEffect_one_one {d : Type*} [Fintype d] [DecidableEq d] (a b : ℕ) :
    tensorEffect (1 : HermitianMat (Fin a → d) ℂ) (1 : HermitianMat (Fin b → d) ℂ) = 1 := by
  dsimp only [tensorEffect]
  rw [HermitianMat.kronecker_one_one]; simp

/-- Helper: `tensorEffect` distributes over finite sums in its second argument. -/
private lemma tensorEffect_sum_right {d ι : Type*} [Fintype d] [DecidableEq d] {a b : ℕ}
    (E₁ : HermitianMat (Fin a → d) ℂ) (s : Finset ι) (f : ι → HermitianMat (Fin b → d) ℂ) :
    ∑ i ∈ s, tensorEffect E₁ (f i) = tensorEffect E₁ (∑ i ∈ s, f i) := by
  apply HermitianMat.ext; ext x₁ x₂
  simp only [tensorEffect, HermitianMat.mat_finset_sum, HermitianMat.mat_reindex,
    Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, HermitianMat.kronecker_mat,
    Matrix.kroneckerMap_apply, Finset.mul_sum]

/-- Helper: `tensorEffect` distributes over finite sums in its first argument. -/
private lemma tensorEffect_sum_left {d ι : Type*} [Fintype d] [DecidableEq d] {a b : ℕ}
    (s : Finset ι) (f : ι → HermitianMat (Fin a → d) ℂ) (E₂ : HermitianMat (Fin b → d) ℂ) :
    ∑ i ∈ s, tensorEffect (f i) E₂ = tensorEffect (∑ i ∈ s, f i) E₂ := by
  apply HermitianMat.ext; ext x₁ x₂
  simp only [tensorEffect, HermitianMat.mat_finset_sum, HermitianMat.mat_reindex,
    Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, HermitianMat.kronecker_mat,
    Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- Helper: merge branch for `peelChunk` when `used + k < B`. -/
private def peelChunkMerge {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k m : ℕ) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → d))
    (used : ℕ) (hlt : used + k < B)
    (sub : (y : Fin m) → PeeledChunk d Out B (2 * B - (used + k))) :
    PeeledChunk d Out B (2 * B - used) :=
  let numOut := Fintype.card (Σ y : Fin m, Fin (sub y).numOut)
  let e_out : Fin numOut ≃ (Σ y : Fin m, Fin (sub y).numOut) := (Fintype.equivFin _).symm
  let e_cast : (Fin (k + (2 * B - (used + k))) → d) ≃ (Fin (2 * B - used) → d) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
  { numOut := numOut
    numOut_pos := by
      have : Nonempty (Σ y : Fin m, Fin (sub y).numOut) :=
        ⟨⟨⟨0, hm⟩, ⟨0, (sub ⟨0, hm⟩).numOut_pos⟩⟩⟩
      exact Fintype.card_pos
    povm :=
      { mats := fun idx =>
          let p := e_out idx
          (tensorEffect (Λ.mats p.1) ((sub p.1).povm.mats p.2)).reindex e_cast
        nonneg := fun idx =>
          hermitian_reindex_nonneg_local e_cast
            (tensorEffect_nonneg (Λ.nonneg _) ((sub _).povm.nonneg _))
        normalized := by
          rw [Equiv.sum_comp e_out
            (fun p : Σ y : Fin m, Fin (sub y).numOut =>
              (tensorEffect (Λ.mats p.1) ((sub p.1).povm.mats p.2)).reindex e_cast),
            Fintype.sum_sigma]
          simp_rw [← hermitian_reindex_sum_local e_cast, tensorEffect_sum_right,
            (sub _).povm.normalized, tensorEffect_sum_left, Λ.normalized, tensorEffect_one_one]
          ext x y; simp [Matrix.one_apply] }
    leaf := fun idx =>
      let p := e_out idx
      (sub p.1).leaf p.2 }

/-- Helper: terminal branch for `peelChunk` when `used + k ≥ B`. -/
private def peelChunkStop {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (k : ℕ) (hk : k ≤ B) (m : ℕ) (hm : 0 < m) (Λ : POVM (Fin m) (Fin k → d))
    (next : Fin m → AdaptiveBatchProtocol d Out B)
    (used : ℕ) (hused : used < B) :
    PeeledChunk d Out B (2 * B - used) :=
  let e_cast : (Fin (k + (2 * B - used - k)) → d) ≃ (Fin (2 * B - used) → d) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl d)
  { numOut := m
    numOut_pos := hm
    povm :=
      { mats := fun y =>
          (tensorEffect (Λ.mats y) (1 : HermitianMat (Fin (2 * B - used - k) → d) ℂ)).reindex e_cast
        nonneg := fun y =>
          hermitian_reindex_nonneg_local e_cast (tensorEffect_nonneg (Λ.nonneg y) zero_le_one)
        normalized := by
          rw [← hermitian_reindex_sum_local e_cast, tensorEffect_sum_left, Λ.normalized,
            tensorEffect_one_one]
          ext x y; simp [Matrix.one_apply] }
    leaf := fun y => Sum.inr (next y) }

/-- Peel consecutive adaptive steps of `P` starting from `used < B` copies already consumed in
    the current chunk until either `P` halts or total consumed copies reaches `≥ B`, then pad
    the remaining registers of the `2 * B`-copy batch with identity (`app_batch.tex:199–201`). -/
def peelChunk {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    (P : AdaptiveBatchProtocol d Out B) → (used : ℕ) → (hused : used < B) →
    PeeledChunk d Out B (2 * B - used)
  | .halt out, used, _ =>
      { numOut := 1
        numOut_pos := Nat.one_pos
        povm :=
          { mats := fun _ => (1 : HermitianMat (Fin (2 * B - used) → d) ℂ)
            nonneg := fun _ => zero_le_one
            normalized := by simp }
        leaf := fun _ => Sum.inl out }
  | .step k hk m hm Λ next, used, hused =>
      if hlt : used + k < B then
        peelChunkMerge k m hm Λ used hlt (fun y => peelChunk hB (next y) (used + k) hlt)
      else
        peelChunkStop k hk m hm Λ next used hused

/-- Every continuation leaf `Q` of `peelChunk hB P used hused` has strictly smaller `protoDepth`. -/
lemma peelChunk_leaf_depth_lt {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (used : ℕ) (hused : used < B)
      (idx : Fin (peelChunk hB P used hused).numOut) (Q : AdaptiveBatchProtocol d Out B),
      (peelChunk hB P used hused).leaf idx = Sum.inr Q →
      protoDepth Q < protoDepth P
  | .halt _, _, _ => fun idx Q hleaf => by
      simp [peelChunk] at hleaf
  | .step k hk m hm Λ next, used, hused => by
      by_cases hlt : used + k < B
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkMerge k m hm Λ used hlt (fun y => peelChunk hB (next y) (used + k) hlt) := by
          rw [peelChunk]; exact dite_eq_left hlt
        rw [hdef]
        dsimp only [peelChunkMerge]
        intro idx Q hleaf
        let sub := fun y : Fin m => peelChunk hB (next y) (used + k) hlt
        let p := (Fintype.equivFin (Σ y : Fin m, Fin (sub y).numOut)).symm idx
        have hih := peelChunk_leaf_depth_lt hB (next p.1) (used + k) hlt p.2 Q hleaf
        have hsup : protoDepth (next p.1) ≤ Finset.univ.sup (fun y : Fin m => protoDepth (next y)) :=
          Finset.le_sup (f := fun y : Fin m => protoDepth (next y)) (Finset.mem_univ p.1)
        simp only [protoDepth]
        omega
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkStop k hk m hm Λ next used hused := by
          rw [peelChunk]; exact dite_eq_right hlt
        rw [hdef]
        dsimp only [peelChunkStop]
        intro idx Q hleaf
        cases hleaf
        have hsup : protoDepth (next idx) ≤ Finset.univ.sup (fun y : Fin m => protoDepth (next y)) :=
          Finset.le_sup (f := fun y : Fin m => protoDepth (next y)) (Finset.mem_univ idx)
        simp only [protoDepth]
        omega

/-- Every continuation leaf `Q` of `peelChunk hB P used hused` has consumed at least `B - used`
    copies of `P`, so if `P` uses `≤ cap` copies then every transcript of `Q` obeys
    `B + transcriptCopies σ ≤ used + cap`. -/
lemma peelChunk_leaf_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (used : ℕ) (hused : used < B) (cap : ℕ),
      (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) →
      ∀ (idx : Fin (peelChunk hB P used hused).numOut) (Q : AdaptiveBatchProtocol d Out B),
        (peelChunk hB P used hused).leaf idx = Sum.inr Q →
        ∀ σ : AdaptiveBatchProtocol.Transcript Q,
          B + AdaptiveBatchProtocol.transcriptCopies σ ≤ used + cap
  | .halt _, _, _, _, _ => fun idx Q hleaf _ => by
      simp [peelChunk] at hleaf
  | .step k hk m hm Λ next, used, hused, cap, hcap => by
      by_cases hlt : used + k < B
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkMerge k m hm Λ used hlt (fun y => peelChunk hB (next y) (used + k) hlt) := by
          rw [peelChunk]; exact dite_eq_left hlt
        rw [hdef]
        dsimp only [peelChunkMerge]
        intro idx Q hleaf σ
        let sub := fun y : Fin m => peelChunk hB (next y) (used + k) hlt
        let p := (Fintype.equivFin (Σ y : Fin m, Fin (sub y).numOut)).symm idx
        have hk_le : k ≤ cap := by
          obtain ⟨τ₀⟩ := transcript_nonempty (next p.1)
          have := hcap ⟨p.1, τ₀⟩
          simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
        have hcap' : ∀ τ' : AdaptiveBatchProtocol.Transcript (next p.1),
            AdaptiveBatchProtocol.transcriptCopies τ' ≤ cap - k := fun τ' => by
          have := hcap ⟨p.1, τ'⟩
          simp only [AdaptiveBatchProtocol.transcriptCopies] at this; omega
        have hih := peelChunk_leaf_copies_le hB (next p.1) (used + k) hlt (cap - k) hcap' p.2 Q hleaf σ
        omega
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkStop k hk m hm Λ next used hused := by
          rw [peelChunk]; exact dite_eq_right hlt
        rw [hdef]
        dsimp only [peelChunkStop]
        intro idx Q hleaf σ
        cases hleaf
        have := hcap ⟨idx, σ⟩
        simp only [AdaptiveBatchProtocol.transcriptCopies] at this
        omega

/-- Exact output expectation preservation of one peeled chunk on i.i.d. copies `σ ⊗ᴹ^ (2B - used)`. -/
lemma peelChunk_expect_out {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (σ : MState d) (f : Out → ℝ) :
    ∀ (P : AdaptiveBatchProtocol d Out B) (used : ℕ) (hused : used < B),
      let C := peelChunk hB P used hused
      ∑ idx : Fin C.numOut, (C.povm.measure (σ ⊗ᴹ^ (2 * B - used)) idx : ℝ) *
        (match C.leaf idx with
         | Sum.inl out => f out
         | Sum.inr Q => probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
             (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))
  | .halt out, used, _ => by
      dsimp only [peelChunk]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, probExpect,
        AdaptiveBatchProtocol.transcriptLaw, AdaptiveBatchProtocol.transcriptOut]
      have h1 : (⟪(1 : HermitianMat (Fin (2 * B - used) → d) ℂ), (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ) = 1 := by
        rw [real_inner_comm (σ ⊗ᴹ^ (2 * B - used)).M 1, HermitianMat.inner_one, MState.tr]
      have hrhs : (∑ x : PUnit, ((ProbDistribution.constant PUnit.unit) x : ℝ) * f out) = f out := by
        simp [ProbDistribution.constant]
      change ⟪(1 : HermitianMat (Fin (2 * B - used) → d) ℂ), (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ * f out =
        ∑ x : PUnit, ((ProbDistribution.constant PUnit.unit) x : ℝ) * f out
      rw [h1, one_mul, hrhs]
  | .step k hk m hm Λ next, used, hused => by
      dsimp only
      by_cases hlt : used + k < B
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkMerge k m hm Λ used hlt (fun y => peelChunk hB (next y) (used + k) hlt) := by
          rw [peelChunk]; exact dite_eq_left hlt
        rw [hdef]
        let sub := fun y : Fin m => peelChunk hB (next y) (used + k) hlt
        let e_out : Fin (peelChunkMerge k m hm Λ used hlt sub).numOut ≃
            (Σ y : Fin m, Fin (sub y).numOut) := (Fintype.equivFin _).symm
        trans (∑ p : Σ y : Fin m, Fin (sub y).numOut,
            ⟪(tensorEffect (Λ.mats p.1) ((sub p.1).povm.mats p.2)).reindex
                (Equiv.arrowCongr (finCongr (show k + (2 * B - (used + k)) = 2 * B - used by omega))
                  (Equiv.refl d)),
              (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ *
            (match (sub p.1).leaf p.2 with
             | Sum.inl out => f out
             | Sum.inr Q => probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
                 (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))))
        · exact Fintype.sum_equiv e_out _ _ (fun _ => rfl)
        rw [Fintype.sum_sigma]
        have hinner : ∀ y : Fin m,
            ∑ z : Fin (sub y).numOut,
              ⟪(tensorEffect (Λ.mats y) ((sub y).povm.mats z)).reindex
                  (Equiv.arrowCongr (finCongr (show k + (2 * B - (used + k)) = 2 * B - used by omega))
                    (Equiv.refl d)),
                (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ *
              (match (sub y).leaf z with
               | Sum.inl out => f out
               | Sum.inr Q => probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
                   (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))) =
            (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
              probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ))
                (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) := by
          intro y
          have hfac : ∀ z : Fin (sub y).numOut,
              ⟪(tensorEffect (Λ.mats y) ((sub y).povm.mats z)).reindex
                  (Equiv.arrowCongr (finCongr (show k + (2 * B - (used + k)) = 2 * B - used by omega))
                    (Equiv.refl d)),
                (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ =
              (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
                ((sub y).povm.measure (σ ⊗ᴹ^ (2 * B - (used + k))) z : ℝ) := fun z =>
            inner_tensorEffect_reindex_npow (by omega) (Λ.mats y) ((sub y).povm.mats z) σ
          simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
          congr 1
          exact peelChunk_expect_out hB σ f (next y) (used + k) hlt
        simp_rw [hinner]
        unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by
          change (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
            ((AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ) t : ℝ) *
              f (AdaptiveBatchProtocol.transcriptOut t)) =
            ((Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ) t : ℝ)) *
            f (AdaptiveBatchProtocol.transcriptOut t)
          ring
      · have hdef : peelChunk hB (.step k hk m hm Λ next) used hused =
            peelChunkStop k hk m hm Λ next used hused := by
          rw [peelChunk]; exact dite_eq_right hlt
        rw [hdef]
        dsimp only [peelChunkStop]
        have hfac : ∀ y : Fin m,
            ⟪(tensorEffect (Λ.mats y) (1 : HermitianMat (Fin (2 * B - used - k) → d) ℂ)).reindex
                (Equiv.arrowCongr (finCongr (show k + (2 * B - used - k) = 2 * B - used by omega))
                  (Equiv.refl d)),
              (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ = (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) := fun y => by
          rw [inner_tensorEffect_reindex_npow (by omega),
            real_inner_comm (σ ⊗ᴹ^ (2 * B - used - k)).M (1 : HermitianMat _ ℂ),
            HermitianMat.inner_one, MState.tr, mul_one]; rfl
        change ∑ y : Fin m,
            ⟪(tensorEffect (Λ.mats y) (1 : HermitianMat (Fin (2 * B - used - k) → d) ℂ)).reindex
                (Equiv.arrowCongr (finCongr (show k + (2 * B - used - k) = 2 * B - used by omega))
                  (Equiv.refl d)),
              (σ ⊗ᴹ^ (2 * B - used)).M⟫_ℝ *
            probExpect (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ))
              (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) = _
        simp_rw [hfac]
        unfold probExpect
        rw [AdaptiveBatchProtocol.sum_transcript_step]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by
          change (Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
            ((AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ) t : ℝ) *
              f (AdaptiveBatchProtocol.transcriptOut t)) =
            ((Λ.measure (σ ⊗ᴹ^ k) y : ℝ) *
              (AdaptiveBatchProtocol.transcriptLaw (next y) (AdaptiveBatchProtocol.iidSupply σ) t : ℝ)) *
            f (AdaptiveBatchProtocol.transcriptOut t)
          ring

/-- Fuel-indexed recursive grouping of a batch-`B` protocol into exact `2 * B`-copy chunks
    (`app_batch.tex:199–201`). -/
def groupProtocolFuel {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    (fuel : ℕ) → (P : AdaptiveBatchProtocol d Out B) → protoDepth P ≤ fuel →
    AdaptiveBatchProtocol d Out (2 * B)
  | 0, .halt out, _ => .halt out
  | 0, .step _ _ _ _ _ _, hdepth => False.elim (by simp [protoDepth] at hdepth)
  | _ + 1, .halt out, _ => .halt out
  | fuel + 1, .step k hk m hm Λ next, hdepth =>
      let P : AdaptiveBatchProtocol d Out B := .step k hk m hm Λ next
      let C := peelChunk hB P 0 hB
      .step (2 * B) le_rfl C.numOut C.numOut_pos C.povm fun idx =>
        match hleaf : C.leaf idx with
        | Sum.inl out => .halt out
        | Sum.inr Q =>
            groupProtocolFuel hB fuel Q (by
              have hlt := peelChunk_leaf_depth_lt hB P 0 hB idx Q hleaf
              change protoDepth P ≤ fuel + 1 at hdepth
              omega)

/-- Group a batch-`B` adaptive protocol into an adaptive protocol whose EVERY step consumes
    EXACTLY `2 * B` copies (`app_batch.tex:199–201`). -/
def groupProtocol {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B) : AdaptiveBatchProtocol d Out (2 * B) :=
  groupProtocolFuel hB (protoDepth P) P le_rfl

/-- Predicate asserting that every `.step` node of `Q` uses batch size exactly `k₀`. -/
def AllStepsBatchSize {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (k₀ : ℕ) :
    AdaptiveBatchProtocol d Out B → Prop
  | .halt _ => True
  | .step k _ _ _ _ next => k = k₀ ∧ ∀ y, AllStepsBatchSize k₀ (next y)

lemma groupProtocolFuel_allSteps {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    ∀ (fuel : ℕ) (P : AdaptiveBatchProtocol d Out B) (hd : protoDepth P ≤ fuel),
      AllStepsBatchSize (2 * B) (groupProtocolFuel hB fuel P hd)
  | 0, .halt _, _ => trivial
  | 0, .step _ _ _ _ _ _, hd => False.elim (by simp [protoDepth] at hd)
  | _ + 1, .halt _, _ => trivial
  | fuel + 1, .step k hk m hm Λ next, hd => by
      dsimp only [groupProtocolFuel, AllStepsBatchSize]
      refine ⟨rfl, fun idx => ?_⟩
      split
      · trivial
      · exact groupProtocolFuel_allSteps hB fuel _ _

lemma groupProtocol_allSteps {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B) :
    AllStepsBatchSize (2 * B) (groupProtocol hB P) :=
  groupProtocolFuel_allSteps hB (protoDepth P) P le_rfl

lemma groupProtocolFuel_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B) :
    ∀ (fuel : ℕ) (P : AdaptiveBatchProtocol d Out B) (hd : protoDepth P ≤ fuel) (cap : ℕ),
      (∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) →
      ∀ τ' : AdaptiveBatchProtocol.Transcript (groupProtocolFuel hB fuel P hd),
        AdaptiveBatchProtocol.transcriptCopies τ' ≤ 2 * cap + 2 * B
  | 0, .halt _, _, _, _, PUnit.unit => Nat.zero_le _
  | 0, .step _ _ _ _ _ _, hd, _, _, _ => False.elim (by simp [protoDepth] at hd)
  | _ + 1, .halt _, _, _, _, PUnit.unit => Nat.zero_le _
  | fuel + 1, .step k hk m hm Λ next, hd, cap, hcap, τ' => by
      dsimp only [groupProtocolFuel] at τ'
      rcases τ' with ⟨idx, rest⟩
      change 2 * B + AdaptiveBatchProtocol.transcriptCopies rest ≤ 2 * cap + 2 * B
      dsimp only at rest ⊢
      revert rest
      split
      · rename_i out hleaf
        rintro ⟨⟩
        change 2 * B + 0 ≤ 2 * cap + 2 * B
        omega
      · rename_i Q hleaf
        intro rest
        have hQ_le := peelChunk_leaf_copies_le hB (.step k hk m hm Λ next) 0 hB cap hcap idx Q hleaf
        have hB_le_cap : B ≤ cap := by
          obtain ⟨σ₀⟩ := transcript_nonempty Q
          have := hQ_le σ₀; omega
        have hcapQ : ∀ σ : AdaptiveBatchProtocol.Transcript Q,
            AdaptiveBatchProtocol.transcriptCopies σ ≤ cap - B := fun σ => by
          have := hQ_le σ; omega
        have hih := groupProtocolFuel_copies_le hB fuel Q _ (cap - B) hcapQ rest
        omega

lemma groupProtocol_copies_le {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B) {cap : ℕ}
    (hcap : ∀ τ : AdaptiveBatchProtocol.Transcript P, AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) :
    ∀ τ' : AdaptiveBatchProtocol.Transcript (groupProtocol hB P),
      AdaptiveBatchProtocol.transcriptCopies τ' ≤ 2 * cap + 2 * B :=
  groupProtocolFuel_copies_le hB (protoDepth P) P le_rfl cap hcap

lemma groupProtocolFuel_expect_out {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (σ : MState d) (f : Out → ℝ) :
    ∀ (fuel : ℕ) (P : AdaptiveBatchProtocol d Out B) (hd : protoDepth P ≤ fuel),
      probExpect (AdaptiveBatchProtocol.transcriptLaw (groupProtocolFuel hB fuel P hd)
          (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
        (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))
  | 0, .halt _, _ => rfl
  | 0, .step _ _ _ _ _ _, hd => False.elim (by simp [protoDepth] at hd)
  | _ + 1, .halt _, _ => rfl
  | fuel + 1, .step k hk m hm Λ next, hd => by
      let P : AdaptiveBatchProtocol d Out B := .step k hk m hm Λ next
      let C := peelChunk hB P 0 hB
      let next' : Fin C.numOut → AdaptiveBatchProtocol d Out (2 * B) := fun idx =>
        match hleaf : C.leaf idx with
        | Sum.inl out => .halt out
        | Sum.inr Q =>
            groupProtocolFuel hB fuel Q (by
              have hlt := peelChunk_leaf_depth_lt hB P 0 hB idx Q hleaf
              change protoDepth P ≤ fuel + 1 at hd
              omega)
      have hdef : groupProtocolFuel hB (fuel + 1) P hd =
          .step (2 * B) le_rfl C.numOut C.numOut_pos C.povm next' := rfl
      have hpeel := peelChunk_expect_out hB σ f P 0 hB
      change probExpect (AdaptiveBatchProtocol.transcriptLaw (groupProtocolFuel hB (fuel + 1) P hd)
            (AdaptiveBatchProtocol.iidSupply σ))
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)) =
        probExpect (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
          (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))
      have hterm : ∀ idx : Fin C.numOut,
          ∑ t : AdaptiveBatchProtocol.Transcript (next' idx),
              ((C.povm.measure (σ ⊗ᴹ^ (2 * B)) idx : ℝ) *
                (AdaptiveBatchProtocol.transcriptLaw (next' idx) (AdaptiveBatchProtocol.iidSupply σ) t : ℝ)) *
              f (AdaptiveBatchProtocol.transcriptOut t) =
            (C.povm.measure (σ ⊗ᴹ^ (2 * B)) idx : ℝ) *
              (match C.leaf idx with
               | Sum.inl out => f out
               | Sum.inr Q => probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
                   (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ))) := by
        intro idx
        cases hleaf : C.leaf idx with
        | inl out =>
            have hnext : next' idx = .halt out := by
              dsimp only [next']
              split
              · rename_i out' h'; rw [hleaf] at h'; cases h'; rfl
              · rename_i Q' h'; rw [hleaf] at h'; cases h'
            rw [hnext]
            change ∑ t : PUnit, ((C.povm.measure (σ ⊗ᴹ^ (2 * B)) idx : ℝ) *
                ((ProbDistribution.constant PUnit.unit t : Prob) : ℝ)) * f out =
              (C.povm.measure (σ ⊗ᴹ^ (2 * B)) idx : ℝ) * f out
            simp [ProbDistribution.constant]
        | inr Q =>
            have hQ_lt : protoDepth Q ≤ fuel := by
              have := peelChunk_leaf_depth_lt hB P 0 hB idx Q hleaf
              change protoDepth P ≤ fuel + 1 at hd
              omega
            have hnext : next' idx = groupProtocolFuel hB fuel Q hQ_lt := by
              dsimp only [next']
              split
              · rename_i out' h'; rw [hleaf] at h'; cases h'
              · rename_i Q' h'; rw [hleaf] at h'; cases h'; rfl
            rw [hnext]
            dsimp only
            have hih := groupProtocolFuel_expect_out hB σ f fuel Q hQ_lt
            rw [← hih]
            unfold probExpect
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
      rw [hdef, ← hpeel]
      change (∑ τ : AdaptiveBatchProtocol.Transcript (.step (2 * B) le_rfl C.numOut C.numOut_pos C.povm next'),
          (AdaptiveBatchProtocol.transcriptLaw (.step (2 * B) le_rfl C.numOut C.numOut_pos C.povm next')
              (AdaptiveBatchProtocol.iidSupply σ) τ : ℝ) *
            f (AdaptiveBatchProtocol.transcriptOut τ)) =
        ∑ idx : Fin C.numOut, (C.povm.measure (σ ⊗ᴹ^ (2 * B)) idx : ℝ) *
          (match C.leaf idx with
           | Sum.inl out => f out
           | Sum.inr Q => probExpect (AdaptiveBatchProtocol.transcriptLaw Q (AdaptiveBatchProtocol.iidSupply σ))
               (fun τ => f (AdaptiveBatchProtocol.transcriptOut τ)))
      rw [AdaptiveBatchProtocol.sum_transcript_step]
      refine Finset.sum_congr rfl fun idx _ => ?_
      exact hterm idx

lemma groupProtocol_event_out {d Out : Type} [Fintype d] [DecidableEq d] {B : ℕ} (hB : 0 < B)
    (P : AdaptiveBatchProtocol d Out B) (σ : MState d) (E : Out → Prop) [DecidablePred E] :
    probEvent (AdaptiveBatchProtocol.transcriptLaw (groupProtocol hB P) (AdaptiveBatchProtocol.iidSupply σ))
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
    probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply σ))
      (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) := by
  rw [probEvent_eq_expect, probEvent_eq_expect]
  exact groupProtocolFuel_expect_out hB σ (fun out => if E out then (1 : ℝ) else 0) (protoDepth P) P le_rfl

/-- Fixed-batch-size version of `adaptive_kl_chain_rule_avg` (for protocols where every `.step`
    uses batch size exactly `k₀`, e.g. `groupProtocol hB P` with `k₀ = 2 * B`). -/
theorem adaptive_kl_chain_rule_avg_fixed {d Out : Type} {Θ : Type*} [Fintype d] [DecidableEq d]
    [Fintype Θ] {B k₀ : ℕ} (hk₀ : k₀ ≤ B)
    (π : ProbDistribution Θ) (Q : AdaptiveBatchProtocol d Out B) (hfixed : AllStepsBatchSize k₀ Q)
    (s₀ : AdaptiveBatchProtocol.BatchSupply d B) (s₁ : Θ → AdaptiveBatchProtocol.BatchSupply d B)
    (rate : ℝ)
    (hac : ∀ (θ : Θ) (m : ℕ) (Λ : POVM (Fin m) (Fin k₀ → d)),
      AbsCont (Λ.measure (s₀ k₀ hk₀)) (Λ.measure (s₁ θ k₀ hk₀)))
    (hstep : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin k₀ → d)),
      probExpect π (fun θ => klDiv (Λ.measure (s₀ k₀ hk₀)) (Λ.measure (s₁ θ k₀ hk₀))) ≤
        rate * (k₀ : ℝ)) :
    (∀ θ : Θ, AbsCont (AdaptiveBatchProtocol.transcriptLaw Q s₀)
        (AdaptiveBatchProtocol.transcriptLaw Q (s₁ θ))) ∧
    probExpect π (fun θ => klDiv (AdaptiveBatchProtocol.transcriptLaw Q s₀)
        (AdaptiveBatchProtocol.transcriptLaw Q (s₁ θ))) ≤
      rate * AdaptiveBatchProtocol.expectedCopiesSupply Q s₀ := by
  induction Q with
  | halt out =>
      refine ⟨fun _ => absCont_refl _, ?_⟩
      rw [AdaptiveBatchProtocol.expectedCopiesSupply_halt, mul_zero]
      have h0 : ∀ θ, klDiv (AdaptiveBatchProtocol.transcriptLaw (.halt out : AdaptiveBatchProtocol d Out B) s₀)
          (AdaptiveBatchProtocol.transcriptLaw (.halt out : AdaptiveBatchProtocol d Out B) (s₁ θ)) = 0 := by
        intro θ; simp [klDiv, AdaptiveBatchProtocol.transcriptLaw, ProbDistribution.constant]
      simp [probExpect, h0]
  | step k hk m hm Λ next ih =>
      rcases hfixed with ⟨rfl, hnext⟩
      have hac_next : ∀ (θ : Θ) (y : Fin m),
          AbsCont (AdaptiveBatchProtocol.transcriptLaw (next y) s₀)
            (AdaptiveBatchProtocol.transcriptLaw (next y) (s₁ θ)) :=
        fun θ y => (ih y (hnext y)).1 θ
      have hac_cur : ∀ θ : Θ,
          AbsCont (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s₀)
            (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (s₁ θ)) := by
        intro θ ⟨y, t⟩ h0
        change (Λ.measure (s₁ θ k hk) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y) (s₁ θ) t : ℝ) = 0 at h0
        change (Λ.measure (s₀ k hk) y : ℝ) *
          (AdaptiveBatchProtocol.transcriptLaw (next y) s₀ t : ℝ) = 0
        rcases mul_eq_zero.mp h0 with hy | ht
        · rw [hac θ m Λ y hy, zero_mul]
        · rw [hac_next θ y t ht, mul_zero]
      refine ⟨hac_cur, ?_⟩
      rw [AdaptiveBatchProtocol.expectedCopiesSupply_step, mul_add]
      have hexp : probExpect π (fun θ =>
          klDiv (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s₀)
                (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (s₁ θ))) =
          probExpect π (fun θ => klDiv (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk))) +
          probExpect (Λ.measure (s₀ k hk)) (fun y =>
            probExpect π (fun θ =>
              klDiv (AdaptiveBatchProtocol.transcriptLaw (next y) s₀)
                    (AdaptiveBatchProtocol.transcriptLaw (next y) (s₁ θ)))) := by
        have hstep_eq : ∀ θ,
            klDiv (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) s₀)
                  (AdaptiveBatchProtocol.transcriptLaw (.step k hk m hm Λ next) (s₁ θ)) =
            klDiv (Λ.measure (s₀ k hk)) (Λ.measure (s₁ θ k hk)) +
            probExpect (Λ.measure (s₀ k hk))
              (fun y => klDiv (AdaptiveBatchProtocol.transcriptLaw (next y) s₀)
                    (AdaptiveBatchProtocol.transcriptLaw (next y) (s₁ θ))) :=
          fun θ => AdaptiveBatchProtocol.klDiv_transcriptLaw_step k hk m hm Λ next s₀ (s₁ θ)
            (hac θ m Λ) (hac_next θ)
        simp_rw [hstep_eq, probExpect_add]
        congr 1
        simp only [probExpect, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun θ _ => by ring
      rw [hexp]
      apply add_le_add (hstep m Λ)
      calc
        probExpect (Λ.measure (s₀ k hk)) (fun y =>
          probExpect π (fun θ =>
            klDiv (AdaptiveBatchProtocol.transcriptLaw (next y) s₀)
                  (AdaptiveBatchProtocol.transcriptLaw (next y) (s₁ θ))))
          ≤ probExpect (Λ.measure (s₀ k hk))
              (fun y => rate * AdaptiveBatchProtocol.expectedCopiesSupply (next y) s₀) :=
            probExpect_mono _ fun y => (ih y (hnext y)).2
        _ = rate * probExpect (Λ.measure (s₀ k hk))
              (fun y => AdaptiveBatchProtocol.expectedCopiesSupply (next y) s₀) :=
            probExpect_smul _ _ _

/-! ### 5.3 Real-Pure Batch Lower Bound, Full Proposition I.4, and Fixed-`ν` Corollary -/

/-- Real-pure-input batch lower bound for any fixed good list `cs` (`app_batch.tex:82, 193–226`):
    under `1 / M ≤ δ ≤ 1 / 3`, the uniform average over random real pure null states
    `realNullKet hl s` (hence some concrete real pure state `ψ`) requires at least
    `(1 / 40000000) * ε⁻² * R^{2/5} * ln(1 / δ)` copies! -/
theorem prop_weyl_real_pure_for_list {M : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hδM : 1 / (M : ℝ) ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ))
    (wp : WeylParamBounds M ε)
    (cs : Fin M → Fin (4 * (2 * Nat.floor (Real.log ((M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) / (360 * ε ^ 2)))) →
      GaloisField 2 (Nat.clog 2 (M ^ 6)))
    (hgood_pos :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (3 * ε) T (cs i)) ≤
        phaseMomentOp wp.l_pos (3 * ε) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (3 * ε) / (1 + (3 * ε) ^ 2))))
    (hgood_neg :
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let T := R ^ (1 / 4 : ℝ)
      let η := R ^ (-(2 / 5 : ℝ))
      (M : ℝ)⁻¹ • (∑ i : Fin M, cappedSquare wp.l_pos (-(3 * ε)) T (cs i)) ≤
        phaseMomentOp wp.l_pos (-(3 * ε)) +
          (η / 8) • (1 + phaseMomentOp wp.l_pos (2 * (-(3 * ε)) / (1 + (-(3 * ε)) ^ 2)))) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
      (∀ (ψ : Ket (GaloisField 2 l)), IsRealKet ψ →
        1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
          (fun τ => ∀ i : Fin M,
            |AdaptiveBatchProtocol.transcriptOut τ i -
              (MState.pure ψ).exp_val (realInvolution wp.l_pos (cs i))| ≤ ε)) →
      (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
        probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) := by
  intro R l B P hsucc
  have : Nonempty (GaloisField 2 l) := ⟨0⟩
  have hM3 : 3 ≤ M := wp.M_ge_three
  have hM_pos : 0 < M := by omega
  have hM_posR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have : Nonempty (Fin M × Bool) := ⟨(⟨0, hM_pos⟩, true)⟩
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le (by norm_num) wp.B_ge_4
  have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hM_posR) hδM
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have hR_gt1 : 1 < R := by linarith only [hR, Real.add_one_le_exp (100 : ℝ)]
  have hlogR_ge : 100 ≤ Real.log R := wp.logR_bounds.1
  have hlogM_ge : 100 ≤ Real.log (M : ℝ) := wp.logM_ge_100
  have hlogδ_ge1 : 1 ≤ Real.log (1 / δ) := by
    have h3 : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ3]
    have hlt : Real.exp 1 < 1 / δ := lt_of_lt_of_le exp_one_lt_three h3
    have hlog := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at hlog; exact hlog.le
  have hlogδ_le_logM : Real.log (1 / δ) ≤ Real.log (M : ℝ) := by
    have hle : 1 / δ ≤ (M : ℝ) := by
      rw [div_le_iff₀ hδ0]
      have := (div_le_iff₀ hM_posR).mp hδM
      linarith only [this]
    exact Real.log_le_log (one_div_pos.mpr hδ0) hle
  set T : ℝ := R ^ (1 / 4 : ℝ)
  set η : ℝ := R ^ (-(2 / 5 : ℝ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hR_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hR_pos _
  set N₀ : ℝ := (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)
  have hN₀_pos : 0 < N₀ := by positivity
  by_contra hN_lt
  push Not at hN_lt
  -- Step 1: Bound `N₀ ≤ M / 40000000` using `ln(1/δ) ≤ ln M` and `ε⁻² ln M = M / R`.
  have hN₀_le_M : N₀ ≤ (M : ℝ) / 40000000 := by
    have hMR : ε⁻¹ ^ 2 * Real.log (M : ℝ) = (M : ℝ) / R := by
      dsimp only [R]; field_simp [hε0.ne', (show Real.log (M : ℝ) ≠ 0 by linarith only [hlogM_ge])]
    have hR_pow : R ^ (2 / 5 : ℝ) / R ≤ 1 := by
      rw [div_le_one hR_pos]
      calc R ^ (2 / 5 : ℝ) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR_gt1.le (by norm_num)
        _ = R := Real.rpow_one R
    have h1 : N₀ ≤ (1 / 40000000 : ℝ) * (ε⁻¹ ^ 2 * Real.log (M : ℝ)) * R ^ (2 / 5 : ℝ) := by
      dsimp only [N₀]
      have hmul := mul_le_mul_of_nonneg_left hlogδ_le_logM
        (by positivity : (0 : ℝ) ≤ (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ))
      linarith only [hmul]
    rw [hMR] at h1
    have h2 : (1 / 40000000 : ℝ) * ((M : ℝ) / R) * R ^ (2 / 5 : ℝ) =
        ((M : ℝ) / 40000000) * (R ^ (2 / 5 : ℝ) / R) := by ring
    rw [h2] at h1
    nlinarith only [h1, hR_pow, hM_posR]
  -- Step 2: Truncate at `cap = ⌈24 N₀⌉` and group into exact `2 * B`-copy blocks `Q`.
  set cap : ℕ := Nat.ceil (24 * N₀)
  have hcap_ge : 24 * N₀ ≤ (cap : ℝ) := Nat.le_ceil _
  have hcap_pos : 0 < cap := by
    have : (0 : ℝ) < (cap : ℝ) := by linarith only [hN₀_pos, hcap_ge]
    exact_mod_cast this
  have hcap_le : (cap : ℝ) ≤ 24 * N₀ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  let P_tr : AdaptiveBatchProtocol (GaloisField 2 l) (Option (Fin M → ℝ)) B := truncateProtocol P cap
  let Q : AdaptiveBatchProtocol (GaloisField 2 l) (Option (Fin M → ℝ)) (2 * B) := groupProtocol hB_pos P_tr
  set m_max : ℕ := 2 * cap + 2 * B
  have hQ_copies : ∀ τ : AdaptiveBatchProtocol.Transcript Q,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ m_max :=
    groupProtocol_copies_le hB_pos P_tr (truncateProtocol_copies_le P cap)
  have hQ_fixed : AllStepsBatchSize (2 * B) Q := groupProtocol_allSteps hB_pos P_tr
  -- Bound `m_max ≤ M / 100` (using `M ≥ e^{100} > 10000`, `2 B = k ≤ M / 180`, `2 cap ≤ 48 N₀ + 2`):
  have hM_ge_10000 : (10000 : ℝ) ≤ (M : ℝ) := by
    have h1 : Real.exp 100 ≤ (M : ℝ) := by
      have hlog := Real.exp_le_exp.mpr hlogM_ge
      rwa [Real.exp_log hM_posR] at hlog
    have h2 : (10000 : ℝ) < Real.exp 10 := by
      have h27 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ two_point_seven_lt_exp_one (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h27
      have : (10000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
      linarith only [h27, this]
    have h3 : Real.exp 10 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    linarith only [h1, h2, h3]
  have hm_max_le : (m_max : ℝ) ≤ (M : ℝ) / 100 := by
    have hk_le : ((2 * B : ℕ) : ℝ) ≤ (M : ℝ) / 180 := wp.k_le_M
    have hcast : (m_max : ℝ) = 2 * (cap : ℝ) + ((2 * B : ℕ) : ℝ) := by
      dsimp only [m_max]; push_cast; ring
    rw [hcast]
    linarith only [hcap_le, hN₀_le_M, hk_le, hM_ge_10000]
  -- Step 3: Transfer error `(1/2) m_max^2 h + (exp(m_max^2 h / 2) - 1) ≤ min(1/1000, δ/1000)`.
  have htransfer_err : ∀ h : ℝ, 0 ≤ h → h ≤ 2 / ((2 ^ l : ℕ) : ℝ) →
      (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤ 1 / 1000 ∧
      (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤ δ / 1000 := by
    intro h hh0 hh_le
    have hd_ge : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast wp.d_ge_M6
    have hm2_le : (m_max : ℝ) ^ 2 ≤ ((M : ℝ) / 100) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m_max) hm_max_le 2
    have hprod : (m_max : ℝ) ^ 2 * h ≤ 1 / (5000 * (M : ℝ) ^ 4) := by
      calc
        (m_max : ℝ) ^ 2 * h ≤ ((M : ℝ) / 100) ^ 2 * (2 / ((2 ^ l : ℕ) : ℝ)) :=
          mul_le_mul hm2_le hh_le hh0 (by positivity)
        _ ≤ ((M : ℝ) / 100) ^ 2 * (2 / (M : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd_ge) (by positivity)
        _ = 1 / (5000 * (M : ℝ) ^ 4) := by field_simp [hM_posR.ne']; ring
    have hM4_ge : (1 : ℝ) ≤ (M : ℝ) ^ 4 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_10000]
      exact one_le_pow₀ this
    have hM3_ge : (1 : ℝ) ≤ (M : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_10000]
      exact one_le_pow₀ this
    have hu1 : (m_max : ℝ) ^ 2 * h / 2 ≤ 1 := by
      have : 1 / (5000 * (M : ℝ) ^ 4) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hM4_ge]
      linarith only [hprod, this]
    have hexp := exp_sub_one_le_two_mul (u := (m_max : ℝ) ^ 2 * h / 2) (by positivity) hu1
    have htot : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + (Real.exp ((m_max : ℝ) ^ 2 * h / 2) - 1) ≤
        3 / (10000 * (M : ℝ) ^ 4) := by
      have h1 : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * h + 2 * ((m_max : ℝ) ^ 2 * h / 2) =
          (3 / 2 : ℝ) * ((m_max : ℝ) ^ 2 * h) := by ring
      have h2 : (3 / 2 : ℝ) * (1 / (5000 * (M : ℝ) ^ 4)) = 3 / (10000 * (M : ℝ) ^ 4) := by ring
      linarith only [hprod, hexp, h1, h2]
    have hle_M : 3 / (10000 * (M : ℝ) ^ 4) ≤ (1 / (M : ℝ)) / 1000 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (3000 : ℝ) * (M : ℝ) ≤ 10000 * (M : ℝ) ^ 4 := by
        have hM_le_M4 : (M : ℝ) ≤ (M : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hM3_ge hM_posR.le
          linarith only [this, show (M : ℝ) * (M : ℝ) ^ 3 = (M : ℝ) ^ 4 by ring]
        linarith only [hM_le_M4, hM_posR]
      linarith only [this]
    have hle_1000 : 3 / (10000 * (M : ℝ) ^ 4) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hM4_ge]
    exact ⟨htot.trans hle_1000, htot.trans (hle_M.trans (div_le_div_of_nonneg_right hδM (by norm_num)))⟩
  -- Step 4: Set up symmetric states, joint event `E`, and upper-bound KL via `sym_batch_kl_le`.
  have ha_pos_lt : |3 * ε| < 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  have ha_neg_lt : |-(3 * ε)| < 1 := by rwa [abs_neg]
  let ρ₀ := MState.uniform (d := GaloisField 2 l)
  let signVal : Bool → ℝ := fun b => if b then 3 * ε else -(3 * ε)
  have hsign_lt : ∀ b : Bool, |signVal b| < 1 := fun b => by cases b <;> simpa [signVal] using ha_pos_lt
  have hsign_ne0 : ∀ b : Bool, signVal b ≠ 0 := fun b => by cases b <;> simp [signVal] <;> linarith only [hε0]
  let alt : Fin M × Bool → MState (GaloisField 2 l) := fun ib =>
    involutionAltState wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le
  let μ : ProbDistribution (Fin M × Bool) := ProbDistribution.uniform
  have hsym_step : ∀ (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      probExpect μ (fun ib =>
        klDiv (Λ.measure (symState (2 * B) ρ₀)) (Λ.measure (symState (2 * B) (alt ib)))) ≤
      (16 * η * Real.log R / (B : ℝ)) * ((2 * B : ℕ) : ℝ) := by
    intro m Λ
    have hB_posR : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
    have hrhs_eq : (16 * η * Real.log R / (B : ℝ)) * ((2 * B : ℕ) : ℝ) = 32 * η * Real.log R := by
      push_cast; field_simp [hB_posR.ne']; ring
    rw [hrhs_eq, probExpect_uniform_fin_bool hM_pos]
    have hpos := sym_batch_kl_le wp.l_pos hM_pos hR ha_pos_lt hT_pos cs hgood_pos
      wp.contraction_le wp.k2_div_d_le.1 wp.gentle_restore_le wp.pow4_tail_le wp.inv_moment_le Λ
    have hneg_pow4 : (T ^ 3)⁻¹ * (1 + 6 * (-(3 * ε)) ^ 2 + (-(3 * ε)) ^ 4) ^ (2 * B) ≤ η := by
      have hsq : (-(3 * ε)) ^ 2 = (3 * ε) ^ 2 := neg_sq _
      have h4 : (-(3 * ε)) ^ 4 = (3 * ε) ^ 4 := by ring
      rw [hsq, h4]; exact wp.pow4_tail_le
    have hneg_inv : ((1 - (-(3 * ε)) ^ 2) ^ (2 * B))⁻¹ ≤ R := by
      rw [neg_sq]; exact wp.inv_moment_le
    have hneg := sym_batch_kl_le wp.l_pos hM_pos hR ha_neg_lt hT_pos cs hgood_neg
      wp.contraction_le wp.k2_div_d_le.1 wp.gentle_restore_le hneg_pow4 hneg_inv Λ
    dsimp only [ρ₀, alt, signVal, η]
    simp only [↓reduceIte, Bool.false_eq_true]
    linarith only [hpos, hneg]
  have hac_sym : ∀ (ib : Fin M × Bool) (m : ℕ) (Λ : POVM (Fin m) (Fin (2 * B) → GaloisField 2 l)),
      AbsCont (Λ.measure (symState (2 * B) ρ₀)) (Λ.measure (symState (2 * B) (alt ib))) :=
    fun ib m Λ => involutionAltState_absCont_sym wp.l_pos (cs ib.1) (hsign_lt ib.2) Λ
  obtain ⟨hac_Q, hkl_Q_upper⟩ := adaptive_kl_chain_rule_avg_fixed (k₀ := 2 * B) le_rfl μ Q hQ_fixed
    (symSupply ρ₀) (fun ib => symSupply (alt ib)) (16 * η * Real.log R / (B : ℝ)) hac_sym hsym_step
  have hexp_Q_le : AdaptiveBatchProtocol.expectedCopiesSupply Q (symSupply ρ₀) ≤ (m_max : ℝ) := by
    calc
      AdaptiveBatchProtocol.expectedCopiesSupply Q (symSupply ρ₀)
        ≤ probExpect (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)) (fun _ => (m_max : ℝ)) :=
          probExpect_mono _ fun τ => by exact_mod_cast hQ_copies τ
      _ = (m_max : ℝ) := probExpect_const _ _
  -- Step 5: Bound `p_sym` (null) and `q_sym` (alt) via `realBasis_sym_transfer` + `groupProtocol_event_out`.
  let E_out : (Fin M × Bool) → Option (Fin M → ℝ) → Prop := fun ib o =>
    ∃ est : Fin M → ℝ, o = some est ∧ ε < |est ib.1 - signVal ib.2|
  let E_tr : (Fin M × Bool) → AdaptiveBatchProtocol.Transcript Q → Prop := fun ib τ =>
    E_out ib (AdaptiveBatchProtocol.transcriptOut τ)
  have hjoint := avg_klDiv_ge_binaryKL_and_pinsker μ
    (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀))
    (fun ib => AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib)))
    hac_Q E_tr
  set p_sym : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)) (E_tr ib))
  set q_sym : ℝ := probExpect μ (fun ib =>
    probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib))) (E_tr ib))
  -- (5a) Lower bound on `p_sym ≥ 1 - δ - 1 / 24 - 1 / 500`:
  have hp_sym_ge : 1 - δ - 1 / 24 - 1 / 500 ≤ p_sym := by
    obtain ⟨W₀, hW₀_comm, hW₀_ket⟩ := exists_realNull_intertwiner wp.l_pos
    have hper_ib : ∀ ib : Fin M × Bool,
        1 - δ - 1 / 24 - 1 / 500 ≤
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀)) (E_tr ib) := by
      intro ib
      have htr := realBasis_sym_transfer ρ₀ W₀ (Equiv.refl _) hW₀_comm (realNullKet wp.l_pos)
        (fun s => by simpa using hW₀_ket s) Q hQ_copies (E_tr ib)
      have herr0 : (1 / 2 : ℝ) * (m_max : ℝ) ^ 2 * ‖ρ₀.m‖ +
          (Real.exp ((m_max : ℝ) ^ 2 * ‖ρ₀.m‖ / 2) - 1) ≤ 1 / 1000 :=
        (htransfer_err ‖ρ₀.m‖ (norm_nonneg _)
          ((uniform_opNorm_galois_le wp.l_pos).trans (by
            rw [div_eq_mul_inv]; linarith only [show (0 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ)⁻¹ by positivity]))).1
      have hdiff_null := (abs_le.mp (htr.trans herr0)).2
      -- Relate each `Q (realNullKet s)` back to `P_tr` and then `P`:
      have hgrp_eq : ∀ s : GaloisField 2 l → Bool,
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))) (E_tr ib) =
          probEvent (AdaptiveBatchProtocol.transcriptLaw P
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s))))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) := fun s => by
        rw [groupProtocol_event_out hB_pos P_tr _ (E_out ib)]
        exact truncateProtocol_some_event_eq (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))
          (fun est => ε < |est ib.1 - signVal ib.2|) P cap
      -- Pointwise lower bound in `s`: whenever `|⟨O_{ib.1}⟩_{ψ_s}| ≤ ε/2`, failure is `≤ δ + copies/cap`.
      have hper_s : ∀ s : GaloisField 2 l → Bool,
          1 - (if ε / 2 < |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))|
                then (1 : ℝ) else 0) -
              δ - AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ) ≤
            probEvent (AdaptiveBatchProtocol.transcriptLaw Q
              (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))) (E_tr ib) := by
        intro s
        rw [hgrp_eq s]
        by_cases hbad : ε / 2 < |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))|
        · rw [ite_eq_left hbad]
          have hnn1 : 0 ≤ AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ) :=
            div_nonneg (probExpect_nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg cap)
          have hnn2 := probEvent_nonneg (AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s))))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|)
          linarith only [hδ0, hnn1, hnn2]
        · rw [ite_eq_right hbad, sub_zero]
          have hgood_s : |(MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs ib.1))| ≤ ε / 2 :=
            not_lt.mp hbad
          let pS := AdaptiveBatchProtocol.transcriptLaw P
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realNullKet wp.l_pos s)))
          have hcompl : 1 - probEvent pS (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
                ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) ≤
              probEvent pS (fun τ => ¬ AdaptiveBatchProtocol.transcriptCopies τ ≤ cap) +
              probEvent pS (fun τ => ¬ (∀ j : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ j -
                  (MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε)) := by
            rw [← probEvent_compl]
            refine (probEvent_mono pS fun τ hnot => ?_).trans (probEvent_union_le pS _ _)
            by_cases hcp : AdaptiveBatchProtocol.transcriptCopies τ ≤ cap
            · right; intro hall
              apply hnot; refine ⟨hcp, ?_⟩
              have hi := abs_le.mp (hall ib.1)
              have h0 := abs_le.mp hgood_s
              cases hsign : ib.2
              · dsimp only [signVal]; rw [ite_eq_right Bool.false_ne_true, lt_abs]
                left; linarith only [hi.1, h0.1, hε0]
              · dsimp only [signVal]; rw [ite_eq_left rfl, lt_abs]
                right; linarith only [hi.2, h0.2, hε0]
            · left; exact hcp
          have hmark := protocol_copies_markov P (MState.pure (realNullKet wp.l_pos s)) hcap_pos
          have hs_ok := hsucc (realNullKet wp.l_pos s) (realNullKet_isReal wp.l_pos s)
          have hs_fail : probEvent pS (fun τ => ¬ (∀ j : Fin M,
              |AdaptiveBatchProtocol.transcriptOut τ j -
                (MState.pure (realNullKet wp.l_pos s)).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε)) ≤ δ := by
            rw [probEvent_compl]; linarith only [hs_ok]
          linarith only [hcompl, hmark, hs_fail]
      have havg_s := probExpect_mono (ProbDistribution.uniform (α := GaloisField 2 l → Bool)) hper_s
      rw [probExpect_sub, probExpect_sub, probExpect_sub, probExpect_const, probExpect_const,
        ← probEvent_eq_expect] at havg_s
      have hdiv_exp : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) / (cap : ℝ)) =
          probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
            (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) / (cap : ℝ) := by
        simp_rw [div_eq_inv_mul, probExpect_smul]
      rw [hdiv_exp] at havg_s
      have hmark_avg : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) / (cap : ℝ) ≤
          1 / 24 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hcap_pos)]
        linarith only [hN_lt, hcap_ge]
      have hcheb_ib := realNullKet_exp_val_tail wp.l_pos (cs ib.1) (show 0 < ε / 2 by linarith only [hε0])
      have hcheb_le : 2 / (((2 ^ l : ℕ) : ℝ) * (ε / 2) ^ 2) ≤ 1 / 1000 := by
        have hd_ge : (M : ℝ) ^ 6 ≤ ((2 ^ l : ℕ) : ℝ) := by exact_mod_cast wp.d_ge_M6
        have hMε2 : 100 ≤ (M : ℝ) * ε ^ 2 := by
          have h1 : (100 : ℝ) ≤ R := by linarith only [hR, Real.add_one_le_exp (100 : ℝ)]
          have h2 : R * Real.log (M : ℝ) = (M : ℝ) * ε ^ 2 := by
            dsimp only [R]; field_simp [(show Real.log (M : ℝ) ≠ 0 by linarith only [hlogM_ge])]
          nlinarith only [h1, h2, hlogM_ge]
        have hden : (8000 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) * (ε / 2) ^ 2 := by
          have hM5 : (1000 : ℝ) ≤ (M : ℝ) ^ 5 := by
            have h1 : (10 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge_10000]
            have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) h1 5
            linarith only [this, show (10 : ℝ) ^ 5 = 100000 by norm_num]
          have hprod : (M : ℝ) ^ 5 * ((M : ℝ) * ε ^ 2) = (M : ℝ) ^ 6 * ε ^ 2 := by ring
          have h1 : (100000 : ℝ) ≤ (M : ℝ) ^ 6 * ε ^ 2 := by nlinarith only [hM5, hMε2, hprod]
          have h2 : (M : ℝ) ^ 6 * ε ^ 2 ≤ ((2 ^ l : ℕ) : ℝ) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right hd_ge (sq_nonneg ε)
          nlinarith only [h1, h2]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hden]
      linarith only [hdiff_null, havg_s, hmark_avg, hcheb_ib, hcheb_le]
    calc
      1 - δ - 1 / 24 - 1 / 500 = probExpect μ (fun _ => 1 - δ - 1 / 24 - 1 / 500) :=
        (probExpect_const μ _).symm
      _ ≤ p_sym := probExpect_mono μ hper_ib
  -- (5b) Upper bound on `q_sym ≤ (1001 / 1000) * δ`:
  have hq_sym_le : q_sym ≤ (1001 / 1000 : ℝ) * δ := by
    have hper_ib : ∀ ib : Fin M × Bool,
        probEvent (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib))) (E_tr ib) ≤
          (1001 / 1000 : ℝ) * δ := by
      intro ib
      obtain ⟨Wi, σi, hWi_comm, hWi_ket⟩ := exists_realAlt_intertwiner wp.l_pos (cs ib.1)
        (hsign_lt ib.2).le (hsign_ne0 ib.2)
      have htr := realBasis_sym_transfer (alt ib) Wi σi hWi_comm
        (realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le) hWi_ket Q hQ_copies (E_tr ib)
      have hnorm_alt : ‖(alt ib).m‖ ≤ 2 / ((2 ^ l : ℕ) : ℝ) :=
        (involutionAltState_opNorm_le wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le).trans
          (div_le_div_of_nonneg_right (by linarith only [hsign_lt ib.2]) (by positivity))
      have herr_alt := (htransfer_err ‖(alt ib).m‖ (norm_nonneg _) hnorm_alt).2
      have hdiff_alt := (abs_le.mp (htr.trans herr_alt)).1
      have hper_s : ∀ s : GaloisField 2 l → Bool,
          probEvent (AdaptiveBatchProtocol.transcriptLaw Q
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s))))
            (E_tr ib) ≤ δ := by
        intro s
        rw [groupProtocol_event_out hB_pos P_tr _ (E_out ib),
          truncateProtocol_some_event_eq _ (fun est => ε < |est ib.1 - signVal ib.2|) P cap]
        let ψs := realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s
        have hs_ok := hsucc ψs (realAltKet_isReal wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s)
        have hcompl : probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψs)))
            (fun τ => AdaptiveBatchProtocol.transcriptCopies τ ≤ cap ∧
              ε < |AdaptiveBatchProtocol.transcriptOut τ ib.1 - signVal ib.2|) ≤
            1 - probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψs)))
              (fun τ => ∀ j : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ j - (MState.pure ψs).exp_val (realInvolution wp.l_pos (cs j))| ≤ ε) := by
          rw [← probEvent_compl]
          refine probEvent_mono _ fun τ ⟨_, hE⟩ hall => ?_
          have hi := hall ib.1
          rw [realAltKet_exp_val wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s] at hi
          exact not_le.mpr hE hi
        linarith only [hs_ok, hcompl]
      have havg_s : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => probEvent (AdaptiveBatchProtocol.transcriptLaw Q
            (AdaptiveBatchProtocol.iidSupply (MState.pure (realAltKet wp.l_pos (cs ib.1) (signVal ib.2) (hsign_lt ib.2).le s))))
            (E_tr ib)) ≤ δ :=
        (probExpect_mono _ hper_s).trans (probExpect_const _ δ).le
      linarith only [hdiff_alt, havg_s]
    calc
      q_sym ≤ probExpect μ (fun _ => (1001 / 1000 : ℝ) * δ) := probExpect_mono μ hper_ib
      _ = (1001 / 1000 : ℝ) * δ := probExpect_const μ _
  -- Step 6: Lower bound KL ≥ (1 / 40) ln(1 / δ) and contradict upper bound < (1 / 40) ln(1 / δ).
  have hp_le1 : p_sym ≤ 1 :=
    (probExpect_mono μ fun _ => probEvent_le_one _ _).trans (probExpect_const μ 1).le
  have hp_pos : 0 < p_sym := by linarith only [hp_sym_ge, hδ3]
  have hq_pos : 0 < q_sym := hjoint.1 hp_pos
  have hkl_lower : (1 / 40 : ℝ) * Real.log (1 / δ) ≤
      probExpect μ (fun ib =>
        klDiv (AdaptiveBatchProtocol.transcriptLaw Q (symSupply ρ₀))
              (AdaptiveBatchProtocol.transcriptLaw Q (symSupply (alt ib)))) := by
    by_cases hδ32 : δ ≤ 1 / 32
    · have hbin := binaryKL_ge_mul_log_inv hp_pos.le hp_le1 hq_pos (by linarith only [hq_sym_le, hδ3])
      have hp9 : (9 / 10 : ℝ) ≤ p_sym := by linarith only [hp_sym_ge, hδ32]
      have hlog_q : Real.log (1 / δ) - 1 / 1000 ≤ Real.log (1 / q_sym) := by
        have h1 : Real.log (1 / ((1001 / 1000 : ℝ) * δ)) ≤ Real.log (1 / q_sym) :=
          Real.log_le_log (one_div_pos.mpr (by positivity)) (one_div_le_one_div_of_le hq_pos hq_sym_le)
        have h2 : Real.log (1 / ((1001 / 1000 : ℝ) * δ)) =
            Real.log (1 / δ) - Real.log (1001 / 1000 : ℝ) := by
          rw [show 1 / ((1001 / 1000 : ℝ) * δ) = (1 / δ) / (1001 / 1000 : ℝ) by ring,
            Real.log_div (one_div_pos.mpr hδ0).ne' (by norm_num)]
        have h3 : Real.log (1001 / 1000 : ℝ) ≤ 1 / 1000 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1001 / 1000 by norm_num)
          linarith only [this]
        linarith only [h1, h2, h3]
      have hlog32 : 5 * Real.log 2 ≤ Real.log (1 / δ) := by
        have h32 : (32 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ32]
        have hlog := Real.log_le_log (by norm_num) h32
        have h25 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h25]
      have hmul : (9 / 10 : ℝ) * (Real.log (1 / δ) - 1 / 1000) ≤ p_sym * Real.log (1 / q_sym) :=
        mul_le_mul hp9 hlog_q (by linarith only [hlogδ_ge1]) hp_pos.le
      dsimp only at hjoint
      linarith only [hjoint.2.1, hbin, hmul, hlog32, hlogδ_ge1]
    · push Not at hδ32
      have hdiff : (1 / 4 : ℝ) ≤ p_sym - q_sym := by linarith only [hp_sym_ge, hq_sym_le, hδ3]
      have hsq : (1 / 8 : ℝ) ≤ 2 * (p_sym - q_sym) ^ 2 := by nlinarith only [hdiff]
      have hlog_lt : Real.log (1 / δ) < 5 := by
        have h32 : 1 / δ < 32 := by rw [div_lt_iff₀ hδ0]; linarith only [hδ32]
        have hlog := Real.log_lt_log (one_div_pos.mpr hδ0) h32
        have h25 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith only [hlog, h25, log_two_lt_one]
      dsimp only at hjoint
      linarith only [hjoint.2.2, hsq, hlog_lt]
  -- Upper bound on KL: `(16 * η * log R / B) * (2 cap + 2 B) < (1 / 40) * log (1 / δ)`:
  have hB_posR : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos
  have hrate_le : 16 * η * Real.log R / (B : ℝ) ≤ 7680 * ε ^ 2 * η := by
    have hB_lo := wp.B_bounds.1
    have hdiv_pos : 0 < Real.log R / (480 * ε ^ 2) := by positivity
    calc
      16 * η * Real.log R / (B : ℝ)
        ≤ 16 * η * Real.log R / (Real.log R / (480 * ε ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hdiv_pos hB_lo
      _ = 7680 * ε ^ 2 * η := by field_simp [(show Real.log R ≠ 0 by linarith only [hlogR_ge]), hε0.ne']; ring
  have hterm1 : (16 * η * Real.log R / (B : ℝ)) * (48 * N₀) ≤ (1 / 100 : ℝ) * Real.log (1 / δ) := by
    have h1 : (7680 * ε ^ 2 * η) * (48 * N₀) = (368640 / 40000000 : ℝ) * Real.log (1 / δ) := by
      dsimp only [N₀, η]
      have hηR : R ^ (-(2 / 5 : ℝ)) * R ^ (2 / 5 : ℝ) = 1 := by
        rw [Real.rpow_def_of_pos hR_pos, Real.rpow_def_of_pos hR_pos, ← Real.exp_add]
        have : Real.log R * -(2 / 5 : ℝ) + Real.log R * (2 / 5 : ℝ) = 0 := by ring
        rw [this, Real.exp_zero]
      have hεc : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hε0.ne', one_pow]
      calc
        7680 * ε ^ 2 * R ^ (-(2 / 5 : ℝ)) * (48 * ((1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)))
          = (368640 / 40000000 : ℝ) * (ε ^ 2 * ε⁻¹ ^ 2) * (R ^ (-(2 / 5 : ℝ)) * R ^ (2 / 5 : ℝ)) * Real.log (1 / δ) := by ring
        _ = (368640 / 40000000 : ℝ) * Real.log (1 / δ) := by rw [hεc, hηR]; ring
    have hmul := mul_le_mul_of_nonneg_right hrate_le (by positivity : (0 : ℝ) ≤ 48 * N₀)
    linarith only [hmul, h1, hlogδ_ge1]
  have hterm2 : (16 * η * Real.log R / (B : ℝ)) * (2 + 2 * (B : ℝ)) ≤ (1 / 100 : ℝ) * Real.log (1 / δ) := by
    have hB4 : (4 : ℝ) ≤ (B : ℝ) := by exact_mod_cast wp.B_ge_4
    have hfrac : (2 + 2 * (B : ℝ)) / (B : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hB_posR]; linarith only [hB4]
    have hηlog : η * Real.log R ≤ 1 / 10000 := by
      have h171 := mul_171_lt_exp_of_ge_10 (u := (2 / 5 : ℝ) * Real.log R) (by linarith only [hlogR_ge])
      have h25 : (10000 : ℝ) * Real.log R ≤ Real.exp ((2 / 5 : ℝ) * Real.log R) := by
        have he40 : (10000 : ℝ) * 100 ≤ Real.exp 40 := by
          have h10 : (20000 : ℝ) < Real.exp 10 := by
            have h27 : (27 / 10 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
              pow_lt_pow_left₀ two_point_seven_lt_exp_one (by norm_num) (by norm_num)
            rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h27
            have : (20000 : ℝ) < (27 / 10 : ℝ) ^ 10 := by norm_num
            linarith only [h27, this]
          have h4 : (20000 : ℝ) ^ 4 < (Real.exp 10) ^ 4 := pow_lt_pow_left₀ h10 (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h4
          have hnum : (10000 : ℝ) * 100 < (20000 : ℝ) ^ 4 := by norm_num
          have h40 : ((4 : ℕ) : ℝ) * 10 = 40 := by norm_num
          rw [h40] at h4
          linarith only [h4, hnum]
        have htail : Real.log R / 100 ≤ Real.exp ((2 / 5 : ℝ) * Real.log R - 40) := by
          have := Real.add_one_le_exp ((2 / 5 : ℝ) * Real.log R - 40)
          linarith only [this, hlogR_ge]
        have hmul := mul_le_mul he40 htail (by positivity) (Real.exp_pos 40).le
        rw [← Real.exp_add, show (40 : ℝ) + ((2 / 5 : ℝ) * Real.log R - 40) = (2 / 5 : ℝ) * Real.log R by ring] at hmul
        linarith only [hmul]
      have hη_eq : η = (Real.exp ((2 / 5 : ℝ) * Real.log R))⁻¹ := by
        dsimp only [η]; rw [Real.rpow_def_of_pos hR_pos, ← Real.exp_neg]; congr 1; ring
      rw [hη_eq, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith only [h25, h171]
    have hrew : (16 * η * Real.log R / (B : ℝ)) * (2 + 2 * (B : ℝ)) =
        (16 * (η * Real.log R)) * ((2 + 2 * (B : ℝ)) / (B : ℝ)) := by ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : (0 : ℝ) ≤ 16 * (η * Real.log R))
    linarith only [hmul, hηlog, hlogδ_ge1]
  have hm_split : (m_max : ℝ) ≤ 48 * N₀ + (2 + 2 * (B : ℝ)) := by
    have hcast : (m_max : ℝ) = 2 * (cap : ℝ) + 2 * (B : ℝ) := by dsimp only [m_max]; push_cast; ring
    linarith only [hcast, hcap_le]
  have hkl_tot : (16 * η * Real.log R / (B : ℝ)) *
      AdaptiveBatchProtocol.expectedCopiesSupply Q (symSupply ρ₀) ≤
      (1 / 50 : ℝ) * Real.log (1 / δ) := by
    have h1 := mul_le_mul_of_nonneg_left (hexp_Q_le.trans hm_split)
      (by positivity : (0 : ℝ) ≤ 16 * η * Real.log R / (B : ℝ))
    linarith only [h1, hterm1, hterm2]
  linarith only [hkl_lower, hkl_Q_upper, hkl_tot, hlogδ_ge1]

/-- **Proposition I.4 (`prop:weyl`, `app_batch.tex:70–82`, combined mixed & real-pure theorem):**
    For `0 < ε ≤ 1/4` and `R = M ε² / ln M ≥ exp 100`, there exists ONE deterministic list of
    `M` real symmetric traceless involutions `O_1, ..., O_M` on `l ≤ 10 ln M` qubits (`2^l ≥ M^6`),
    each implemented by an explicit elementary `RealGate` circuit of `≤ 40 ε⁻² (ln M)^3` gates with
    exact clean-ancilla action, such that for batches of size `≤ B = ⌊ln R / (360 ε²)⌋`:
    1. *(Mixed inputs, `0 < δ < 1/2`)* every `ε`-accurate, `(1 - δ)`-confident adaptive batch-`B`
       protocol uses at least `(1 / 300000) ε⁻² R^{2/5} ln(1 / δ)` expected copies on `I / d`;
    2. *(Real pure inputs, `1 / M ≤ δ ≤ 1 / 3`)* every adaptive batch-`B` protocol succeeding on
       unknown real pure states uses at least `(1 / 40000000) ε⁻² R^{2/5} ln(1 / δ)` expected
       copies on average over random real pure null states (hence on some concrete real pure state
       `ψ` with `IsRealKet ψ`). -/
theorem prop_weyl {M : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hR : Real.exp 100 ≤ (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)) :
    let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
    let l := Nat.clog 2 (M ^ 6)
    let B := Nat.floor (Real.log R / (360 * ε ^ 2))
    let k := 2 * B
    letI : Nonempty (GaloisField 2 l) := ⟨0⟩
    ∃ (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l),
      (l : ℝ) ≤ 10 * Real.log (M : ℝ) ∧ M ^ 6 ≤ 2 ^ l ∧
      (∀ i : Fin M,
        (realInvolution hl (cs i)).mat = (realInvolution hl (cs i)).matᵀ ∧
        (realInvolution hl (cs i)).mat * (realInvolution hl (cs i)).mat = 1 ∧
        (realInvolution hl (cs i)).trace = 0 ∧
        (∀ x y, ((realInvolution hl (cs i)).mat x y).im = 0) ∧
        ((realInvolutionCircuit hl (cs i)).length : ℝ) ≤ 40 * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ 3 ∧
        (∀ x s', evalRealCircuit (realInvolutionCircuit hl (cs i)) s' (embedClean hl x) =
          if (∀ q : Fin (hornerQubits l k), l ≤ q.val → s' q = false) then
            (realInvolution hl (cs i)).mat ((galoisToBits hl).symm (fun r => s' (hqData l k r))) x
          else 0)) ∧
      (∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
        ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
          (∀ (ρ : MState (GaloisField 2 l)),
            1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ i : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (realInvolution hl (cs i))| ≤ ε)) →
          (1 / 300000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
            AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := GaloisField 2 l))) ∧
      (∀ (δ : ℝ), 1 / (M : ℝ) ≤ δ → δ ≤ 1 / 3 →
        ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
          (∀ (ψ : Ket (GaloisField 2 l)), IsRealKet ψ →
            1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply (MState.pure ψ)))
              (fun τ => ∀ i : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ i -
                  (MState.pure ψ).exp_val (realInvolution hl (cs i))| ≤ ε)) →
          (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
            probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
              (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet hl s))) ∧
          ∃ ψ : Ket (GaloisField 2 l), IsRealKet ψ ∧
            (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) ≤
              AdaptiveBatchProtocol.expectedCopies P (MState.pure ψ)) := by
  intro R l B k
  have wp := weylParams_bounds hε0 hε1 hR
  have hM_pos : 0 < M := by have := wp.M_ge_three; omega
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR
  have ha_le : |3 * ε| ≤ 1 := by rw [abs_of_pos (by linarith only [hε0])]; linarith only [hε1]
  obtain ⟨cs, hgood⟩ := exists_good_involution_list wp.l_pos hM_pos ha_le
    (Real.rpow_pos_of_pos hR_pos (1 / 4 : ℝ)) (Real.rpow_pos_of_pos hR_pos (-(2 / 5 : ℝ)))
    wp.bernstein_lt_one
  have hgood_pos := hgood true
  dsimp only at hgood_pos
  simp only [↓reduceIte] at hgood_pos
  have hgood_neg := hgood false
  dsimp only at hgood_neg
  simp only [Bool.false_eq_true, ↓reduceIte] at hgood_neg
  refine ⟨wp.l_pos, cs, wp.l_le_10logM, wp.d_ge_M6, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(realInvolution_transpose wp.l_pos (cs i)).symm, realInvolution_sq_one wp.l_pos (cs i),
      realInvolution_trace_zero wp.l_pos (cs i), realInvolution_real wp.l_pos (cs i), ?_,
      fun x s' => realInvolutionCircuit_correct wp.l_pos (cs i) x s'⟩
    have hlen : ((realInvolutionCircuit wp.l_pos (cs i)).length : ℝ) ≤
        ((64 * k * l ^ 2 + 16 * k * l + 5 * l + 2 : ℕ) : ℝ) := by
      exact_mod_cast realInvolutionCircuit_length_le wp.l_pos (cs i)
    exact hlen.trans wp.gate_bound
  · intro δ hδ0 hδ1 P hsucc
    exact prop_weyl_mixed_for_list hε0 hε1 hδ0 hδ1 hR wp cs hgood_pos hgood_neg P hsucc
  · intro δ hδM hδ3 P hsucc
    have havg := prop_weyl_real_pure_for_list hε0 hε1 hδM hδ3 hR wp cs hgood_pos hgood_neg P hsucc
    refine ⟨havg, ?_⟩
    by_contra hnone
    push Not at hnone
    have hlt_all : ∀ s : GaloisField 2 l → Bool,
        AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s)) <
          (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) :=
      fun s => hnone (realNullKet wp.l_pos s) (realNullKet_isReal wp.l_pos s)
    have hlt_avg : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
        (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) <
        (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by
      have hstrict : probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
          (fun s => AdaptiveBatchProtocol.expectedCopies P (MState.pure (realNullKet wp.l_pos s))) <
          probExpect (ProbDistribution.uniform (α := GaloisField 2 l → Bool))
            (fun _ => (1 / 40000000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)) := by
        unfold probExpect
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => ?_
        have hu_pos : 0 < (ProbDistribution.uniform (α := GaloisField 2 l → Bool) s : ℝ) := by
          rw [ProbDistribution.uniform_def]; positivity
        exact mul_lt_mul_of_pos_left (hlt_all s) hu_pos
      rwa [probExpect_const] at hstrict
    linarith only [havg, hlt_avg]

/-- **Proposition I.4 Polylogarithmic-Copy Corollary (`app_batch.tex:83–86`):**
    For fixed `0 < ν < 1`, polylog copy budget `C * ε⁻² * (ln M)^p`, and confidence `0 < δ < 1/2`,
    for all sufficiently large `M ≥ M₀(ν, C, p, δ)` and all `M^{-(1 - ν)/2} ≤ ε ≤ 1/4`,
    `B = ⌊ln R / (360 ε²)⌋ ≥ (ν / 960) ε⁻² ln M`, and NO adaptive batch-`B` protocol can
    estimate all `M` real symmetric involutions within `C * ε⁻² * (ln M)^p` expected copies! -/
theorem prop_weyl_polylog_batch_lb {ν C δ : ℝ} (hν0 : 0 < ν) (_hν1 : ν < 1)
    (hC : 0 < C) (p : ℕ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ M₀ : ℕ, ∀ (M : ℕ) (ε : ℝ), M₀ ≤ M →
      (M : ℝ) ^ (-((1 - ν) / 2)) ≤ ε → ε ≤ 1 / 4 →
      let R := (M : ℝ) * ε ^ 2 / Real.log (M : ℝ)
      let l := Nat.clog 2 (M ^ 6)
      let B := Nat.floor (Real.log R / (360 * ε ^ 2))
      let k := 2 * B
      letI : Nonempty (GaloisField 2 l) := ⟨0⟩
      Real.exp 100 ≤ R ∧
      (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) ≤ (B : ℝ) ∧
      ∃ (hl : 0 < l) (cs : Fin M → Fin (4 * k) → GaloisField 2 l),
        ∀ (P : AdaptiveBatchProtocol (GaloisField 2 l) (Fin M → ℝ) B),
          (∀ (ρ : MState (GaloisField 2 l)),
            1 - δ ≤ probEvent (AdaptiveBatchProtocol.transcriptLaw P (AdaptiveBatchProtocol.iidSupply ρ))
              (fun τ => ∀ i : Fin M,
                |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (realInvolution hl (cs i))| ≤ ε)) →
          C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p <
            AdaptiveBatchProtocol.expectedCopies P (MState.uniform (d := GaloisField 2 l)) := by
  have hlogδ_pos : 0 < Real.log (1 / δ) := by
    have hgt1 : (1 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith only [hδ1]
    exact Real.log_pos hgt1
  let T_log : ℝ :=
    max (200 / ν)
      (max (8 / ν ^ 2)
        ((300000 * C / Real.log (1 / δ)) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1)) + 1))
  refine ⟨Nat.ceil (Real.exp T_log) + 3, ?_⟩
  intro M ε hM_ge hε_lo hε_hi R l B k
  have hM_ge3 : 3 ≤ M := by omega
  have hM_posR : (0 : ℝ) < M := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hM_posR _) hε_lo
  have hlogM_ge_T : T_log ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp T_log ≤ (M : ℝ) := by
      have hceil : Real.exp T_log ≤ (Nat.ceil (Real.exp T_log) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp T_log) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp T_log) ≤ M by omega)
      exact hceil.trans h2
    have hlog := Real.log_le_log (Real.exp_pos T_log) h1
    rwa [Real.log_exp] at hlog
  have hx_ge1 : 200 / ν ≤ Real.log (M : ℝ) := (le_max_left _ _).trans hlogM_ge_T
  have hx_ge2 : 8 / ν ^ 2 ≤ Real.log (M : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogM_ge_T
  have hx_ge3 : (300000 * C / Real.log (1 / δ)) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1)) <
      Real.log (M : ℝ) := by
    have hle := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogM_ge_T
    linarith only [hle]
  have hlogM_pos : 0 < Real.log (M : ℝ) := lt_of_lt_of_le (by positivity) hx_ge1
  -- Show `R ≥ (M : ℝ) ^ (ν / 2) = Real.exp ((ν / 2) * Real.log M)`:
  have hMε2_ge : (M : ℝ) ^ ν ≤ (M : ℝ) * ε ^ 2 := by
    have hsq : ((M : ℝ) ^ (-((1 - ν) / 2))) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hM_posR.le _) hε_lo 2
    have hpow : (M : ℝ) * ((M : ℝ) ^ (-((1 - ν) / 2))) ^ 2 = (M : ℝ) ^ ν := by
      rw [Real.rpow_def_of_pos hM_posR, Real.rpow_def_of_pos hM_posR, sq, ← Real.exp_add]
      nth_rw 1 [← Real.exp_log hM_posR]
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hsq, hpow, hM_posR]
  have hlog_le_Mnu2 : Real.log (M : ℝ) ≤ (M : ℝ) ^ (ν / 2 : ℝ) := by
    rw [Real.rpow_def_of_pos hM_posR]
    have hpow2 := Real.pow_div_factorial_le_exp (Real.log (M : ℝ) * (ν / 2)) (by positivity) 2
    have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac2] at hpow2
    have hsq_ge : Real.log (M : ℝ) ≤ (Real.log (M : ℝ) * (ν / 2)) ^ 2 / 2 := by
      have h1 : (8 : ℝ) ≤ ν ^ 2 * Real.log (M : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < ν ^ 2)).mp hx_ge2
        linarith only [this]
      nlinarith only [h1, hlogM_pos]
    exact hsq_ge.trans hpow2
  have hR_ge_exp : Real.exp ((ν / 2) * Real.log (M : ℝ)) ≤ R := by
    have hMnu_eq : (M : ℝ) ^ ν / (M : ℝ) ^ (ν / 2 : ℝ) = Real.exp ((ν / 2) * Real.log (M : ℝ)) := by
      rw [Real.rpow_def_of_pos hM_posR, Real.rpow_def_of_pos hM_posR, ← Real.exp_sub]; congr 1; ring
    rw [← hMnu_eq]
    dsimp only [R]
    exact div_le_div₀ (by positivity) hMε2_ge hlogM_pos hlog_le_Mnu2
  have hR_ge100 : Real.exp 100 ≤ R := by
    have h1 : (100 : ℝ) ≤ (ν / 2) * Real.log (M : ℝ) := by
      have := (div_le_iff₀ hν0).mp hx_ge1
      linarith only [this]
    exact (Real.exp_le_exp.mpr h1).trans hR_ge_exp
  have hR_pos : 0 < R := lt_of_lt_of_le (Real.exp_pos 100) hR_ge100
  have wp := weylParams_bounds hε0 hε_hi hR_ge100
  have hlogR_ge : (ν / 2) * Real.log (M : ℝ) ≤ Real.log R := by
    have hlog := Real.log_le_log (Real.exp_pos _) hR_ge_exp
    rwa [Real.log_exp] at hlog
  have hB_ge : (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) ≤ (B : ℝ) := by
    have h1 := wp.B_bounds.1
    have h2 : ((ν / 2) * Real.log (M : ℝ)) / (480 * ε ^ 2) ≤ Real.log R / (480 * ε ^ 2) :=
      div_le_div_of_nonneg_right hlogR_ge (by positivity)
    have h3 : ((ν / 2) * Real.log (M : ℝ)) / (480 * ε ^ 2) = (ν / 960 : ℝ) * ε⁻¹ ^ 2 * Real.log (M : ℝ) := by
      rw [inv_pow]; field_simp [hε0.ne']; ring
    linarith only [h1, h2, h3]
  obtain ⟨hl, cs, _, _, _, hmixed, _⟩ := prop_weyl hε0 hε_hi hR_ge100
  refine ⟨hR_ge100, hB_ge, hl, cs, ?_⟩
  intro P hsucc
  have hlb := hmixed δ hδ0 hδ1 P hsucc
  -- Show `C * (ln M)^p < (1 / 300000) * R^{2/5} * ln(1 / δ)`:
  have hR25_ge : ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) ≤ R ^ (2 / 5 : ℝ) := by
    have h1 : Real.exp ((ν / 5) * Real.log (M : ℝ)) ≤ R ^ (2 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hR_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hlogR_ge])
    exact (Real.pow_div_factorial_le_exp ((ν / 5) * Real.log (M : ℝ)) (by positivity) (p + 1)).trans h1
  have hstrict : C * (Real.log (M : ℝ)) ^ p < (1 / 300000 : ℝ) * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial (p + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hν5_pos : (0 : ℝ) < (ν / 5) ^ (p + 1) := by positivity
    have hstep1 : 300000 * C / Real.log (1 / δ) <
        ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) * Real.log (M : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hx_ge3 (div_pos hν5_pos hfac_pos)
      have hlhs : ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) *
          ((300000 * C / Real.log (1 / δ)) * ((Nat.factorial (p + 1) : ℝ) / (ν / 5) ^ (p + 1))) =
          300000 * C / Real.log (1 / δ) := by
        field_simp [hfac_pos.ne', hν5_pos.ne']
      rwa [hlhs] at hmul
    have hstep2 : (300000 * C / Real.log (1 / δ)) * (Real.log (M : ℝ)) ^ p <
        ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hstep1 (pow_pos hlogM_pos p)
      have hrhs : ((ν / 5) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ)) * Real.log (M : ℝ) *
          (Real.log (M : ℝ)) ^ p =
          ((ν / 5) * Real.log (M : ℝ)) ^ (p + 1) / (Nat.factorial (p + 1) : ℝ) := by
        rw [mul_pow, pow_succ']; ring
      rwa [hrhs] at hmul
    have hstep3 : (300000 * C / Real.log (1 / δ)) * (Real.log (M : ℝ)) ^ p < R ^ (2 / 5 : ℝ) :=
      lt_of_lt_of_le hstep2 hR25_ge
    have hmul := mul_lt_mul_of_pos_left hstep3 (by positivity : (0 : ℝ) < (1 / 300000 : ℝ) * Real.log (1 / δ))
    have hlhs : ((1 / 300000 : ℝ) * Real.log (1 / δ)) *
        ((300000 * C / Real.log (1 / δ)) * (Real.log (M : ℝ)) ^ p) =
        C * (Real.log (M : ℝ)) ^ p := by
      field_simp [hlogδ_pos.ne']
    linarith only [hmul, hlhs]
  have hmul_ε := mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < ε⁻¹ ^ 2)
  have hl1 : ε⁻¹ ^ 2 * (C * (Real.log (M : ℝ)) ^ p) = C * ε⁻¹ ^ 2 * (Real.log (M : ℝ)) ^ p := by ring
  have hr1 : ε⁻¹ ^ 2 * ((1 / 300000 : ℝ) * R ^ (2 / 5 : ℝ) * Real.log (1 / δ)) =
      (1 / 300000 : ℝ) * ε⁻¹ ^ 2 * R ^ (2 / 5 : ℝ) * Real.log (1 / δ) := by ring
  linarith only [hmul_ε, hl1, hr1, hlb]

end PropWeyl

end WUP.LowerBounds
