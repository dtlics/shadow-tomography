import WUP.PauliTomography.MainCore

/-!
# Two-Copy Empirical-Square Pauli Shadow Tomography (`WUP.PauliTomography.PairNoCap`)

Unconditional, zero-oracle formalization of **Proposition E.4** (`prop:pair-nocap`,
`app_full_pair.tex:6–56`): training with the two-copy empirical square on
`R_i = (1/4)(P_i ⊗ I + I ⊗ P_i)` (`pairTestOp`) and verifying on single copies
`R'_i = (1/2) P_i` (`singleTestOp`) using one ordinary probe per position (`N = 1`,
`2 n + m₀` live qubits, `B ≤ 2`) preserves the `O(ε⁻⁴ log(2 + d₀) log(M / δ))` copy
bound of Main Theorem 1.

## Structure
- **Section 4.1 (`PairNoCapHolevo`):** Parameters (`pairCHol`, `pairLambda`, `pairB`, `pairN`),
  `pairTests` / `singleTests` / `pairLossField` / `singleLossField`, and the mixed-unitary
  two-register central-Pauli dephasing Holevo bound `two_register_replayState_dephasing_holevo`
  (`≤ 4 d ln 2`).
- **Section 4.2 (`PairOneTransition`):** `PairTrainCircuit` (2-copy `weakMeas1CopyPOVM`),
  `PairVerifCircuit` (1-copy `weakMeas1CopyPOVM` + 2-copy `leftReplayPOVM ... (bellPOVM n)`),
  `pairColdStartCircuit`, two-turn `pairTransitionProto`, and `prop_pair_one_transition`
  (via `prop_feedback_rates_general` at `g = 1` and `g = 2` + `pair_nocap_expected_misses_le`).
- **Section 4.3 (`PairRetryTree`):** Recursive 4-quarter retry tree (`pairRetrySubProto`,
  `pairRoundProto`, `lem_pair_retry_tree`) with wrong-vote bound `≤ 6 ν exp(-128 ν) ≤ 2^(-100 ν)`.
- **Section 4.4 (`PropPairNoCap`):** Adaptive weighted-voting loop `pairVotingLoopProto`,
  full run `pairRunProto`, median amplification, and unconditional **`prop_pair_nocap`**.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 4.1: Parameters & Two-Register Replay-State Dephasing Holevo Bound -/

section PairNoCapHolevo

private lemma pair_kron_sum_right {ι d₁ d₂ : Type*} [Fintype ι] (A : Matrix d₁ d₁ ℂ)
    (B : ι → Matrix d₂ d₂ ℂ) :
    ∑ i : ι, (A ⊗ₖ B i) = A ⊗ₖ (∑ i : ι, B i) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.sum_apply, Finset.mul_sum]

private lemma pair_kron_sum_left {ι d₁ d₂ : Type*} [Fintype ι] (A : ι → Matrix d₁ d₁ ℂ)
    (B : Matrix d₂ d₂ ℂ) :
    ∑ i : ι, (A i ⊗ₖ B) = (∑ i : ι, A i) ⊗ₖ B := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma pair_continuous_mstateConj_entry {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ρ : MState d) (a b : d) :
    Continuous (fun t : ℝ => (mstateConj (unitaryEvol H t) (unitaryEvol_unitary H t) ρ).m a b) := by
  have hU := continuous_unitaryEvol H
  have hUe : ∀ x y : d, Continuous (fun t : ℝ => unitaryEvol H t x y) :=
    fun x y => (continuous_apply y).comp ((continuous_apply x).comp hU)
  change Continuous (fun t : ℝ => (unitaryEvol H t * ρ.m * (unitaryEvol H t)ᴴ) a b)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ fun c _ =>
    (continuous_finsetSum _ fun c' _ => (hUe a c').mul continuous_const).mul (continuous_star.comp (hUe b c))

private lemma pair_kronecker_one_opNorm_le {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (A : Matrix d₂ d₂ ℂ) :
    ‖(1 : Matrix d₁ d₁ ℂ) ⊗ₖ A‖ ≤ ‖A‖ := by
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := d₁ × d₂) (n := d₁ × d₂)
  let _ := Matrix.instL2OpNormedAddCommGroup (𝕜 := ℂ) (m := d₂) (n := d₂)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  have hvec : ∀ p : d₁ × d₂,
      (Matrix.toEuclideanLin ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ A) v).ofLp p =
      (Matrix.toEuclideanLin A (WithLp.toLp 2 fun y : d₂ => v.ofLp (p.1, y))).ofLp p.2 := fun p => by
    change ∑ q : d₁ × d₂, ((1 : Matrix d₁ d₁ ℂ) p.1 q.1 * A p.2 q.2) * v.ofLp q =
      ∑ y : d₂, A p.2 y * v.ofLp (p.1, y)
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1]
    · refine Finset.sum_congr rfl fun y _ => by simp
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsq : ‖Matrix.toEuclideanLin ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ A) v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    let vx : EuclideanSpace ℂ d₂ := WithLp.toLp 2 fun y : d₂ => v.ofLp (x, y)
    have h1 : ∑ y : d₂, ‖(Matrix.toEuclideanLin ((1 : Matrix d₁ d₁ ℂ) ⊗ₖ A) v).ofLp (x, y)‖ ^ 2 =
        ‖Matrix.toEuclideanLin A vx‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun y _ => by rw [hvec (x, y)]
    have h2 : ‖Matrix.toEuclideanLin A vx‖ ≤ ‖A‖ * ‖vx‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin A).toContinuousLinearMap vx
    have h3 : ‖Matrix.toEuclideanLin A vx‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖vx‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [h1]
    exact h3.trans_eq (by rw [EuclideanSpace.norm_sq_eq])
  have hroot := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hroot

lemma pair_probProdPi_map {N : ℕ}
    {α β : Fin N → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (f : ∀ i, α i → β i) (p : ∀ i, ProbDistribution (α i)) :
    probProdPi (fun i => probMap (f i) (p i)) =
      probMap (fun (x : ∀ i, α i) (i : Fin N) => f i (x i)) (probProdPi p) := by
  ext y
  rw [probProdPi_apply, probMap_apply]
  have h_eq : ∀ i, (probMap (f i) (p i) (y i) : ℝ) =
      ∑ x : α i, if f i x = y i then (p i x : ℝ) else 0 := fun i => by
    rw [probMap_apply, Finset.sum_filter]
  simp_rw [h_eq]
  rw [Fintype.prod_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxy : (fun i => f i (x i)) = y
  · subst hxy
    simp only [↓reduceIte]
    rw [probProdPi_apply]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, f i (x i) ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma pair_protoMap_probExpect {d α β : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (f : AdaptiveBatchProtocol.Transcript (protoMap g P) → ℝ) :
    probExpect (AdaptiveBatchProtocol.transcriptLaw (protoMap g P) sup) f =
      probExpect (AdaptiveBatchProtocol.transcriptLaw P sup)
        (fun τ₁ => f ((protoBindTranscriptEquiv P (fun a => .halt (g a))).symm ⟨τ₁, PUnit.unit⟩)) := by
  refine (protoBind_probExpect P (fun a => .halt (g a)) sup f).trans ?_
  refine Finset.sum_congr rfl fun τ₁ _ => congrArg _ ?_
  change ∑ x : PUnit, (ProbDistribution.constant PUnit.unit x : ℝ) *
      f ((protoBindTranscriptEquiv P (fun a => .halt (g a))).symm ⟨τ₁, x⟩) = _
  rw [Fintype.sum_unique, probConst_self, one_mul]

private lemma pair_probMap_comp {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (f : α → β) (g : β → γ) (p : ProbDistribution α) :
    probMap g (probMap f p) = probMap (g ∘ f) p := by
  ext c
  rw [probMap_apply, probMap_apply]
  simp_rw [probMap_apply, Finset.sum_filter]
  trans ∑ b : β, ∑ a : α, if g b = c ∧ f a = b then (p a : ℝ) else 0
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hgb : g b = c <;> simp [hgb]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma pair_protoMap_outputLaw {d α β : Type} [Fintype d] [DecidableEq d] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {B : ℕ}
    (g : α → β) (P : AdaptiveBatchProtocol d α B) (sup : AdaptiveBatchProtocol.BatchSupply d B) :
    AdaptiveBatchProtocol.outputLaw (protoMap g P) sup =
      probMap g (AdaptiveBatchProtocol.outputLaw P sup) := by
  ext y
  rw [AdaptiveBatchProtocol.outputLaw, probMap_apply, probMap_apply]
  change probEvent (AdaptiveBatchProtocol.transcriptLaw (protoMap g P) sup)
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ = y) = _
  rw [protoMap_probEvent_out (E := (· = y)), probEvent_transcript_eq_output (E := fun a => g a = y)]
  rfl

private lemma pair_probMap_finCast_prodPi {α : Type} [Fintype α] [DecidableEq α] {m n : ℕ}
    (h : m = n) (p : ProbDistribution α) :
    probMap (fun (f : Fin n → α) (l : Fin m) => f (Fin.cast h l)) (probProdPi fun _ : Fin n => p) =
      probProdPi fun _ : Fin m => p := by
  subst h
  ext f
  rw [probMap_apply]
  have hf : Finset.univ.filter (fun g : Fin m → α => (fun l => g (Fin.cast rfl l)) = f) = {f} := by
    ext g; simp
  rw [hf, Finset.sum_singleton]

lemma pair_probExpect_prodPi_coord {N : ℕ}
    {α : Fin N → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (p : ∀ i, ProbDistribution (α i)) (i₀ : Fin N) (f : α i₀ → ℝ) :
    probExpect (probProdPi p) (fun x => f (x i₀)) = probExpect (p i₀) f := by
  have h1 : probExpect (probProdPi p) (fun x => f (x i₀)) =
      probExpect (probMap (fun x : ∀ i, α i => x i₀) (probProdPi p)) f :=
    (probExpect_map (fun x : ∀ i, α i => x i₀) (probProdPi p) f).symm
  rw [h1]
  congr 1
  ext y
  rw [probMap_apply]
  have hsum : ∑ x ∈ Finset.univ.filter (fun x : ∀ i, α i => x i₀ = y), (probProdPi p x : ℝ) =
      (p i₀ y : ℝ) * ∑ g : (∀ i : {j : Fin N // j ≠ i₀}, α i.1), ∏ j : {j : Fin N // j ≠ i₀}, (p j.1 (g j) : ℝ) := by
    let e : (∀ j : {j : Fin N // j ≠ i₀}, α j.1) ≃ {x : ∀ i, α i // x i₀ = y} :=
      { toFun := fun g => ⟨fun i => if hi : i = i₀ then hi ▸ y else g ⟨i, hi⟩, by simp⟩
        invFun := fun ⟨x, _⟩ j => x j.1
        left_inv := fun g => funext fun ⟨j, hj⟩ => by simp [hj]
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (funext fun i => by
          by_cases hi : i = i₀
          · subst hi; simp [hx]
          · simp [hi]) }
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Finset.univ.filter (fun x : ∀ i, α i => x i₀ = y))]
    have hcard_eq : ∑ x : {x : ∀ i, α i // x ∈ Finset.univ.filter (fun x : ∀ i, α i => x i₀ = y)}, (probProdPi p x.1 : ℝ) =
        ∑ x : {x : ∀ i, α i // x i₀ = y}, (probProdPi p x.1 : ℝ) :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp) _ _ fun _ => rfl
    rw [hcard_eq, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [probProdPi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have he0 : (e g).1 i₀ = y := (e g).2
    rw [he0]; congr 1
    refine Finset.prod_bij (fun (j : Fin N) (hj : j ∈ Finset.univ.erase i₀) => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin N // j ≠ i₀}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun j hj => by have hne := (Finset.mem_erase.mp hj).1; simp [e, hne])
  have hprod1 : ∑ g : (∀ j : {j : Fin N // j ≠ i₀}, α j.1), ∏ j : {j : Fin N // j ≠ i₀}, (p j.1 (g j) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j : Fin N // j ≠ i₀}) (x : α j.1) => (p j.1 x : ℝ))]
    exact Finset.prod_eq_one fun j _ => (p j.1).normalized
  rw [hsum, hprod1, mul_one]

/-- Two-register Holevo constant (`4 d ln 2 ≤ pairCHol * t^2 * m` under `m t^2 ≥ c₁^2 d / 16`). -/
def pairCHol : ℝ := 64 * Real.log 2 / pauliC1 ^ 2

/-- Feedback batch-scaling constant for two-copy empirical-square training (`C_noise = 16`, `C_β = 1`, `C_T = 1`). -/
def pairLambda : ℝ := max (feedbackGeneralLambda 16 1 1 pairCHol) ((2 : ℝ) ^ 36)

/-- Per-step shot count `B(a)` for PairNoCap. -/
def pairB (a : ℝ) : ℕ := max 1 (Nat.ceil pairLambda * pauliS a)

/-- Per-turn copy unit `N(a) = s(a) * B(a)` for PairNoCap. -/
def pairN (a : ℝ) : ℕ := pauliS a * pairB a

lemma pairCHol_pos : 0 < pairCHol := by
  unfold pairCHol; have := pauliC1_pos; have := Real.log_pos one_lt_two; positivity

lemma pairLambda_ge_2_36 : (2 : ℝ) ^ 36 ≤ pairLambda := le_max_right _ _

lemma pairLambda_pos : 0 < pairLambda := lt_of_lt_of_le (by positivity) pairLambda_ge_2_36

lemma pairParams_bounds {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ))) :
    1 ≤ pauliR a ∧
    (pauliR a : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 ∧
    (pauliC1 * a) ^ 2 ≤ 1 / (8192 * (1 + 1) * (pauliR a : ℝ)) ∧
    pairLambda * (pauliS a : ℝ) ≤ (pairB a : ℝ) ∧
    2 * pauliV a 1 ≤ pairN a ∧
    (pairN a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * a⁻¹ ^ 4 ∧
    (∀ E : ℕ, 1 ≤ E →
      (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (pauliV a E : ℝ) ∧
      (pauliV a E : ℝ) ≤ (8192 / pauliC1 ^ 2) * (E : ℝ) * a⁻¹ ^ 4) := by
  have hpb := pauliParams_bounds ha_pos ha_le ha_pow
  have hR_eq := hpb.2.1
  have hs_eq : (pauliS a : ℝ) = 256 * (pauliR a : ℝ) := by
    unfold pauliS rotStep; rw [div_one, Nat.ceil_natCast]; push_cast; ring
  have hB_ge : pairLambda * (pauliS a : ℝ) ≤ (pairB a : ℝ) :=
    (mul_le_mul_of_nonneg_right (Nat.le_ceil pairLambda) (Nat.cast_nonneg (pauliS a))).trans (by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (le_max_right _ _))
  have hB_le : (pairB a : ℝ) ≤ 2 * pairLambda * (pauliS a : ℝ) := by
    have hbig : (1 : ℝ) ≤ pairLambda * (pauliS a : ℝ) := by
      have h1 : (1 : ℝ) ≤ pairLambda := le_trans (by norm_num) pairLambda_ge_2_36
      have h2 : (1 : ℝ) ≤ (pauliS a : ℝ) := by
        rw [hs_eq]; have : (1 : ℝ) ≤ (pauliR a : ℝ) := by exact_mod_cast hpb.1
        linarith
      nlinarith
    have hmul : (Nat.ceil pairLambda : ℝ) * (pauliS a : ℝ) ≤
        2 * pairLambda * (pauliS a : ℝ) :=
      mul_le_mul_of_nonneg_right (by
        linarith only [pairLambda_ge_2_36, (Nat.ceil_lt_add_one pairLambda_pos.le).le]) (Nat.cast_nonneg _)
    rw [pairB, Nat.cast_max, Nat.cast_mul, Nat.cast_one]
    exact max_le (by linarith only [hbig]) hmul
  have h2V_le_N : 2 * pauliV a 1 ≤ pairN a := by
    have hV1 := (hpb.2.2.2.2.2.2 1 le_rfl).2
    have hN_ge : (pairN a : ℝ) ≥ (2 : ℝ) ^ 36 * (256 * (2 : ℝ) ^ 18 / a ^ 2) ^ 2 := by
      have h1 : (pairN a : ℝ) = (pauliS a : ℝ) * (pairB a : ℝ) := by dsimp only [pairN]; push_cast; rfl
      have hs_r : (pauliS a : ℝ) = 256 * (2 : ℝ) ^ 18 / a ^ 2 := by rw [hs_eq, hR_eq]; ring
      rw [h1]
      calc (pauliS a : ℝ) * (pairB a : ℝ)
          ≥ (pauliS a : ℝ) * (pairLambda * (pauliS a : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_ge (Nat.cast_nonneg _)
        _ ≥ (pauliS a : ℝ) * ((2 : ℝ) ^ 36 * (pauliS a : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairLambda_ge_2_36 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ 36 * (256 * (2 : ℝ) ^ 18 / a ^ 2) ^ 2 := by rw [hs_r]; ring
    have hV1_r : 2 * (pauliV a 1 : ℝ) ≤ (pairN a : ℝ) := by
      have hconst : 2 * (8192 / pauliC1 ^ 2) ≤ (2 : ℝ) ^ 36 * (256 * (2 : ℝ) ^ 18) ^ 2 := by
        unfold pauliC1; norm_num
      have hrew : (2 : ℝ) ^ 36 * (256 * (2 : ℝ) ^ 18 / a ^ 2) ^ 2 =
          ((2 : ℝ) ^ 36 * (256 * (2 : ℝ) ^ 18) ^ 2) * a⁻¹ ^ 4 := by
        field_simp [ha_pos.ne']
      rw [hrew] at hN_ge
      have h1 : 2 * (pauliV a 1 : ℝ) ≤ (2 * (8192 / pauliC1 ^ 2)) * a⁻¹ ^ 4 := by
        simpa [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hV1 (by norm_num : (0 : ℝ) ≤ 2)
      exact h1.trans ((mul_le_mul_of_nonneg_right hconst (by positivity)).trans hN_ge)
    exact_mod_cast hV1_r
  have hN_ub : (pairN a : ℝ) ≤ (2 : ℝ) ^ 55 * pairLambda * a⁻¹ ^ 4 := by
    have h1 : (pairN a : ℝ) = (pauliS a : ℝ) * (pairB a : ℝ) := by dsimp only [pairN]; push_cast; rfl
    have hs_r : (pauliS a : ℝ) = 256 * (2 : ℝ) ^ 18 / a ^ 2 := by rw [hs_eq, hR_eq]; ring
    rw [h1]
    calc (pauliS a : ℝ) * (pairB a : ℝ)
        ≤ (pauliS a : ℝ) * (2 * pairLambda * (pauliS a : ℝ)) :=
          mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)
      _ = 2 * pairLambda * (256 * (2 : ℝ) ^ 18 / a ^ 2) ^ 2 := by rw [hs_r]; ring
      _ = (2 : ℝ) ^ 53 * pairLambda * a⁻¹ ^ 4 := by field_simp [ha_pos.ne']; ring
      _ ≤ (2 : ℝ) ^ 55 * pairLambda * a⁻¹ ^ 4 := by
          have := pairLambda_pos; nlinarith [show (0 : ℝ) ≤ pairLambda * a⁻¹ ^ 4 by positivity]
  exact ⟨hpb.1, hpb.2.1, hpb.2.2.1, hB_ge, h2V_le_N, hN_ub, hpb.2.2.2.2.2.2⟩

/-- Genuine 1-copy (or 2-copy on `d = QubitVec n × QubitVec n`) POVM implementing
    `weakMeasState F R u ω 1` followed by `probeYPOVM m d`. -/
def pairWeakMeasPOVM {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ) : POVM (QubitVec m) d :=
  let K₀ : Matrix (QubitVec m × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll m).vec p.1 else 0
  let U : Matrix (QubitVec m × d) (QubitVec m × d) ℂ := unitaryEvol (weakMeasH F R u) 1
  let V : Matrix (QubitVec m × d) d ℂ := U * K₀
  have hK₀ : K₀ᴴ * K₀ = 1 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have hinner : ∀ z : QubitVec m,
          ∑ w : d, star (if w = x then (ketPlusAll m).vec z else 0) *
            (if w = x then (ketPlusAll m).vec z else 0) =
          ((‖(ketPlusAll m).vec z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro w _ hw; simp [hw]
        · simp
      simp_rw [hinner, ← Complex.ofReal_sum, (ketPlusAll m).normalized', Complex.ofReal_one]
      simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => ?_
      by_cases hwx : w = x
      · subst hwx; simp [hxy]
      · simp [hwx]
  have hVV : Vᴴ * V = 1 := by
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary (weakMeasH F R u) 1)
    calc Vᴴ * V = (K₀ᴴ * Uᴴ) * (U * K₀) := by dsimp only [V]; rw [Matrix.conjTranspose_mul]
      _ = K₀ᴴ * (Uᴴ * U) * K₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hK₀]
  let M_of : QubitVec m → HermitianMat d ℂ := fun y =>
    ⟨Vᴴ * ((probeYPOVM m d).mats y).mat * V, by
      show (Vᴴ * ((probeYPOVM m d).mats y).mat * V)ᴴ = _
      generalize V = W
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ((probeYPOVM m d).mats y).H, Matrix.mul_assoc]⟩
  { mats := M_of
    nonneg := fun y => by
      rw [HermitianMat.zero_le_iff]
      simpa [M_of, Matrix.conjTranspose_conjTranspose] using
        (HermitianMat.zero_le_iff.mp ((probeYPOVM m d).nonneg y)).mul_mul_conjTranspose_same Vᴴ
    normalized := by
      apply Subtype.ext
      change (∑ y : QubitVec m, M_of y).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      have hsum : (∑ y : QubitVec m, Vᴴ * ((probeYPOVM m d).mats y).mat * V) =
          Vᴴ * (∑ y : QubitVec m, ((probeYPOVM m d).mats y).mat) * V := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      have hnorm : (∑ y : QubitVec m, ((probeYPOVM m d).mats y).mat) = 1 := by
        simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
          congrArg HermitianMat.mat (probeYPOVM m d).normalized
      change (∑ y : QubitVec m, Vᴴ * ((probeYPOVM m d).mats y).mat * V) = 1
      rw [hsum, hnorm, Matrix.mul_one, hVV] }

lemma pairWeakMeasPOVM_measure {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (u : ℝ) (ω : MState d) :
    (pairWeakMeasPOVM F R u).measure ω =
      (probeYPOVM m d).measure (weakMeasState F R u ω 1) := by
  let K₀ : Matrix (QubitVec m × d) d ℂ :=
    Matrix.of fun p y => if p.2 = y then (ketPlusAll m).vec p.1 else 0
  let U : Matrix (QubitVec m × d) (QubitVec m × d) ℂ := unitaryEvol (weakMeasH F R u) 1
  let V : Matrix (QubitVec m × d) d ℂ := U * K₀
  have hKωK : K₀ * ω.m * K₀ᴴ = ((MState.pure (ketPlusAll m)) ⊗ᴹ ω).m := by
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, K₀, Matrix.of_apply]
    rw [Finset.sum_eq_single x₂]
    · rw [Finset.sum_eq_single x₁]
      · simp only [↓reduceIte]
        change ((ketPlusAll m).vec z₁ * ω.m x₁ x₂) * star ((ketPlusAll m).vec z₂) =
          ((ketPlusAll m).vec z₁ * star ((ketPlusAll m).vec z₂)) * ω.m x₁ x₂
        ring
      · intro w _ hw; simp [Ne.symm hw]
      · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
  have hVωV : V * ω.m * Vᴴ = (weakMeasState F R u ω 1).m := by
    change (U * K₀) * ω.m * (U * K₀)ᴴ = U * ((MState.pure (ketPlusAll m)) ⊗ᴹ ω).m * Uᴴ
    rw [Matrix.conjTranspose_mul, ← hKωK]
    simp only [Matrix.mul_assoc]
  ext y
  change Complex.re (((pairWeakMeasPOVM F R u).mats y).mat * ω.m).trace =
    Complex.re (((probeYPOVM m d).mats y).mat * (weakMeasState F R u ω 1).m).trace
  dsimp only [pairWeakMeasPOVM]
  congr 1
  change ((Vᴴ * ((probeYPOVM m d).mats y).mat * V) * ω.m).trace = _
  rw [← hVωV]
  calc ((Vᴴ * ((probeYPOVM m d).mats y).mat * V) * ω.m).trace
      = (Vᴴ * (((probeYPOVM m d).mats y).mat * V * ω.m)).trace := by simp only [Matrix.mul_assoc]
    _ = ((((probeYPOVM m d).mats y).mat * V * ω.m) * Vᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (((probeYPOVM m d).mats y).mat * (V * ω.m * Vᴴ)).trace := by simp only [Matrix.mul_assoc]

private lemma pauliPOVM_mats_zero_mat {n : ℕ} (P : PauliString n) :
    ((pauliPOVM P).mats 0).mat = (1 / 2 : ℂ) • (1 + pauliMat P) := by
  change ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) + pauliHerm P)).mat = _
  rw [HermitianMat.mat_smul, HermitianMat.mat_add, HermitianMat.mat_one, pauliHerm_mat]
  ext x y; simp [Complex.real_smul]; ring

private lemma pauliPOVM_mats_one_mat {n : ℕ} (P : PauliString n) :
    ((pauliPOVM P).mats 1).mat = (1 / 2 : ℂ) • (1 - pauliMat P) := by
  change ((1 / 2 : ℝ) • ((1 : HermitianMat (QubitVec n) ℂ) - pauliHerm P)).mat = _
  rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one, pauliHerm_mat]
  ext x y; simp [Complex.real_smul]

/-- Single-copy quantum test `R = singleTestOp P = P / 2`, `D = R^2 = I / 4`. -/
def singleQuantumTest {n : ℕ} (P : PauliString n) : QuantumTest (QubitVec n) where
  X := Qubit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  povm := pauliPOVM P
  val := fun b => if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

lemma singleQuantumTest_R {n : ℕ} (P : PauliString n) :
    (singleQuantumTest P).R = singleTestOp P := by
  apply Subtype.ext
  change (∑ b : Qubit, (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • (pauliPOVM P).mats b).mat =
    ((1 / 2 : ℝ) • pauliHerm P).mat
  rw [Fin.sum_univ_two, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_smul]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10, pauliPOVM_mats_zero_mat, pauliPOVM_mats_one_mat, pauliHerm_mat]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

lemma singleQuantumTest_D {n : ℕ} (P : PauliString n) :
    (singleQuantumTest P).D = singleTestOp P ^ 2 := by
  rw [singleTestOp_sq]
  apply Subtype.ext
  change (∑ b : Qubit, ((if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) ^ 2) • (pauliPOVM P).mats b).mat =
    ((1 / 4 : ℝ) • (1 : HermitianMat (QubitVec n) ℂ)).mat
  rw [Fin.sum_univ_two, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10, pauliPOVM_mats_zero_mat, pauliPOVM_mats_one_mat]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- Product POVM `(pauliPOVM P) ⊗ (pauliPOVM P)` on two copies `QubitVec n × QubitVec n`. -/
def pauliPairPOVM {n : ℕ} (P : PauliString n) : POVM (Qubit × Qubit) (QubitVec n × QubitVec n) where
  mats := fun b => kronH ((pauliPOVM P).mats b.1) ((pauliPOVM P).mats b.2)
  nonneg := fun b => by
    rw [HermitianMat.zero_le_iff, kronH_mat]
    exact (HermitianMat.zero_le_iff.mp ((pauliPOVM P).nonneg b.1)).kronecker
      (HermitianMat.zero_le_iff.mp ((pauliPOVM P).nonneg b.2))
  normalized := by
    apply Subtype.ext
    change (∑ x : Qubit × Qubit, kronH ((pauliPOVM P).mats x.1) ((pauliPOVM P).mats x.2)).mat =
      (1 : HermitianMat (QubitVec n × QubitVec n) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Fintype.sum_prod_type]
    have hnorm : ∑ b : Qubit, ((pauliPOVM P).mats b).mat = 1 := by
      simpa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] using
        congrArg HermitianMat.mat (pauliPOVM P).normalized
    simp_rw [kronH_mat, pair_kron_sum_right, hnorm, pair_kron_sum_left, hnorm, Matrix.one_kronecker_one]

/-- Two-copy empirical-square quantum test `R = pairTestOp P = (1/4)(P ⊗ I + I ⊗ P)`,
    `D = R^2 = (1/8)(I ⊗ I + P ⊗ P)`. -/
def pairQuantumTest {n : ℕ} (P : PauliString n) : QuantumTest (QubitVec n × QubitVec n) where
  X := Qubit × Qubit
  instFintype := inferInstance
  instDecidableEq := inferInstance
  povm := pauliPairPOVM P
  val := fun b => (if b.1 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) +
    (if b.2 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ))

lemma pairQuantumTest_R {n : ℕ} (P : PauliString n) :
    (pairQuantumTest P).R = pairTestOp P := by
  apply Subtype.ext
  change (∑ b : Qubit × Qubit, (((if b.1 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) +
    (if b.2 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ))) •
    kronH ((pauliPOVM P).mats b.1) ((pauliPOVM P).mats b.2))).mat = (pairTestOp P).mat
  rw [HermitianMat.mat_finset_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, ↓reduceIte, h10, HermitianMat.mat_smul, kronH_mat,
    pauliPOVM_mats_zero_mat, pauliPOVM_mats_one_mat, pairTestOp_mat]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

lemma pairQuantumTest_D {n : ℕ} (P : PauliString n) :
    (pairQuantumTest P).D = pairTestOp P ^ 2 := by
  rw [pairTestOp_sq]
  apply Subtype.ext
  change (∑ b : Qubit × Qubit, ((((if b.1 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) +
    (if b.2 = 0 then (1 / 4 : ℝ) else -(1 / 4 : ℝ))) ^ 2) •
    kronH ((pauliPOVM P).mats b.1) ((pauliPOVM P).mats b.2))).mat =
    ((1 / 8 : ℝ) • ((1 : HermitianMat (QubitVec n × QubitVec n) ℂ) + kronH (pauliHerm P) (pauliHerm P))).mat
  rw [HermitianMat.mat_finset_sum, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, ↓reduceIte, h10, HermitianMat.mat_smul, kronH_mat,
    pauliPOVM_mats_zero_mat, pauliPOVM_mats_one_mat, HermitianMat.mat_add,
    HermitianMat.mat_one, pauliHerm_mat]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, Complex.real_smul, smul_eq_mul]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb] <;> ring

/-- Empirical-square feedback field `F_tr(cHat) = -16 u^2 ∑_i (R_i^2 - 2 cHat_i R_i + cHat_i^2 I)` on 2 copies. -/
def pairLossField {n m : ℕ} (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ) :
    HermitianMat (QubitVec n × QubitVec n) ℂ :=
  (-16 * u ^ 2) • lossOp (fun i => pairQuantumTest (P_pos i)) cHat

/-- Linear-square feedback field `F_v(cHat) = -16 u^2 ∑_i ((R'_i)^2 - 2 cHat_i R'_i + cHat_i^2 I)` on 1 copy. -/
def singleLossField {n m : ℕ} (P_pos : Fin m → PauliString n) (u : ℝ) (cHat : Fin m → ℝ) :
    HermitianMat (QubitVec n) ℂ :=
  (-16 * u ^ 2) • lossOp (fun i => singleQuantumTest (P_pos i)) cHat

lemma pairLossField_mem_inPairPauliSubalg {n M m : ℕ}
    (P_all : Fin M → PauliString n) (P_pos : Fin m → PauliString n)
    (hP : ∀ i : Fin m, ∃ j : Fin M, P_pos i = P_all j) (u : ℝ) (cHat : Fin m → ℝ) :
    (pairLossField P_pos u cHat).mat ∈ InPairPauliSubalg P_all := by
  have hsmul : ∀ (r : ℝ) (A : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ),
      A ∈ InPairPauliSubalg P_all → r • A ∈ InPairPauliSubalg P_all := fun r A hA => by
    rw [show r • A = (r : ℂ) • A from by ext a b; simp [Complex.real_smul]]
    exact Submodule.smul_mem _ (r : ℂ) hA
  change ((-16 * u ^ 2 : ℝ) • ∑ i : Fin m,
    ((pairQuantumTest (P_pos i)).D - (2 * cHat i) • (pairQuantumTest (P_pos i)).R +
      (cHat i ^ 2) • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ))).mat ∈ InPairPauliSubalg P_all
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  refine hsmul _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rcases hP i with ⟨j, hj⟩
  rw [pairQuantumTest_D, pairQuantumTest_R, hj, HermitianMat.mat_add, HermitianMat.mat_sub,
    HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_one]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (pairTestOp_sq_mem_inPairPauliSubalg P_all j)
    (hsmul _ _ (pairTestOp_mem_inPairPauliSubalg P_all j)))
    (hsmul _ _ (one_mem_inPairPauliSubalg P_all))

lemma singleLossField_mem_pauliAlg {n M m : ℕ}
    (P_all : Fin M → PauliString n) (P_pos : Fin m → PauliString n)
    (hP : ∀ i : Fin m, ∃ j : Fin M, P_pos i = P_all j) (u : ℝ) (cHat : Fin m → ℝ) :
    (singleLossField P_pos u cHat).mat ∈ pauliAlg P_all := by
  have hsmul : ∀ (r : ℝ) (A : Matrix (QubitVec n) (QubitVec n) ℂ),
      A ∈ pauliAlg P_all → r • A ∈ pauliAlg P_all := fun r A hA => by
    rw [show r • A = (r : ℂ) • A from by ext a b; simp [Complex.real_smul]]
    exact Subalgebra.smul_mem (pauliAlg P_all) hA (r : ℂ)
  change ((-16 * u ^ 2 : ℝ) • ∑ i : Fin m,
    ((singleQuantumTest (P_pos i)).D - (2 * cHat i) • (singleQuantumTest (P_pos i)).R +
      (cHat i ^ 2) • (1 : HermitianMat (QubitVec n) ℂ))).mat ∈ pauliAlg P_all
  rw [HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  refine hsmul _ _ (Subalgebra.sum_mem (pauliAlg P_all) fun i _ => ?_)
  rcases hP i with ⟨j, hj⟩
  rw [singleQuantumTest_D, singleQuantumTest_R, hj, singleTestOp_sq,
    HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  refine Subalgebra.add_mem _ (Subalgebra.sub_mem _ (hsmul _ _ (pauliAlg P_all).one_mem) ?_)
    (hsmul _ _ (pauliAlg P_all).one_mem)
  change (2 * cHat i) • ((1 / 2 : ℝ) • pauliHerm (P_all j)).mat ∈ pauliAlg P_all
  rw [HermitianMat.mat_smul, pauliHerm_mat]
  exact hsmul _ _ (hsmul _ _ (Algebra.subset_adjoin ⟨j, rfl⟩))

/-- **Two-register mixed-unitary central-Pauli dephasing Holevo bound (`app_full_pair.tex:28–30`):**
    For any `P_all : Fin M → PauliString n` with `rank(pauliCommMatrix P_all) = 2 * d`,
    initial two-copy state `ω`, and fields `F x ∈ InPairPauliSubalg P_all`,
    `R i = pairTestOp (P_pos i)`, the dephased two-register replay ensemble
    `x ↦ dephaseTwoReg P_all (replayState (F x) R u ω)`:
    1. Preserves all `pairTestOp (P_all i)` and `(pairTestOp (P_all i))^2` expectations,
    2. Satisfies `WUP.InfoGain.holevoInfo p ρ_dep ≤ 4 * d * Real.log 2`! -/
theorem two_register_replayState_dephasing_holevo {n M m d : ℕ} {X : Type}
    [Fintype X] [DecidableEq X]
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    (P_pos : Fin m → PauliString n) (hP_pos : ∀ j : Fin m, ∃ i : Fin M, P_pos j = P_all i)
    (F : X → HermitianMat (QubitVec n × QubitVec n) ℂ)
    (hF : ∀ x : X, (F x).mat ∈ InPairPauliSubalg P_all)
    (u : ℝ) (ω : MState (QubitVec n × QubitVec n)) (p : ProbDistribution X) :
    let R : Fin m → HermitianMat (QubitVec n × QubitVec n) ℂ := fun j => pairTestOp (P_pos j)
    let ρ_dep : X → MState (QubitVec n × QubitVec n) := fun x =>
      dephaseTwoReg P_all (WUP.WeakMeasurement.replayState (F x) R u ω)
    (∀ x : X, ∀ i : Fin M,
      (ρ_dep x).exp_val (pairTestOp (P_all i)) =
        (WUP.WeakMeasurement.replayState (F x) R u ω).exp_val (pairTestOp (P_all i)) ∧
      (ρ_dep x).exp_val (pairTestOp (P_all i) ^ 2) =
        (WUP.WeakMeasurement.replayState (F x) R u ω).exp_val (pairTestOp (P_all i) ^ 2)) ∧
    WUP.InfoGain.holevoInfo p ρ_dep ≤ 4 * (d : ℝ) * Real.log 2 := by
  intro R ρ_dep
  refine ⟨fun x i => ⟨dephaseTwoReg_exp_val P_all _ _ (pairTestOp_mem_inPairPauliSubalg P_all i),
      dephaseTwoReg_exp_val P_all _ _ (pairTestOp_sq_mem_inPairPauliSubalg P_all i)⟩, ?_⟩
  rw [WUP.FeedbackInfo.holevoInfo_eq_weakMeas_holevoInfo]
  let D := QubitVec n × QubitVec n
  have hsmul_alg : ∀ (r : ℝ) (A : Matrix D D ℂ), A ∈ InPairPauliSubalg P_all → r • A ∈ InPairPauliSubalg P_all :=
    fun r A hA => by
      rw [show r • A = (r : ℂ) • A from by ext a b; simp [Complex.real_smul]]
      exact Submodule.smul_mem _ (r : ℂ) hA
  have hbranch_mem : ∀ (x : X) (z : QubitVec m), (branchH (F x) R u z).mat ∈ InPairPauliSubalg P_all := fun x z => by
    change (F x + ∑ j : Fin m, (u * WUP.WeakMeasurement.qubitSign (z j)) • R j).mat ∈ InPairPauliSubalg P_all
    rw [HermitianMat.mat_add, HermitianMat.mat_finset_sum]
    refine Submodule.add_mem _ (hF x) (Submodule.sum_mem _ fun j _ => ?_)
    rw [HermitianMat.mat_smul]
    rcases hP_pos j with ⟨i, hi⟩
    refine hsmul_alg _ _ ?_
    simpa [R, hi] using pairTestOp_mem_inPairPauliSubalg P_all i
  have hU_mem : ∀ (x : X) (z : QubitVec m) (r : ℝ),
      unitaryEvol (branchH (F x) R u z) r ∈ InPairPauliSubalg P_all := fun x z r =>
    unitaryEvol_mem_inPairPauliSubalg P_all (branchH (F x) R u z) (hbranch_mem x z) r
  -- Sector decomposition matching `dephaseTwoReg P_all`
  let Sec := (Fin (centralKerRank P_all) → Bool) × (Fin (centralKerRank P_all) → Bool)
  let : DecidableEq D := inferInstance
  let : DecidableEq Sec := Classical.decEq Sec
  let : DecidableEq (Sec × (D × D)) := inferInstance
  let : DecidableEq (D × (Sec × D)) := inferInstance
  let : DecidableEq (X × (D × (Sec × D))) := inferInstance
  let secP : Sec → Matrix D D ℂ := fun s => centralSectorProj P_all s.1 ⊗ₖ centralSectorProj P_all s.2
  have hP := centralSectorProj_props P_all
  have hsecP_H : ∀ s : Sec, (secP s).IsHermitian := fun s => by
    dsimp only [secP]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hP.1 s.1).eq, (hP.1 s.2).eq]
  have hsecP_mul : ∀ s t : Sec, secP s * secP t = if s = t then secP s else 0 := fun s t => by
    dsimp only [secP]
    rw [← Matrix.mul_kronecker_mul, hP.2.1 s.1 t.1, hP.2.1 s.2 t.2]
    by_cases hst : s = t
    · subst hst; simp
    · simp only [hst, ↓reduceIte]
      by_cases h1 : s.1 = t.1
      · have h2 : s.2 ≠ t.2 := fun h2 => hst (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
  have hsecP_sum : ∑ s : Sec, secP s = 1 := by
    change ∑ s : (Fin (centralKerRank P_all) → Bool) × (Fin (centralKerRank P_all) → Bool),
      (centralSectorProj P_all s.1 ⊗ₖ centralSectorProj P_all s.2) = 1
    rw [Fintype.sum_prod_type]
    simp_rw [pair_kron_sum_right, hP.2.2.1, pair_kron_sum_left, hP.2.2.1, Matrix.one_kronecker_one]
  have hω_psd : ω.m.PosSemidef := HermitianMat.zero_le_iff.mp ω.nonneg
  have hpSec_nn : ∀ s : Sec, 0 ≤ RCLike.re (secP s * ω.m * secP s).trace := fun s => by
    have hpsd : (secP s * ω.m * secP s).PosSemidef := by
      simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω_psd.conjTranspose_mul_mul_same (secP s)
    exact (Complex.le_def.mp hpsd.trace_nonneg).1
  have hpSec_sum : ∑ s : Sec, RCLike.re (secP s * ω.m * secP s).trace = 1 := by
    have h1 := (dephaseTwoReg P_all ω).tr
    change RCLike.re (∑ s : Sec, secP s * ω.m * secP s).trace = 1 at h1
    rw [Matrix.trace_sum, map_sum] at h1; exact h1
  let pSec : ProbDistribution Sec := ProbDistribution.mk'
    (fun s => RCLike.re (secP s * ω.m * secP s).trace) hpSec_nn hpSec_sum
  let ωSec : Sec → MState D := fun s =>
    if hs : 0 < (pSec s : ℝ) then
      { M := ⟨(((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s), by
          show (_ • _)ᴴ = _
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hsecP_H s).eq, ω.Hermitian.eq, Matrix.mul_assoc]⟩
        nonneg := HermitianMat.zero_le_iff.mpr (by
          have hpsd : (secP s * ω.m * secP s).PosSemidef := by
            simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω_psd.conjTranspose_mul_mul_same (secP s)
          exact hpsd.smul (Complex.le_def.mpr ⟨by simp [inv_nonneg.mpr hs.le], by simp⟩))
        tr := by
          change RCLike.re ((((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s)).trace = 1
          rw [Matrix.trace_smul, smul_eq_mul]
          simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have heq : (secP s * ω.m * secP s).trace.re = (pSec s : ℝ) := rfl
          rw [heq, inv_mul_cancel₀ hs.ne'] }
    else ω
  have hωSec_mul : ∀ s : Sec, ((pSec s : ℝ) : ℂ) • (ωSec s).m = secP s * ω.m * secP s := by
    intro s; by_cases hs : 0 < (pSec s : ℝ)
    · dsimp only [ωSec]; simp only [hs, ↓reduceDIte]
      change ((pSec s : ℝ) : ℂ) • ((((pSec s : ℝ)⁻¹ : ℝ) : ℂ) • (secP s * ω.m * secP s)) = _
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
    · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
      rw [hp0, Complex.ofReal_zero, zero_smul]
      have hpsd : (secP s * ω.m * secP s).PosSemidef := by
        simpa [(hsecP_H s).eq, Matrix.mul_assoc] using hω_psd.conjTranspose_mul_mul_same (secP s)
      have htr0 : (secP s * ω.m * secP s).trace = 0 :=
        Complex.ext hp0 (by simpa using (Complex.le_def.mp hpsd.trace_nonneg).2.symm)
      exact (Matrix.PosSemidef.trace_eq_zero_iff hpsd |>.mp htr0).symm
  have hsecP_ωSec : ∀ s : Sec, 0 < (pSec s : ℝ) → secP s * (ωSec s).m * secP s = (ωSec s).m := by
    intro s hs
    have h1 : ((pSec s : ℝ) : ℂ) • (secP s * (ωSec s).m * secP s) = ((pSec s : ℝ) : ℂ) • (ωSec s).m := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hωSec_mul s]
      have hsq : secP s * secP s = secP s := by rw [hsecP_mul s s]; simp
      calc secP s * (secP s * ω.m * secP s) * secP s
          = ((secP s * secP s) * ω.m) * (secP s * secP s) := by simp only [Matrix.mul_assoc]
        _ = secP s * ω.m * secP s := by rw [hsq]
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hs.ne') h1
  -- Lifted replay on `D × D` acting only on the left register (`A ⊗ I`)
  let liftF : X → HermitianMat (D × D) ℂ := fun x => kronH (F x) (1 : HermitianMat D ℂ)
  let liftR : Fin m → HermitianMat (D × D) ℂ := fun j => kronH (R j) (1 : HermitianMat D ℂ)
  let ψSec : Sec → Ket (D × D) := fun s => purifyState (ωSec s)
  let ρPurSec : Sec → X → MState (D × D) := fun s x =>
    WUP.WeakMeasurement.replayState (liftF x) liftR u (MState.pure (ψSec s))
  have hbranch_lift : ∀ (x : X) (z : QubitVec m),
      (branchH (liftF x) liftR u z).mat = (branchH (F x) R u z).mat ⊗ₖ (1 : Matrix D D ℂ) := fun x z => by
    change (liftF x + ∑ j : Fin m, (u * WUP.WeakMeasurement.qubitSign (z j)) • liftR j).mat =
      (F x + ∑ j : Fin m, (u * WUP.WeakMeasurement.qubitSign (z j)) • R j).mat ⊗ₖ (1 : Matrix D D ℂ)
    simp only [liftF, liftR, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
      kronH_mat, HermitianMat.mat_one]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Complex.real_smul]
    by_cases hb : b₁ = b₂ <;> simp [hb]
  have hU_lift : ∀ (x : X) (z : QubitVec m) (r : ℝ),
      unitaryEvol (branchH (liftF x) liftR u z) r =
        unitaryEvol (branchH (F x) R u z) r ⊗ₖ (1 : Matrix D D ℂ) := fun x z r => by
    refine (unitaryEvol_unique_of_hasDerivAt _ (g := fun s => unitaryEvol (branchH (F x) R u z) s ⊗ₖ (1 : Matrix D D ℂ))
      ?_ ?_ r).symm
    · rw [unitaryEvol_zero, Matrix.one_kronecker_one]
    · intro s
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D)
      let _ : NormedAlgebra ℝ (Matrix D D ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := D × D)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := D × D)
      let _ : NormedAlgebra ℝ (Matrix (D × D) (D × D) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
      let kron1 : Matrix D D ℂ →ₗ[ℝ] Matrix (D × D) (D × D) ℂ :=
        { toFun := fun A => A ⊗ₖ (1 : Matrix D D ℂ)
          map_add' := fun A B => Matrix.add_kronecker A B 1
          map_smul' := fun r' A => by
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, Complex.real_smul]; ring }
      have hd := hasDerivAt_unitaryEvol (branchH (F x) R u z) s
      have hcomp := kron1.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hd
      refine hcomp.congr_deriv ?_
      change (((-Complex.I) • (branchH (F x) R u z).mat) * unitaryEvol (branchH (F x) R u z) s) ⊗ₖ (1 : Matrix D D ℂ) = _
      rw [hbranch_lift, Matrix.smul_mul, Matrix.smul_kronecker, Matrix.smul_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  -- Support dimension bound `≤ 2^(4d)` per sector
  let RSub := LinearMap.range (pauliCommMatrix P_all).mulVecLin
  have hRSub_card : Fintype.card RSub = 2 ^ (2 * d) := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := RSub)
    have hfin : Module.finrank (ZMod 2) RSub = 2 * d := by simpa [RSub, Matrix.rank] using hrank
    rw [hfin, ZMod.card] at hcard; exact hcard
  let rep : RSub → (Fin M → ZMod 2) := fun w => Classical.choose w.2
  have hrep_spec : ∀ w : RSub, (pauliCommMatrix P_all).mulVec (rep w) = w.1 :=
    fun w => Classical.choose_spec w.2
  have hS_sec : ∀ s : Sec, 0 < (pSec s : ℝ) →
      Sᵥₙ (mixMState p (ρPurSec s)) ≤ 4 * (d : ℝ) * Real.log 2 := by
    intro s hs
    let genVec : RSub × RSub → EuclideanSpace ℂ (D × D) := fun ww =>
      WithLp.toLp 2 fun q : D × D =>
        ∑ k : D, (pauliMat (pauliWord P_all (rep ww.1)) ⊗ₖ pauliMat (pauliWord P_all (rep ww.2))) q.1 k *
          (ψSec s).vec (k, q.2)
    let W : Submodule ℂ (EuclideanSpace ℂ (D × D)) := Submodule.span ℂ (Set.range genVec)
    have hW_dim : Module.finrank ℂ W ≤ 2 ^ (4 * d) := by
      classical
      have h1 : Module.finrank ℂ W ≤ (Finset.image genVec Finset.univ).card := by
        simpa [W, Set.toFinset_range] using finrank_span_le_card (R := ℂ) (Set.range genVec)
      have hle : Module.finrank ℂ W ≤ Fintype.card (RSub × RSub) :=
        h1.trans (Finset.card_image_le.trans (by simp))
      rw [Fintype.card_prod, hRSub_card, ← pow_add, show 2 * d + 2 * d = 4 * d by omega] at hle
      exact hle
    have hsecP_ψ : ∀ q : D × D, ∑ k : D, secP s q.1 k * (ψSec s).vec (k, q.2) = (ψSec s).vec q := by
      intro q
      have hlam_nn := (HermitianMat.zero_le_iff.mp (ωSec s).nonneg).eigenvalues_nonneg q.2
      by_cases h0 : (ωSec s).M.H.eigenvalues q.2 = 0
      · dsimp only [ψSec, purifyState]; rw [h0]; simp
      · have hpos : 0 < (ωSec s).M.H.eigenvalues q.2 := lt_of_le_of_ne hlam_nn (Ne.symm h0)
        set bj := (ωSec s).M.H.eigenvectorBasis q.2
        have hbj_eig : (ωSec s).m *ᵥ bj.ofLp = ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
          simpa [bj] using (ωSec s).M.H.mulVec_eigenvectorBasis q.2
        have hpb : secP s *ᵥ bj.ofLp = bj.ofLp := by
          have h1 : (secP s * (ωSec s).m * secP s) *ᵥ bj.ofLp = ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
            rw [hsecP_ωSec s hs, hbj_eig]
          have hsq : secP s * secP s = secP s := by rw [hsecP_mul s s]; simp
          have hmulP : secP s *ᵥ (((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp) =
              ((ωSec s).M.H.eigenvalues q.2 : ℂ) • bj.ofLp := by
            rw [← h1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc (secP s), ← Matrix.mul_assoc (secP s), hsq, h1]
          rw [Matrix.mulVec_smul] at hmulP
          exact smul_right_injective _ (by exact_mod_cast hpos.ne') hmulP
        dsimp only [ψSec, purifyState]
        have hfac : ∑ k : D, secP s q.1 k * ((Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℂ) * bj.ofLp k) =
            (Real.sqrt ((ωSec s).M.H.eigenvalues q.2) : ℂ) * (secP s *ᵥ bj.ofLp) q.1 := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac, hpb]
    have hAlg_mem_W : ∀ A : Matrix D D ℂ, A ∈ InPairPauliSubalg P_all →
        (WithLp.toLp 2 fun q : D × D => ∑ k : D, A q.1 k * (ψSec s).vec (k, q.2)) ∈ W := by
      intro A hA
      induction hA using Submodule.span_induction with
      | mem B hB =>
          rcases hB with ⟨⟨u₁, u₂⟩, rfl⟩
          let w₁ : RSub := ⟨(pauliCommMatrix P_all).mulVec u₁, u₁, rfl⟩
          let w₂ : RSub := ⟨(pauliCommMatrix P_all).mulVec u₂, u₂, rfl⟩
          have hk₁ : (pauliCommMatrix P_all).mulVec (u₁ + rep w₁) = 0 := by
            rw [Matrix.mulVec_add, hrep_spec w₁]
            funext i; simp only [Pi.add_apply, Pi.zero_apply, w₁]; exact CharTwo.add_self_eq_zero _
          have hk₂ : (pauliCommMatrix P_all).mulVec (u₂ + rep w₂) = 0 := by
            rw [Matrix.mulVec_add, hrep_spec w₂]
            funext i; simp only [Pi.add_apply, Pi.zero_apply, w₂]; exact CharTwo.add_self_eq_zero _
          obtain ⟨c₁, hc₁⟩ := central_pauliWord_mul_sectorProj P_all hk₁ s.1
          obtain ⟨c₂, hc₂⟩ := central_pauliWord_mul_sectorProj P_all hk₂ s.2
          have hu₁ : u₁ = rep w₁ + (u₁ + rep w₁) := by
            funext i; simp only [Pi.add_apply]
            rw [add_comm (u₁ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          have hu₂ : u₂ = rep w₂ + (u₂ + rep w₂) := by
            funext i; simp only [Pi.add_apply]
            rw [add_comm (u₂ i), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
          have hP₁ : ∃ α₁ : ℂ, pauliMat (pauliWord P_all u₁) * centralSectorProj P_all s.1 =
              α₁ • (pauliMat (pauliWord P_all (rep w₁)) * centralSectorProj P_all s.1) := by
            have hm := pauliMat_mul_eq_phase (pauliWord P_all (rep w₁)) (pauliWord P_all (u₁ + rep w₁))
            have hne : pauliPhase (pauliWord P_all (rep w₁)) (pauliWord P_all (u₁ + rep w₁)) ≠ 0 := by
              intro h0; have := norm_pauliPhase (pauliWord P_all (rep w₁)) (pauliWord P_all (u₁ + rep w₁))
              rw [h0, norm_zero] at this; norm_num at this
            rw [← pauliWord_add, ← hu₁] at hm
            refine ⟨(pauliPhase (pauliWord P_all (rep w₁)) (pauliWord P_all (u₁ + rep w₁)))⁻¹ * c₁, ?_⟩
            have hinv : pauliMat (pauliWord P_all u₁) =
                (pauliPhase (pauliWord P_all (rep w₁)) (pauliWord P_all (u₁ + rep w₁)))⁻¹ •
                  (pauliMat (pauliWord P_all (rep w₁)) * pauliMat (pauliWord P_all (u₁ + rep w₁))) := by
              rw [hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [hinv, Matrix.smul_mul, Matrix.mul_assoc, hc₁, Matrix.mul_smul, smul_smul]
          have hP₂ : ∃ α₂ : ℂ, pauliMat (pauliWord P_all u₂) * centralSectorProj P_all s.2 =
              α₂ • (pauliMat (pauliWord P_all (rep w₂)) * centralSectorProj P_all s.2) := by
            have hm := pauliMat_mul_eq_phase (pauliWord P_all (rep w₂)) (pauliWord P_all (u₂ + rep w₂))
            have hne : pauliPhase (pauliWord P_all (rep w₂)) (pauliWord P_all (u₂ + rep w₂)) ≠ 0 := by
              intro h0; have := norm_pauliPhase (pauliWord P_all (rep w₂)) (pauliWord P_all (u₂ + rep w₂))
              rw [h0, norm_zero] at this; norm_num at this
            rw [← pauliWord_add, ← hu₂] at hm
            refine ⟨(pauliPhase (pauliWord P_all (rep w₂)) (pauliWord P_all (u₂ + rep w₂)))⁻¹ * c₂, ?_⟩
            have hinv : pauliMat (pauliWord P_all u₂) =
                (pauliPhase (pauliWord P_all (rep w₂)) (pauliWord P_all (u₂ + rep w₂)))⁻¹ •
                  (pauliMat (pauliWord P_all (rep w₂)) * pauliMat (pauliWord P_all (u₂ + rep w₂))) := by
              rw [hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
            rw [hinv, Matrix.smul_mul, Matrix.mul_assoc, hc₂, Matrix.mul_smul, smul_smul]
          rcases hP₁ with ⟨α₁, hα₁⟩; rcases hP₂ with ⟨α₂, hα₂⟩
          have hvec_eq : (WithLp.toLp 2 fun q : D × D =>
              ∑ k : D, (pauliMat (pauliWord P_all u₁) ⊗ₖ pauliMat (pauliWord P_all u₂)) q.1 k * (ψSec s).vec (k, q.2)) =
              (α₁ * α₂) • genVec (w₁, w₂) := by
            ext q
            change (∑ k : D, (pauliMat (pauliWord P_all u₁) ⊗ₖ pauliMat (pauliWord P_all u₂)) q.1 k *
              (ψSec s).vec (k, q.2)) = (α₁ * α₂) * ∑ k : D,
                (pauliMat (pauliWord P_all (rep w₁)) ⊗ₖ pauliMat (pauliWord P_all (rep w₂))) q.1 k *
                  (ψSec s).vec (k, q.2)
            have hmat_eq : (pauliMat (pauliWord P_all u₁) ⊗ₖ pauliMat (pauliWord P_all u₂)) * secP s =
                (α₁ * α₂) • ((pauliMat (pauliWord P_all (rep w₁)) ⊗ₖ pauliMat (pauliWord P_all (rep w₂))) * secP s) := by
              dsimp only [secP]
              rw [← Matrix.mul_kronecker_mul, hα₁, hα₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
                smul_smul, Matrix.mul_kronecker_mul]
            have hstep1 : ∀ M' : Matrix D D ℂ,
                ∑ k : D, M' q.1 k * (ψSec s).vec (k, q.2) =
                ∑ l : D, (M' * secP s) q.1 l * (ψSec s).vec (l, q.2) := by
              intro M'
              conv_lhs => arg 2; ext k; rw [← hsecP_ψ (k, q.2)]
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hstep1 (pauliMat (pauliWord P_all u₁) ⊗ₖ pauliMat (pauliWord P_all u₂)), hmat_eq,
              hstep1 (pauliMat (pauliWord P_all (rep w₁)) ⊗ₖ pauliMat (pauliWord P_all (rep w₂)))]
            simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hvec_eq]; exact Submodule.smul_mem W (α₁ * α₂) (Submodule.subset_span ⟨(w₁, w₂), rfl⟩)
      | zero =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (0 : Matrix D D ℂ) q.1 k * (ψSec s).vec (k, q.2)) = 0 := by
            ext q; simp
          rw [this]; exact W.zero_mem
      | add B₁ B₂ _ _ ih₁ ih₂ =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (B₁ + B₂) q.1 k * (ψSec s).vec (k, q.2)) =
              (WithLp.toLp 2 fun q : D × D => ∑ k : D, B₁ q.1 k * (ψSec s).vec (k, q.2)) +
              (WithLp.toLp 2 fun q : D × D => ∑ k : D, B₂ q.1 k * (ψSec s).vec (k, q.2)) := by
            ext q; simp [add_mul, Finset.sum_add_distrib]
          rw [this]; exact W.add_mem ih₁ ih₂
      | smul c B _ ihB =>
          have : (WithLp.toLp 2 fun q : D × D => ∑ k : D, (c • B) q.1 k * (ψSec s).vec (k, q.2)) =
              c • (WithLp.toLp 2 fun q : D × D => ∑ k : D, B q.1 k * (ψSec s).vec (k, q.2)) := by
            ext q; simp [Finset.mul_sum, mul_assoc]
          rw [this]; exact W.smul_mem c ihB
    -- Each `(U ⊗ I) |ψSec s⟩⟨ψSec s| (U† ⊗ I)` annihilates `Wᗮ`, hence so does `ρPurSec s x`!
    have hred_orth : ∀ (x : X) (r : ℝ) (v : EuclideanSpace ℂ (D × D)), v ∈ Wᗮ →
        (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) r).m *ᵥ v.ofLp = 0 := by
      intro x r v hv
      rw [reducedDataState_eq_avg, Matrix.smul_mulVec, Matrix.sum_mulVec]
      have hterm : ∀ z : QubitVec m,
          (unitaryEvol (branchH (liftF x) liftR u z) r * (MState.pure (ψSec s)).m *
            (unitaryEvol (branchH (liftF x) liftR u z) r)ᴴ) *ᵥ v.ofLp = 0 := fun z => by
        rw [hU_lift x z r]
        set Uz := unitaryEvol (branchH (F x) R u z) r
        have hUz_u : Uz ∈ Matrix.unitaryGroup D ℂ := unitaryEvol_unitary _ r
        have hpure_eq : Uz ⊗ₖ (1 : Matrix D D ℂ) * (MState.pure (ψSec s)).m * (Uz ⊗ₖ (1 : Matrix D D ℂ))ᴴ =
            (MState.pure (applyLeftToKet Uz hUz_u (ψSec s))).m := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          change (∑ p : D × D, (∑ k : D × D, (Uz a₁ k.1 * (1 : Matrix D D ℂ) b₁ k.2) *
              ((ψSec s).vec k * star ((ψSec s).vec p))) *
            star (Uz a₂ p.1 * (1 : Matrix D D ℂ) b₂ p.2)) =
            (∑ k : D, Uz a₁ k * (ψSec s).vec (k, b₁)) * star (∑ p : D, Uz a₂ p * (ψSec s).vec (p, b₂))
          simp_rw [Fintype.sum_prod_type]
          have hL : ∀ p₁ p₂ : D, ∑ k₁ : D, ∑ k₂ : D, Uz a₁ k₁ * (1 : Matrix D D ℂ) b₁ k₂ *
              ((ψSec s).vec (k₁, k₂) * star ((ψSec s).vec (p₁, p₂))) =
              (∑ k₁ : D, Uz a₁ k₁ * (ψSec s).vec (k₁, b₁)) * star ((ψSec s).vec (p₁, p₂)) := fun p₁ p₂ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp; ring
            · intro k₂ _ hne; simp [Ne.symm hne]
            · simp
          simp_rw [hL, star_sum, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp; ring
          · intro p₂ _ hne; simp [Ne.symm hne]
          · simp
        rw [hpure_eq]
        ext q
        have hket_W : WithLp.toLp 2 (applyLeftToKet Uz hUz_u (ψSec s)).vec ∈ W :=
          hAlg_mem_W Uz (hU_mem x z r)
        have h0 := (Submodule.mem_orthogonal W v).mp hv _ hket_W
        have hdot : ∑ r' : D × D, star ((applyLeftToKet Uz hUz_u (ψSec s)).vec r') * v.ofLp r' = 0 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h0
        change ∑ r' : D × D, (applyLeftToKet Uz hUz_u (ψSec s)).vec q *
          star ((applyLeftToKet Uz hUz_u (ψSec s)).vec r') * v.ofLp r' = 0
        have hfac : ∑ r' : D × D, (applyLeftToKet Uz hUz_u (ψSec s)).vec q *
            star ((applyLeftToKet Uz hUz_u (ψSec s)).vec r') * v.ofLp r' =
            (applyLeftToKet Uz hUz_u (ψSec s)).vec q *
              ∑ r' : D × D, star ((applyLeftToKet Uz hUz_u (ψSec s)).vec r') * v.ofLp r' := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => by ring
        rw [hfac, hdot, mul_zero]
      simp [hterm, smul_zero]
    have hreplay_orth : ∀ (x : X) (v : EuclideanSpace ℂ (D × D)), v ∈ Wᗮ →
        (ρPurSec s x).m *ᵥ v.ofLp = 0 := by
      intro x v hv; ext q
      change ∑ r' : D × D, (∫ t in (0 : ℝ)..1,
        (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m q r') * v.ofLp r' = 0
      have hcont_r : ∀ r' : D × D, Continuous (fun t : ℝ =>
          (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m q r' * v.ofLp r') := fun r' => by
        have h1 : ∀ t, (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m q r' =
            (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
              (mstateConj (unitaryEvol (branchH (liftF x) liftR u z) t) (unitaryEvol_unitary _ t)
                (MState.pure (ψSec s))).m q r' := fun t => by
          rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
        simp_rw [h1]
        refine Continuous.mul (continuous_const.mul (continuous_finsetSum _ fun z _ => ?_)) continuous_const
        exact pair_continuous_mstateConj_entry (branchH (liftF x) liftR u z) _ q r'
      simp_rw [← intervalIntegral.integral_mul_const]
      rw [← intervalIntegral.integral_finsetSum (fun r' _ => (hcont_r r').intervalIntegrable 0 1)]
      have hpt0 : ∀ t : ℝ, ∑ r' : D × D,
          (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m q r' * v.ofLp r' = 0 := fun t =>
        congrFun (hred_orth x t v hv) q
      simp [hpt0]
    have hsupp : ∀ v ∈ Wᗮ, (mixMState p (ρPurSec s)).m *ᵥ v.ofLp = 0 := by
      intro v hv
      change (∑ x : X, ((p x : ℝ) : ℂ) • (ρPurSec s x).m) *ᵥ v.ofLp = 0
      rw [Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun x _ => by rw [Matrix.smul_mulVec, hreplay_orth x v hv, smul_zero]
    have hle := Sᵥₙ_le_log_of_support_dim (mixMState p (ρPurSec s)) W (Nat.one_le_pow _ _ (by norm_num)) hW_dim hsupp
    calc Sᵥₙ (mixMState p (ρPurSec s)) ≤ Real.log ((2 ^ (4 * d) : ℕ) : ℝ) := hle
      _ = Real.log ((2 : ℝ) ^ (4 * d)) := by push_cast; rfl
      _ = ((4 * d : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (4 * d)
      _ = 4 * (d : ℝ) * Real.log 2 := by push_cast; ring
  -- Assemble `ρFull x := cqState pSec (fun s => ρPurSec s x)` and trace out `(Sec, purification)` via SSA!
  let ρFull : X → MState (Sec × (D × D)) := fun x => cqState pSec (fun s => ρPurSec s x)
  have hholevo_full : WUP.WeakMeasurement.holevoInfo p ρFull ≤ 4 * (d : ℝ) * Real.log 2 := by
    have hmix_eq : mixMState p ρFull = cqState pSec (fun s => mixMState p (ρPurSec s)) := by
      apply MState.ext_m; ext ⟨s₁, q₁⟩ ⟨s₂, q₂⟩
      change (∑ x : X, ((p x : ℝ) : ℂ) • blockDiagGen (fun s => ((pSec s : ℝ) : ℂ) • (ρPurSec s x).m)) (s₁, q₁) (s₂, q₂) =
        blockDiagGen (fun s => ((pSec s : ℝ) : ℂ) • (mixMState p (ρPurSec s)).m) (s₁, q₁) (s₂, q₂)
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockDiagGen, Matrix.of_apply]
      by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceIte]
        have hmix_m : (mixMState p (ρPurSec s₁)).m q₁ q₂ = ∑ x : X, ((p x : ℝ) : ℂ) * (ρPurSec s₁ x).m q₁ q₂ := by
          change (∑ x : X, ((p x : ℝ) : ℂ) • (ρPurSec s₁ x).m) q₁ q₂ = _; simp [Matrix.sum_apply, Matrix.smul_apply]
        rw [hmix_m, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      · simp [hs]
    have hS_mix := cqState_Sᵥₙ pSec (fun s => mixMState p (ρPurSec s))
    have hS_x_ge : ∀ x : X, ∑ s : Sec, Real.negMulLog (pSec s : ℝ) ≤ Sᵥₙ (ρFull x) := fun x => by
      rw [cqState_Sᵥₙ pSec (fun s => ρPurSec s x)]
      have hnn : 0 ≤ ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (ρPurSec s x) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (prob_nonneg pSec s) (Sᵥₙ_nonneg _)
      linarith
    have hsum_ge : ∑ s : Sec, Real.negMulLog (pSec s : ℝ) ≤ ∑ x : X, (p x : ℝ) * Sᵥₙ (ρFull x) := by
      calc ∑ s : Sec, Real.negMulLog (pSec s : ℝ)
          = ∑ x : X, (p x : ℝ) * (∑ s : Sec, Real.negMulLog (pSec s : ℝ)) := by
            rw [← Finset.sum_mul, p.normalized, one_mul]
        _ ≤ ∑ x : X, (p x : ℝ) * Sᵥₙ (ρFull x) :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hS_x_ge x) (prob_nonneg p x)
    unfold WUP.WeakMeasurement.holevoInfo
    rw [hmix_eq, hS_mix]
    have hsec_sum : ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (mixMState p (ρPurSec s)) ≤ 4 * (d : ℝ) * Real.log 2 := by
      calc ∑ s : Sec, (pSec s : ℝ) * Sᵥₙ (mixMState p (ρPurSec s))
          ≤ ∑ s : Sec, (pSec s : ℝ) * (4 * (d : ℝ) * Real.log 2) := by
            refine Finset.sum_le_sum fun s _ => ?_
            by_cases hs : 0 < (pSec s : ℝ)
            · exact mul_le_mul_of_nonneg_left (hS_sec s hs) hs.le
            · have hp0 : (pSec s : ℝ) = 0 := le_antisymm (not_lt.mp hs) (prob_nonneg pSec s)
              rw [hp0, zero_mul, zero_mul]
        _ = 4 * (d : ℝ) * Real.log 2 := by rw [← Finset.sum_mul, pSec.normalized, one_mul]
    linarith
  let eDrop : (Sec × (D × D)) ≃ (D × (Sec × D)) :=
    { toFun := fun ⟨s, d₁, d₂⟩ => (d₁, (s, d₂))
      invFun := fun ⟨d₁, s, d₂⟩ => (s, (d₁, d₂))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let ρReord : X → MState (D × (Sec × D)) := fun x => (ρFull x).relabel eDrop.symm
  have htrace_eq : ∀ x : X, (ρReord x).traceRight = ρ_dep x := by
    intro x; apply MState.ext_m; ext a b
    change ∑ sr : Sec × D, (ρFull x).m (sr.1, a, sr.2) (sr.1, b, sr.2) = (ρ_dep x).m a b
    rw [Fintype.sum_prod_type]
    have hsec : ∀ s : Sec,
        ∑ r : D, (ρFull x).m (s, a, r) (s, b, r) =
          (secP s * (WUP.WeakMeasurement.replayState (F x) R u ω).m * secP s) a b := by
      intro s
      have h1 : ∑ r : D, (ρFull x).m (s, a, r) (s, b, r) =
          ((pSec s : ℝ) : ℂ) * ∑ r : D, (ρPurSec s x).m (a, r) (b, r) := by
        change ∑ r : D, blockDiagGen (fun s' : Sec => ((pSec s' : ℝ) : ℂ) • (ρPurSec s' x).m)
          (s, (a, r)) (s, (b, r)) = _
        simp only [blockDiagGen, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [h1]
      -- Pull `∑ r : D` inside `∫ t in 0..1` and `∑ z : QubitVec m`!
      have hcont_r : ∀ r : D, Continuous (fun t : ℝ =>
          (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m (a, r) (b, r)) := fun r => by
        have h2 : ∀ t, (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m (a, r) (b, r) =
            (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
              (mstateConj (unitaryEvol (branchH (liftF x) liftR u z) t) (unitaryEvol_unitary _ t)
                (MState.pure (ψSec s))).m (a, r) (b, r) := fun t => by
          rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
        simp_rw [h2]
        exact continuous_const.mul (continuous_finsetSum _ fun z _ =>
          pair_continuous_mstateConj_entry (branchH (liftF x) liftR u z) _ (a, r) (b, r))
      have htr_int : ∑ r : D, (ρPurSec s x).m (a, r) (b, r) =
          ∫ t in (0 : ℝ)..1, (reducedDataState (F x) R u (ωSec s) t).m a b := by
        change ∑ r : D, ∫ t in (0 : ℝ)..1, (reducedDataState (liftF x) liftR u (MState.pure (ψSec s)) t).m (a, r) (b, r) = _
        rw [← intervalIntegral.integral_finsetSum (fun r _ => (hcont_r r).intervalIntegrable 0 1)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [reducedDataState_eq_avg, reducedDataState_eq_avg]
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hU_lift x z t]
        set Uz := unitaryEvol (branchH (F x) R u z) t
        have hUz_u : Uz ∈ Matrix.unitaryGroup D ℂ := unitaryEvol_unitary _ t
        have htr := congrFun₂ (congrArg MState.m (applyLeftToKet_traceRight Uz hUz_u (ωSec s))) a b
        have hpure_eq : ∀ r : D,
            (Uz ⊗ₖ (1 : Matrix D D ℂ) * (MState.pure (ψSec s)).m * (Uz ⊗ₖ (1 : Matrix D D ℂ))ᴴ) (a, r) (b, r) =
            (MState.pure (applyLeftToKet Uz hUz_u (ψSec s))).m (a, r) (b, r) := fun r => by
          change (∑ p : D × D, (∑ k : D × D, (Uz a k.1 * (1 : Matrix D D ℂ) r k.2) *
              ((ψSec s).vec k * star ((ψSec s).vec p))) *
            star (Uz b p.1 * (1 : Matrix D D ℂ) r p.2)) =
            (∑ k : D, Uz a k * (ψSec s).vec (k, r)) * star (∑ p : D, Uz b p * (ψSec s).vec (p, r))
          simp_rw [Fintype.sum_prod_type]
          have hL : ∀ p₁ p₂ : D, ∑ k₁ : D, ∑ k₂ : D, Uz a k₁ * (1 : Matrix D D ℂ) r k₂ *
              ((ψSec s).vec (k₁, k₂) * star ((ψSec s).vec (p₁, p₂))) =
              (∑ k₁ : D, Uz a k₁ * (ψSec s).vec (k₁, r)) * star ((ψSec s).vec (p₁, p₂)) := fun p₁ p₂ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_eq_single r]; · simp; ring
            · intro k₂ _ hne; simp [Ne.symm hne]
            · simp
          simp_rw [hL, star_sum, star_mul', Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [Finset.sum_eq_single r]; · simp; ring
          · intro p₂ _ hne; simp [Ne.symm hne]
          · simp
        simp_rw [hpure_eq]; exact htr
      rw [htr_int, ← intervalIntegral.integral_const_mul]
      have hcont_ab : ∀ c₁ c₂ : D, Continuous (fun t : ℝ => (reducedDataState (F x) R u ω t).m c₁ c₂) := fun c₁ c₂ => by
        have h2 : ∀ t, (reducedDataState (F x) R u ω t).m c₁ c₂ =
            (((1 : ℝ) / (2 ^ m : ℝ) : ℂ)) * ∑ z : QubitVec m,
              (mstateConj (unitaryEvol (branchH (F x) R u z) t) (unitaryEvol_unitary _ t) ω).m c₁ c₂ := fun t => by
          rw [reducedDataState_eq_avg, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
        simp_rw [h2]
        exact continuous_const.mul (continuous_finsetSum _ fun z _ =>
          pair_continuous_mstateConj_entry (branchH (F x) R u z) _ c₁ c₂)
      have hrhs_int : (secP s * (WUP.WeakMeasurement.replayState (F x) R u ω).m * secP s) a b =
          ∫ t in (0 : ℝ)..1, (secP s * (reducedDataState (F x) R u ω t).m * secP s) a b := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        change ∑ c₂ : D, ∑ c₁ : D, secP s a c₁ * (∫ t in (0 : ℝ)..1, (reducedDataState (F x) R u ω t).m c₁ c₂) * secP s c₂ b = _
        have hstep : ∀ c₂ : D, ∑ c₁ : D, secP s a c₁ * (∫ t in (0 : ℝ)..1, (reducedDataState (F x) R u ω t).m c₁ c₂) * secP s c₂ b =
            ∫ t in (0 : ℝ)..1, ∑ c₁ : D, secP s a c₁ * (reducedDataState (F x) R u ω t).m c₁ c₂ * secP s c₂ b := fun c₂ => by
          have h1 : ∀ c₁ : D, secP s a c₁ * (∫ t in (0 : ℝ)..1, (reducedDataState (F x) R u ω t).m c₁ c₂) * secP s c₂ b =
              ∫ t in (0 : ℝ)..1, secP s a c₁ * (reducedDataState (F x) R u ω t).m c₁ c₂ * secP s c₂ b := fun c₁ => by
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
          simp_rw [h1]
          exact (intervalIntegral.integral_finsetSum fun c₁ _ =>
            ((continuous_const.mul (hcont_ab c₁ c₂)).mul continuous_const).intervalIntegrable 0 1).symm
        simp_rw [hstep]
        exact (intervalIntegral.integral_finsetSum fun c₂ _ =>
          (continuous_finsetSum _ fun c₁ _ =>
            (continuous_const.mul (hcont_ab c₁ c₂)).mul continuous_const).intervalIntegrable 0 1).symm
      rw [hrhs_int]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hmat : ((pSec s : ℝ) : ℂ) • (reducedDataState (F x) R u (ωSec s) t).m =
          secP s * (reducedDataState (F x) R u ω t).m * secP s := by
        rw [reducedDataState_eq_avg, reducedDataState_eq_avg, smul_comm, Finset.smul_sum,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        set Uz := unitaryEvol (branchH (F x) R u z) t
        have hcommU : Uz * secP s = secP s * Uz := inPairPauliSubalg_comm_sectorProj P_all (hU_mem x z t) s.1 s.2
        have hcommU' : Uzᴴ * secP s = secP s * Uzᴴ := by
          have h := congrArg Matrix.conjTranspose hcommU
          simpa [Matrix.conjTranspose_mul, (hsecP_H s).eq] using h.symm
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hωSec_mul s]
        calc Uz * (secP s * ω.m * secP s) * Uzᴴ
            = (Uz * secP s) * ω.m * (secP s * Uzᴴ) := by simp only [Matrix.mul_assoc]
          _ = (secP s * Uz) * ω.m * (Uzᴴ * secP s) := by rw [hcommU, ← hcommU']
          _ = secP s * (Uz * ω.m * Uzᴴ) * secP s := by simp only [Matrix.mul_assoc]
      exact congrFun₂ hmat a b
    simp_rw [hsec]
    change ∑ s : Sec, (secP s * (WUP.WeakMeasurement.replayState (F x) R u ω).m * secP s) a b =
      (∑ s : Sec, secP s * (WUP.WeakMeasurement.replayState (F x) R u ω).m * secP s) a b
    simp [Matrix.sum_apply]
  have hcq_trace : (cqState p ρReord).assoc'.traceRight = cqState p ρ_dep := by
    apply MState.ext_m; ext ⟨x₁, a⟩ ⟨x₂, b⟩
    change ∑ sr : Sec × D, blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρReord x).m)
      (x₁, (a, sr)) (x₂, (b, sr)) =
      blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ_dep x).m) (x₁, a) (x₂, b)
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [blockDiagGen, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      congr 1; exact congrFun₂ (congrArg MState.m (htrace_eq x₁)) a b
    · simp [blockDiagGen, hx]
  have hcq_reord_mi : qMutualInfo (cqState p ρReord) = WUP.WeakMeasurement.holevoInfo p ρFull := by
    rw [qMutualInfo_cqState_eq_holevoInfo]
    unfold WUP.WeakMeasurement.holevoInfo
    have hmix_reord : mixMState p ρReord = (mixMState p ρFull).relabel eDrop.symm := by
      apply MState.ext_m; ext a' b'
      change (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m.submatrix eDrop.symm eDrop.symm) a' b' =
        (∑ x : X, ((p x : ℝ) : ℂ) • (ρFull x).m) (eDrop.symm a') (eDrop.symm b')
      simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply]
    rw [hmix_reord, Sᵥₙ_relabel]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [show ρReord x = (ρFull x).relabel eDrop.symm from rfl, Sᵥₙ_relabel]
  have hssa := qMutualInfo_strong_subadditivity (cqState p ρReord)
  rw [hcq_trace, hcq_reord_mi, qMutualInfo_cqState_eq_holevoInfo] at hssa
  exact hssa.trans hholevo_full

end PairNoCapHolevo

/-! ## Section 4.2: Two-Copy Empirical-Square Saved Circuits & Two-Turn Transition -/

section PairOneTransition

private def probMix {L : ℕ} {α : Type} [Fintype α]
    (w : ProbDistribution (Fin L)) (Qs : Fin L → ProbDistribution α) : ProbDistribution α :=
  ProbDistribution.mk'
    (fun a => ∑ l : Fin L, (w l : ℝ) * (Qs l a : ℝ))
    (fun a => Finset.sum_nonneg fun l _ => mul_nonneg (prob_nonneg w l) (prob_nonneg (Qs l) a))
    (by
      rw [Finset.sum_comm]
      have h1 : ∀ l : Fin L, ∑ a : α, (w l : ℝ) * (Qs l a : ℝ) = (w l : ℝ) := fun l => by
        rw [← Finset.mul_sum, (Qs l).normalized, mul_one]
      simp_rw [h1]; exact w.normalized)

private lemma probMix_apply {L : ℕ} {α : Type} [Fintype α]
    (w : ProbDistribution (Fin L)) (Qs : Fin L → ProbDistribution α) (a : α) :
    (probMix w Qs a : ℝ) = ∑ l : Fin L, (w l : ℝ) * (Qs l a : ℝ) := rfl

private lemma probExpect_mix {L : ℕ} {α : Type} [Fintype α]
    (w : ProbDistribution (Fin L)) (Qs : Fin L → ProbDistribution α) (f : α → ℝ) :
    probExpect (probMix w Qs) f = ∑ l : Fin L, (w l : ℝ) * probExpect (Qs l) f := by
  unfold probExpect
  simp_rw [probMix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

private lemma convexMixPOVM_measure_eq_probMix {L : ℕ} {Y d : Type} [Fintype Y] [Fintype d] [DecidableEq d]
    (w : ProbDistribution (Fin L)) (Λ : Fin L → POVM Y d) (ω : MState d) :
    (convexMixPOVM w Λ).measure ω = probMix w (fun l => (Λ l).measure ω) := by
  ext y; exact convexMixPOVM_measure w Λ ω y

/-- Convex-mixture inequality for `signFullMean` squared (`E_Q[(E_Q[Y_i | Y_{-i}])^2] ≤ ∑_l w_l E_{Q_l}[(E_{Q_l}[Y_i | Y_{-i}])^2]`):
    immediate from Cauchy-Schwarz on the conditional expectations! -/
lemma signFullMean_convexMix_sq_le {L m : ℕ} (w : ProbDistribution (Fin L))
    (Qs : Fin L → ProbDistribution (Fin m → Bool)) (i : Fin m) :
    let Q := probMix w Qs
    probExpect Q (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2) ≤
      ∑ l : Fin L, (w l : ℝ) * probExpect (Qs l) (fun y => (signFullMean (Qs l) i (fun r => y r.1)) ^ 2) := by
  intro Q
  let eB : Bool × ({j : Fin m // j ≠ i} → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ⟨b, yr⟩ j => if h : j = i then b else yr ⟨j, h⟩
      invFun := fun y => (y i, fun r => y r.1)
      left_inv := fun ⟨b, yr⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj])
      right_inv := fun y => funext fun j => by by_cases hj : j = i <;> simp [hj] }
  have hrew : ∀ (R : ProbDistribution (Fin m → Bool)),
      probExpect R (fun y => (signFullMean R i (fun r => y r.1)) ^ 2) =
        ∑ yr : {j : Fin m // j ≠ i} → Bool,
          let pt : ℝ := (R (eB (true, yr)) : ℝ)
          let pf : ℝ := (R (eB (false, yr)) : ℝ)
          if pt + pf = 0 then 0 else (pt - pf) ^ 2 / (pt + pf) := fun R => by
    unfold probExpect
    rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun yr _ => ?_
    rw [Fintype.sum_bool]
    have hrest : ∀ b : Bool, (fun r : {j : Fin m // j ≠ i} => eB (b, yr) r.1) = yr := fun b =>
      funext fun ⟨j, hj⟩ => by simp [eB, hj]
    dsimp only
    rw [hrest true, hrest false]
    set pt : ℝ := (R (eB (true, yr)) : ℝ)
    set pf : ℝ := (R (eB (false, yr)) : ℝ)
    by_cases h0 : pt + pf = 0
    · have hpt0 : pt = 0 := by linarith [prob_nonneg R (eB (true, yr)), prob_nonneg R (eB (false, yr))]
      have hpf0 : pf = 0 := by linarith
      simp [hpt0, hpf0]
    · simp only [h0, ↓reduceIte]
      have hsfm : signFullMean R i yr = (pt - pf) / (pt + pf) := by
        unfold signFullMean
        change (if pf + pt = 0 then 0 else (pt - pf) / (pf + pt)) = _
        rw [add_comm pf pt, ite_eq_right h0]
      rw [hsfm]; field_simp [h0]
  rw [hrew Q]
  simp_rw [hrew, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun yr _ => ?_
  let pt_l : Fin L → ℝ := fun l => (Qs l (eB (true, yr)) : ℝ)
  let pf_l : Fin L → ℝ := fun l => (Qs l (eB (false, yr)) : ℝ)
  have hpt_eq : (Q (eB (true, yr)) : ℝ) = ∑ l : Fin L, (w l : ℝ) * pt_l l := rfl
  have hpf_eq : (Q (eB (false, yr)) : ℝ) = ∑ l : Fin L, (w l : ℝ) * pf_l l := rfl
  rw [hpt_eq, hpf_eq]
  set P_tot : ℝ := (∑ l : Fin L, (w l : ℝ) * pt_l l) + (∑ l : Fin L, (w l : ℝ) * pf_l l)
  by_cases h0 : P_tot = 0
  · simp only [h0, ↓reduceIte]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (prob_nonneg w l) (by
      split_ifs; · exact le_rfl
      · exact div_nonneg (sq_nonneg _) (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))
  · simp only [h0, ↓reduceIte]
    have hP_pos : 0 < P_tot := lt_of_le_of_ne
      (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (prob_nonneg w l) (prob_nonneg _ _))
        (Finset.sum_nonneg fun l _ => mul_nonneg (prob_nonneg w l) (prob_nonneg _ _))) (Ne.symm h0)
    rw [div_le_iff₀ hP_pos]
    let a_l : Fin L → ℝ := fun l => Real.sqrt ((w l : ℝ) * (pt_l l + pf_l l))
    let b_l : Fin L → ℝ := fun l =>
      if pt_l l + pf_l l = 0 then 0 else Real.sqrt (w l : ℝ) * (pt_l l - pf_l l) / Real.sqrt (pt_l l + pf_l l)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a_l b_l
    have hL_eq : ∑ l : Fin L, a_l l * b_l l =
        (∑ l : Fin L, (w l : ℝ) * pt_l l) - (∑ l : Fin L, (w l : ℝ) * pf_l l) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [a_l, b_l]
      have hw_nn : 0 ≤ (w l : ℝ) := prob_nonneg w l
      have hsum_nn : 0 ≤ pt_l l + pf_l l := add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)
      by_cases hl0 : pt_l l + pf_l l = 0
      · have hpt0 : pt_l l = 0 := by linarith [prob_nonneg (Qs l) (eB (true, yr)), prob_nonneg (Qs l) (eB (false, yr))]
        have hpf0 : pf_l l = 0 := by linarith
        simp [hpt0, hpf0]
      · simp only [hl0, ↓reduceIte]
        have hs_pos : 0 < Real.sqrt (pt_l l + pf_l l) := Real.sqrt_pos.mpr (lt_of_le_of_ne hsum_nn (Ne.symm hl0))
        rw [Real.sqrt_mul hw_nn]
        field_simp [hs_pos.ne']
        rw [Real.sq_sqrt hw_nn]; ring
    have hA_eq : ∑ l : Fin L, a_l l ^ 2 = P_tot := by
      have h1 : ∀ l : Fin L, a_l l ^ 2 = (w l : ℝ) * pt_l l + (w l : ℝ) * pf_l l := fun l => by
        dsimp only [a_l]
        rw [Real.sq_sqrt (mul_nonneg (prob_nonneg w l) (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)))]
        ring
      simp_rw [h1, Finset.sum_add_distrib]; rfl
    have hB_eq : ∑ l : Fin L, b_l l ^ 2 =
        ∑ l : Fin L, (w l : ℝ) * (if pt_l l + pf_l l = 0 then 0 else (pt_l l - pf_l l) ^ 2 / (pt_l l + pf_l l)) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [b_l]
      have hw_nn : 0 ≤ (w l : ℝ) := prob_nonneg w l
      have hsum_nn : 0 ≤ pt_l l + pf_l l := add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)
      by_cases hl0 : pt_l l + pf_l l = 0
      · simp [hl0]
      · simp only [hl0, ↓reduceIte, div_pow, mul_pow, Real.sq_sqrt hw_nn, Real.sq_sqrt hsum_nn]
        ring
    rw [hL_eq, hA_eq, hB_eq, mul_comm] at hcs
    exact hcs

/-- Bound on `probExpect ((pairWeakMeasPOVM F R u).measure ω)` of `signFullMean^2` via `lem_conservation_cond_spin` at `c = 0`! -/
lemma pairWeakMeasPOVM_signFullMean_sq_le {m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin m → HermitianMat d ℂ) (hR : ∀ i, ‖(R i).mat‖ ≤ 1 / 2)
    {u : ℝ} (hu : 0 ≤ u) (ω : MState d) (i : Fin m) :
    let Q := probMap (fun y : QubitVec m => fun j : Fin m => boolToQubit.symm (y j))
      ((pairWeakMeasPOVM F R u).measure ω)
    probExpect Q (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2) ≤ u ^ 2 := by
  intro Q
  let Q_raw := (probeYPOVM m d).measure (weakMeasState F R u ω 1)
  let phi : QubitVec m ≃ (Fin m → Bool) :=
    { toFun := fun y j => boolToQubit.symm (y j)
      invFun := fun s j => boolToQubit (s j)
      left_inv := fun y => funext fun j => by simp
      right_inv := fun s => funext fun j => by simp }
  have hQ_eq : Q = probMap phi Q_raw := by
    dsimp only [Q, Q_raw, phi]; rw [pairWeakMeasPOVM_measure]; rfl
  have hmap_val : ∀ s : Fin m → Bool, (Q s : ℝ) = (Q_raw (phi.symm s) : ℝ) := fun s => by
    rw [hQ_eq, probMap_apply, Finset.sum_eq_single (phi.symm s)]
    · intro y hy hne; exfalso; apply hne
      exact phi.injective ((Finset.mem_filter.mp hy).2.trans (phi.apply_symm_apply s).symm)
    · intro hnot; exfalso; apply hnot; simp
  let eY : Qubit × ({j : Fin m // j ≠ i} → Qubit) ≃ QubitVec m :=
    { toFun := fun qr => insertBit i qr.1 qr.2
      invFun := fun y => (y i, fun j => y j.1)
      left_inv := fun ⟨b₀, yr⟩ => Prod.ext (by simp [insertBit]) (funext fun ⟨j, hj⟩ => by simp [insertBit, hj])
      right_inv := fun y => funext fun j => by
        by_cases hj : j = i
        · subst hj; simp [insertBit]
        · simp [insertBit, hj] }
  have hsfm : ∀ (b₀ : Qubit) (y_rest : {j : Fin m // j ≠ i} → Qubit),
      signFullMean Q i (fun r => phi (insertBit i b₀ y_rest) r.1) =
        probeYCondMean F R u ω i y_rest := fun b₀ y_rest => by
    have hinv : ∀ b_bool : Bool,
        phi.symm (fun j => if h : j = i then b_bool else phi (insertBit i b₀ y_rest) j) =
          insertBit i (boolToQubit b_bool) y_rest := fun b_bool => by
      funext j; dsimp only [phi, Equiv.coe_fn_symm_mk]
      by_cases hj : j = i
      · subst hj; simp [insertBit]
      · simp [insertBit, hj]
    unfold signFullMean probeYCondMean probeYOtherProb
    simp_rw [hmap_val, hinv, probeYProb_eq_povm]
    have hT : boolToQubit true = (0 : Qubit) := rfl
    have hF : boolToQubit false = (1 : Qubit) := rfl
    rw [hT, hF]
    set p0 := (Q_raw (insertBit i 0 y_rest) : ℝ)
    set p1 := (Q_raw (insertBit i 1 y_rest) : ℝ)
    change (if p1 + p0 = 0 then 0 else (p0 - p1) / (p1 + p0)) = if p0 + p1 = 0 then 0 else (p0 - p1) / (p0 + p1)
    rw [add_comm p1 p0]
  have hcond_eq : probExpect Q (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2) =
      ∑ y_rest : {j : Fin m // j ≠ i} → Qubit,
        probeYOtherProb F R u ω i y_rest * (probeYCondMean F R u ω i y_rest) ^ 2 := by
    have hpm : probExpect Q (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2) =
        probExpect Q_raw (fun x => (signFullMean Q i (fun r => phi x r.1)) ^ 2) := by
      rw [← probExpect_map phi Q_raw (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2)]
      congr 1
    rw [hpm]; unfold probExpect
    rw [← Equiv.sum_comp eY, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y_rest _ => ?_
    rw [Fin.sum_univ_two]
    change (Q_raw (insertBit i 0 y_rest) : ℝ) * (signFullMean Q i (fun r => phi (insertBit i 0 y_rest) r.1)) ^ 2 +
      (Q_raw (insertBit i 1 y_rest) : ℝ) * (signFullMean Q i (fun r => phi (insertBit i 1 y_rest) r.1)) ^ 2 = _
    rw [hsfm 0 y_rest, hsfm 1 y_rest, ← add_mul]
    unfold probeYOtherProb; simp_rw [probeYProb_eq_povm]; rfl
  rw [hcond_eq]
  have hcs := lem_conservation_cond_spin F R hu ω (fun _ => (0 : ℝ)) i
  simp only [mul_zero, Real.sin_zero, sub_zero, zero_smul] at hcs
  have hsq_le : (WUP.WeakMeasurement.replayState F R u ω).exp_val (R i ^ 2) ≤ 1 / 4 := by
    have h1 := (exp_val_sq_bounds (WUP.WeakMeasurement.replayState F R u ω) (R i)).2
    have h2 := hR i
    nlinarith [norm_nonneg (R i).mat]
  exact hcs.trans (by nlinarith [sq_nonneg u])

/-- Saved two-copy training mixture (`Turn 1`, `pairTestOp`, `2 n + m` live qubits, `B = 2`). -/
structure PairTrainCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  u : ℝ
  hu_pos : 0 < u
  L_mix : ℕ
  weights : ProbDistribution (Fin L_mix)
  fields : Fin L_mix → HermitianMat (QubitVec n × QubitVec n) ℂ

namespace PairTrainCircuit

def readoutPOVM {n m : ℕ} (C : PairTrainCircuit n m) : POVM (QubitVec m) (QubitVec n × QubitVec n) :=
  convexMixPOVM C.weights fun l =>
    pairWeakMeasPOVM (C.fields l) (fun i => pairTestOp (C.P_pos i)) C.u

/-- Single 2-copy readout shot (`2` copies, `2 n + m` live qubits). -/
def readoutProto {n m : ℕ} (C : PairTrainCircuit n m) : AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  twoCopyStep C.readoutPOVM

lemma readoutProto_copies {n m : ℕ} (C : PairTrainCircuit n m)
    (τ : AdaptiveBatchProtocol.Transcript C.readoutProto) :
    AdaptiveBatchProtocol.transcriptCopies τ = 2 :=
  twoCopyStep_copies C.readoutPOVM τ

lemma readoutProto_outputLaw {n m : ℕ} (C : PairTrainCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) =
      C.readoutPOVM.measure (ρ ⊗ᴹ ρ) :=
  twoCopyStep_outputLaw C.readoutPOVM ρ

/-- True normalized mean `h̄_tr i = E[Y_i] / (2 u)` of `C.readoutProto` on `ρ ⊗ ρ`. -/
def hMean {n m : ℕ} (C : PairTrainCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) : ℝ :=
  (∑ l : Fin C.L_mix, (C.weights l : ℝ) *
    probeYMean (C.fields l) (fun j => pairTestOp (C.P_pos j)) C.u (ρ ⊗ᴹ ρ) i) / (2 * C.u)

lemma probExpect_readout {n m : ℕ} (C : PairTrainCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) :
    probExpect (C.readoutPOVM.measure (ρ ⊗ᴹ ρ)) (fun y => WUP.WeakMeasurement.qubitSign (y i) / (2 * C.u)) =
      C.hMean ρ i := by
  unfold readoutPOVM hMean
  rw [convexMixPOVM_measure_eq_probMix, probExpect_mix]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairWeakMeasPOVM_measure, mul_div_assoc]
  congr 1
  unfold probExpect
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [probeYMean_eq_sum]
  refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring

/-- Hoeffding tail on `V = pauliV a E` fresh 2-copy shots (`u = pauliC1 * a`):
    `P(|ĥ_tr i - h̄_tr i| > a / 8) ≤ 2 * exp(-128 * E)`! -/
lemma readoutProto_hoeffding {n m : ℕ} (C : PairTrainCircuit n m) (ρ : MState (QubitVec n))
    {a : ℝ} (ha : 0 < a) (hu_eq : C.u = pauliC1 * a) {E : ℕ} (_hE : 1 ≤ E) (i : Fin m) :
    let V := pauliV a E
    probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat V C.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun ys => a / 8 < |(V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i|) ≤
      2 * Real.exp (-128 * (E : ℝ)) := by
  intro V
  have hV_pos : 0 < V := le_max_left 1 _
  have hV_rpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hV_ge : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (V : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
  rw [protoRepeat_outputLaw]
  simp_rw [C.readoutProto_outputLaw]
  let f : Fin V → QubitVec m → ℝ := fun _ y => WUP.WeakMeasurement.qubitSign (y i) / (2 * C.u)
  have hf_bd : ∀ (s : Fin V) (y : QubitVec m), -(1 / (2 * C.u)) ≤ f s y ∧ f s y ≤ 1 / (2 * C.u) := fun _ y => by
    dsimp only [f, WUP.WeakMeasurement.qubitSign]
    have h2u : 0 < 2 * C.u := mul_pos two_pos C.hu_pos
    have hpos : 0 < 1 / (2 * C.u) := div_pos one_pos h2u
    split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · rw [neg_div]; exact ⟨le_rfl, by linarith⟩
  have hsum_var : ∑ _s : Fin V, (1 / (2 * C.u) - -(1 / (2 * C.u))) ^ 2 = (V : ℝ) / C.u ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hu_ne : C.u ≠ 0 := C.hu_pos.ne'
    field_simp [hu_ne]; ring
  have hhoef := hoeffding_finset_two_sided (fun _ : Fin V => C.readoutPOVM.measure (ρ ⊗ᴹ ρ)) f
    (fun _ => -(1 / (2 * C.u))) (fun _ => 1 / (2 * C.u)) hf_bd (t := (V : ℝ) * (a / 8))
    (by positivity) (by rw [hsum_var]; have := C.hu_pos; positivity)
  have hsub : ∀ ys : Fin V → QubitVec m,
      a / 8 < |(V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i| →
      (V : ℝ) * (a / 8) ≤ |∑ s : Fin V, (f s (ys s) - probExpect (C.readoutPOVM.measure (ρ ⊗ᴹ ρ)) (f s))| := by
    intro ys hlt
    have hμ : ∀ s : Fin V, probExpect (C.readoutPOVM.measure (ρ ⊗ᴹ ρ)) (f s) = C.hMean ρ i :=
      fun _ => C.probExpect_readout ρ i
    simp_rw [hμ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrew : (∑ s : Fin V, f s (ys s)) - (V : ℝ) * C.hMean ρ i =
        (V : ℝ) * ((V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i) := by
      dsimp only [f]; field_simp [hV_rpos.ne']
    rw [hrew, abs_mul, abs_of_pos hV_rpos]
    exact mul_le_mul_of_nonneg_left hlt.le hV_rpos.le
  refine (probEvent_mono _ hsub).trans (hhoef.trans ?_)
  rw [hsum_var]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h1 : -2 * ((V : ℝ) * (a / 8)) ^ 2 / ((V : ℝ) / C.u ^ 2) = -(V : ℝ) * (C.u * a) ^ 2 / 32 := by
    have hu_ne : C.u ≠ 0 := C.hu_pos.ne'
    field_simp [hV_rpos.ne', hu_ne]; ring
  rw [h1, hu_eq]
  have hV_mul : 4096 * (E : ℝ) ≤ (V : ℝ) * ((pauliC1 * a) * a) ^ 2 :=
    (div_le_iff₀ (by have := pauliC1_pos; positivity)).mp hV_ge
  linarith

end PairTrainCircuit

/-- Saved single-copy verification mixture (`Turn 2`, `singleTestOp`, `n + m` live qubits,
    2-copy Bell comparison `2 n + m` live qubits). -/
structure PairVerifCircuit (n m : ℕ) where
  P_pos : Fin m → PauliString n
  u : ℝ
  hu_pos : 0 < u
  L_mix : ℕ
  weights : ProbDistribution (Fin L_mix)
  fields : Fin L_mix → HermitianMat (QubitVec n) ℂ

namespace PairVerifCircuit

def readoutPOVM {n m : ℕ} (C : PairVerifCircuit n m) : POVM (QubitVec m) (QubitVec n) :=
  convexMixPOVM C.weights fun l =>
    pairWeakMeasPOVM (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u

/-- Single 1-copy readout shot (`1` copy, `n + m` live qubits). -/
def readoutProto {n m : ℕ} (C : PairVerifCircuit n m) : AdaptiveBatchProtocol (QubitVec n) (QubitVec m) 2 :=
  singleCopyStep C.readoutPOVM

lemma readoutProto_copies {n m : ℕ} (C : PairVerifCircuit n m)
    (τ : AdaptiveBatchProtocol.Transcript C.readoutProto) :
    AdaptiveBatchProtocol.transcriptCopies τ = 1 :=
  singleCopyStep_copies C.readoutPOVM τ

lemma readoutProto_outputLaw {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw C.readoutProto (AdaptiveBatchProtocol.iidSupply ρ) =
      C.readoutPOVM.measure ρ :=
  singleCopyStep_outputLaw C.readoutPOVM ρ

/-- Replay mixture state `σ = ∑_l w_l replayState (F_l) R' u ρ`. -/
def replayState {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) : MState (QubitVec n) :=
  mixMState C.weights fun l =>
    WUP.WeakMeasurement.replayState (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u ρ

/-- Genuine 2-copy Bell comparison protocol against `C.replayState ρ` (`2` copies, `2 n + m` live qubits). -/
def bellCompareProto {n m : ℕ} (C : PairVerifCircuit n m) :
    AdaptiveBatchProtocol (QubitVec n) (Fin n → Qubit × Qubit) 2 :=
  twoCopyStep (convexMixPOVM C.weights fun l =>
    leftReplayPOVM (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u (bellPOVM n))

lemma bellCompareProto_copies {n m : ℕ} (C : PairVerifCircuit n m)
    (τ : AdaptiveBatchProtocol.Transcript C.bellCompareProto) :
    AdaptiveBatchProtocol.transcriptCopies τ = 2 :=
  twoCopyStep_copies _ τ

lemma bellCompareProto_outputLaw {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) :
    AdaptiveBatchProtocol.outputLaw C.bellCompareProto (AdaptiveBatchProtocol.iidSupply ρ) =
      (bellPOVM n).measure (C.replayState ρ ⊗ᴹ ρ) := by
  unfold bellCompareProto
  rw [twoCopyStep_outputLaw, convexMixPOVM_measure_eq_probMix]
  ext x
  rw [probMix_apply]
  simp_rw [leftReplayPOVM_measure]
  change ∑ l : Fin C.L_mix, (C.weights l : ℝ) *
      Complex.re ((((bellPOVM n).mats x).mat *
        ((WUP.WeakMeasurement.replayState (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u ρ) ⊗ᴹ ρ).m).trace) =
    Complex.re ((((bellPOVM n).mats x).mat * (C.replayState ρ ⊗ᴹ ρ).m).trace)
  have hkron : (C.replayState ρ ⊗ᴹ ρ).m =
      ∑ l : Fin C.L_mix, ((C.weights l : ℝ) : ℂ) •
        ((WUP.WeakMeasurement.replayState (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u ρ) ⊗ᴹ ρ).m := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (C.replayState ρ).m a₁ a₂ * ρ.m b₁ b₂ =
      (∑ l : Fin C.L_mix, ((C.weights l : ℝ) : ℂ) •
        ((WUP.WeakMeasurement.replayState (C.fields l) (fun i => singleTestOp (C.P_pos i)) C.u ρ).m ⊗ₖ ρ.m)) (a₁, b₁) (a₂, b₂)
    rw [PairVerifCircuit.replayState, mixMState_mat]
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hkron, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- True normalized mean `h̄_v i = E[Y_i] / (2 u)` of `C.readoutProto` on `ρ`. -/
def hMean {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) : ℝ :=
  (∑ l : Fin C.L_mix, (C.weights l : ℝ) *
    probeYMean (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.u ρ i) / (2 * C.u)

lemma probExpect_readout {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) :
    probExpect (C.readoutPOVM.measure ρ) (fun y => WUP.WeakMeasurement.qubitSign (y i) / (2 * C.u)) =
      C.hMean ρ i := by
  unfold readoutPOVM hMean
  rw [convexMixPOVM_measure_eq_probMix, probExpect_mix, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pairWeakMeasPOVM_measure, mul_div_assoc]; congr 1
  unfold probExpect
  simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]; congr 1
  rw [probeYMean_eq_sum]
  refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring

/-- Readout bias `|h̄_v i - m̄_v i| ≤ u^2` (from `lem_conservation_readout_bias`). -/
lemma readoutProto_bias {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) :
    |C.hMean ρ i - (C.replayState ρ).exp_val (singleTestOp (C.P_pos i))| ≤ C.u ^ 2 := by
  unfold hMean PairVerifCircuit.replayState
  rw [mixMState_exp_val, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ l : Fin C.L_mix,
      |(C.weights l : ℝ) * probeYMean (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.u ρ i / (2 * C.u) -
        (C.weights l : ℝ) * (WUP.WeakMeasurement.replayState (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.u ρ).exp_val
          (singleTestOp (C.P_pos i))| ≤ (C.weights l : ℝ) * C.u ^ 2 := fun l => by
    rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg (prob_nonneg C.weights l)]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg C.weights l)
    have hb := lem_conservation_readout_bias (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.hu_pos ρ i
      (singleTestOp_opNorm_le (C.P_pos i))
    have hsq : (WUP.WeakMeasurement.replayState (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.u ρ).exp_val
        (singleTestOp (C.P_pos i) ^ 2) ≤ 1 / 4 := by
      rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one]; norm_num
    exact hb.trans (by nlinarith [sq_nonneg C.u])
  exact (Finset.sum_le_sum fun l _ => hterm l).trans (by rw [← Finset.sum_mul, C.weights.normalized, one_mul])

/-- Conditional-spin second moment bound `≤ u^2` for `C.readoutPOVM.measure ρ`. -/
lemma readoutProto_condSpin_sq {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n)) (i : Fin m) :
    let Q := probMap (fun y : QubitVec m => fun j : Fin m => boolToQubit.symm (y j)) (C.readoutPOVM.measure ρ)
    probExpect Q (fun y => (signFullMean Q i (fun r => y r.1)) ^ 2) ≤ C.u ^ 2 := by
  intro Q
  have hmix : Q = probMix C.weights (fun l => probMap (fun y : QubitVec m => fun j : Fin m => boolToQubit.symm (y j))
      ((pairWeakMeasPOVM (C.fields l) (fun j => singleTestOp (C.P_pos j)) C.u).measure ρ)) := by
    dsimp only [Q, readoutPOVM]
    rw [convexMixPOVM_measure_eq_probMix]
    ext s; simp only [probMap_apply, probMix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmix]
  refine (signFullMean_convexMix_sq_le C.weights _ i).trans ?_
  calc ∑ l : Fin C.L_mix, (C.weights l : ℝ) * _
      ≤ ∑ l : Fin C.L_mix, (C.weights l : ℝ) * C.u ^ 2 :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (pairWeakMeasPOVM_signFullMean_sq_le (C.fields l) _ (fun j => singleTestOp_opNorm_le (C.P_pos j))
            C.hu_pos.le ρ i) (prob_nonneg C.weights l)
    _ = C.u ^ 2 := by rw [← Finset.sum_mul, C.weights.normalized, one_mul]

/-- Hoeffding tail on `V = pauliV a E` fresh 1-copy shots (`u = pauliC1 * a`):
    `P(|ĥ_v i - h̄_v i| > a / 8) ≤ 2 * exp(-128 * E)`! -/
lemma readoutProto_hoeffding {n m : ℕ} (C : PairVerifCircuit n m) (ρ : MState (QubitVec n))
    {a : ℝ} (ha : 0 < a) (hu_eq : C.u = pauliC1 * a) {E : ℕ} (_hE : 1 ≤ E) (i : Fin m) :
    let V := pauliV a E
    probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat V C.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
      (fun ys => a / 8 < |(V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i|) ≤
      2 * Real.exp (-128 * (E : ℝ)) := by
  intro V
  have hV_pos : 0 < V := le_max_left 1 _
  have hV_rpos : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV_pos
  have hV_ge : (4096 : ℝ) * (E : ℝ) / ((pauliC1 * a) * a) ^ 2 ≤ (V : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
  rw [protoRepeat_outputLaw]
  simp_rw [C.readoutProto_outputLaw]
  let f : Fin V → QubitVec m → ℝ := fun _ y => WUP.WeakMeasurement.qubitSign (y i) / (2 * C.u)
  have hf_bd : ∀ (s : Fin V) (y : QubitVec m), -(1 / (2 * C.u)) ≤ f s y ∧ f s y ≤ 1 / (2 * C.u) := fun _ y => by
    dsimp only [f, WUP.WeakMeasurement.qubitSign]
    have h2u : 0 < 2 * C.u := mul_pos two_pos C.hu_pos
    have hpos : 0 < 1 / (2 * C.u) := div_pos one_pos h2u
    split_ifs
    · exact ⟨by linarith, le_rfl⟩
    · rw [neg_div]; exact ⟨le_rfl, by linarith⟩
  have hsum_var : ∑ _s : Fin V, (1 / (2 * C.u) - -(1 / (2 * C.u))) ^ 2 = (V : ℝ) / C.u ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hu_ne : C.u ≠ 0 := C.hu_pos.ne'
    field_simp [hu_ne]; ring
  have hhoef := hoeffding_finset_two_sided (fun _ : Fin V => C.readoutPOVM.measure ρ) f
    (fun _ => -(1 / (2 * C.u))) (fun _ => 1 / (2 * C.u)) hf_bd (t := (V : ℝ) * (a / 8))
    (by positivity) (by rw [hsum_var]; have := C.hu_pos; positivity)
  have hsub : ∀ ys : Fin V → QubitVec m,
      a / 8 < |(V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i| →
      (V : ℝ) * (a / 8) ≤ |∑ s : Fin V, (f s (ys s) - probExpect (C.readoutPOVM.measure ρ) (f s))| := by
    intro ys hlt
    have hμ : ∀ s : Fin V, probExpect (C.readoutPOVM.measure ρ) (f s) = C.hMean ρ i :=
      fun _ => C.probExpect_readout ρ i
    simp_rw [hμ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrew : (∑ s : Fin V, f s (ys s)) - (V : ℝ) * C.hMean ρ i =
        (V : ℝ) * ((V : ℝ)⁻¹ * (∑ s : Fin V, WUP.WeakMeasurement.qubitSign (ys s i) / (2 * C.u)) - C.hMean ρ i) := by
      dsimp only [f]; field_simp [hV_rpos.ne']
    rw [hrew, abs_mul, abs_of_pos hV_rpos]
    exact mul_le_mul_of_nonneg_left hlt.le hV_rpos.le
  refine (probEvent_mono _ hsub).trans (hhoef.trans ?_)
  rw [hsum_var]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h1 : -2 * ((V : ℝ) * (a / 8)) ^ 2 / ((V : ℝ) / C.u ^ 2) = -(V : ℝ) * (C.u * a) ^ 2 / 32 := by
    have hu_ne : C.u ≠ 0 := C.hu_pos.ne'
    field_simp [hV_rpos.ne', hu_ne]; ring
  rw [h1, hu_eq]
  have hV_mul : 4096 * (E : ℝ) ≤ (V : ℝ) * ((pauliC1 * a) * a) ^ 2 :=
    (div_le_iff₀ (by have := pauliC1_pos; positivity)).mp hV_ge
  linarith

end PairVerifCircuit

/-- Cold-start zero-field verification circuit at `t₀ = pauliStartStrength H m₀ a`. -/
def pairColdStartCircuit {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a) : PairVerifCircuit n m₀ where
  P_pos := P_pos
  u := pauliStartStrength H m₀ a
  hu_pos := (pauliStartStrength_spec hH hm₀ ha).1
  L_mix := 1
  weights := ProbDistribution.constant (0 : Fin 1)
  fields := fun _ => 0

lemma pairColdStartCircuit_replay_bias {n m₀ : ℕ} (P_pos : Fin m₀ → PauliString n)
    (H : ℕ) (a : ℝ) (hH : 1 ≤ H) (hm₀ : 1 ≤ m₀) (ha : 0 < a)
    (ρ : MState (QubitVec n)) (i : Fin m₀) :
    let C₀ := pairColdStartCircuit P_pos H a hH hm₀ ha
    let b_i := ρ.exp_val (singleTestOp (P_pos i))
    |(C₀.replayState ρ).exp_val (singleTestOp (P_pos i)) - b_i| ≤ 2 * pauliC1 ^ 2 * |b_i| := by
  intro C₀ b_i
  have ht0 := pauliStartStrength_spec hH hm₀ ha
  have hcs := cold_start_pauli_zero_field P_pos
  set t₀ := pauliStartStrength H m₀ a
  have hrep_eq : C₀.replayState ρ = WUP.WeakMeasurement.replayState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ := by
    apply MState.ext_m
    change (mixMState (ProbDistribution.constant (0 : Fin 1))
      (fun _ => WUP.WeakMeasurement.replayState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ)).m = _
    rw [mixMState_mat, Fin.sum_univ_one]
    simp [ProbDistribution.constant]
  rw [hrep_eq]
  -- Evaluate `replayState 0 R t₀ ρ` on `singleTestOp (P_pos i)` using `cold_start_pauli_zero_field`!
  let Φ : ℝ → Matrix (QubitVec n) (QubitVec n) ℂ → Matrix (QubitVec n) (QubitVec n) ℂ :=
    fun lam X => ∑ g : Fin m₀ → Qubit, (((2 ^ m₀ : ℝ)⁻¹ : ℝ) : ℂ) •
      heis (lam • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)) 1 X
  have hred_pauli : ∀ s : ℝ,
      (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) =
        Complex.re (ρ.m * Φ (s * t₀) (pauliMat (P_pos i))).trace := fun s => by
    change Complex.re ((reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).m * pauliMat (P_pos i)).trace = _
    rw [reducedDataState_eq_avg, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have hsm : ((1 : ℝ) / (2 ^ m₀ : ℝ) : ℂ) = (((2 ^ m₀ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
    rw [hsm, Matrix.mul_sum, Matrix.trace_sum]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
    have hbr : s • branchH 0 (fun j => singleTestOp (P_pos j)) t₀ g =
        (s * t₀) • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j) := by
      apply Subtype.ext
      change (s • (0 + ∑ j : Fin m₀, (t₀ * WUP.WeakMeasurement.qubitSign (g j)) • singleTestOp (P_pos j))).mat =
        ((s * t₀) • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)).mat
      simp only [zero_add, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, singleTestOp,
        WUP.WeakMeasurement.qubitSign]
      ext a₁ b₁
      simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> push_cast <;> ring
    have hu_eq : unitaryEvol (branchH 0 (fun j => singleTestOp (P_pos j)) t₀ g) s =
        unitaryEvol ((s * t₀) • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)) 1 := by
      rw [← hbr]
      unfold unitaryEvol
      congr 1; ext a₁ b₁
      simp only [Matrix.smul_apply, HermitianMat.mat_smul, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rw [hu_eq]
    unfold heis
    set U := unitaryEvol ((s * t₀) • ∑ j : Fin m₀, (if g j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) • pauliHerm (P_pos j)) 1
    calc (U * ρ.m * Uᴴ * pauliMat (P_pos i)).trace
        = (U * (ρ.m * (Uᴴ * pauliMat (P_pos i)))).trace := by simp only [Matrix.mul_assoc]
      _ = ((ρ.m * (Uᴴ * pauliMat (P_pos i))) * U).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.m * (Uᴴ * pauliMat (P_pos i) * U)).trace := by simp only [Matrix.mul_assoc]
  have hexp_int : (WUP.WeakMeasurement.replayState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ).exp_val (pauliHerm (P_pos i)) =
      ∫ s in (0 : ℝ)..1, (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) :=
    replayState_exp_val 0 (fun j => singleTestOp (P_pos j)) t₀ ρ (pauliHerm (P_pos i))
  have hsingle_eq : ∀ σ : MState (QubitVec n), σ.exp_val (singleTestOp (P_pos i)) = (1 / 2 : ℝ) * σ.exp_val (pauliHerm (P_pos i)) :=
    fun σ => by unfold singleTestOp; rw [MState.exp_val_smul]
  rw [hsingle_eq, show b_i = (1 / 2 : ℝ) * ρ.exp_val (pauliHerm (P_pos i)) from hsingle_eq ρ,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← mul_assoc, mul_comm (2 * pauliC1 ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hexp_int]
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      |(reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) -
        ρ.exp_val (pauliHerm (P_pos i))| ≤ 2 * pauliC1 ^ 2 * |ρ.exp_val (pauliHerm (P_pos i))| := fun s hs => by
    rw [hred_pauli s]
    obtain ⟨θ, hθ_eq, _, hθ_bd⟩ := hcs.2.1 (P_pos i) (s * t₀)
    have hre_eq : Complex.re (ρ.m * Φ (s * t₀) (pauliMat (P_pos i))).trace =
        θ * ρ.exp_val (pauliHerm (P_pos i)) := by
      have h1 : Φ (s * t₀) (pauliMat (P_pos i)) = (θ : ℂ) • pauliMat (P_pos i) := hθ_eq
      rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
    rw [hre_eq, show θ * ρ.exp_val (pauliHerm (P_pos i)) - ρ.exp_val (pauliHerm (P_pos i)) =
      (θ - 1) * ρ.exp_val (pauliHerm (P_pos i)) by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hs1 : (s * t₀) ^ 2 ≤ t₀ ^ 2 := by
      have hs0 : 0 ≤ s := hs.1; have hs1' : s ≤ 1 := hs.2
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg t₀]
    have hmt : (m₀ : ℝ) * (s * t₀) ^ 2 ≤ pauliC1 ^ 2 := by
      nlinarith [ht0.2.2.2.2.1, Nat.cast_nonneg (α := ℝ) m₀]
    have hnn : 0 ≤ pauliC1 ^ 2 := sq_nonneg _
    have hhalf : 1 / 2 * (m₀ : ℝ) * (s * t₀) ^ 2 = (1 / 2 : ℝ) * ((m₀ : ℝ) * (s * t₀) ^ 2) := by ring
    linarith
  have hcont : Continuous (fun s : ℝ =>
      (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i))) := by
    have h1 : ∀ s : ℝ, (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) =
        Complex.re ((((1 : ℝ) / (2 ^ m₀ : ℝ) : ℝ) : ℂ) * ∑ g : Fin m₀ → Qubit,
          ((mstateConj (unitaryEvol (branchH 0 (fun j => singleTestOp (P_pos j)) t₀ g) s)
            (unitaryEvol_unitary _ s) ρ).m * pauliMat (P_pos i)).trace) := fun s => by
      change Complex.re ((reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).m * pauliMat (P_pos i)).trace = _
      rw [reducedDataState_eq_avg, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      congr 1; congr 1
      simp [Complex.ofReal_pow]
    simp_rw [h1]
    refine Complex.continuous_re.comp (continuous_const.mul (continuous_finsetSum _ fun g _ => ?_))
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact (pair_continuous_mstateConj_entry (branchH 0 (fun j => singleTestOp (P_pos j)) t₀ g) ρ a b).mul continuous_const
  have hsub_int : (∫ s in (0 : ℝ)..1, (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i))) -
      ρ.exp_val (pauliHerm (P_pos i)) =
      ∫ s in (0 : ℝ)..1, ((reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) -
        ρ.exp_val (pauliHerm (P_pos i))) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsub_int]
  have habs := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s : ℝ => (reducedDataState 0 (fun j => singleTestOp (P_pos j)) t₀ ρ s).exp_val (pauliHerm (P_pos i)) -
      ρ.exp_val (pauliHerm (P_pos i)))
    (C := 2 * pauliC1 ^ 2 * |ρ.exp_val (pauliHerm (P_pos i))|)
    (fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      simpa only [Real.norm_eq_abs] using hpt s ⟨hs.1.le, hs.2⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using habs

/-- Bundle of `G` saved verification circuits at common strength `t`. -/
structure PairSavedBundle (n m G : ℕ) where
  t : ℝ
  ht_pos : 0 < t
  P_pos : Fin m → PauliString n
  mGrp : Fin G → ℕ
  circ : ∀ g : Fin G, PairVerifCircuit n (mGrp g)
  grp : Fin m → Fin G
  posInGrp : ∀ i : Fin m, Fin (mGrp (grp i))
  hP_eq : ∀ i : Fin m, (circ (grp i)).P_pos (posInGrp i) = P_pos i
  ht_eq : ∀ g : Fin G, (circ g).u = t
  hG_pos : 1 ≤ G
  hpos_inj : ∀ i₁ i₂ : Fin m, (hg : grp i₁ = grp i₂) →
    hg ▸ posInGrp i₁ = posInGrp i₂ → i₁ = i₂

/-- Output of a single two-turn PairNoCap transition attempt (`app_full_pair.tex:16–45`). -/
structure PairTransitionOut (n m : ℕ) where
  outVerif : PairVerifCircuit n m
  outTrain : PairTrainCircuit n m
  zNew : Fin m → ℝ
  passed : Fin m → Bool
  voteSign : Fin m → Option Bool

/-- Data-processing / Jensen inequality for `signFullMean^2` under independent product-group embedding:
    if `(grp, pos)` injects `Fin m` into `Σ g : Fin G, Fin (mG g)`, then the conditional spin variance
    of coordinate `q` given the other `m - 1` embedded coordinates is at most its conditional spin
    variance given all other coordinates within its own group `grp q`. -/
lemma signFullMean_prod_embed_sq_le {G m : ℕ} {mG : Fin G → ℕ}
    (Ps : ∀ g : Fin G, ProbDistribution (Fin (mG g) → Bool))
    (grp : Fin m → Fin G) (pos : ∀ q : Fin m, Fin (mG (grp q)))
    (hinj : ∀ q₁ q₂ : Fin m, (hg : grp q₁ = grp q₂) → hg ▸ pos q₁ = pos q₂ → q₁ = q₂)
    (q₀ : Fin m) :
    let Q : ProbDistribution (Fin m → Bool) :=
      probMap (fun (trajs : ∀ g : Fin G, Fin (mG g) → Bool) (q : Fin m) => trajs (grp q) (pos q))
        (probProdPi Ps)
    probExpect Q (fun y => (signFullMean Q q₀ (fun r => y r.1)) ^ 2) ≤
      probExpect (Ps (grp q₀)) (fun z => (signFullMean (Ps (grp q₀)) (pos q₀) (fun r => z r.1)) ^ 2) := by
  intro Q
  -- Express both sides as `∑_rest (P(true, rest) - P(false, rest))^2 / (P(true, rest) + P(false, rest))`
  let eB : Bool × ({q : Fin m // q ≠ q₀} → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun ⟨b, yr⟩ q => if h : q = q₀ then b else yr ⟨q, h⟩
      invFun := fun y => (y q₀, fun r => y r.1)
      left_inv := fun ⟨b, yr⟩ => Prod.ext (by simp) (funext fun ⟨q, hq⟩ => by simp [hq])
      right_inv := fun y => funext fun q => by by_cases hq : q = q₀ <;> simp [hq] }
  let g₀ : Fin G := grp q₀
  let p₀ : Fin (mG g₀) := pos q₀
  let eG : Bool × ({p : Fin (mG g₀) // p ≠ p₀} → Bool) ≃ (Fin (mG g₀) → Bool) :=
    { toFun := fun x p => if h : p = p₀ then x.1 else x.2 ⟨p, h⟩
      invFun := fun z => (z p₀, fun r => z r.1)
      left_inv := fun ⟨b, zr⟩ => Prod.ext (by simp) (funext fun ⟨p, hp⟩ => by simp [hp])
      right_inv := fun z => funext fun p => by by_cases hp : p = p₀ <;> simp [hp] }
  -- Fine conditioning space `Fine := ({g : Fin G // g ≠ g₀} → ... ) × ({p : Fin (mG g₀) // p ≠ p₀} → Bool)`
  let Fine := (∀ g : {g : Fin G // g ≠ g₀}, Fin (mG g.1) → Bool) × ({p : Fin (mG g₀) // p ≠ p₀} → Bool)
  let eFull : Bool × Fine ≃ (∀ g : Fin G, Fin (mG g) → Bool) :=
    { toFun := fun x g => if h : g = g₀ then h ▸ eG (x.1, x.2.2) else x.2.1 ⟨g, h⟩
      invFun := fun trajs => (trajs g₀ p₀, fun g => trajs g.1, fun r => trajs g₀ r.1)
      left_inv := fun ⟨b, oth, zr⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [eG]
        · funext ⟨g, hg⟩; simp [hg]
        · funext ⟨p, hp⟩; simp [eG, hp]
      right_inv := fun trajs => funext fun g => by
        by_cases hg : g = g₀
        · subst hg; simp only [↓reduceDIte]; funext p; by_cases hp : p = p₀ <;> simp [eG, hp]
        · simp [hg] }
  -- Map `proj : Fine → ({q : Fin m // q ≠ q₀} → Bool)` independent of `b` (by `hinj`)!
  let proj : Fine → ({q : Fin m // q ≠ q₀} → Bool) := fun f ⟨q, hq⟩ =>
    if hg : grp q = g₀ then f.2 ⟨hg ▸ pos q, fun hc => hq (hinj q q₀ hg hc)⟩
    else f.1 ⟨grp q, hg⟩ (pos q)
  have hemb_eq : ∀ (b : Bool) (f : Fine),
      (fun q : Fin m => eFull (b, f) (grp q) (pos q)) = eB (b, proj f) := fun b f => by
    funext q; by_cases hq : q = q₀
    · subst hq; simp [eFull, eG, eB, g₀, p₀]
    · dsimp only [eB, eFull, proj, Equiv.coe_fn_mk]
      simp only [hq, ↓reduceDIte]
      by_cases hg : grp q = g₀
      · simp only [hg, ↓reduceDIte]
        have hpne : (hg ▸ pos q : Fin (mG g₀)) ≠ p₀ := fun hc => hq (hinj q q₀ hg hc)
        have hstep : ∀ (g' : Fin G) (hg' : g' = g₀) (p' : Fin (mG g'))
            (hne : (hg' ▸ p' : Fin (mG g₀)) ≠ p₀),
            (hg' ▸ eG (b, f.2)) p' = f.2 ⟨hg' ▸ p', hne⟩ := by
          rintro g' rfl p' hne; simp [eG, hne]
        exact hstep (grp q) hg (pos q) hpne
      · simp only [hg, ↓reduceDIte]
  have hQ_val : ∀ (b : Bool) (yr : {q : Fin m // q ≠ q₀} → Bool),
      (Q (eB (b, yr)) : ℝ) = ∑ f ∈ Finset.univ.filter (fun f : Fine => proj f = yr),
        (probProdPi Ps (eFull (b, f)) : ℝ) := fun b yr => by
    dsimp only [Q]; rw [probMap_apply, Finset.sum_filter, ← Equiv.sum_comp eFull]
    have hsplit : ∑ x : Bool × Fine,
          (if (fun q => eFull x (grp q) (pos q)) = eB (b, yr) then (probProdPi Ps (eFull x) : ℝ) else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : Fine => proj f = yr), (probProdPi Ps (eFull (b, f)) : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.sum_filter, Fintype.sum_bool]
      have hiff : ∀ (b' : Bool) (f : Fine),
          ((fun q => eFull (b', f) (grp q) (pos q)) = eB (b, yr)) ↔ (b' = b ∧ proj f = yr) := fun b' f => by
        rw [hemb_eq b' f, eB.injective.eq_iff, Prod.mk.injEq]
      simp_rw [hiff]
      cases b <;> simp
    exact hsplit
  have hprod_factor : ∀ (b : Bool) (f : Fine),
      (probProdPi Ps (eFull (b, f)) : ℝ) =
        (∏ g : {g : Fin G // g ≠ g₀}, (Ps g.1 (f.1 g) : ℝ)) * (Ps g₀ (eG (b, f.2)) : ℝ) := fun b f => by
    rw [probProdPi_apply]
    have hmul := Finset.mul_prod_erase Finset.univ (fun g : Fin G => (Ps g (eFull (b, f) g) : ℝ)) (Finset.mem_univ g₀)
    rw [← hmul, mul_comm]
    congr 1
    · refine Finset.prod_bij (fun g hg => (⟨g, (Finset.mem_erase.mp hg).1⟩ : {g : Fin G // g ≠ g₀}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun g _ => ⟨g.1, Finset.mem_erase.mpr ⟨g.2, Finset.mem_univ _⟩, by ext; rfl⟩)
        (fun g hg => by have hne := (Finset.mem_erase.mp hg).1; simp [eFull, hne])
    · simp [eFull]
  -- Standard `signFullMean^2` rewrite on `Q` and `Ps g₀`
  have hrewQ : probExpect Q (fun y => (signFullMean Q q₀ (fun r => y r.1)) ^ 2) =
      ∑ yr : {q : Fin m // q ≠ q₀} → Bool,
        let pt := (Q (eB (true, yr)) : ℝ)
        let pf := (Q (eB (false, yr)) : ℝ)
        if pt + pf = 0 then 0 else (pt - pf) ^ 2 / (pt + pf) := by
    unfold probExpect; rw [← Equiv.sum_comp eB, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun yr _ => ?_
    rw [Fintype.sum_bool]
    have hr : ∀ b, (fun r : {q : Fin m // q ≠ q₀} => eB (b, yr) r.1) = yr := fun b =>
      funext fun ⟨q, hq⟩ => by simp [eB, hq]
    dsimp only; rw [hr true, hr false]
    set pt := (Q (eB (true, yr)) : ℝ); set pf := (Q (eB (false, yr)) : ℝ)
    by_cases h0 : pt + pf = 0
    · have hpt : pt = 0 := by linarith [prob_nonneg Q (eB (true, yr)), prob_nonneg Q (eB (false, yr))]
      have hpf : pf = 0 := by linarith
      simp [hpt, hpf]
    · simp only [h0, ↓reduceIte]
      have hs : signFullMean Q q₀ yr = (pt - pf) / (pt + pf) := by
        unfold signFullMean
        change (if pf + pt = 0 then 0 else (pt - pf) / (pf + pt)) = _
        rw [add_comm pf pt, ite_eq_right h0]
      rw [hs]; field_simp [h0]
  have hrewG : probExpect (Ps g₀) (fun z => (signFullMean (Ps g₀) p₀ (fun r => z r.1)) ^ 2) =
      ∑ zr : {p : Fin (mG g₀) // p ≠ p₀} → Bool,
        let pt := (Ps g₀ (eG (true, zr)) : ℝ)
        let pf := (Ps g₀ (eG (false, zr)) : ℝ)
        if pt + pf = 0 then 0 else (pt - pf) ^ 2 / (pt + pf) := by
    unfold probExpect; rw [← Equiv.sum_comp eG, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun zr _ => ?_
    rw [Fintype.sum_bool]
    have hr : ∀ b, (fun r : {p : Fin (mG g₀) // p ≠ p₀} => eG (b, zr) r.1) = zr := fun b =>
      funext fun ⟨p, hp⟩ => by simp [eG, hp]
    dsimp only; rw [hr true, hr false]
    set pt := (Ps g₀ (eG (true, zr)) : ℝ); set pf := (Ps g₀ (eG (false, zr)) : ℝ)
    by_cases h0 : pt + pf = 0
    · have hpt : pt = 0 := by linarith [prob_nonneg (Ps g₀) (eG (true, zr)), prob_nonneg (Ps g₀) (eG (false, zr))]
      have hpf : pf = 0 := by linarith
      simp [hpt, hpf]
    · simp only [h0, ↓reduceIte]
      have hs : signFullMean (Ps g₀) p₀ zr = (pt - pf) / (pt + pf) := by
        unfold signFullMean
        change (if pf + pt = 0 then 0 else (pt - pf) / (pf + pt)) = _
        rw [add_comm pf pt, ite_eq_right h0]
      rw [hs]; field_simp [h0]
  rw [hrewQ, hrewG]
  -- Apply Cauchy-Schwarz on each fiber `proj f = yr`!
  have hfiber : ∀ yr : {q : Fin m // q ≠ q₀} → Bool,
      (let pt := (Q (eB (true, yr)) : ℝ); let pf := (Q (eB (false, yr)) : ℝ);
        if pt + pf = 0 then 0 else (pt - pf) ^ 2 / (pt + pf)) ≤
      ∑ f ∈ Finset.univ.filter (fun f : Fine => proj f = yr),
        let pt_f := (probProdPi Ps (eFull (true, f)) : ℝ)
        let pf_f := (probProdPi Ps (eFull (false, f)) : ℝ)
        if pt_f + pf_f = 0 then 0 else (pt_f - pf_f) ^ 2 / (pt_f + pf_f) := fun yr => by
    dsimp only
    rw [hQ_val true yr, hQ_val false yr]
    set S := Finset.univ.filter (fun f : Fine => proj f = yr)
    set pt := ∑ f ∈ S, (probProdPi Ps (eFull (true, f)) : ℝ)
    set pf := ∑ f ∈ S, (probProdPi Ps (eFull (false, f)) : ℝ)
    by_cases h0 : pt + pf = 0
    · simp only [h0, ↓reduceIte]
      exact Finset.sum_nonneg fun f _ => by
        split_ifs; · exact le_rfl
        · exact div_nonneg (sq_nonneg _) (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    · simp only [h0, ↓reduceIte]
      have hpos : 0 < pt + pf := lt_of_le_of_ne
        (add_nonneg (Finset.sum_nonneg fun _ _ => prob_nonneg _ _) (Finset.sum_nonneg fun _ _ => prob_nonneg _ _)) (Ne.symm h0)
      rw [div_le_iff₀ hpos]
      let af : Fine → ℝ := fun f => Real.sqrt ((probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ))
      let bf : Fine → ℝ := fun f =>
        if (probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ) = 0 then 0
        else ((probProdPi Ps (eFull (true, f)) : ℝ) - (probProdPi Ps (eFull (false, f)) : ℝ)) / af f
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S af bf
      have hL : ∑ f ∈ S, af f * bf f = pt - pf := by
        rw [show pt - pf = ∑ f ∈ S, ((probProdPi Ps (eFull (true, f)) : ℝ) - (probProdPi Ps (eFull (false, f)) : ℝ)) from
          (Finset.sum_sub_distrib _ _).symm]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only [af, bf]
        by_cases hf0 : (probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ) = 0
        · have h1 : (probProdPi Ps (eFull (true, f)) : ℝ) = 0 := by linarith [prob_nonneg (probProdPi Ps) (eFull (true, f)), prob_nonneg (probProdPi Ps) (eFull (false, f))]
          have h2 : (probProdPi Ps (eFull (false, f)) : ℝ) = 0 := by linarith
          simp [h1, h2]
        · simp only [hf0, ↓reduceIte]
          have hfp : 0 < Real.sqrt ((probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ)) :=
            Real.sqrt_pos.mpr (lt_of_le_of_ne (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _)) (Ne.symm hf0))
          field_simp [hfp.ne']
      have hA : ∑ f ∈ S, af f ^ 2 = pt + pf := by
        rw [show pt + pf = ∑ f ∈ S, ((probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ)) from
          (Finset.sum_add_distrib).symm]
        refine Finset.sum_congr rfl fun f _ => Real.sq_sqrt (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
      have hB : ∑ f ∈ S, bf f ^ 2 = ∑ f ∈ S,
          if (probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ) = 0 then 0
          else ((probProdPi Ps (eFull (true, f)) : ℝ) - (probProdPi Ps (eFull (false, f)) : ℝ)) ^ 2 /
            ((probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ)) := by
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp only [af, bf]
        by_cases hf0 : (probProdPi Ps (eFull (true, f)) : ℝ) + (probProdPi Ps (eFull (false, f)) : ℝ) = 0
        · simp [hf0]
        · simp only [hf0, ↓reduceIte, div_pow, Real.sq_sqrt (add_nonneg (prob_nonneg _ _) (prob_nonneg _ _))]
      rw [hL, hA, hB, mul_comm] at hcs; exact hcs
  refine (Finset.sum_le_sum fun yr _ => hfiber yr).trans_eq ?_
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Fine))
    (t := (Finset.univ : Finset ({q : Fin m // q ≠ q₀} → Bool))) (g := proj)
    (f := fun f : Fine =>
      let pt_f := (probProdPi Ps (eFull (true, f)) : ℝ)
      let pf_f := (probProdPi Ps (eFull (false, f)) : ℝ)
      if pt_f + pf_f = 0 then 0 else (pt_f - pf_f) ^ 2 / (pt_f + pf_f))
    (fun _ _ => Finset.mem_univ _)
  rw [hfib_sum]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (oth : ∀ g : {g : Fin G // g ≠ g₀}, Fin (mG g.1) → Bool)
      (zr : {p : Fin (mG g₀) // p ≠ p₀} → Bool),
      (let pt_f := (probProdPi Ps (eFull (true, (oth, zr))) : ℝ)
       let pf_f := (probProdPi Ps (eFull (false, (oth, zr))) : ℝ)
       if pt_f + pf_f = 0 then 0 else (pt_f - pf_f) ^ 2 / (pt_f + pf_f)) =
      (∏ g : {g : Fin G // g ≠ g₀}, (Ps g.1 (oth g) : ℝ)) *
        (let pt := (Ps g₀ (eG (true, zr)) : ℝ); let pf := (Ps g₀ (eG (false, zr)) : ℝ)
         if pt + pf = 0 then 0 else (pt - pf) ^ 2 / (pt + pf)) := fun oth zr => by
    dsimp only; rw [hprod_factor true (oth, zr), hprod_factor false (oth, zr)]
    set c := ∏ g : {g : Fin G // g ≠ g₀}, (Ps g.1 (oth g) : ℝ)
    set pt := (Ps g₀ (eG (true, zr)) : ℝ); set pf := (Ps g₀ (eG (false, zr)) : ℝ)
    by_cases hc : c = 0
    · simp [hc]
    · by_cases h0 : pt + pf = 0
      · have h1 : c * pt + c * pf = 0 := by rw [← mul_add, h0, mul_zero]
        simp [h0, h1]
      · have h1 : c * pt + c * pf ≠ 0 := by
          intro h; apply h0; exact mul_left_cancel₀ hc (by linarith [show c * (pt + pf) = c * pt + c * pf by ring])
        simp only [h0, h1, ↓reduceIte]; field_simp [hc, h0, h1]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  have hoth_sum : ∑ oth : ∀ g : {g : Fin G // g ≠ g₀}, Fin (mG g.1) → Bool,
      ∏ g : {g : Fin G // g ≠ g₀}, (Ps g.1 (oth g) : ℝ) = 1 := by
    rw [← Fintype.prod_sum (fun (g : {g : Fin G // g ≠ g₀}) (v : Fin (mG g.1) → Bool) => (Ps g.1 v : ℝ))]
    refine Finset.prod_eq_one fun g _ => (Ps g.1).normalized
  rw [hoth_sum, one_mul]

/-- Prefix coincidence of `rotP`, `rotp`, `pathGram`, `pathCoeff`, `pathPred` between `g = 1` and `g = 2`! -/
lemma rotP_prefix_one_two (r : ℕ) (γ : ℝ) (j : Fin (1 * rotStep r γ + 1)) :
    let j2 : Fin (2 * rotStep r γ + 1) := ⟨j.val, by omega⟩
    (∀ c : Fin 2, rotP r 2 γ j2 ⟨c.val, by omega⟩ = rotP r 1 γ j c) ∧
    rotP r 2 γ j2 ⟨2, by omega⟩ = 0 := by
  intro j2
  unfold rotP
  by_cases hj : j.val = 0
  · simp [j2, hj]
  · have hq : (j.val - 1) / rotStep r γ = 0 := Nat.div_eq_of_lt (by have := j.isLt; omega)
    exact ⟨fun _ => by simp only [j2, hj, ↓reduceIte], by simp [j2, hj, hq]⟩

lemma rotp_prefix_one_two (r : ℕ) (γ : ℝ) (j : Fin (1 * rotStep r γ + 1)) :
    let j2 : Fin (2 * rotStep r γ + 1) := ⟨j.val, by omega⟩
    (∀ c : Fin 2, rotp r 2 γ j2 ⟨c.val, by omega⟩ = rotp r 1 γ j c) ∧
    rotp r 2 γ j2 ⟨2, by omega⟩ = 0 := by
  intro j2
  unfold rotp
  by_cases hj : j.val = 0
  · have h0 := rotP_prefix_one_two r γ j
    simp only [j2, hj, ↓reduceDIte] at h0 ⊢
    exact h0
  · simp only [j2, hj, ↓reduceDIte]
    have h1 := rotP_prefix_one_two r γ j
    have h2 := rotP_prefix_one_two r γ ⟨j.val - 1, by omega⟩
    exact ⟨fun c => by rw [h1.1 c, h2.1 c], by rw [h1.2, h2.2, sub_self]⟩

lemma pathPred_prefix_one_two {r m : ℕ} {γ : ℝ}
    (y₁ : Fin (1 * rotStep r γ + 1) → Fin m → ℝ)
    (y₂ : Fin (2 * rotStep r γ + 1) → Fin m → ℝ)
    (hy : ∀ k : Fin (1 * rotStep r γ + 1), y₂ ⟨k.val, by omega⟩ = y₁ k)
    (j : Fin (1 * rotStep r γ + 1)) :
    pathPred (rotp r 2 γ) y₂ ⟨j.val, by omega⟩ = pathPred (rotp r 1 γ) y₁ j := by
  have hgram : ∀ a b : Fin (1 * rotStep r γ + 1),
      pathGram (rotp r 2 γ) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ = pathGram (rotp r 1 γ) a b := fun a b => by
    unfold pathGram vecDot
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    have ha := rotp_prefix_one_two r γ a
    have hb := rotp_prefix_one_two r γ b
    have ha0 := ha.1 0; have ha1 := ha.1 1; have ha2 := ha.2
    have hb0 := hb.1 0; have hb1 := hb.1 1; have hb2 := hb.2
    simp only [Fin.val_zero, Fin.val_one] at ha0 ha1 hb0 hb1
    change rotp r 2 γ ⟨a.val, _⟩ ⟨0, _⟩ * rotp r 2 γ ⟨b.val, _⟩ ⟨0, _⟩ +
      rotp r 2 γ ⟨a.val, _⟩ ⟨1, _⟩ * rotp r 2 γ ⟨b.val, _⟩ ⟨1, _⟩ +
      rotp r 2 γ ⟨a.val, _⟩ ⟨2, _⟩ * rotp r 2 γ ⟨b.val, _⟩ ⟨2, _⟩ = _
    rw [ha0, ha1, ha2, hb0, hb1, hb2]; ring
  have hw : pathWeight (rotp r 2 γ) ⟨j.val, by omega⟩ = pathWeight (rotp r 1 γ) j := by
    have hrew : ∀ {T : ℕ} {ιR : Type} [Fintype ιR] (p : Fin (T + 1) → ιR → ℝ) (idx : Fin (T + 1)),
        pathWeight p idx = ∑ k ∈ Finset.univ.filter (· < idx), -(pathGram p idx k) := fun p idx => by
      unfold pathWeight pathGram vecDot
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    rw [hrew, hrew]
    refine Finset.sum_bij
      (fun (k : Fin (2 * rotStep r γ + 1)) hk =>
        (⟨k.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk; omega⟩ :
          Fin (1 * rotStep r γ + 1)))
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk ⊢; omega)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k hk => ⟨⟨k.val, by omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk ⊢; omega, rfl⟩)
      (fun k hk => by
        have hlt : k.val < 1 * rotStep r γ + 1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk; omega
        exact congrArg Neg.neg (hgram j ⟨k.val, hlt⟩))
  funext i; unfold pathPred
  refine Finset.sum_bij
    (fun (k : Fin (2 * rotStep r γ + 1)) hk =>
      (⟨k.val, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk; omega⟩ :
        Fin (1 * rotStep r γ + 1)))
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk ⊢; omega)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk => ⟨⟨k.val, by omega⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk ⊢; omega, rfl⟩)
    (fun k hk => by
      have hlt : k.val < 1 * rotStep r γ + 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk; omega
      unfold pathCoeff; rw [hw, hgram j ⟨k.val, hlt⟩, ← hy ⟨k.val, hlt⟩])

lemma piWeight_two_eq_zero_of_le {r : ℕ} {γ : ℝ}
    {m B : ℕ} (P : FeedbackProtocol r 2 m B γ) (j : Fin (2 * rotStep r γ + 1)) (hj : j.val ≤ rotStep r γ) :
    P.piWeight j = 0 := by
  unfold FeedbackProtocol.piWeight
  have h := (rotp_prefix_one_two r γ ⟨j.val, by omega⟩).2
  change rotp r 2 γ j ⟨2, by omega⟩ / _ = 0
  rw [h, zero_div]

/-- `g`-turn (`g ∈ {1, 2}`) empirical-square `FeedbackProtocol` for PairNoCap:
    - Step `0`: reads saved verification bundle `bun` at strength `t`,
    - Turn 1 (`1 ≤ j ≤ s`): 2-copy `pairWeakMeasPOVM` on `pairTestOp` with `pairLossField` at `u`,
    - Turn 2 (`s + 1 ≤ j ≤ 2 s`, when `g = 2`): 1-copy `pairWeakMeasPOVM` on `singleTestOp` with `singleLossField` at `u`. -/
def pairFeedbackProto {n m G : ℕ} (g : ℕ) (a u : ℝ) (hu : 0 < u)
    (bun : PairSavedBundle n m G) (d0 : Fin m → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (ρ : MState (QubitVec n)) :
    FeedbackProtocol (pauliR a) g m (pairB a) 1 where
  u := fun k => if k.val = 0 then bun.t else u
  hu_pos := fun k => by split_ifs; exact bun.ht_pos; exact hu
  N_cnt := fun _ _ => 1
  hN_cnt := fun _ _ => Nat.zero_lt_one
  M_cell := fun k _ => if k = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
  hM_cell := fun k _ => by split_ifs <;> exact le_max_left 1 _
  d_mult := fun k i => if k.val = 0 then d0 i else 1
  hd_mult_pos := fun k hk _ => by simp [hk.ne']
  hd_mult_bound := fun k i => by split_ifs; exact hd0 i; norm_num
  shotLaw := fun k y_past =>
    let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    if hk0 : k.val = 0 then
      probMap (fun (trajs : ∀ g' : Fin G, QubitVec (bun.mGrp g')) (q : Fin (∑ _i : Fin m, (1 : ℕ))) =>
          let i := (eS.symm q).1
          boolToQubit.symm (trajs (bun.grp i) (bun.posInGrp i)))
        (probProdPi fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ)
    else
      let y_ext : Fin (g * rotStep (pauliR a) 1 + 1) → Fin m → ℝ :=
        fun j i => if hj : j.val < k.val then y_past ⟨j.val, hj⟩ i else 0
      let cHat := pathPred (rotp (pauliR a) g 1) y_ext k
      if k.val ≤ rotStep (pauliR a) 1 then
        probMap (fun (y : QubitVec m) (q : Fin (∑ _i : Fin m, (1 : ℕ))) =>
            boolToQubit.symm (y (eS.symm q).1))
          ((pairWeakMeasPOVM (pairLossField bun.P_pos u cHat) (fun i => pairTestOp (bun.P_pos i)) u).measure (ρ ⊗ᴹ ρ))
      else
        probMap (fun (y : QubitVec m) (q : Fin (∑ _i : Fin m, (1 : ℕ))) =>
            boolToQubit.symm (y (eS.symm q).1))
          ((pairWeakMeasPOVM (singleLossField bun.P_pos u cHat) (fun i => singleTestOp (bun.P_pos i)) u).measure ρ)

/-- Helper: `totalVar (pairQuantumTest) (ρ ⊗ ρ) = (1/2) * totalVar (singleQuantumTest) ρ ≤ totalVar (singleQuantumTest) ρ`. -/
lemma pairQuantumTest_totalVar_le_single {n m : ℕ} (P_pos : Fin m → PauliString n) (ρ : MState (QubitVec n)) :
    totalVar (fun i => pairQuantumTest (P_pos i)) (ρ ⊗ᴹ ρ) ≤
      totalVar (fun i => singleQuantumTest (P_pos i)) ρ ∧
    totalVar (fun i => singleQuantumTest (P_pos i)) ρ ≤ (m : ℝ) / 4 := by
  have hterm : ∀ i : Fin m,
      (pairQuantumTest (P_pos i)).testVar (ρ ⊗ᴹ ρ) = (1 / 2 : ℝ) * (singleQuantumTest (P_pos i)).testVar ρ ∧
      (singleQuantumTest (P_pos i)).testVar ρ ≤ 1 / 4 := fun i => by
    unfold QuantumTest.testVar QuantumTest.testMean
    rw [pairQuantumTest_D, pairQuantumTest_R, singleQuantumTest_D, singleQuantumTest_R,
      pairTestOp_exp_val, pairTestOp_sq_exp_val, singleTestOp_sq_exp_val, singleTestOp_exp_val]
    have hsq_nn : 0 ≤ (ρ.exp_val (pauliHerm (P_pos i))) ^ 2 := sq_nonneg _
    constructor
    · ring
    · linarith
  constructor
  · unfold totalVar
    refine Finset.sum_le_sum fun i _ => ?_
    have hv_nn : 0 ≤ (singleQuantumTest (P_pos i)).testVar ρ := by
      unfold QuantumTest.testVar QuantumTest.testMean
      rw [singleQuantumTest_D, singleQuantumTest_R, singleTestOp_sq_exp_val]
      have habs := (abs_exp_val_le_l2_opNorm ρ (singleTestOp (P_pos i))).trans (singleTestOp_opNorm_le (P_pos i))
      have hsq : (ρ.exp_val (singleTestOp (P_pos i))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [abs_le.mp habs]
      linarith
    linarith [(hterm i).1]
  · unfold totalVar
    calc ∑ i : Fin m, (singleQuantumTest (P_pos i)).testVar ρ
        ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => (hterm i).2
      _ = (m : ℝ) / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option maxHeartbeats 1600000 in
/-- Unified `prop_feedback_rates_general` instantiation for `pairFeedbackProto g` (`g = 1` or `g = 2`),
    using `StepReplayOption.field` on doubling steps (`u = 2 * t`) and `StepReplayOption.holevo`
    with `two_register_replayState_dephasing_holevo` (Turn 1) + `slotReplayState_pauli_dephase_holevo`
    (Turn 2) on jump steps (`2 * t < u ∧ c₁^2 d / 16 ≤ m t^2`)! -/
lemma pairFeedbackProto_rates {n M m d G g : ℕ}
    (hg1 : 1 ≤ g) (hg2 : g ≤ 2)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    {a t u : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (ht_pos : 0 < t) (ht_le : t ≤ u) (hu_le : u ≤ pauliC1 * a)
    (bun : PairSavedBundle n m G) (hbun_t : bun.t = t)
    (hbun_P : ∀ i : Fin m, ∃ j : Fin M, bun.P_pos i = P_all j)
    (d0 : Fin m → ℝ) (hd0 : ∀ i, |d0 i| ≤ 2)
    (hmode : u = 2 * t ∨ (2 * t < u ∧ pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (m : ℝ) * t ^ 2))
    (ρ : MState (QubitVec n)) :
    let r := pauliR a
    let s := rotStep r 1
    let T := g * s
    let P := pairFeedbackProto g a u (lt_of_lt_of_le ht_pos ht_le) bun d0 hd0 ρ
    let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
    let m_step : ∀ j : Fin (T + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ := fun j y_past =>
      if j.val = 0 then b
      else
        let y_ext : Fin (T + 1) → Fin m → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
        let cHat := pathPred (rotp r g 1) y_ext j
        if j.val ≤ s then
          fun i => (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat)
            (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val (pairTestOp (bun.P_pos i))
        else
          fun i => (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat)
            (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val (singleTestOp (bun.P_pos i))
    let mBar : DepPrefix P.StepOut (T + 1) → Fin m → ℝ := fun h i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), P.piWeight j * m_step j (P.yPastOf h j) i
    let β₀ : Fin m → ℝ := fun i => P.hVal 0 (fun j => Fin.elim0 j) i - b i
    probExpect P.stepLaw (fun h => vecNormSq (fun i => mBar h i - b i)) ≤
      9 * ((g : ℝ) / (r : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) + 32 * vecNormSq β₀ ∧
    probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hBar h i - b i)) ≤
      20 * ((g : ℝ) / (r : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) + 68 * vecNormSq β₀ := by
  intro r s T P b m_step mBar β₀
  have hu : 0 < u := lt_of_lt_of_le ht_pos ht_le
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hr_ge2 : 2 ≤ r := by
    have hR : (r : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
    have hge : (2 : ℝ) ≤ (r : ℝ) := by
      rw [hR, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast hge
  have hgr : g ≤ r := le_trans hg2 hr_ge2
  let V_ω : ℝ := totalVar (fun i => singleQuantumTest (bun.P_pos i)) ρ
  have hV_ω_nn : 0 ≤ V_ω := totalVar_nonneg _ _
  have hV_le := pairQuantumTest_totalVar_le_single bun.P_pos ρ
  have hV_ω_le : V_ω ≤ (m : ℝ) / 4 := hV_le.2
  have hu_sq : u ^ 2 ≤ 1 / (8192 * (1 + 1) * (r : ℝ)) := by
    have h1 : u ^ 2 ≤ (pauliC1 * a) ^ 2 := pow_le_pow_left₀ hu.le hu_le 2
    exact h1.trans hpb.2.2.1
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  let eM : Fin (∑ _i : Fin m, (1 : ℕ)) ≃ Fin m :=
    { toFun := fun q => (eS.symm q).1
      invFun := fun i => eS ⟨i, 0⟩
      left_inv := fun q => by
        change eS ⟨(eS.symm q).1, 0⟩ = q
        have h0 : (eS.symm q).2 = 0 := Subsingleton.elim _ _
        have heq : (⟨(eS.symm q).1, 0⟩ : (Σ _i : Fin m, Fin 1)) = eS.symm q := by
          rcases h : eS.symm q with ⟨i, j⟩
          fin_cases j; rfl
        rw [heq, eS.apply_symm_apply]
      right_inv := fun i => by simp }
  let eM_of (k : ℕ) : Fin (P.S_shot k) ≃ Fin m :=
    { toFun := fun q => P.shotCoord k q
      invFun := fun i => P.shotEquiv k ⟨i, ⟨0, P.hN_cnt k i⟩⟩
      left_inv := fun q => by
        have heq : (⟨P.shotCoord k q, ⟨0, P.hN_cnt k (P.shotCoord k q)⟩⟩ : Σ i : Fin m, Fin (P.N_cnt k i)) =
            (P.shotEquiv k).symm q := by
          unfold FeedbackProtocol.shotCoord
          rcases h : (P.shotEquiv k).symm q with ⟨i', ⟨v, hv⟩⟩
          have h1 : P.N_cnt k i' = 1 := rfl
          have hv0 : v = 0 := by omega
          subst hv0; rfl
        dsimp only; rw [heq, Equiv.apply_symm_apply]
      right_inv := fun i => by unfold FeedbackProtocol.shotCoord; simp }
  -- Common `V_step`, `hΔ_bound`, `hβ_bound`, `hnoise_cond`, `hmesh`, `hsubg` independent of `ξ`/`opts`!
  let V_step : ∀ j : Fin (T + 1), (Fin j.val → Fin m → ℝ) → ℝ := fun j y_past =>
    if j.val = 0 then V_ω
    else
      let y_ext : Fin (T + 1) → Fin m → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g 1) y_ext j
      if j.val ≤ s then
        totalVar (fun i => pairQuantumTest (bun.P_pos i))
          (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ))
      else
        totalVar (fun i => singleQuantumTest (bun.P_pos i))
          (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ)
  have hV_ge : ∀ j : Fin (T + 1), 0 < j.val → ∀ y_past, (0 : ℝ) ≤ V_step j y_past := fun j hj y_past => by
    dsimp only [V_step]; simp only [hj.ne', ↓reduceIte]
    split_ifs <;> exact totalVar_nonneg _ _
  have hΔ_bound : ∀ (j : Fin (T + 1)), 0 < j.val → ∀ (y_past : Fin j.val → Fin m → ℝ),
      let y_ext : Fin (T + 1) → Fin m → ℝ := fun k i => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ i else 0
      let cHat := pathPred (rotp r g 1) y_ext j
      ((V_step j y_past + ∑ i : Fin m, (m_step j y_past i - cHat i) ^ 2) -
        (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2)) ≤
        1 * ((m : ℝ) + (V_step j y_past - 0 + vecNormSq (fun i => m_step j y_past i - b i))) / 8 := by
    intro j hj y_past y_ext cHat
    dsimp only [V_step, m_step]; simp only [hj.ne', ↓reduceIte]
    split_ifs with hjs
    · have hfm := fresh_move_identity (fun i => pairQuantumTest (bun.P_pos i)) cHat cHat hu one_pos (ρ ⊗ᴹ ρ)
      have hF_eq : (-16 * u ^ 2 / 1) • lossOp (fun i => pairQuantumTest (bun.P_pos i)) cHat =
          pairLossField bun.P_pos u cHat := by unfold pairLossField; rw [div_one]
      have hR_eq : (fun i => (pairQuantumTest (bun.P_pos i)).R) = fun i => pairTestOp (bun.P_pos i) :=
        funext fun i => pairQuantumTest_R (bun.P_pos i)
      have hm_eq : ∀ i, (pairQuantumTest (bun.P_pos i)).testMean
          (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)) =
          (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val (pairTestOp (bun.P_pos i)) :=
        fun i => by unfold QuantumTest.testMean; rw [pairQuantumTest_R]
      have hb_eq : ∀ i, (pairQuantumTest (bun.P_pos i)).testMean (ρ ⊗ᴹ ρ) = b i :=
        fun i => by unfold QuantumTest.testMean; rw [pairQuantumTest_R, pairTestOp_exp_val]; dsimp only [b, singleTestOp]; rw [MState.exp_val_smul]
      rw [hF_eq, hR_eq] at hfm
      simp only [sub_self, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hm_eq, hb_eq] at hfm
      set σ_rep := WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)
      have hΔ : (totalVar (fun i => pairQuantumTest (bun.P_pos i)) σ_rep +
            ∑ i : Fin m, (σ_rep.exp_val (pairTestOp (bun.P_pos i)) - cHat i) ^ 2) -
          (totalVar (fun i => pairQuantumTest (bun.P_pos i)) (ρ ⊗ᴹ ρ) + ∑ i : Fin m, (b i - cHat i) ^ 2) ≤
          (1 / 16 : ℝ) * totalVar (fun i => pairQuantumTest (bun.P_pos i)) σ_rep := by
        linarith [(le_abs_self _).trans hfm.2, hfm.1]
      have hV_nn : 0 ≤ totalVar (fun i => pairQuantumTest (bun.P_pos i)) σ_rep := totalVar_nonneg _ _
      have hf_nn : 0 ≤ vecNormSq (fun i => σ_rep.exp_val (pairTestOp (bun.P_pos i)) - b i) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hV_le.1]
    · have hfm := fresh_move_identity (fun i => singleQuantumTest (bun.P_pos i)) cHat cHat hu one_pos ρ
      have hF_eq : (-16 * u ^ 2 / 1) • lossOp (fun i => singleQuantumTest (bun.P_pos i)) cHat =
          singleLossField bun.P_pos u cHat := by unfold singleLossField; rw [div_one]
      have hR_eq : (fun i => (singleQuantumTest (bun.P_pos i)).R) = fun i => singleTestOp (bun.P_pos i) :=
        funext fun i => singleQuantumTest_R (bun.P_pos i)
      have hm_eq : ∀ i, (singleQuantumTest (bun.P_pos i)).testMean
          (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ) =
          (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val (singleTestOp (bun.P_pos i)) :=
        fun i => by unfold QuantumTest.testMean; rw [singleQuantumTest_R]
      have hb_eq : ∀ i, (singleQuantumTest (bun.P_pos i)).testMean ρ = b i :=
        fun i => by unfold QuantumTest.testMean; rw [singleQuantumTest_R]
      rw [hF_eq, hR_eq] at hfm
      simp only [sub_self, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, hm_eq, hb_eq] at hfm
      set σ_rep := WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ
      have hΔ : (totalVar (fun i => singleQuantumTest (bun.P_pos i)) σ_rep +
            ∑ i : Fin m, (σ_rep.exp_val (singleTestOp (bun.P_pos i)) - cHat i) ^ 2) -
          (V_ω + ∑ i : Fin m, (b i - cHat i) ^ 2) ≤
          (1 / 16 : ℝ) * totalVar (fun i => singleQuantumTest (bun.P_pos i)) σ_rep := by
        linarith [(le_abs_self _).trans hfm.2, hfm.1]
      have hV_nn : 0 ≤ totalVar (fun i => singleQuantumTest (bun.P_pos i)) σ_rep := totalVar_nonneg _ _
      have hf_nn : 0 ≤ vecNormSq (fun i => σ_rep.exp_val (singleTestOp (bun.P_pos i)) - b i) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
  -- Step `j > 0` `hVal` equals `probeYMean / (2 * u)`!
  have hhVal_pos : ∀ (j : Fin (T + 1)) (hj : 0 < j.val) (y_past : Fin j.val → Fin m → ℝ) (i : Fin m),
      let y_ext : Fin (T + 1) → Fin m → ℝ := fun k l => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ l else 0
      let cHat := pathPred (rotp r g 1) y_ext j
      P.hVal j y_past i =
        if j.val ≤ s then
          probeYMean (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) i / (2 * u)
        else
          probeYMean (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ i / (2 * u) := by
    intro j hj y_past i y_ext cHat
    unfold FeedbackProtocol.hVal
    have hdi : P.d_mult j i = 1 := P.hd_mult_pos j hj i
    have hui : P.u j = u := by dsimp only [P, pairFeedbackProto]; simp [hj.ne']
    rw [hdi, hui]
    have hsum_single : ∀ (y : QubitVec m),
        P.shotSignSum j.val (fun (q : Fin (P.S_shot j.val)) => boolToQubit.symm (y (eM_of j.val q))) i =
          WUP.WeakMeasurement.qubitSign (y i) := fun y => by
      unfold FeedbackProtocol.shotSignSum
      have hNi : P.N_cnt j.val i = 1 := rfl
      rw [hNi, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
      rw [Finset.sum_eq_single ((eM_of j.val).symm i)]
      · rw [signVal_boolToQubit_symm]; congr 1; simp
      · intro q hq hne; exfalso; apply hne
        have hcoord : eM_of j.val q = i := (Finset.mem_filter.mp hq).2
        exact (eM_of j.val).injective (by simpa using hcoord)
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eM_of j.val).apply_symm_apply i⟩
    have hlaw_eq : P.shotLaw j y_past =
        if j.val ≤ s then
          probMap (fun (y : QubitVec m) (q : Fin (P.S_shot j.val)) => boolToQubit.symm (y (eM_of j.val q)))
            ((pairWeakMeasPOVM (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u).measure (ρ ⊗ᴹ ρ))
        else
          probMap (fun (y : QubitVec m) (q : Fin (P.S_shot j.val)) => boolToQubit.symm (y (eM_of j.val q)))
            ((pairWeakMeasPOVM (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u).measure ρ) := by
      dsimp only [P, pairFeedbackProto]; simp only [hj.ne', ↓reduceDIte]; rfl
    rw [hlaw_eq]
    split_ifs with hjs
    · rw [probExpect_map, pairWeakMeasPOVM_measure]; simp_rw [hsum_single]
      rw [one_div, mul_comm (2 * u)⁻¹, ← div_eq_mul_inv]; congr 1
      unfold probExpect; rw [probeYMean_eq_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
    · rw [probExpect_map, pairWeakMeasPOVM_measure]; simp_rw [hsum_single]
      rw [one_div, mul_comm (2 * u)⁻¹, ← div_eq_mul_inv]; congr 1
      unfold probExpect; rw [probeYMean_eq_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
  have hβ_bound : ∀ (j : Fin (T + 1)), 0 < j.val →
      probExpect P.stepLaw (fun h => vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i)) ≤
        1 * (P.u j) ^ 4 * ((m : ℝ) + probExpect P.stepLaw (fun h =>
          V_step j (P.yPastOf h j) - 0 + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i))) := by
    intro j hj
    have hui : P.u j = u := by dsimp only [P, pairFeedbackProto]; simp [hj.ne']
    rw [hui]
    have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
        vecNormSq (fun i => P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ≤ u ^ 4 * (m : ℝ) := fun h => by
      unfold vecNormSq
      calc ∑ i : Fin m, (P.hVal j (P.yPastOf h j) i - m_step j (P.yPastOf h j) i) ^ 2
          ≤ ∑ _i : Fin m, u ^ 4 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hhVal_pos j hj (P.yPastOf h j) i]
            dsimp only [m_step]; simp only [hj.ne', ↓reduceIte]
            split_ifs with hjs
            · let F_j := pairLossField bun.P_pos u (pathPred (rotp r g 1)
                (fun k l => if hk : k.val < j.val then P.yPastOf h j ⟨k.val, hk⟩ l else 0) j)
              have hb := lem_conservation_readout_bias F_j (fun l => pairTestOp (bun.P_pos l)) hu (ρ ⊗ᴹ ρ) i
                (pairTestOp_opNorm_le (bun.P_pos i))
              have hsq : (WUP.WeakMeasurement.replayState F_j (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val
                  (pairTestOp (bun.P_pos i) ^ 2) ≤ 1 / 4 := by
                have h1 := (exp_val_sq_bounds
                  (WUP.WeakMeasurement.replayState F_j (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ))
                  (pairTestOp (bun.P_pos i))).2
                have h2 := pairTestOp_opNorm_le (bun.P_pos i)
                nlinarith [norm_nonneg (pairTestOp (bun.P_pos i)).mat]
              have habs : |probeYMean F_j (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) i / (2 * u) -
                  (WUP.WeakMeasurement.replayState F_j (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val
                    (pairTestOp (bun.P_pos i))| ≤ u ^ 2 :=
                hb.trans (by nlinarith [sq_nonneg u])
              have hle := sq_le_sq.mpr (habs.trans (le_abs_self _))
              linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
            · let F_j := singleLossField bun.P_pos u (pathPred (rotp r g 1)
                (fun k l => if hk : k.val < j.val then P.yPastOf h j ⟨k.val, hk⟩ l else 0) j)
              have hb := lem_conservation_readout_bias F_j (fun l => singleTestOp (bun.P_pos l)) hu ρ i
                (singleTestOp_opNorm_le (bun.P_pos i))
              have hsq : (WUP.WeakMeasurement.replayState F_j (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val
                  (singleTestOp (bun.P_pos i) ^ 2) ≤ 1 / 4 := by
                rw [singleTestOp_sq, MState.exp_val_smul, MState.exp_val_one]; norm_num
              have habs : |probeYMean F_j (fun l => singleTestOp (bun.P_pos l)) u ρ i / (2 * u) -
                  (WUP.WeakMeasurement.replayState F_j (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val
                    (singleTestOp (bun.P_pos i))| ≤ u ^ 2 :=
                hb.trans (by nlinarith [sq_nonneg u])
              have hle := sq_le_sq.mpr (habs.trans (le_abs_self _))
              linarith [show (u ^ 2) ^ 2 = u ^ 4 by ring]
        _ = u ^ 4 * (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    refine (probExpect_mono _ hpt).trans ?_
    rw [probExpect_const]
    have hnn : 0 ≤ probExpect P.stepLaw (fun h => V_step j (P.yPastOf h j) - 0 + vecNormSq (fun i => m_step j (P.yPastOf h j) i - b i)) :=
      probExpect_nonneg _ fun h => add_nonneg (by linarith [hV_ge j hj (P.yPastOf h j)]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [pow_nonneg hu.le 4]
  -- `hnoise_cond`: using `d' := 0` (`(μ - 0)^2 + μ^2 / 1 = 2 μ^2 ≤ 2 u_k^2` per coordinate → `2 u_k^2 m ≤ 16 u_k^2 E_k`)!
  have hnoise_cond : ∀ (k : Fin (T + 1)),
      let E_k : ℝ := if k.val = 0 then (m : ℝ)
        else (m : ℝ) + probExpect P.stepLaw (fun h =>
          V_step k (P.yPastOf h k) - 0 + vecNormSq (fun i => m_step k (P.yPastOf h k) i - b i))
      ∃ d' : Fin (P.S_shot k.val) → ℝ,
        probExpect P.stepLaw (fun h =>
          let Q := P.shotLaw k (P.yPastOf h k)
          ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - d' q) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ))) ≤
          16 * (P.u k) ^ 2 * E_k := by
    intro k E_k
    refine ⟨fun _ => 0, ?_⟩
    have hpt : ∀ h : DepPrefix P.StepOut (T + 1),
        let Q := P.shotLaw k (P.yPastOf h k)
        ∑ q : Fin (P.S_shot k.val), probExpect Q (fun y =>
          let μ := signFullMean Q q (fun r' => y r'.1)
          (μ - 0) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤
        2 * (P.u k) ^ 2 * (m : ℝ) := by
      intro h Q
      have hterm : ∀ q : Fin (P.S_shot k.val),
          probExpect Q (fun y =>
            let μ := signFullMean Q q (fun r' => y r'.1)
            (μ - 0) ^ 2 + μ ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) ≤ 2 * (P.u k) ^ 2 := by
        intro q
        have hN1 : (P.N_cnt k.val (P.shotCoord k.val q) : ℝ) = 1 := by
          change ((1 : ℕ) : ℝ) = 1; exact Nat.cast_one
        have hrew : (fun y : Fin (P.S_shot k.val) → Bool =>
            (signFullMean Q q (fun r' => y r'.1) - 0) ^ 2 +
              (signFullMean Q q (fun r' => y r'.1)) ^ 2 / (P.N_cnt k.val (P.shotCoord k.val q) : ℝ)) =
            fun y => 2 * (signFullMean Q q (fun r' => y r'.1)) ^ 2 := funext fun y => by rw [hN1]; ring
        rw [hrew, probExpect_smul]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        -- Reindex `Q` via `eM_of k.val : Fin (P.S_shot k.val) ≃ Fin m` so `signFullMean Q q` matches `signFullMean Q_m (eM_of k.val q)`!
        let eMk := eM_of k.val
        have hsfm_reidx : ∀ (Q_m : ProbDistribution (Fin m → Bool)),
            Q = probMap (fun (s : Fin m → Bool) (q' : Fin (P.S_shot k.val)) => s (eMk q')) Q_m →
            probExpect Q (fun y => (signFullMean Q q (fun r' => y r'.1)) ^ 2) =
              probExpect Q_m (fun s => (signFullMean Q_m (eMk q) (fun r' => s r'.1)) ^ 2) := fun Q_m hQm => by
          rw [hQm, probExpect_map]
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 1; dsimp only; congr 1
          let phi : (Fin m → Bool) ≃ (Fin (P.S_shot k.val) → Bool) :=
            { toFun := fun s q' => s (eMk q')
              invFun := fun y i => y (eMk.symm i)
              left_inv := fun s => funext fun i => by simp
              right_inv := fun y => funext fun q' => by simp }
          have hval : ∀ y, (probMap phi Q_m y : ℝ) = (Q_m (phi.symm y) : ℝ) := fun y => by
            rw [probMap_apply, Finset.sum_eq_single (phi.symm y)]
            · intro a ha hne; exfalso; exact hne (phi.injective ((Finset.mem_filter.mp ha).2.trans (phi.apply_symm_apply y).symm))
            · intro hnot; exfalso; exact hnot (by simp)
          have hinv_b : ∀ b' : Bool,
              phi.symm (fun j => if h : j = q then b' else phi s j) =
                fun i => if h : i = eMk q then b' else s i := fun b' => by
            funext i; dsimp only [phi, Equiv.coe_fn_symm_mk]
            by_cases hi : i = eMk q
            · subst hi; simp
            · have hne : eMk.symm i ≠ q := fun hc => hi ((eMk.apply_symm_apply i).symm.trans (congrArg eMk hc))
              simp [hi, hne]
          have hval_b : ∀ b' : Bool,
              (probMap phi Q_m (fun j => if h : j = q then b' else s (eMk j)) : ℝ) =
                (Q_m (fun i => if h : i = eMk q then b' else s i) : ℝ) := fun b' => by
            rw [hval]; exact congrArg (fun x => (Q_m x : ℝ)) (hinv_b b')
          unfold signFullMean
          change (if (probMap phi Q_m (fun j => if h : j = q then false else s (eMk j)) : ℝ) +
              (probMap phi Q_m (fun j => if h : j = q then true else s (eMk j)) : ℝ) = 0 then 0
            else ((probMap phi Q_m (fun j => if h : j = q then true else s (eMk j)) : ℝ) -
              (probMap phi Q_m (fun j => if h : j = q then false else s (eMk j)) : ℝ)) /
              ((probMap phi Q_m (fun j => if h : j = q then false else s (eMk j)) : ℝ) +
              (probMap phi Q_m (fun j => if h : j = q then true else s (eMk j)) : ℝ))) =
            (if (Q_m (fun i => if h : i = eMk q then false else s i) : ℝ) +
              (Q_m (fun i => if h : i = eMk q then true else s i) : ℝ) = 0 then 0
            else ((Q_m (fun i => if h : i = eMk q then true else s i) : ℝ) -
              (Q_m (fun i => if h : i = eMk q then false else s i) : ℝ)) /
              ((Q_m (fun i => if h : i = eMk q then false else s i) : ℝ) +
              (Q_m (fun i => if h : i = eMk q then true else s i) : ℝ)))
          rw [hval_b false, hval_b true]
        by_cases hk0 : k.val = 0
        · have hu0 : P.u k = bun.t := by dsimp only [P, pairFeedbackProto]; simp [hk0]
          rw [hu0]
          let Ps : ∀ g' : Fin G, ProbDistribution (Fin (bun.mGrp g') → Bool) := fun g' =>
            probMap (fun y : QubitVec (bun.mGrp g') => fun j => boolToQubit.symm (y j))
              ((bun.circ g').readoutPOVM.measure ρ)
          let Q_m : ProbDistribution (Fin m → Bool) :=
            probMap (fun (trajs : ∀ g' : Fin G, Fin (bun.mGrp g') → Bool) (i : Fin m) =>
              trajs (bun.grp i) (bun.posInGrp i)) (probProdPi Ps)
          have hQm : Q = probMap (fun (s : Fin m → Bool) (q' : Fin (P.S_shot k.val)) => s (eMk q')) Q_m := by
            dsimp only [Q_m, Ps]
            rw [pair_probMap_comp, pair_probProdPi_map, pair_probMap_comp]
            dsimp only [Q, P, pairFeedbackProto]
            simp only [hk0, ↓reduceDIte]
            rfl
          rw [hsfm_reidx Q_m hQm]
          have h1 := signFullMean_prod_embed_sq_le Ps bun.grp bun.posInGrp bun.hpos_inj (eMk q)
          have h2 := (bun.circ (bun.grp (eMk q))).readoutProto_condSpin_sq ρ (bun.posInGrp (eMk q))
          rw [bun.ht_eq (bun.grp (eMk q))] at h2
          exact h1.trans h2
        · have huk : P.u k = u := by dsimp only [P, pairFeedbackProto]; simp [hk0]
          rw [huk]
          set y_ext : Fin (T + 1) → Fin m → ℝ := fun j i => if hj : j.val < k.val then P.yPastOf h k ⟨j.val, hj⟩ i else 0
          set cHat := pathPred (rotp r g 1) y_ext k
          by_cases hks : k.val ≤ s
          · let Q_m := probMap (fun y : QubitVec m => fun j : Fin m => boolToQubit.symm (y j))
              ((pairWeakMeasPOVM (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u).measure (ρ ⊗ᴹ ρ))
            have hQm : Q = probMap (fun (s' : Fin m → Bool) (q' : Fin (P.S_shot k.val)) => s' (eMk q')) Q_m := by
              have hks' : k.val ≤ rotStep (pauliR a) 1 := hks
              dsimp only [Q_m]; rw [pair_probMap_comp]
              dsimp only [Q, P, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks', ↓reduceIte]; rfl
            rw [hsfm_reidx Q_m hQm]
            exact pairWeakMeasPOVM_signFullMean_sq_le _ _ (fun l => pairTestOp_opNorm_le (bun.P_pos l)) hu.le (ρ ⊗ᴹ ρ) (eMk q)
          · let Q_m := probMap (fun y : QubitVec m => fun j : Fin m => boolToQubit.symm (y j))
              ((pairWeakMeasPOVM (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u).measure ρ)
            have hQm : Q = probMap (fun (s' : Fin m → Bool) (q' : Fin (P.S_shot k.val)) => s' (eMk q')) Q_m := by
              have hks' : ¬ k.val ≤ rotStep (pauliR a) 1 := hks
              dsimp only [Q_m]; rw [pair_probMap_comp]
              dsimp only [Q, P, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks', ↓reduceIte]; rfl
            rw [hsfm_reidx Q_m hQm]
            exact pairWeakMeasPOVM_signFullMean_sq_le _ _ (fun l => singleTestOp_opNorm_le (bun.P_pos l)) hu.le ρ (eMk q)
      calc ∑ q : Fin (P.S_shot k.val), _ ≤ ∑ _q : Fin (P.S_shot k.val), 2 * (P.u k) ^ 2 :=
            Finset.sum_le_sum fun q _ => hterm q
        _ = 2 * (P.u k) ^ 2 * (m : ℝ) := by
            have hS : P.S_shot k.val = m := by unfold FeedbackProtocol.S_shot; simp [P, pairFeedbackProto]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hS, nsmul_eq_mul, mul_comm]
    refine (probExpect_mono _ hpt).trans ?_
    rw [probExpect_const]
    have hE_ge : (m : ℝ) ≤ E_k := by
      dsimp only [E_k]; split_ifs with hk0
      · exact le_rfl
      · refine le_add_of_nonneg_right (probExpect_nonneg P.stepLaw fun h => ?_)
        exact add_nonneg (sub_nonneg.mpr (hV_ge k (Nat.pos_of_ne_zero hk0) (P.yPastOf h k)))
          (Finset.sum_nonneg fun (i : Fin m) _ => sq_nonneg (m_step k (P.yPastOf h k) i - b i))
    nlinarith [sq_nonneg (P.u k), Nat.cast_nonneg (α := ℝ) m]
  have hmesh : ∀ k : Fin (T + 1),
      ∑ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 * (m : ℝ) := fun k => by
    have hterm : ∀ i : Fin m, (P.N_cnt k.val i : ℝ) / ((P.M_cell k.val i : ℝ) ^ 2) ≤ (P.u k) ^ 2 := fun i => by
      have hN1 : (P.N_cnt k.val i : ℝ) = 1 := by
        change ((1 : ℕ) : ℝ) = 1; exact Nat.cast_one
      have hM_ge : 1 / P.u k ≤ (P.M_cell k.val i : ℝ) := by
        dsimp only [P, pairFeedbackProto]
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceIte]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
        · simp only [hk0, ↓reduceIte]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 1 _))
      have hupos : 0 < P.u k := P.hu_pos k
      have hM_pos : 0 < (P.M_cell k.val i : ℝ) := lt_of_lt_of_le (by positivity) hM_ge
      rw [hN1, div_le_iff₀ (sq_pos_of_pos hM_pos)]
      have hsq := pow_le_pow_left₀ (by positivity) hM_ge 2
      rw [div_pow, one_pow] at hsq
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (P.u k))
      have h2 : (P.u k) ^ 2 * (1 / (P.u k) ^ 2) = 1 := by field_simp [hupos.ne']
      linarith
    calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, (P.u k) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (P.u k) ^ 2 * (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hsubg : ∀ (j : Fin (T + 1)), 0 < j.val → (j.val - 1) / s = g - 1 →
      ∀ (y_past : Fin j.val → Fin m → ℝ) (i : Fin m) (t_s : ℝ),
        let Q := P.shotLaw j y_past
        let μ := probExpect Q (fun y => P.shotSignSum j.val y i)
        probExpect Q (fun y => Real.exp (t_s * (P.shotSignSum j.val y i - μ))) ≤ Real.exp (1 * t_s ^ 2) := by
    intro j _ _ y_past i t_s Q μ
    have hbd : ∀ y : Fin (P.S_shot j.val) → Bool, -1 ≤ P.shotSignSum j.val y i ∧ P.shotSignSum j.val y i ≤ 1 := fun y => by
      unfold FeedbackProtocol.shotSignSum
      have hNi : P.N_cnt j.val i = 1 := rfl
      rw [hNi, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
      have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin (P.S_shot j.val) => P.shotCoord j.val q = i), signVal (y q)) =
          signVal (y (eM.symm i)) := by
        change (∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i), signVal (y q)) = _
        rw [Finset.sum_eq_single (eM.symm i)]
        · intro q hq hne; exfalso; exact hne (eM.injective (by simpa [eM] using (Finset.mem_filter.mp hq).2))
        · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [eM]⟩)
      rw [hsum]; unfold signVal; split_ifs <;> norm_num
    refine (hoeffding_mgf_bound Q (fun y => P.shotSignSum j.val y i) hbd t_s).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t_s])
  have hV_sum : V_ω - 0 + 1 * (m : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) := by linarith
  -- Split on doubling (`u = 2 * t`, Option (i) `.field`) vs jump (`2 * t < u`, Option (ii) `.holevo`)!
  rcases hmode with hu2t | ⟨_, hsize⟩
  · -- Option (i): Doubling (`u = 2 * t`) → `StepReplayOption.field` with `ξ k = P.u k`!
    let isFirst : Fin T → Bool := fun j' => decide (j'.val < s)
    let d_rep_of : Bool → Type := fun flag =>
      match flag with
      | true => QubitVec m × (QubitVec n × QubitVec n)
      | false => QubitVec m × QubitVec n
    let : ∀ flag : Bool, Fintype (d_rep_of flag) := fun flag =>
      match flag with | true => inferInstance | false => inferInstance
    let : ∀ flag : Bool, DecidableEq (d_rep_of flag) := fun flag =>
      match flag with | true => inferInstance | false => inferInstance
    let d_rep : Fin T → Type := fun j' => d_rep_of (isFirst j')
    have hξ_mono : Monotone P.u := fun k₁ k₂ hle => by
      dsimp only [P, pairFeedbackProto]
      by_cases h1 : k₁.val = 0
      · by_cases h2 : k₂.val = 0
        · simp [h1, h2]
        · simp [h1, h2, hbun_t, ht_le]
      · have h2 : k₂.val ≠ 0 := by have : k₁.val ≤ k₂.val := hle; omega
        simp [h1, h2]
    have hξ_step : ∀ k j : Fin (T + 1), k < j → pathGram (rotp r g 1) j k ≠ 0 → P.u j ≤ 2 * P.u k := fun k j _ _ => by
      dsimp only [P, pairFeedbackProto]
      by_cases hk : k.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hk, hj, hbun_t, hu2t] <;> linarith
    let opts_of : ∀ (j' : Fin T) (flag : Bool),
        StepReplayOption (j'.val + 1) m (P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) 1 (d_rep_of flag) := fun j' flag =>
      match flag with
      | true =>
        StepReplayOption.field (j_val := j'.val + 1) (m := m) (ξ_j := P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (γ := 1)
          ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ))
          (weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (pairQuantumTest (bun.P_pos i)).D)
            (fun i => pairTestOp (bun.P_pos i)) u)
          (fun i => (1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (pairTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ)))
          (fun cHat => (32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, (cHat i) ^ 2))
      | false =>
        StepReplayOption.field (j_val := j'.val + 1) (m := m) (ξ_j := P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) (γ := 1)
          ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ)
          (weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (singleQuantumTest (bun.P_pos i)).D)
            (fun i => singleTestOp (bun.P_pos i)) u)
          (fun i => (1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (singleTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n) ℂ)))
          (fun cHat => (32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, (cHat i) ^ 2))
    let opts : ∀ j' : Fin T, StepReplayOption (j'.val + 1) m (P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩) 1 (d_rep j') :=
      fun j' => opts_of j' (isFirst j')
    -- Hamiltonian identity for both turns (`H₀ + 32 u^2 ∑ cHat_i T_i + α I = weakMeasH F R u`)!
    have hH_tr : ∀ cHat : Fin m → ℝ,
        weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (pairQuantumTest (bun.P_pos i)).D) (fun i => pairTestOp (bun.P_pos i)) u +
        (∑ i : Fin m, ((32 * u ^ 2 / 1) * cHat i) • ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ
          (pairTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ)))) +
        ((32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, (cHat i) ^ 2)) •
          (1 : HermitianMat (QubitVec m × (QubitVec n × QubitVec n)) ℂ) =
        weakMeasH (pairLossField bun.P_pos u cHat) (fun i => pairTestOp (bun.P_pos i)) u := fun cHat => by
      apply Subtype.ext
      change HermitianMat.mat (_ + _ + _) = HermitianMat.mat _
      rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
        HermitianMat.mat_one, weakMeasH_eq_sum, weakMeasH_eq_sum]
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [pairLossField, lossOp, pairQuantumTest_R, HermitianMat.kronecker_mat,
        HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul, div_one]
      by_cases hz : z₁ = z₂
      · subst hz; simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
        have hc : ((-16 * u ^ 2 : ℝ) : ℂ) * (∑ i : Fin m, (pairQuantumTest (bun.P_pos i)).D.mat x y) +
            ∑ i : Fin m, ((32 * u ^ 2 * cHat i : ℝ) : ℂ) * ((pairTestOp (bun.P_pos i)).mat x y - (b i : ℂ) * (if x = y then 1 else 0)) +
            (((32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, cHat i ^ 2) : ℝ) : ℂ) * (if x = y then 1 else 0) =
            ((-16 * u ^ 2 : ℝ) : ℂ) * ∑ i : Fin m,
              ((pairQuantumTest (bun.P_pos i)).D.mat x y - ((2 * cHat i : ℝ) : ℂ) * (pairTestOp (bun.P_pos i)).mat x y +
                ((cHat i ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
            Complex.ofReal_neg, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linear_combination hc
      · simp [hz, probeZ_apply]
    have hH_v : ∀ cHat : Fin m → ℝ,
        weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (singleQuantumTest (bun.P_pos i)).D) (fun i => singleTestOp (bun.P_pos i)) u +
        (∑ i : Fin m, ((32 * u ^ 2 / 1) * cHat i) • ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ
          (singleTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n) ℂ)))) +
        ((32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, (cHat i) ^ 2)) •
          (1 : HermitianMat (QubitVec m × QubitVec n) ℂ) =
        weakMeasH (singleLossField bun.P_pos u cHat) (fun i => singleTestOp (bun.P_pos i)) u := fun cHat => by
      apply Subtype.ext
      change HermitianMat.mat (_ + _ + _) = HermitianMat.mat _
      rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul,
        HermitianMat.mat_one, weakMeasH_eq_sum, weakMeasH_eq_sum]
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [singleLossField, lossOp, singleQuantumTest_R, HermitianMat.kronecker_mat,
        HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_finset_sum,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul, div_one]
      by_cases hz : z₁ = z₂
      · subst hz; simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
        have hc : ((-16 * u ^ 2 : ℝ) : ℂ) * (∑ i : Fin m, (singleQuantumTest (bun.P_pos i)).D.mat x y) +
            ∑ i : Fin m, ((32 * u ^ 2 * cHat i : ℝ) : ℂ) * ((singleTestOp (bun.P_pos i)).mat x y - (b i : ℂ) * (if x = y then 1 else 0)) +
            (((32 * u ^ 2) * (∑ i : Fin m, cHat i * b i) - (16 * u ^ 2) * (∑ i : Fin m, cHat i ^ 2) : ℝ) : ℂ) * (if x = y then 1 else 0) =
            ((-16 * u ^ 2 : ℝ) : ℂ) * ∑ i : Fin m,
              ((singleQuantumTest (bun.P_pos i)).D.mat x y - ((2 * cHat i : ℝ) : ℂ) * (singleTestOp (bun.P_pos i)).mat x y +
                ((cHat i ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
          simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
            Complex.ofReal_neg, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linear_combination hc
      · simp [hz, probeZ_apply]
    have hrates := prop_feedback_rates_general hg1 hgr one_pos le_rfl P P.u u
      (fun k => by dsimp only [P, pairFeedbackProto]; by_cases hk : k.val = 0 <;> simp [hk, hbun_t, ht_le])
      (fun j hj _ => by dsimp only [P, pairFeedbackProto]; simp [hj.ne'])
      P.hu_pos (fun _ => le_rfl) hξ_mono hξ_step b V_ω 0 (m : ℝ) hV_ω_nn (Nat.cast_nonneg m)
      16 1 1 pairCHol 1 pairLambda (by norm_num) (by norm_num) (by norm_num) pairCHol_pos.le one_pos
      hu_sq (le_max_left _ _) hpb.2.2.2.1
      m_step (fun _ => by dsimp only [m_step]; simp) V_step hV_ge hΔ_bound hβ_bound hnoise_cond hmesh
      opts
      -- `hopt_mean`
      (fun j' y_past i => by
        let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
        have huj : P.u ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩ = u := by dsimp only [P, pairFeedbackProto]; simp
        suffices ∀ (flag : Bool), isFirst j' = flag →
            (opts_of j' flag).avgExpVal (r := r) (g := g) (γ := 1) j (P.u j) y_past
              ((opts_of j' flag).driftOp i).mat = m_step j y_past i - b i by
          exact this (isFirst j') rfl
        rintro (_ | _) hflag
        · have hj : ¬ j'.val < s := of_decide_eq_false hflag
          have hgt_s : ¬ j'.val + 1 ≤ s := by omega
          dsimp only [opts_of, m_step, j, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hgt_s, huj]
          set cHat := pathPred (rotp r g 1) (fun k i' => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ i' else 0) j
          have h1 : ∀ t' : ℝ,
              Complex.re ((evolveState (weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (singleQuantumTest (bun.P_pos i)).D)
                  (fun l => singleTestOp (bun.P_pos l)) u +
                (∑ l : Fin m, ((32 * u ^ 2 / 1) * cHat l) •
                  ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (singleTestOp (bun.P_pos l) - b l • 1))) +
                ((32 * u ^ 2) * (∑ l : Fin m, cHat l * b l) -
                  (16 * u ^ 2) * (∑ l : Fin m, (cHat l) ^ 2)) • 1)
                t' ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ)).m *
                ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (singleTestOp (bun.P_pos i) - b i • 1)).mat).trace =
              (reducedDataState (singleLossField bun.P_pos u cHat)
                (fun l => singleTestOp (bun.P_pos l)) u ρ t').exp_val (singleTestOp (bun.P_pos i) - b i • 1) := fun t' => by
            rw [hH_v cHat]
            have hev : evolveState (weakMeasH (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u) t'
                ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ) =
                weakMeasState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ t' := by
              apply MState.ext_m; rw [evolveState_mat, weakMeasState, mstateConj_m]
            rw [hev]
            exact weakMeasState_exp_val_data (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ t' _
          rw [show (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val (singleTestOp (bun.P_pos i)) - b i =
              (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ).exp_val (singleTestOp (bun.P_pos i) - b i • 1) by
            rw [MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one], replayState_exp_val]
          exact intervalIntegral.integral_congr fun t' _ => h1 t'
        · have hj : j'.val < s := of_decide_eq_true hflag
          have hle_s : j'.val + 1 ≤ s := by omega
          dsimp only [opts_of, m_step, j, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hle_s, huj]
          set cHat := pathPred (rotp r g 1) (fun k i' => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ i' else 0) j
          have h1 : ∀ t' : ℝ,
              Complex.re ((evolveState (weakMeasH ((-16 * u ^ 2) • ∑ i : Fin m, (pairQuantumTest (bun.P_pos i)).D)
                  (fun l => pairTestOp (bun.P_pos l)) u +
                (∑ l : Fin m, ((32 * u ^ 2 / 1) * cHat l) •
                  ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (pairTestOp (bun.P_pos l) - b l • 1))) +
                ((32 * u ^ 2) * (∑ l : Fin m, cHat l * b l) -
                  (16 * u ^ 2) * (∑ l : Fin m, (cHat l) ^ 2)) • 1)
                t' ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ))).m *
                ((1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (pairTestOp (bun.P_pos i) - b i • 1)).mat).trace =
              (reducedDataState (pairLossField bun.P_pos u cHat)
                (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) t').exp_val (pairTestOp (bun.P_pos i) - b i • 1) := fun t' => by
            rw [hH_tr cHat]
            have hev : evolveState (weakMeasH (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u) t'
                ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ)) =
                weakMeasState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) t' := by
              apply MState.ext_m; rw [evolveState_mat, weakMeasState, mstateConj_m]
            rw [hev]
            exact weakMeasState_exp_val_data (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) t' _
          rw [show (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val (pairTestOp (bun.P_pos i)) - b i =
              (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)).exp_val (pairTestOp (bun.P_pos i) - b i • 1) by
            rw [MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one], replayState_exp_val]
          exact intervalIntegral.integral_congr fun t' _ => h1 t')
      -- `hopt_sq`: `E[∑_i avgExpVal (T_i^2)] ≤ 1 * E_j` (since `‖R_i - b_i I‖ ≤ 1`, so `T_i^2 ≤ I` → `∑ ≤ m ≤ E_j`!)
      (fun j' => by
        let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
        have hpt_sq : ∀ h : DepPrefix P.StepOut (T + 1),
            ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := 1) j
              (P.u j) (P.yPastOf h j)
              (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤ (m : ℝ) := by
          intro h
          have hb_abs : ∀ i : Fin m, |b i| ≤ 1 / 2 := fun i => by
            have h1 := abs_exp_val_le_l2_opNorm ρ (singleTestOp (bun.P_pos i))
            exact h1.trans (singleTestOp_opNorm_le (bun.P_pos i))
          calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                suffices ∀ (flag : Bool), isFirst j' = flag →
                    (opts_of j' flag).avgExpVal (r := r) (g := g) (γ := 1) j (P.u j) (P.yPastOf h j)
                      (((opts_of j' flag).driftOp i).mat * ((opts_of j' flag).driftOp i).mat) ≤ 1 by
                  exact this (isFirst j') rfl
                rintro (_ | _) _
                · dsimp only [opts_of, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
                  set A : HermitianMat (QubitVec m × QubitVec n) ℂ :=
                    (1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (singleTestOp (bun.P_pos i) - b i • 1)
                  have hsq_le : ∀ (H_op : HermitianMat (QubitVec m × QubitVec n) ℂ) (t' : ℝ),
                      Complex.re ((evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ)).m *
                        (A.mat * A.mat)).trace ≤ 1 := fun H_op t' => by
                    set σt := evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ)
                    have h1 : Complex.re (σt.m * (A.mat * A.mat)).trace = σt.exp_val (A ^ 2) := by
                      rw [← sq, ← HermitianMat.mat_pow]; rfl
                    rw [h1]
                    have hnorm : ‖A.mat‖ ≤ 1 := by
                      have hkron := pair_kronecker_one_opNorm_le (d₁ := QubitVec m) (singleTestOp (bun.P_pos i) - b i • 1).mat
                      have htri : ‖(singleTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n) ℂ)).mat‖ ≤ 1 := by
                        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
                        have hsub := norm_sub_le (singleTestOp (bun.P_pos i)).mat ((b i : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
                        have h1n : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ ≤ 1 := by
                          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n)
                          exact unitary_l2_opNorm_le_one (by rw [Matrix.mem_unitaryGroup_iff']; simp)
                        have hsm : ‖((b i : ℝ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ))‖ ≤ 1 / 2 := by
                          rw [norm_smul, Real.norm_eq_abs]; nlinarith [hb_abs i, norm_nonneg (1 : Matrix (QubitVec n) (QubitVec n) ℂ)]
                        have hreal : (b i : ℝ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
                            (b i : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
                          ext a₁ b₁; simp [Complex.real_smul]
                        rw [← hreal] at hsub
                        linarith [singleTestOp_opNorm_le (bun.P_pos i)]
                      exact hkron.trans htri
                    exact (exp_val_sq_bounds σt A).2.trans (by nlinarith [norm_nonneg A.mat])
                  have hcont : ∀ (H_op : HermitianMat (QubitVec m × QubitVec n) ℂ),
                      Continuous (fun t' : ℝ =>
                        Complex.re ((evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ ρ)).m *
                          (A.mat * A.mat)).trace) := fun H_op =>
                    Complex.continuous_re.comp (continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun b₁ _ =>
                      (pair_continuous_mstateConj_entry H_op _ a₁ b₁).mul continuous_const)
                  calc ∫ t' in (0 : ℝ)..1, _ ≤ ∫ _t' in (0 : ℝ)..1, (1 : ℝ) :=
                        intervalIntegral.integral_mono_on zero_le_one ((hcont _).intervalIntegrable 0 1)
                          (continuous_const.intervalIntegrable 0 1) (fun t' _ => hsq_le _ t')
                    _ = 1 := by simp
                · dsimp only [opts_of, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
                  set A : HermitianMat (QubitVec m × (QubitVec n × QubitVec n)) ℂ :=
                    (1 : HermitianMat (QubitVec m) ℂ) ⊗ₖ (pairTestOp (bun.P_pos i) - b i • 1)
                  have hsq_le : ∀ (H_op : HermitianMat (QubitVec m × (QubitVec n × QubitVec n)) ℂ) (t' : ℝ),
                      Complex.re ((evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ))).m *
                        (A.mat * A.mat)).trace ≤ 1 := fun H_op t' => by
                    set σt := evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ))
                    have h1 : Complex.re (σt.m * (A.mat * A.mat)).trace = σt.exp_val (A ^ 2) := by
                      rw [← sq, ← HermitianMat.mat_pow]; rfl
                    rw [h1]
                    have hnorm : ‖A.mat‖ ≤ 1 := by
                      have hkron := pair_kronecker_one_opNorm_le (d₁ := QubitVec m) (pairTestOp (bun.P_pos i) - b i • 1).mat
                      have htri : ‖(pairTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ)).mat‖ ≤ 1 := by
                        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
                        have hsub := norm_sub_le (pairTestOp (bun.P_pos i)).mat ((b i : ℂ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ))
                        have h1n : ‖(1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)‖ ≤ 1 := by
                          let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
                          exact unitary_l2_opNorm_le_one (by rw [Matrix.mem_unitaryGroup_iff']; simp)
                        have hsm : ‖((b i : ℝ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ))‖ ≤ 1 / 2 := by
                          rw [norm_smul, Real.norm_eq_abs]; nlinarith [hb_abs i, norm_nonneg (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)]
                        have hreal : (b i : ℝ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) =
                            (b i : ℂ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) := by
                          ext a₁ b₁; simp [Complex.real_smul]
                        rw [← hreal] at hsub
                        linarith [pairTestOp_opNorm_le (bun.P_pos i)]
                      exact hkron.trans htri
                    exact (exp_val_sq_bounds σt A).2.trans (by nlinarith [norm_nonneg A.mat])
                  have hcont : ∀ (H_op : HermitianMat (QubitVec m × (QubitVec n × QubitVec n)) ℂ),
                      Continuous (fun t' : ℝ =>
                        Complex.re ((evolveState H_op t' ((MState.pure (ketPlusAll m)) ⊗ᴹ (ρ ⊗ᴹ ρ))).m *
                          (A.mat * A.mat)).trace) := fun H_op =>
                    Complex.continuous_re.comp (continuous_finsetSum _ fun a₁ _ => continuous_finsetSum _ fun b₁ _ =>
                      (pair_continuous_mstateConj_entry H_op _ a₁ b₁).mul continuous_const)
                  calc ∫ t' in (0 : ℝ)..1, _ ≤ ∫ _t' in (0 : ℝ)..1, (1 : ℝ) :=
                        intervalIntegral.integral_mono_on zero_le_one ((hcont _).intervalIntegrable 0 1)
                          (continuous_const.intervalIntegrable 0 1) (fun t' _ => hsq_le _ t')
                    _ = 1 := by simp
            _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        refine (probExpect_mono P.stepLaw hpt_sq).trans ?_
        rw [probExpect_const, one_mul]
        refine le_add_of_nonneg_right (probExpect_nonneg P.stepLaw fun h => ?_)
        exact add_nonneg (sub_nonneg.mpr (hV_ge j (Nat.succ_pos j'.val) (P.yPastOf h j)))
          (Finset.sum_nonneg fun (i : Fin m) _ => sq_nonneg (m_step j (P.yPastOf h j) i - b i)))
      -- `hopt_hol`: vacuously true since every `opts j'` is `.field`, never `.holevo`!
      (fun j' Stop instFin q τ T_op hcontra _ => by
        exfalso
        suffices ∀ (flag : Bool) (τ' : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep_of flag))
            (T_op' : Fin m → HermitianMat (d_rep_of flag) ℂ),
            opts_of j' flag = StepReplayOption.holevo Stop instFin q τ' T_op' → False by
          exact this (isFirst j') τ T_op hcontra
        rintro (_ | _) _ _ h' <;> cases h')
      hsubg
    exact ⟨hrates.1.trans (by nlinarith [show 0 ≤ 9 * ((g : ℝ) / (r : ℝ)) by positivity]),
      hrates.2.1.trans (by nlinarith [show 0 ≤ 20 * ((g : ℝ) / (r : ℝ)) by positivity])⟩
  · -- Option (ii): Jump (`2 * t < u ∧ pauliC1^2 * d / 16 ≤ m * t^2`) → `StepReplayOption.holevo` with `ξ k = t`!
    let isFirst : Fin T → Bool := fun j' => decide (j'.val < s)
    let d_rep_of : Bool → Type := fun flag =>
      match flag with
      | true => QubitVec n × QubitVec n
      | false => QubitVec n
    let : ∀ flag : Bool, Fintype (d_rep_of flag) := fun flag =>
      match flag with | true => inferInstance | false => inferInstance
    let : ∀ flag : Bool, DecidableEq (d_rep_of flag) := fun flag =>
      match flag with | true => inferInstance | false => inferInstance
    let d_rep : Fin T → Type := fun j' => d_rep_of (isFirst j')
    let opts_of : ∀ (j' : Fin T) (flag : Bool),
        StepReplayOption (j'.val + 1) m t 1 (d_rep_of flag) := fun j' flag =>
      match flag with
      | true =>
        StepReplayOption.holevo (j_val := j'.val + 1) (m := m) (ξ_j := t) (γ := 1)
          Unit inferInstance (ProbDistribution.constant ())
          (fun _ y_past =>
            let y_ext : Fin (T + 1) → Fin m → ℝ := fun k i => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ i else 0
            let cHat := pathPred (rotp r g 1) y_ext ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
            dephaseTwoReg P_all (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat)
              (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ)))
          (fun i => pairTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n × QubitVec n) ℂ))
      | false =>
        StepReplayOption.holevo (j_val := j'.val + 1) (m := m) (ξ_j := t) (γ := 1)
          Unit inferInstance (ProbDistribution.constant ())
          (fun _ y_past =>
            let y_ext : Fin (T + 1) → Fin m → ℝ := fun k i => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ i else 0
            let cHat := pathPred (rotp r g 1) y_ext ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
            dephaseCentral P_all (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat)
              (fun l => singleTestOp (bun.P_pos l)) u ρ))
          (fun i => singleTestOp (bun.P_pos i) - b i • (1 : HermitianMat (QubitVec n) ℂ))
    let opts : ∀ j' : Fin T, StepReplayOption (j'.val + 1) m t 1 (d_rep j') :=
      fun j' => opts_of j' (isFirst j')
    have hrates := prop_feedback_rates_general hg1 hgr one_pos le_rfl P (fun _ => t) u
      (fun k => by dsimp only [P, pairFeedbackProto]; by_cases hk : k.val = 0 <;> simp [hk, hbun_t, ht_le])
      (fun j hj _ => by dsimp only [P, pairFeedbackProto]; simp [hj.ne'])
      (fun _ => ht_pos)
      (fun k => by dsimp only [P, pairFeedbackProto]; by_cases hk : k.val = 0 <;> simp [hk, hbun_t, ht_le])
      (fun _ _ _ => le_rfl)
      (fun _ _ _ _ => by linarith)
      b V_ω 0 (m : ℝ) hV_ω_nn (Nat.cast_nonneg m)
      16 1 1 pairCHol 1 pairLambda (by norm_num) (by norm_num) (by norm_num) pairCHol_pos.le one_pos
      hu_sq (le_max_left _ _) hpb.2.2.2.1
      m_step (fun _ => by dsimp only [m_step]; simp) V_step hV_ge hΔ_bound hβ_bound hnoise_cond hmesh
      opts
      -- `hopt_mean`
      (fun j' y_past i => by
        let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
        have hre : ∀ {d' : Type} [Fintype d'] [DecidableEq d'] (σ : MState d') (X : HermitianMat d' ℂ),
            Complex.re (σ.m * X.mat).trace = σ.exp_val X := fun _ _ => rfl
        suffices ∀ (flag : Bool), isFirst j' = flag →
            (opts_of j' flag).avgExpVal (r := r) (g := g) (γ := 1) j t y_past
              ((opts_of j' flag).driftOp i).mat = m_step j y_past i - b i by
          exact this (isFirst j') rfl
        rintro (_ | _) hflag
        · have hj : ¬ j'.val < s := of_decide_eq_false hflag
          have hgt_s : ¬ j'.val + 1 ≤ s := by omega
          dsimp only [opts_of, m_step, j, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hgt_s, Fintype.sum_unique, probConst_self, one_mul]
          rw [hre, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one]
          rcases hbun_P i with ⟨jP, hjP⟩
          set cHat := pathPred (rotp r g 1) (fun k l => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ l else 0) j
          have hpres := (slotReplayState_pauli_dephase_holevo P_all hrank bun.P_pos hbun_P
            (fun _ : Fin 1 => singleLossField bun.P_pos u cHat) (fun _ => singleLossField_mem_pauliAlg P_all bun.P_pos hbun_P u cHat)
            u ρ 0 (ProbDistribution.constant 0)).1 0 jP
          have h0 : slotReplayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ 0 =
              WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat) (fun l => singleTestOp (bun.P_pos l)) u ρ := rfl
          rw [h0] at hpres
          dsimp only at hpres
          have hs : singleTestOp (bun.P_pos i) = (1 / 2 : ℝ) • pauliHerm (P_all jP) := by rw [hjP]; rfl
          rw [hs, MState.exp_val_smul, MState.exp_val_smul, hpres]
        · have hj : j'.val < s := of_decide_eq_true hflag
          have hle_s : j'.val + 1 ≤ s := by omega
          dsimp only [opts_of, m_step, j, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
          simp only [Nat.succ_ne_zero, ↓reduceIte, hle_s, Fintype.sum_unique, probConst_self, one_mul]
          rw [hre]
          rcases hbun_P i with ⟨jP, hjP⟩
          set cHat := pathPred (rotp r g 1) (fun k l => if hk : k.val < j'.val + 1 then y_past ⟨k.val, hk⟩ l else 0) j
          have hpres := dephaseTwoReg_exp_val P_all
            (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ))
            (pairTestOp (bun.P_pos i) - b i • 1)
            (by
              rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one, hjP]
              refine Submodule.sub_mem _ (pairTestOp_mem_inPairPauliSubalg P_all jP) ?_
              rw [show b i • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) = (b i : ℂ) • 1 from by ext a₁ b₁; simp [Complex.real_smul]]
              exact Submodule.smul_mem _ _ (one_mem_inPairPauliSubalg P_all))
          rw [hpres, MState.exp_val_sub, MState.exp_val_smul, MState.exp_val_one, mul_one])
      -- `hopt_sq`: `‖R_i - b_i I‖ ≤ 1` → `∑ ≤ m ≤ E_j`!
      (fun j' => by
        let j : Fin (T + 1) := ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩
        have hre : ∀ {d' : Type} [Fintype d'] [DecidableEq d'] (σ : MState d') (X : HermitianMat d' ℂ),
            Complex.re (σ.m * X.mat).trace = σ.exp_val X := fun _ _ => rfl
        have hb_abs : ∀ i : Fin m, |b i| ≤ 1 / 2 := fun i =>
          (abs_exp_val_le_l2_opNorm ρ (singleTestOp (bun.P_pos i))).trans (singleTestOp_opNorm_le (bun.P_pos i))
        have hpt_sq : ∀ h : DepPrefix P.StepOut (T + 1),
            ∑ i : Fin m, (opts j').avgExpVal (r := r) (g := g) (γ := 1) j
              t (P.yPastOf h j)
              (((opts j').driftOp i).mat * ((opts j').driftOp i).mat) ≤ (m : ℝ) := fun h => by
          calc ∑ i : Fin m, _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                suffices ∀ (flag : Bool), isFirst j' = flag →
                    (opts_of j' flag).avgExpVal (r := r) (g := g) (γ := 1) j t (P.yPastOf h j)
                      (((opts_of j' flag).driftOp i).mat * ((opts_of j' flag).driftOp i).mat) ≤ 1 by
                  exact this (isFirst j') rfl
                rintro (_ | _) _
                · dsimp only [opts_of, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
                  simp only [Fintype.sum_unique, probConst_self, one_mul]
                  set A : HermitianMat (QubitVec n) ℂ := singleTestOp (bun.P_pos i) - b i • 1
                  rw [← sq, ← HermitianMat.mat_pow, hre]
                  have htri : ‖A.mat‖ ≤ 1 := by
                    dsimp only [A]; rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
                    have hsub := norm_sub_le (singleTestOp (bun.P_pos i)).mat ((b i : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ))
                    have h1n : ‖(1 : Matrix (QubitVec n) (QubitVec n) ℂ)‖ ≤ 1 := by
                      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n)
                      exact unitary_l2_opNorm_le_one (by rw [Matrix.mem_unitaryGroup_iff']; simp)
                    have hsm : ‖((b i : ℝ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ))‖ ≤ 1 / 2 := by
                      rw [norm_smul, Real.norm_eq_abs]; nlinarith [hb_abs i, norm_nonneg (1 : Matrix (QubitVec n) (QubitVec n) ℂ)]
                    have hreal : (b i : ℝ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) =
                        (b i : ℂ) • (1 : Matrix (QubitVec n) (QubitVec n) ℂ) := by
                      ext a₁ b₁; simp [Complex.real_smul]
                    rw [← hreal] at hsub; linarith [singleTestOp_opNorm_le (bun.P_pos i)]
                  exact (exp_val_sq_bounds _ A).2.trans (by nlinarith [norm_nonneg A.mat])
                · dsimp only [opts_of, StepReplayOption.avgExpVal, StepReplayOption.driftOp]
                  simp only [Fintype.sum_unique, probConst_self, one_mul]
                  set A : HermitianMat (QubitVec n × QubitVec n) ℂ := pairTestOp (bun.P_pos i) - b i • 1
                  rw [← sq, ← HermitianMat.mat_pow, hre]
                  have htri : ‖A.mat‖ ≤ 1 := by
                    dsimp only [A]; rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one]
                    have hsub := norm_sub_le (pairTestOp (bun.P_pos i)).mat ((b i : ℂ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ))
                    have h1n : ‖(1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)‖ ≤ 1 := by
                      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec n × QubitVec n)
                      exact unitary_l2_opNorm_le_one (by rw [Matrix.mem_unitaryGroup_iff']; simp)
                    have hsm : ‖((b i : ℝ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ))‖ ≤ 1 / 2 := by
                      rw [norm_smul, Real.norm_eq_abs]; nlinarith [hb_abs i, norm_nonneg (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ)]
                    have hreal : (b i : ℝ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) =
                        (b i : ℂ) • (1 : Matrix (QubitVec n × QubitVec n) (QubitVec n × QubitVec n) ℂ) := by
                      ext a₁ b₁; simp [Complex.real_smul]
                    rw [← hreal] at hsub; linarith [pairTestOp_opNorm_le (bun.P_pos i)]
                  exact (exp_val_sq_bounds _ A).2.trans (by nlinarith [norm_nonneg A.mat])
            _ = (m : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        refine (probExpect_mono P.stepLaw hpt_sq).trans ?_
        rw [probExpect_const, one_mul]
        refine le_add_of_nonneg_right (probExpect_nonneg P.stepLaw fun h => ?_)
        exact add_nonneg (sub_nonneg.mpr (hV_ge j (Nat.succ_pos j'.val) (P.yPastOf h j)))
          (Finset.sum_nonneg fun (i : Fin m) _ => sq_nonneg (m_step j (P.yPastOf h j) i - b i)))
      -- `hopt_hol`: `≤ 4 d ln 2 ≤ pairCHol * t^2 * m` via `two_register_replayState_dephasing_holevo` & `slotReplayState_pauli_dephase_holevo`!
      (fun j' Stop instFin q τ T_op heq enc => by
        have h4d_le : 4 * (d : ℝ) * Real.log 2 ≤ pairCHol * t ^ 2 * (m : ℝ) := by
          unfold pairCHol
          have hc1 : 0 < pauliC1 ^ 2 := sq_pos_of_pos pauliC1_pos
          have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
          have h1 : 4 * (d : ℝ) ≤ (64 / pauliC1 ^ 2) * ((m : ℝ) * t ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hlog.le
          calc 4 * (d : ℝ) * Real.log 2 ≤ (64 / pauliC1 ^ 2) * ((m : ℝ) * t ^ 2) * Real.log 2 := h2
            _ = 64 * Real.log 2 / pauliC1 ^ 2 * t ^ 2 * (m : ℝ) := by ring
        suffices ∀ (flag : Bool) (τ' : Stop → (Fin (j'.val + 1) → Fin m → ℝ) → MState (d_rep_of flag))
            (T_op' : Fin m → HermitianMat (d_rep_of flag) ℂ),
            opts_of j' flag = StepReplayOption.holevo Stop instFin q τ' T_op' →
            ∑ t_stop : Stop, (q t_stop : ℝ) * holevoInfo (uniformSigns P.totalBits) (fun sv => τ' t_stop (enc sv)) ≤
              pairCHol * t ^ 2 * (m : ℝ) by
          exact this (isFirst j') τ T_op heq
        rintro (_ | _) τ' T_op' hopt'
        · dsimp only [opts_of] at hopt'
          cases hopt'
          simp only [Fintype.sum_unique, probConst_self, one_mul]
          have h2d := (slotReplayState_pauli_dephase_holevo P_all hrank bun.P_pos hbun_P
            (fun sv => singleLossField bun.P_pos u (pathPred (rotp r g 1)
              (fun k i => if hk : k.val < j'.val + 1 then enc sv ⟨k.val, hk⟩ i else 0) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))
            (fun sv => singleLossField_mem_pauliAlg P_all bun.P_pos hbun_P u _)
            u ρ 0 (uniformSigns P.totalBits)).2
          have h24 : 2 * (d : ℝ) * Real.log 2 ≤ 4 * (d : ℝ) * Real.log 2 := by
            have := Real.log_pos one_lt_two; nlinarith [Nat.cast_nonneg (α := ℝ) d]
          exact h2d.trans (h24.trans h4d_le)
        · dsimp only [opts_of] at hopt'
          cases hopt'
          simp only [Fintype.sum_unique, probConst_self, one_mul]
          exact (two_register_replayState_dephasing_holevo P_all hrank bun.P_pos hbun_P
            (fun sv => pairLossField bun.P_pos u (pathPred (rotp r g 1)
              (fun k i => if hk : k.val < j'.val + 1 then enc sv ⟨k.val, hk⟩ i else 0) ⟨j'.val + 1, Nat.succ_lt_succ j'.isLt⟩))
            (fun sv => pairLossField_mem_inPairPauliSubalg P_all bun.P_pos hbun_P u _)
            u (ρ ⊗ᴹ ρ) (uniformSigns P.totalBits)).2.trans h4d_le)
      hsubg
    exact ⟨hrates.1.trans (by nlinarith [show 0 ≤ 9 * ((g : ℝ) / (r : ℝ)) by positivity]),
      hrates.2.1.trans (by nlinarith [show 0 ≤ 20 * ((g : ℝ) / (r : ℝ)) by positivity])⟩

/-- Step output type for two-turn PairNoCap transition (`k' = 0`: `s * pairB a` shots; `k' > 0`: `pairB a` shots). -/
abbrev pairTransitionStepV {n m G : ℕ} (a u : ℝ) (bun : PairSavedBundle n m G) (k' : ℕ) : Type :=
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
  Fin (if k' = 0 then s * B else B) → (Fin (∑ _i : Fin m, (1 : ℕ)) → Bool × Fin M_k)

/-- Reconstruct reading `y_k i` from step-`k` output of `pairTransitionStepV`. -/
def pairStepReading {n m G : ℕ} (a u : ℝ) (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (k' : ℕ) (out : pairTransitionStepV a u bun k') (i : Fin m) : ℝ :=
  let s := rotStep (pauliR a) 1
  let B := pairB a
  let u_k : ℝ := if k' = 0 then bun.t else u
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
  let B_k : ℕ := if k' = 0 then s * B else B
  let d_i : ℝ := if k' = 0 then p_pos i / z_prev i else 1
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
  (d_i / (2 * u_k * (B_k : ℝ))) *
    ∑ l : Fin B_k, (1 / Real.sqrt ((1 : ℕ) : ℝ)) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => (eS.symm q).1 = i),
        (signVal (out l q).1 + cellMidpoint M_k (out l q).2)

/-- Step-`k'` batch protocol for two-turn PairNoCap training (`0`: `bun` readout; `1..s`: 2-copy `pairTestOp`;
    `s+1..2s`: 1-copy `singleTestOp`). -/
def pairTransitionStepProto {n m G : ℕ} (a u : ℝ)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u bun) k') :
    AdaptiveBatchProtocol (QubitVec n) (pairTransitionStepV a u bun k') 2 :=
  let r := pauliR a
  let s := rotStep r 1
  let B := pairB a
  let M_k : ℕ := if k' = 0 then max 1 (Nat.ceil (1 / bun.t)) else max 1 (Nat.ceil (1 / u))
  have hMk : 0 < M_k := by dsimp only [M_k]; split_ifs <;> exact le_max_left 1 _
  let S_k := ∑ _i : Fin m, (1 : ℕ)
  let eS : (Σ _i : Fin m, Fin 1) ≃ Fin S_k :=
    Fintype.equivFinOfCardEq (by simp [S_k, Fintype.card_sigma, Fintype.card_fin])
  if hk0 : k' = 0 then
    have hB_eq : (if k' = 0 then s * B else B) = s * B := ite_eq_left hk0
    protoMap (fun f l => f (Fin.cast hB_eq l))
      (protoRepeat (s * B)
        (protoBind (protoDepSeq G fun g' => (bun.circ g').readoutProto) fun trajs =>
          protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
              let i := (eS.symm q).1
              (boolToQubit.symm (trajs (bun.grp i) (bun.posInGrp i)), cells q))
            (offsetCellsProto (B := 2) S_k (fun _ => M_k) (fun _ => hMk))))
  else if hk_lt : k' < 2 * s + 1 then
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    let y_ext : Fin (2 * s + 1) → Fin m → ℝ := fun j i =>
      if hj : j.val < k' then pairStepReading a u bun p_pos z_prev j.val (depGet j.val hj pref) i else 0
    let cHat : Fin m → ℝ := pathPred (rotp r 2 1) y_ext ⟨k', hk_lt⟩
    if k' ≤ s then
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (twoCopyStep (pairWeakMeasPOVM (pairLossField bun.P_pos u cHat)
              (fun i => pairTestOp (bun.P_pos i)) u)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (boolToQubit.symm (y (eS.symm q).1), cells q))
              (offsetCellsProto (B := 2) S_k (fun _ => M_k) (fun _ => hMk))))
    else
      protoMap (fun f l => f (Fin.cast hB_eq l))
        (protoRepeat B
          (protoBind (singleCopyStep (pairWeakMeasPOVM (singleLossField bun.P_pos u cHat)
              (fun i => singleTestOp (bun.P_pos i)) u)) fun y =>
            protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) =>
                (boolToQubit.symm (y (eS.symm q).1), cells q))
              (offsetCellsProto (B := 2) S_k (fun _ => M_k) (fun _ => hMk))))
  else
    have hB_eq : (if k' = 0 then s * B else B) = B := ite_eq_right hk0
    protoMap (fun f l => f (Fin.cast hB_eq l))
      (protoRepeat B
        (protoMap (fun (cells : ∀ _q : Fin S_k, Fin M_k) (q : Fin S_k) => (false, cells q))
          (offsetCellsProto (B := 2) S_k (fun _ => M_k) (fun _ => hMk))))

/-- Extract `(C_tr, C_v)` from the `2 s + 1`-step prefix transcript of `pairTransitionStepProto`. -/
def pairTransitionBuildCircuits {n m G : ℕ} (a u : ℝ) (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (h : DepPrefix (pairTransitionStepV a u bun) (2 * rotStep (pauliR a) 1 + 1)) :
    PairTrainCircuit n m × PairVerifCircuit n m :=
  let r := pauliR a
  let s := rotStep r 1
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hr2 : 2 ≤ r := by
    have hR : (r : ℝ) = (2 : ℝ) ^ 18 / a ^ 2 := hpb.2.1
    have hge : (2 : ℝ) ≤ (r : ℝ) := by rw [hR, le_div_iff₀ (sq_pos_of_pos ha_pos)]; nlinarith [ha_pos, ha_le]
    exact_mod_cast hge
  have hpi1 := piWeight_nonneg_and_sum (r := r) (g := 1) (γ := 1) le_rfl (by omega) zero_lt_one le_rfl
  have hpi2 := piWeight_nonneg_and_sum (r := r) (g := 2) (γ := 1) (by omega) hr2 zero_lt_one le_rfl
  let wTr : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 1 1 ⟨j.val + 1, by omega⟩ ⟨1, by omega⟩ /
          rotP r 1 1 ⟨1 * s, Nat.lt_succ_self _⟩ ⟨1, by omega⟩)
      (fun j => hpi1.2.1 ⟨j.val, by omega⟩)
      (by
        have hsum := hpi1.2.2
        have h1s : 1 * s = s := one_mul s
        refine (Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin (1 * s)))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)).trans hsum)
  let wV : ProbDistribution (Fin s) :=
    ProbDistribution.mk'
      (fun j : Fin s =>
        rotp r 2 1 ⟨s + j.val + 1, by omega⟩ ⟨2, by omega⟩ /
          rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩)
      (fun j => hpi2.2.1 ⟨s + j.val, by omega⟩)
      (by
        have hsum := hpi2.2.2
        -- First `s` terms (`j' < s`) have `rotp r 2 1 j'.succ 2 = 0` by `rotp_prefix_one_two`!
        have hzero : ∀ j' : Fin (2 * s), j'.val < s →
            rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ = 0 := fun j' hj' => by
          have h0 := (rotp_prefix_one_two r 1 ⟨j'.val + 1, by omega⟩).2
          change rotp r 2 1 ⟨j'.val + 1, by omega⟩ ⟨2, by omega⟩ / _ = 0
          rw [h0, zero_div]
        refine Eq.trans ?_ hsum
        have hsplit : ∑ j' : Fin (2 * s),
              rotp r 2 1 j'.succ ⟨2, by omega⟩ / rotP r 2 1 ⟨2 * s, Nat.lt_succ_self _⟩ ⟨2, by omega⟩ =
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * s) => j'.val < s), _) +
            (∑ j' ∈ Finset.univ.filter (fun j' : Fin (2 * s) => ¬ j'.val < s), _) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit, Finset.sum_eq_zero (fun j' hj' => hzero j' (Finset.mem_filter.mp hj').2), zero_add]
        refine Finset.sum_bij (fun j _ => (⟨s + j.val, by omega⟩ : Fin (2 * s)))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j' hj' => ⟨⟨j'.val - s, by have := (Finset.mem_filter.mp hj').2; omega⟩, Finset.mem_univ _,
            Fin.ext (by have := (Finset.mem_filter.mp hj').2; dsimp; omega)⟩)
          (fun j _ => rfl))
  let y_full : Fin (2 * s + 1) → Fin m → ℝ := fun k i =>
    pairStepReading a u bun p_pos z_prev k.val (depGet k.val k.isLt h) i
  let C_tr : PairTrainCircuit n m :=
    { P_pos := bun.P_pos, u := u, hu_pos := hu, L_mix := s, weights := wTr
      fields := fun j => pairLossField bun.P_pos u (pathPred (rotp r 2 1) y_full ⟨j.val + 1, by omega⟩) }
  let C_v : PairVerifCircuit n m :=
    { P_pos := bun.P_pos, u := u, hu_pos := hu, L_mix := s, weights := wV
      fields := fun j => singleLossField bun.P_pos u (pathPred (rotp r 2 1) y_full ⟨s + j.val + 1, by omega⟩) }
  (C_tr, C_v)

/-- Full two-turn PairNoCap transition protocol (`app_full_pair.tex:16–46`):
    runs `2 s + 1` steps of `pairTransitionStepProto`, builds `(C_tr, C_v)`, runs `V(a, E)`
    Bell comparisons on `C_v`, and if `isFinal = true` also runs `V(a, E)` fresh 2-copy shots of
    `C_tr` + `V(a, E)` fresh 1-copy shots of `C_v` for the verified training-sign vote! -/
def pairTransitionProto {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ) :
    AdaptiveBatchProtocol (QubitVec n) (PairTransitionOut n m) 2 :=
  let s := rotStep (pauliR a) 1
  let V_E := pauliV a E
  protoBind (depPathBatchProto (pairTransitionStepV a u bun) (pairTransitionStepProto a u bun p_pos z_prev) (2 * s + 1)) fun h =>
    let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
    let C_tr := circuits.1
    let C_v := circuits.2
    protoBind (protoRepeat V_E C_v.bellCompareProto) fun bellOuts =>
      let zNew : Fin m → ℝ := fun i =>
        (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, bellPauliSign (bun.P_pos i) (bellOuts r') / 4
      match isFinal with
      | true =>
        protoBind (protoRepeat V_E C_tr.readoutProto) fun trReads =>
          protoMap (fun vReads : Fin V_E → QubitVec m =>
            let htr_hat : Fin m → ℝ := fun i =>
              (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u)
            let hv_hat : Fin m → ℝ := fun i =>
              (V_E : ℝ)⁻¹ * ∑ r' : Fin V_E, WUP.WeakMeasurement.qubitSign (vReads r' i) / (2 * u)
            let passed : Fin m → Bool := fun i =>
              decide (p_pos i / 2 ≤ |zNew i| ∧ 0 < htr_hat i * ((p_pos i / zNew i) * hv_hat i))
            { outVerif := C_v
              outTrain := C_tr
              zNew := zNew
              passed := passed
              voteSign := fun i => if passed i then some (decide (0 ≤ htr_hat i)) else none })
            (protoRepeat V_E C_v.readoutProto)
      | false =>
        .halt
          { outVerif := C_v
            outTrain := C_tr
            zNew := zNew
            passed := fun i => decide (p_pos i / 2 ≤ |zNew i|)
            voteSign := fun _ => none }

lemma pairTransitionProto_copies_le {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : AdaptiveBatchProtocol.Transcript (pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev)) :
    AdaptiveBatchProtocol.transcriptCopies τ ≤
      (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E := by
  let s := rotStep (pauliR a) 1
  let B := pairB a
  have hstep_cap : ∀ (k' : ℕ) (pref : DepPrefix (pairTransitionStepV a u bun) k')
      (τs : AdaptiveBatchProtocol.Transcript (pairTransitionStepProto a u bun p_pos z_prev k' pref)),
      AdaptiveBatchProtocol.transcriptCopies τs ≤
        if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B := by
    intro k' pref τs
    unfold pairTransitionStepProto at τs
    by_cases hk0 : k' = 0
    · simp only [hk0, ↓reduceIte]
      have h1 : AdaptiveBatchProtocol.transcriptCopies τs ≤ (s * B) * G := by
        refine transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, ↓reduceDIte]; rfl) ((s * B) * G) (fun τ' => ?_) τs
        rw [protoMap_transcriptCopies]
        refine protoRepeat_copies_le (s * B) _ (C := G) (fun τ1 => ?_) _
        refine (protoBind_transcriptCopies_le _ _ (C₁ := G) (C₂ := 0) (fun τseq => ?_) (fun _ τoff => ?_) τ1).trans_eq (Nat.add_zero G)
        · exact (protoDepSeq_copies_le G (fun g' => (bun.circ g').readoutProto) (fun _ => 1)
            (fun g' τg => ((bun.circ g').readoutProto_copies τg).le) τseq).trans_eq (by simp)
        · rw [protoMap_transcriptCopies]; exact (offsetCellsProto_copies _ _ _ _).le
      rw [mul_comm]; exact h1
    · by_cases hk_lt : k' < 2 * s + 1
      · by_cases hks : k' ≤ s
        · simp only [hk0, hks, ↓reduceIte]
          have hlt' : k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
          have hle' : k' ≤ rotStep (pauliR a) 1 := hks
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', hle', ↓reduceDIte, ↓reduceIte]; rfl) (B * 2) (fun τ' => ?_) τs).trans_eq (mul_comm B 2)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 2) (fun τ1 => ?_) _
          refine (protoBind_transcriptCopies_le _ _ (C₁ := 2) (C₂ := 0) (fun τw => (twoCopyStep_copies _ τw).le)
            (fun _ τoff => by rw [protoMap_transcriptCopies]; exact (offsetCellsProto_copies _ _ _ _).le) τ1).trans_eq (Nat.add_zero 2)
        · simp only [hk0, hks, ↓reduceIte]
          have hlt' : k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
          have hle' : ¬ k' ≤ rotStep (pauliR a) 1 := hks
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', hle', ↓reduceDIte, ↓reduceIte]; rfl) (B * 1) (fun τ' => ?_) τs).trans_eq (mul_one B)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 1) (fun τ1 => ?_) _
          refine (protoBind_transcriptCopies_le _ _ (C₁ := 1) (C₂ := 0) (fun τw => (singleCopyStep_copies _ τw).le)
            (fun _ τoff => by rw [protoMap_transcriptCopies]; exact (offsetCellsProto_copies _ _ _ _).le) τ1).trans_eq (Nat.add_zero 1)
      · simp only [hk0, ↓reduceIte]
        have hlt' : ¬ k' < 2 * rotStep (pauliR a) 1 + 1 := hk_lt
        have h0 : AdaptiveBatchProtocol.transcriptCopies τs ≤ 0 := by
          refine (transcriptCopies_le_nat_of_proto_eq (by simp only [hk0, hlt', ↓reduceDIte]; rfl) (B * 0) (fun τ' => ?_) τs).trans_eq (mul_zero B)
          rw [protoMap_transcriptCopies]
          refine protoRepeat_copies_le B _ (C := 0) (fun τ1 => by
            rw [protoMap_transcriptCopies]; exact (offsetCellsProto_copies _ _ _ _).le) _
        exact h0.trans (Nat.zero_le _)
  have htrain_cap : ∀ τh : AdaptiveBatchProtocol.Transcript (depPathBatchProto (pairTransitionStepV a u bun)
      (pairTransitionStepProto a u bun p_pos z_prev) (2 * s + 1)),
      AdaptiveBatchProtocol.transcriptCopies τh ≤ (G + 3) * pairN a := fun τh => by
    have hsum := depPathBatchProto_copies_le (pairTransitionStepV a u bun)
      (pairTransitionStepProto a u bun p_pos z_prev)
      (fun k' => if k' = 0 then G * (s * B) else if k' ≤ s then 2 * B else B) hstep_cap (2 * s + 1) τh
    have heval : ∑ k' : Fin (2 * s + 1), (if k'.val = 0 then G * (s * B) else if k'.val ≤ s then 2 * B else B) =
        (G + 3) * (s * B) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
      have hsplit : ∑ x : Fin (2 * s), (if x.val + 1 ≤ s then 2 * B else B) =
          (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * s) => x.val < s), 2 * B) +
          (∑ x ∈ Finset.univ.filter (fun x : Fin (2 * s) => ¬ x.val < s), B) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 * s) => x.val < s)
          (fun x : Fin (2 * s) => if x.val + 1 ≤ s then 2 * B else B)]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ite_eq_left (by have := (Finset.mem_filter.mp hx).2; omega)
        · refine Finset.sum_congr rfl fun x hx => ite_eq_right (by have := (Finset.mem_filter.mp hx).2; omega)
      have hc1 : (Finset.univ.filter (fun x : Fin (2 * s) => x.val < s)).card = s := by
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin s)))
          (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun y _ => ⟨⟨y.val, by have := y.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩)).trans ?_
        simp
      have hc2 : (Finset.univ.filter (fun x : Fin (2 * s) => ¬ x.val < s)).card = s := by
        have htot := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (2 * s))))
          (p := fun x : Fin (2 * s) => x.val < s) (f := fun _ => (1 : ℕ))
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
        omega
      rw [hsplit, Finset.sum_const, hc1, Finset.sum_const, hc2, smul_eq_mul, smul_eq_mul]
      ring
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum.trans_eq heval
  unfold pairTransitionProto at τ
  refine (protoBind_transcriptCopies_le _ _ (C₁ := (G + 3) * pairN a) (C₂ := (if isFinal then 5 else 2) * pauliV a E) htrain_cap (fun _ τb => ?_) τ).trans_eq rfl
  refine (protoBind_transcriptCopies_le _ _ (C₁ := 2 * pauliV a E) (C₂ := (if isFinal then 3 else 0) * pauliV a E)
    (fun τrep => (protoRepeat_copies_le (pauliV a E) _ (C := 2) (fun τ1 => (PairVerifCircuit.bellCompareProto_copies _ τ1).le) τrep).trans_eq (mul_comm _ 2))
    (fun _ τf => ?_) τb).trans_eq (by
      cases isFinal
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte]; ring)
  cases isFinal
  · cases τf; exact Nat.zero_le _
  · refine (protoBind_transcriptCopies_le _ _ (C₁ := 2 * pauliV a E) (C₂ := pauliV a E)
      (fun τtr => (protoRepeat_copies_le (pauliV a E) _ (C := 2) (fun τ1 => (PairTrainCircuit.readoutProto_copies _ τ1).le) τtr).trans_eq (mul_comm _ 2))
      (fun _ τv => by
        rw [protoMap_transcriptCopies]
        exact (protoRepeat_copies_le (pauliV a E) _ (C := 1) (fun τ1 => (PairVerifCircuit.readoutProto_copies _ τ1).le) _).trans_eq (mul_one _))
      τf).trans_eq (by simp; ring)

lemma pairTransitionProto_out_fields {n m G : ℕ} (a u : ℝ) (hu : 0 < u) (E : ℕ) (isFinal : Bool)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8) (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (τ : AdaptiveBatchProtocol.Transcript (pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev)) :
    let out := AdaptiveBatchProtocol.transcriptOut τ
    out.outVerif.u = u ∧
    out.outVerif.P_pos = bun.P_pos ∧
    (isFinal = true → ∀ i : Fin m, (out.voteSign i).isSome ↔ out.passed i = true) ∧
    (∀ q₁ q₂ : Fin m, bun.P_pos q₁ = bun.P_pos q₂ → p_pos q₁ = p_pos q₂ →
      z_prev q₁ = z_prev q₂ → out.zNew q₁ = out.zNew q₂) := by
  unfold pairTransitionProto at τ ⊢
  obtain ⟨τh, τ1, h1⟩ := protoBind_transcriptOut_exists _ _ τ
  obtain ⟨τb, τ2, h2⟩ := protoBind_transcriptOut_exists _ _ τ1
  cases isFinal
  · dsimp only; rw [h1, h2]; cases τ2
    refine ⟨rfl, rfl, fun h => Bool.noConfusion h, fun q₁ q₂ hP _ _ => by
      change (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos q₁) (AdaptiveBatchProtocol.transcriptOut τb r') / 4 = _
      rw [hP]; rfl⟩
  · obtain ⟨τtr, τv, h3⟩ := protoBind_transcriptOut_exists _ _ τ2
    obtain ⟨τvr, h4⟩ := protoMap_transcriptOut_exists _ _ τv
    dsimp only; rw [h1, h2, h3, h4]
    refine ⟨rfl, rfl, fun _ i => by
        dsimp only
        split_ifs with h
        · exact ⟨fun _ => h, fun _ => rfl⟩
        · exact ⟨fun hc => Bool.noConfusion hc, fun hp => absurd hp h⟩,
      fun q₁ q₂ hP _ _ => by dsimp only; rw [hP]⟩

private lemma pairTransition_bell_cond {n m G E : ℕ} (hE : 1 ≤ E)
    {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (ρ : MState (QubitVec n))
    (C_v : PairVerifCircuit n m) (i : Fin m) :
    let b : Fin m → ℝ := fun l => ρ.exp_val (singleTestOp (bun.P_pos l))
    let μV := AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_v.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ)
    let z := fun (xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit)) =>
      (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4
    let D_new := fun xs => excessCharge pauliEta0 a (z xs) (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))
    probEvent μV (fun xs => 0 < D_new xs) ≤ 2 * Real.exp (-128 * (E : ℝ)) ∧
    probEvent μV (fun xs => 0 < D_new xs) + probExpect μV D_new ≤ (2 : ℝ) ^ (-(100 * (E : ℝ))) := by
  intro b μV z D_new
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hV_E_ge := (hpb.2.2.2.2.2.2 E hE).1
  have hV_E_pos : 0 < pauliV a E := le_max_left 1 _
  have hμV : μV = probProdPi (fun _ : Fin (pauliV a E) => (bellPOVM n).measure (ρ ⊗ᴹ C_v.replayState ρ)) := by
    dsimp only [μV]; rw [protoRepeat_outputLaw]
    refine congrArg probProdPi (funext fun _ => ?_)
    rw [C_v.bellCompareProto_outputLaw, bellPOVM_measure_swap]
  rw [hμV]
  have hbt := bell_comparison_charge_tail ρ (C_v.replayState ρ) (bun.P_pos i)
    pauliEta0_pos pauliC1_pos pauliC1_le ha_pos hE hV_E_pos hV_E_ge
  refine ⟨(probEvent_mono _ fun xs hpos => ?_).trans (by simpa only [one_pow, mul_one] using hbt.2.1 1 zero_le_one), hbt.2.2⟩
  dsimp only [D_new, excessCharge] at hpos
  have hgt1 : 1 < (z xs - b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) ^ 2 / (pauliEta0 ^ 2 * a ^ 4) := by
    rcases lt_max_iff.mp hpos with h0 | h1
    · exact absurd h0 (lt_irrefl 0)
    · linarith
  have hden : 0 < pauliEta0 ^ 2 * a ^ 4 := mul_pos (sq_pos_of_pos pauliEta0_pos) (pow_pos ha_pos 4)
  have hsq : (pauliEta0 * a ^ 2) ^ 2 < |z xs - b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))| ^ 2 := by
    rw [sq_abs]; have := (one_lt_div hden).mp hgt1; nlinarith [show (pauliEta0 * a ^ 2) ^ 2 = pauliEta0 ^ 2 * a ^ 4 by ring]
  have hle : pauliEta0 * a ^ 2 ≤ |z xs - b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))| := by
    nlinarith [abs_nonneg (z xs - b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))), mul_pos pauliEta0_pos (sq_pos_of_pos ha_pos)]
  simpa only [one_mul, singleTestOp, b] using hle

/-- `hmode`-free per-position outgoing Bell comparison charge tail (`≤ 2^(-100 E)`) and
    final wrong-vote probability (`≤ 6 * exp(-128 E)`) for `pairTransitionProto`. -/
lemma pairTransitionProto_charge_and_wrong_vote {n m G E : ℕ}
    (hE : 1 ≤ E) {a u : ℝ} (hu : 0 < u)
    (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (isFinal : Bool) (ρ : MState (QubitVec n)) :
    let prot := pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev
    let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
    (∀ i : Fin m,
      probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
          (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) +
      probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
          (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) ≤
        (2 : ℝ) ^ (-(100 * (E : ℝ)))) ∧
    ((∀ i : Fin m, |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i) →
     isFinal = true → u = pauliC1 * a → ∀ i : Fin m,
      probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
        6 * Real.exp (-128 * (E : ℝ))) := by
  classical
  intro prot b
  constructor
  · intro i
    let g_ch : PairTransitionOut n m → ℝ := fun o =>
      (if 0 < excessCharge pauliEta0 a (o.zNew i) (b i * (o.outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))
       then (1 : ℝ) else 0) +
      excessCharge pauliEta0 a (o.zNew i) (b i * (o.outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))
    unfold prot pairTransitionProto
    rw [probEvent_eq_expect, ← probExpect_add, protoBind_probExpect_out (g := g_ch)]
    refine (probExpect_mono _ fun τh => ?_).trans_eq (probExpect_const _ _)
    dsimp only
    set C_v := (pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)).2
    rw [protoBind_probExpect_out (g := g_ch)]
    refine (probExpect_mono _ (g := fun (τb : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.bellCompareProto)) =>
      let z_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4
      (if 0 < excessCharge pauliEta0 a z_i (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) then (1 : ℝ) else 0) +
      excessCharge pauliEta0 a z_i (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) fun τb => ?_).trans ?_
    · dsimp only
      cases isFinal
      · dsimp only
        rw [halt_probExpect]
      · dsimp only
        rw [protoBind_probExpect_out (g := g_ch)]
        refine (probExpect_mono _ fun τtr => ?_).trans_eq (probExpect_const _ _)
        rw [protoMap_probExpect_out (h := g_ch)]
        dsimp only [g_ch, C_v]
        refine (probExpect_mono _ fun _ => ?_).trans_eq (probExpect_const _ _)
        split_ifs <;> exact le_rfl
    · rw [probExpect_add, ← probEvent_eq_expect,
        probEvent_transcript_eq_output (E := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
          0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
            (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))),
        probExpect_transcript_eq_output (f := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
          excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
            (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
      exact (pairTransition_bell_cond hE ha_pos ha_le ha_pow bun ρ C_v i).2
  · intro hpilot hfin_t hu_eq i
    subst hfin_t
    have hb_ge : ∀ j : Fin m, a ≤ |b j| := fun j => by
      have h1 : (b j) ^ 2 ≥ p_pos j - pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp (hpilot j).1).1]
      have h2 : a ^ 2 ≤ (b j) ^ 2 := by unfold pauliEta0 at h1; nlinarith [sq_pos_of_pos ha_pos, (hpilot j).2]
      nlinarith [sq_abs (b j), abs_nonneg (b j), ha_pos]
    have h2u_le : 2 * u ^ 2 ≤ pauliEta0 * a := by
      rw [hu_eq]; unfold pauliC1 pauliEta0; nlinarith [ha_pos, ha_le]
    let g_wr : PairTransitionOut n m → ℝ := fun o =>
      if o.voteSign i = some (decide (b i < 0)) then (1 : ℝ) else 0
    unfold prot pairTransitionProto
    rw [probEvent_eq_expect, protoBind_probExpect_out (g := g_wr)]
    refine (probExpect_mono _ fun τh => ?_).trans_eq (probExpect_const _ _)
    dsimp only
    set circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)
    set C_tr := circuits.1
    set C_v := circuits.2
    rw [protoBind_probExpect_out (g := g_wr)]
    refine (probExpect_mono _ (g := fun (τb : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.bellCompareProto)) =>
      let z_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4
      (if 0 < excessCharge pauliEta0 a z_i (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) then (1 : ℝ) else 0) +
        2 * Real.exp (-128 * (E : ℝ)) + 2 * Real.exp (-128 * (E : ℝ))) fun τb => ?_).trans ?_
    · dsimp only
      set z_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4
      by_cases hD : 0 < excessCharge pauliEta0 a z_i (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))
      · simp only [hD, ↓reduceIte]
        refine ((probExpect_mono _ (g := fun _ => (1 : ℝ)) fun _ => by dsimp only [g_wr]; split_ifs <;> norm_num).trans_eq (probExpect_const _ (1 : ℝ))).trans ?_
        linarith [Real.exp_pos (-128 * (E : ℝ))]
      · simp only [hD, ↓reduceIte, zero_add]
        have hD0 : bellCharge pauliEta0 a (b i) ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) z_i = 0 :=
          le_antisymm (not_lt.mp hD) (bellCharge_nonneg _ _ _ _ _)
        rw [protoBind_probExpect_out (g := g_wr)]
        refine (probExpect_mono _ (g := fun (τtr : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_tr.readoutProto)) =>
          let htr_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τtr r' i) / (2 * u)
          (if a / 8 < |htr_i - C_tr.hMean ρ i| then (1 : ℝ) else 0) + 2 * Real.exp (-128 * (E : ℝ))) fun τtr => ?_).trans ?_
        · dsimp only
          set htr_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τtr r' i) / (2 * u)
          by_cases hT : a / 8 < |htr_i - C_tr.hMean ρ i|
          · simp only [hT, ↓reduceIte]
            refine ((probExpect_mono _ (g := fun _ => (1 : ℝ)) fun _ => by dsimp only [g_wr]; split_ifs <;> norm_num).trans_eq (probExpect_const _ (1 : ℝ))).trans ?_
            linarith [Real.exp_pos (-128 * (E : ℝ))]
          · simp only [hT, ↓reduceIte, zero_add]
            rw [protoMap_probExpect_out (h := g_wr)]
            refine (probExpect_mono _ (g := fun (τvr : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.readoutProto)) =>
              let hv_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τvr r' i) / (2 * u)
              if a / 8 < |hv_i - C_v.hMean ρ i| then (1 : ℝ) else 0) fun τvr => ?_).trans ?_
            · dsimp only [g_wr]
              set hv_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τvr r' i) / (2 * u)
              change (if (if decide (p_pos i / 2 ≤ |z_i| ∧ 0 < htr_i * ((p_pos i / z_i) * hv_i)) = true
                  then some (decide (0 ≤ htr_i)) else none) = some (decide (b i < 0)) then (1 : ℝ) else 0) ≤
                if a / 8 < |hv_i - C_v.hMean ρ i| then (1 : ℝ) else 0
              by_cases hpass : decide (p_pos i / 2 ≤ |z_i| ∧ 0 < htr_i * ((p_pos i / z_i) * hv_i)) = true
              · simp only [hpass, ↓reduceIte, Option.some.injEq]
                by_cases hwr : decide (0 ≤ htr_i) = decide (b i < 0)
                · by_cases hV : a / 8 < |hv_i - C_v.hMean ρ i|
                  · simp only [hwr, hV, ↓reduceIte]; exact le_rfl
                  · exfalso
                    have ⟨hz_ge, hagree⟩ := of_decide_eq_true hpass
                    have hcert := (pair_nocap_deterministic_vote_costs pauliEta0_pos (by unfold pauliEta0; norm_num) ha_pos
                      (hb_ge i) (hpilot i).1 (C_v.readoutProto_bias ρ i) h2u_le hD0 (not_lt.mp hV) (not_lt.mp hT)).2.1 hz_ge
                    have hsame : 0 < htr_i * b i := by
                      have hmul := mul_pos hagree hcert
                      have hsq_pos : 0 < ((p_pos i / z_i) * hv_i) ^ 2 := by
                        have hne : (p_pos i / z_i) * hv_i ≠ 0 := fun h0 => by rw [h0, mul_zero] at hagree; linarith
                        exact sq_pos_of_ne_zero hne
                      have hrew : htr_i * ((p_pos i / z_i) * hv_i) * ((p_pos i / z_i) * hv_i * b i) =
                          ((p_pos i / z_i) * hv_i) ^ 2 * (htr_i * b i) := by ring
                      nlinarith
                    by_cases hbi : b i < 0
                    · rw [decide_eq_true hbi, decide_eq_true_iff] at hwr
                      nlinarith [mul_nonpos_of_nonneg_of_nonpos hwr hbi.le]
                    · rw [decide_eq_false hbi, decide_eq_false_iff_not, not_le] at hwr
                      have hbi_pos : 0 < b i := lt_of_le_of_ne (not_lt.mp hbi) (fun h0 => by rw [← h0, mul_zero] at hsame; linarith)
                      nlinarith [mul_neg_of_neg_of_pos hwr hbi_pos]
                · simp only [hwr, ↓reduceIte]; split_ifs <;> norm_num
              · simp only [hpass, ↓reduceIte, reduceCtorEq]; split_ifs <;> norm_num
            · rw [← probEvent_eq_expect,
                probEvent_transcript_eq_output (E := fun vReads : Fin (pauliV a E) → QubitVec m =>
                  a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (vReads r' i) / (2 * u) - C_v.hMean ρ i|)]
              exact C_v.readoutProto_hoeffding ρ ha_pos hu_eq hE i
        · rw [probExpect_add, probExpect_const, ← probEvent_eq_expect,
            probEvent_transcript_eq_output (E := fun trReads : Fin (pauliV a E) → QubitVec m =>
              a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u) - C_tr.hMean ρ i|)]
          have hhtr : probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) circuits.1.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun trReads : Fin (pauliV a E) → QubitVec m =>
                a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u) - C_tr.hMean ρ i|) ≤
              2 * Real.exp (-128 * (E : ℝ)) := C_tr.readoutProto_hoeffding ρ ha_pos hu_eq hE i
          linarith
    · rw [probExpect_add, probExpect_add, probExpect_const, ← probEvent_eq_expect,
        probEvent_transcript_eq_output (E := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
          0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
            (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
      have hbc := (pairTransition_bell_cond hE ha_pos ha_le ha_pow bun ρ C_v i).1
      linarith

private lemma pairStepReading_eq_stepReadout {n m G : ℕ} (g : ℕ) (a u : ℝ) (hu : 0 < u)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2) (ρ : MState (QubitVec n))
    (k : Fin (g * rotStep (pauliR a) 1 + 1))
    (out : (pairFeedbackProto g a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ).StepOut k.val)
    (i : Fin m) :
    pairStepReading a u bun p_pos z_prev k.val out i =
      (pairFeedbackProto g a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ).stepReadout k out i :=
  rfl

private lemma pairTransition_train_law {n m G : ℕ}
    (a u : ℝ) (hu : 0 < u) (bun : PairSavedBundle n m G)
    (p_pos z_prev : Fin m → ℝ) (hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2)
    (ρ : MState (QubitVec n)) :
    let s := rotStep (pauliR a) 1
    let P₁ := pairFeedbackProto 1 a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
    let P₂ := pairFeedbackProto 2 a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
    AdaptiveBatchProtocol.outputLaw
      (depPathBatchProto (pairTransitionStepV a u bun) (pairTransitionStepProto a u bun p_pos z_prev) (2 * s + 1))
      (AdaptiveBatchProtocol.iidSupply ρ) = P₂.stepLaw ∧
    depPathLaw P₂.stepKernel (1 * s + 1) = P₁.stepLaw := by
  intro s P₁ P₂
  let r := pauliR a
  have hoff_pair : ∀ {S : ℕ} (M : Fin S → ℕ) (hM : ∀ q, 0 < M q)
      (bits : Fin S → Bool) (s_val : ∀ q : Fin S, Bool × Fin (M q)),
      probEvent (AdaptiveBatchProtocol.transcriptLaw
          (protoMap (fun cells q => (bits q, cells q)) (offsetCellsProto (B := 2) S M hM))
          (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) =
      (if bits = (fun q => (s_val q).1) then (1 : ℝ) else 0) * ∏ q : Fin S, (1 / (M q : ℝ)) := by
    intro S M hM bits s_val
    rw [protoMap_probEvent_out (E := (· = s_val))]
    by_cases hy : bits = (fun q => (s_val q).1)
    · simp only [hy, ↓reduceIte, one_mul]
      have hiff : ∀ cells : ∀ q, Fin (M q),
          (fun q => ((s_val q).1, cells q)) = s_val ↔ cells = fun q => (s_val q).2 := fun cells => by
        constructor
        · intro h; funext q; exact congrArg Prod.snd (congrFun h q)
        · rintro rfl; funext q; exact Prod.ext rfl rfl
      have hc := offsetCellsProto_outputLaw (B := 2) S M hM (AdaptiveBatchProtocol.iidSupply ρ) (fun q => (s_val q).2)
      simpa [AdaptiveBatchProtocol.outputLaw, probMap_apply, probEvent, hiff] using hc
    · simp only [hy, ↓reduceIte, zero_mul]
      have hne : ∀ cells : ∀ q, Fin (M q), (fun q => (bits q, cells q)) ≠ s_val :=
        fun cells heq => hy (funext fun q => congrArg Prod.fst (congrFun heq q))
      simp [probEvent, hne]
  constructor
  · refine depPathBatchProto_outputLaw (pairTransitionStepV a u bun) (pairTransitionStepProto a u bun p_pos z_prev)
      P₂.stepKernel (AdaptiveBatchProtocol.iidSupply ρ) (fun k' pref => ?_) (2 * s + 1)
    dsimp only [pairTransitionStepProto, FeedbackProtocol.stepKernel]
    let eS : (Σ _i : Fin m, Fin 1) ≃ Fin (∑ _i : Fin m, (1 : ℕ)) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])
    by_cases hk0 : k' = 0
    · subst hk0
      rw [dite_eq_left rfl, dite_eq_left (Nat.succ_pos _)]
      rw [pair_protoMap_outputLaw, protoRepeat_outputLaw, pair_probMap_finCast_prodPi]
      refine congrArg probProdPi (funext fun _ => ?_)
      ext s_val; dsimp only [FeedbackProtocol.oneShotDist]
      rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
      change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
      rw [protoBind_probEvent_out (E := (· = s_val))]
      simp_rw [hoff_pair, probExpect_mul_const]; congr 1
      rw [← probEvent_eq_expect]
      have hseq := protoDepSeq_outputLaw G (fun g' => (bun.circ g').readoutProto) (AdaptiveBatchProtocol.iidSupply ρ)
      have htr := probEvent_transcript_eq_output (protoDepSeq G (fun g' => (bun.circ g').readoutProto))
        (AdaptiveBatchProtocol.iidSupply ρ) (fun trajs =>
          (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) =>
            boolToQubit.symm (trajs (bun.grp (eS.symm q).1) (bun.posInGrp (eS.symm q).1))) = fun q => (s_val q).1)
      rw [htr, hseq]
      have hprod_eq : (probProdPi fun g' : Fin G => AdaptiveBatchProtocol.outputLaw (bun.circ g').readoutProto (AdaptiveBatchProtocol.iidSupply ρ)) =
          probProdPi fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ :=
        congrArg probProdPi (funext fun g' => (bun.circ g').readoutProto_outputLaw ρ)
      rw [hprod_eq]
      have hP2 : P₂.shotLaw ⟨0, Nat.succ_pos _⟩ (P₂.yPastOfPrefix (Nat.zero_le _) pref) =
          probMap (fun (trajs : ∀ g' : Fin G, QubitVec (bun.mGrp g')) (q : Fin (P₂.S_shot 0)) =>
            boolToQubit.symm (trajs (bun.grp (P₂.shotCoord 0 q)) (bun.posInGrp (P₂.shotCoord 0 q))))
            (probProdPi fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ) := by
        dsimp only [P₂, pairFeedbackProto]; simp only [↓reduceDIte]; rfl
      rw [hP2, probMap_apply]; rfl
    · by_cases hk_lt : k' < 2 * s + 1
      · rw [dite_eq_right hk0, dite_eq_left hk_lt, dite_eq_left hk_lt]
        by_cases hks : k' ≤ s
        · rw [ite_eq_left hks, pair_protoMap_outputLaw, protoRepeat_outputLaw, pair_probMap_finCast_prodPi]
          refine congrArg probProdPi (funext fun _ => ?_)
          ext s_val; dsimp only [FeedbackProtocol.oneShotDist]
          rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
          change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
          rw [protoBind_probEvent_out (E := (· = s_val))]
          simp_rw [hoff_pair, probExpect_mul_const]; congr 1
          rw [← probEvent_eq_expect]
          let F_k := pairLossField bun.P_pos u (pathPred (rotp r 2 1)
            (fun j i => if hj : j.val < k' then pairStepReading a u bun p_pos z_prev j.val (depGet j.val hj pref) i else 0)
            ⟨k', hk_lt⟩)
          have hwm := twoCopyStep_outputLaw (pairWeakMeasPOVM F_k (fun i => pairTestOp (bun.P_pos i)) u) ρ
          have htr := probEvent_transcript_eq_output (twoCopyStep (pairWeakMeasPOVM F_k (fun i => pairTestOp (bun.P_pos i)) u))
            (AdaptiveBatchProtocol.iidSupply ρ) (fun y : QubitVec m =>
              (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => boolToQubit.symm (y (eS.symm q).1)) = fun q => (s_val q).1)
          refine htr.trans ?_
          rw [hwm]
          have hP2 : P₂.shotLaw ⟨k', hk_lt⟩ (P₂.yPastOfPrefix (le_of_lt hk_lt) pref) =
              probMap (fun (y : QubitVec m) (q : Fin (P₂.S_shot k')) => boolToQubit.symm (y (P₂.shotCoord k' q)))
                ((pairWeakMeasPOVM F_k (fun i => pairTestOp (bun.P_pos i)) u).measure (ρ ⊗ᴹ ρ)) := by
            have hks' : k' ≤ rotStep (pauliR a) 1 := hks
            dsimp only [P₂, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks', ↓reduceIte]; rfl
          rw [hP2, probMap_apply]; rfl
        · rw [ite_eq_right hks, pair_protoMap_outputLaw, protoRepeat_outputLaw, pair_probMap_finCast_prodPi]
          refine congrArg probProdPi (funext fun _ => ?_)
          ext s_val; dsimp only [FeedbackProtocol.oneShotDist]
          rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
          change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
          rw [protoBind_probEvent_out (E := (· = s_val))]
          simp_rw [hoff_pair, probExpect_mul_const]; congr 1
          rw [← probEvent_eq_expect]
          let F_k := singleLossField bun.P_pos u (pathPred (rotp r 2 1)
            (fun j i => if hj : j.val < k' then pairStepReading a u bun p_pos z_prev j.val (depGet j.val hj pref) i else 0)
            ⟨k', hk_lt⟩)
          have hwm := singleCopyStep_outputLaw (pairWeakMeasPOVM F_k (fun i => singleTestOp (bun.P_pos i)) u) ρ
          have htr := probEvent_transcript_eq_output (singleCopyStep (pairWeakMeasPOVM F_k (fun i => singleTestOp (bun.P_pos i)) u))
            (AdaptiveBatchProtocol.iidSupply ρ) (fun y : QubitVec m =>
              (fun q : Fin (∑ _i : Fin m, (1 : ℕ)) => boolToQubit.symm (y (eS.symm q).1)) = fun q => (s_val q).1)
          refine htr.trans ?_
          rw [hwm]
          have hP2 : P₂.shotLaw ⟨k', hk_lt⟩ (P₂.yPastOfPrefix (le_of_lt hk_lt) pref) =
              probMap (fun (y : QubitVec m) (q : Fin (P₂.S_shot k')) => boolToQubit.symm (y (P₂.shotCoord k' q)))
                ((pairWeakMeasPOVM F_k (fun i => singleTestOp (bun.P_pos i)) u).measure ρ) := by
            have hks' : ¬ k' ≤ rotStep (pauliR a) 1 := hks
            dsimp only [P₂, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks', ↓reduceIte]; rfl
          rw [hP2, probMap_apply]; rfl
      · rw [dite_eq_right hk0, dite_eq_right hk_lt, dite_eq_right hk_lt, pair_protoMap_outputLaw, protoRepeat_outputLaw, pair_probMap_finCast_prodPi]
        refine congrArg probProdPi (funext fun _ => ?_)
        ext s_val; dsimp only [FeedbackProtocol.oneShotDist]
        rw [AdaptiveBatchProtocol.outputLaw, probMap_apply]
        change probEvent _ (fun τ => AdaptiveBatchProtocol.transcriptOut τ = s_val) = _
        rw [hoff_pair]; congr 1
        by_cases h1 : (fun _ : Fin (∑ _i : Fin m, (1 : ℕ)) => false) = (fun q => (s_val q).1)
        · rw [ite_eq_left h1]; exact (probConst_apply_eq _ _ h1).symm
        · rw [ite_eq_right h1]; exact (probConst_apply_ne _ _ h1).symm
  · have hkern_eq : ∀ (k : ℕ) (hk : k < 1 * s + 1) (pref : DepPrefix P₁.StepOut k),
        P₂.stepKernel k pref = P₁.stepKernel k pref := fun k hk pref => by
      dsimp only [FeedbackProtocol.stepKernel]
      have hk2 : k < 2 * s + 1 := by omega
      rw [dite_eq_left hk, dite_eq_left hk2]
      refine congrArg probProdPi (funext fun _ => ?_)
      have hQ : P₂.shotLaw ⟨k, hk2⟩ (P₂.yPastOfPrefix (le_of_lt hk2) pref) =
          P₁.shotLaw ⟨k, hk⟩ (P₁.yPastOfPrefix (le_of_lt hk) pref) := by
        by_cases hk0 : k = 0
        · dsimp only [P₁, P₂, pairFeedbackProto]; simp only [hk0, ↓reduceDIte]; rfl
        · have hks : k ≤ rotStep (pauliR a) 1 := by dsimp only [s] at hk; omega
          have hL : P₂.shotLaw ⟨k, hk2⟩ (P₂.yPastOfPrefix (le_of_lt hk2) pref) =
              probMap (fun (y : QubitVec m) (q : Fin (P₂.S_shot k)) => boolToQubit.symm (y (P₂.shotCoord k q)))
                ((pairWeakMeasPOVM (pairLossField bun.P_pos u (pathPred (rotp r 2 1)
                  (fun j i => if hj : j.val < k then P₂.yPastOfPrefix (le_of_lt hk2) pref ⟨j.val, hj⟩ i else 0) ⟨k, hk2⟩))
                  (fun i => pairTestOp (bun.P_pos i)) u).measure (ρ ⊗ᴹ ρ)) := by
            dsimp only [P₂, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks, ↓reduceIte]; rfl
          have hR : P₁.shotLaw ⟨k, hk⟩ (P₁.yPastOfPrefix (le_of_lt hk) pref) =
              probMap (fun (y : QubitVec m) (q : Fin (P₁.S_shot k)) => boolToQubit.symm (y (P₁.shotCoord k q)))
                ((pairWeakMeasPOVM (pairLossField bun.P_pos u (pathPred (rotp r 1 1)
                  (fun j i => if hj : j.val < k then P₁.yPastOfPrefix (le_of_lt hk) pref ⟨j.val, hj⟩ i else 0) ⟨k, hk⟩))
                  (fun i => pairTestOp (bun.P_pos i)) u).measure (ρ ⊗ᴹ ρ)) := by
            dsimp only [P₁, pairFeedbackProto]; simp only [hk0, ↓reduceDIte, hks, ↓reduceIte]; rfl
          rw [hL, hR]
          have hpred : pathPred (rotp r 2 1)
              (fun j i => if hj : j.val < k then P₂.yPastOfPrefix (le_of_lt hk2) pref ⟨j.val, hj⟩ i else 0) ⟨k, hk2⟩ =
              pathPred (rotp r 1 1)
              (fun j i => if hj : j.val < k then P₁.yPastOfPrefix (le_of_lt hk) pref ⟨j.val, hj⟩ i else 0) ⟨k, hk⟩ :=
            pathPred_prefix_one_two _ _ (fun j => funext fun i => by
              by_cases hj : j.val < k
              · simp only [hj, ↓reduceDIte]; rfl
              · simp only [hj, ↓reduceDIte]) ⟨k, hk⟩
          rw [hpred]; rfl
      ext s_val; dsimp only [FeedbackProtocol.oneShotDist]
      rw [hQ]; rfl
    have hgen : ∀ (k : ℕ) (hk : k ≤ 1 * s + 1),
        depPathLaw P₂.stepKernel k = depPathLaw P₁.stepKernel k := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          dsimp only [depPathLaw]
          rw [ih (by omega)]
          congr 1; funext pref; exact hkern_eq k (by omega) pref
    exact hgen (1 * s + 1) le_rfl

private lemma pairTransition_step0_hVal {n m G : ℕ} (g : ℕ) (a u : ℝ) (hu : 0 < u)
    (bun : PairSavedBundle n m G) (p_pos z_prev : Fin m → ℝ)
    (hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2) (ρ : MState (QubitVec n)) (i : Fin m) :
    (pairFeedbackProto g a u hu bun (fun l => p_pos l / z_prev l) hhd0 ρ).hVal 0 (fun j => Fin.elim0 j) i =
      (p_pos i / z_prev i) * (bun.circ (bun.grp i)).hMean ρ (bun.posInGrp i) := by
  let s := rotStep (pauliR a) 1
  let P := pairFeedbackProto g a u hu bun (fun l => p_pos l / z_prev l) hhd0 ρ
  change P.hVal 0 (fun j => Fin.elim0 j) i = _
  unfold FeedbackProtocol.hVal
  have hd0 : P.d_mult 0 i = p_pos i / z_prev i := rfl
  have hu0 : P.u 0 = bun.t := rfl
  rw [hd0, hu0]
  let eMg : Fin (P.S_shot (0 : Fin (g * s + 1)).val) ≃ Fin m :=
    { toFun := fun q => P.shotCoord (0 : Fin (g * s + 1)).val q
      invFun := fun i => P.shotEquiv (0 : Fin (g * s + 1)).val ⟨i, ⟨0, P.hN_cnt _ i⟩⟩
      left_inv := fun q => by
        have heq : (⟨P.shotCoord (0 : Fin (g * s + 1)).val q, ⟨0, P.hN_cnt _ (P.shotCoord _ q)⟩⟩ :
            Σ i : Fin m, Fin (P.N_cnt (0 : Fin (g * s + 1)).val i)) =
            (P.shotEquiv (0 : Fin (g * s + 1)).val).symm q := by
          unfold FeedbackProtocol.shotCoord
          rcases h : (P.shotEquiv (0 : Fin (g * s + 1)).val).symm q with ⟨i', ⟨v, hv⟩⟩
          have h1 : P.N_cnt (0 : Fin (g * s + 1)).val i' = 1 := rfl
          have hv0 : v = 0 := by omega
          subst hv0; rfl
        dsimp only; rw [heq, Equiv.apply_symm_apply]
      right_inv := fun i => by
        unfold FeedbackProtocol.shotCoord
        exact congrArg Sigma.fst ((P.shotEquiv (0 : Fin (g * s + 1)).val).symm_apply_apply _) }
  have hlaw : P.shotLaw 0 (fun j => Fin.elim0 j) =
      probMap (fun (trajs : ∀ g' : Fin G, QubitVec (bun.mGrp g')) (q : Fin (P.S_shot (0 : Fin (g * s + 1)).val)) =>
        boolToQubit.symm (trajs (bun.grp (eMg q)) (bun.posInGrp (eMg q))))
        (probProdPi fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ) := by
    dsimp only [P, pairFeedbackProto]; simp only [Fin.val_zero, ↓reduceDIte]; rfl
  rw [hlaw, probExpect_map]
  have hsign : ∀ trajs : ∀ g' : Fin G, QubitVec (bun.mGrp g'),
      P.shotSignSum (0 : Fin (g * s + 1)).val (fun q => boolToQubit.symm (trajs (bun.grp (eMg q)) (bun.posInGrp (eMg q)))) i =
        WUP.WeakMeasurement.qubitSign (trajs (bun.grp i) (bun.posInGrp i)) := fun trajs => by
    unfold FeedbackProtocol.shotSignSum
    have hN1 : P.N_cnt (0 : Fin (g * s + 1)).val i = 1 := rfl
    rw [hN1, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
    rw [Finset.sum_eq_single (eMg.symm i)]
    · rw [signVal_boolToQubit_symm, eMg.apply_symm_apply]
    · intro q hq hne; exfalso; apply hne
      have hc : eMg q = i := (Finset.mem_filter.mp hq).2
      exact eMg.injective (hc.trans (eMg.apply_symm_apply i).symm)
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eMg.apply_symm_apply i⟩)
  simp_rw [hsign]
  have hmarg : probExpect (probProdPi fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ)
        (fun trajs => WUP.WeakMeasurement.qubitSign (trajs (bun.grp i) (bun.posInGrp i))) =
      probExpect ((bun.circ (bun.grp i)).readoutPOVM.measure ρ)
        (fun y => WUP.WeakMeasurement.qubitSign (y (bun.posInGrp i))) := by
    exact pair_probExpect_prodPi_coord (fun g' : Fin G => (bun.circ g').readoutPOVM.measure ρ) (bun.grp i)
      (fun y => WUP.WeakMeasurement.qubitSign (y (bun.posInGrp i)))
  rw [hmarg, ← bun.ht_eq (bun.grp i)]
  have hread := (bun.circ (bun.grp i)).probExpect_readout ρ (bun.posInGrp i)
  have hrew : probExpect ((bun.circ (bun.grp i)).readoutPOVM.measure ρ)
        (fun y => WUP.WeakMeasurement.qubitSign (y (bun.posInGrp i)) / (2 * (bun.circ (bun.grp i)).u)) =
      probExpect ((bun.circ (bun.grp i)).readoutPOVM.measure ρ)
        (fun y => WUP.WeakMeasurement.qubitSign (y (bun.posInGrp i))) / (2 * (bun.circ (bun.grp i)).u) := by
    unfold probExpect; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrew] at hread
  rw [← hread]; ring

private lemma pairTransition_drift_1000 {n M m d G : ℕ}
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    {a t u : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (ht_pos : 0 < t) (ht_le : t ≤ u) (hu_le : u ≤ pauliC1 * a)
    (bun : PairSavedBundle n m G) (hbun_t : bun.t = t)
    (hbun_P : ∀ i : Fin m, ∃ j : Fin M, bun.P_pos i = P_all j)
    (p_pos z_prev : Fin m → ℝ) (hpass_prev : ∀ i : Fin m, p_pos i / 2 ≤ |z_prev i|)
    (hmode : u = 2 * t ∨ (2 * t < u ∧ pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (m : ℝ) * t ^ 2))
    (ρ : MState (QubitVec n))
    (hpilot : ∀ i : Fin m, |p_pos i - (ρ.exp_val (singleTestOp (bun.P_pos i))) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i)
    (hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2) :
    let hu : 0 < u := lt_of_lt_of_le ht_pos ht_le
    let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
    let mbar_prev : Fin m → ℝ := fun i =>
      ((bun.circ (bun.grp i)).replayState ρ).exp_val (singleTestOp (bun.P_pos i))
    let D_in : ℝ := ∑ i : Fin m, excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)
    let P₂ := pairFeedbackProto 2 a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
    probExpect P₂.stepLaw (fun h =>
      let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
      (∑ i : Fin m, (circuits.1.hMean ρ i - b i) ^ 2) +
      (∑ i : Fin m, ((circuits.2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2)) ≤
      a ^ 2 * ((m : ℝ) + D_in) / 1000 := by
  intro hu b mbar_prev D_in P₂
  have hpb := pairParams_bounds ha_pos ha_le ha_pow
  have hb_ge : ∀ i : Fin m, a ≤ |b i| := fun i => by
    have h1 : (b i) ^ 2 ≥ p_pos i - pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp (hpilot i).1).1]
    have h2 : a ^ 2 ≤ (b i) ^ 2 := by unfold pauliEta0 at h1; nlinarith [sq_pos_of_pos ha_pos, (hpilot i).2]
    nlinarith [sq_abs (b i), abs_nonneg (b i), ha_pos]
  let s := rotStep (pauliR a) 1
  let P₁ := pairFeedbackProto 1 a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
  have hrates1 := pairFeedbackProto_rates (g := 1) le_rfl (by omega) P_all hrank ha_pos ha_le ha_pow
    ht_pos ht_le hu_le bun hbun_t hbun_P (fun i => p_pos i / z_prev i) hhd0 hmode ρ
  have hrates2 := pairFeedbackProto_rates (g := 2) (by omega) le_rfl P_all hrank ha_pos ha_le ha_pow
    ht_pos ht_le hu_le bun hbun_t hbun_P (fun i => p_pos i / z_prev i) hhd0 hmode ρ
  have hlaw_prefix : depPathLaw P₂.stepKernel (1 * s + 1) = P₁.stepLaw :=
    (pairTransition_train_law a u hu bun p_pos z_prev hhd0 ρ).2
  have hβ0_eq1 : ∀ i : Fin m, P₁.hVal 0 (fun j => Fin.elim0 j) i = P₂.hVal 0 (fun j => Fin.elim0 j) i := fun i =>
    (pairTransition_step0_hVal 1 a u hu bun p_pos z_prev hhd0 ρ i).trans
      (pairTransition_step0_hVal 2 a u hu bun p_pos z_prev hhd0 ρ i).symm
  have hβ0_bound : vecNormSq (fun i => P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
      16 * pauliEta0 ^ 2 * a ^ 2 * ((m : ℝ) + D_in) := by
    unfold vecNormSq
    have hterm : ∀ i : Fin m, (P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) ^ 2 ≤
        16 * pauliEta0 ^ 2 * a ^ 2 * (1 + excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)) := fun i => by
      rw [pairTransition_step0_hVal 2 a u hu bun p_pos z_prev hhd0 ρ i]
      have hres := rescaled_verification_bias_bound (η₀ := pauliEta0) (a := a) (u := t)
        (b := b i) (p := p_pos i) (mbar := mbar_prev i)
        (hbar := (bun.circ (bun.grp i)).hMean ρ (bun.posInGrp i)) (z := z_prev i)
        pauliEta0_pos (by unfold pauliEta0; norm_num) ha_pos (hb_ge i) (hpilot i).1 (hpass_prev i)
        (by
          have hb1 := (bun.circ (bun.grp i)).readoutProto_bias ρ (bun.posInGrp i)
          rw [bun.ht_eq (bun.grp i), hbun_t, bun.hP_eq i] at hb1; exact hb1)
        (by
          have ht_u : t ≤ pauliC1 * a := le_trans ht_le hu_le
          have h1 : t ^ 2 ≤ (pauliC1 * a) ^ 2 := pow_le_pow_left₀ ht_pos.le ht_u 2
          have h2 : 2 * pauliC1 ^ 2 * a ≤ pauliEta0 := by unfold pauliC1 pauliEta0; nlinarith [ha_le, ha_pos]
          nlinarith [ha_pos])
      have hD_eq : bellCharge pauliEta0 a (b i) (mbar_prev i) (z_prev i) =
          excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i) := rfl
      rw [hD_eq] at hres
      have hsq := sq_le_sq.mpr (hres.trans (le_abs_self _))
      have hnn : 0 ≤ 1 + excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i) := by
        linarith [excessCharge_nonneg pauliEta0 a (z_prev i) (b i * mbar_prev i)]
      have hr : (4 * pauliEta0 * a * Real.sqrt (1 + excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i))) ^ 2 =
          16 * pauliEta0 ^ 2 * a ^ 2 * (1 + excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)) := by
        rw [mul_pow, Real.sq_sqrt hnn]; ring
      linarith
    calc ∑ i : Fin m, _ ≤ ∑ i : Fin m, 16 * pauliEta0 ^ 2 * a ^ 2 * (1 + excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 16 * pauliEta0 ^ 2 * a ^ 2 * ((m : ℝ) + D_in) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  let truncH : DepPrefix P₂.StepOut (2 * s + 1) → DepPrefix P₁.StepOut (1 * s + 1) :=
    depTake (1 * s + 1) (by omega)
  have htr_eq : ∀ h : DepPrefix P₂.StepOut (2 * s + 1),
      (fun i => (pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).1.hMean ρ i) =
      P₁.hBar (truncH h) := fun h => by
    funext i
    dsimp only [pairTransitionBuildCircuits, PairTrainCircuit.hMean, FeedbackProtocol.hBar]
    rw [Finset.sum_div]
    refine Finset.sum_bij (fun j _ => ⟨j.val + 1, by omega⟩)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun j hj => ⟨⟨j.val - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun j _ => by
        rw [mul_div_assoc]
        congr 1
        have hval : P₁.hVal ⟨j.val + 1, by omega⟩ (P₁.yPastOf (truncH h) ⟨j.val + 1, by omega⟩) i =
            probeYMean (pairLossField bun.P_pos u (pathPred (rotp (pauliR a) 1 1)
              (fun k l => if hk : k.val < j.val + 1 then P₁.yPastOf (truncH h) ⟨j.val + 1, by omega⟩ ⟨k.val, hk⟩ l else 0)
              ⟨j.val + 1, by omega⟩)) (fun l => pairTestOp (bun.P_pos l)) u (ρ ⊗ᴹ ρ) i / (2 * u) := by
          unfold FeedbackProtocol.hVal
          have hd1 : P₁.d_mult ⟨j.val + 1, by omega⟩ i = 1 := P₁.hd_mult_pos _ (Nat.succ_pos _) i
          have hu1 : P₁.u ⟨j.val + 1, by omega⟩ = u := by dsimp only [P₁, pairFeedbackProto]; simp
          rw [hd1, hu1]
          let eM1 : Fin (P₁.S_shot (j.val + 1)) ≃ Fin m :=
            { toFun := fun q => P₁.shotCoord (j.val + 1) q
              invFun := fun i => P₁.shotEquiv (j.val + 1) ⟨i, ⟨0, P₁.hN_cnt (j.val + 1) i⟩⟩
              left_inv := fun q => by
                have heq : (⟨P₁.shotCoord (j.val + 1) q, ⟨0, P₁.hN_cnt (j.val + 1) (P₁.shotCoord (j.val + 1) q)⟩⟩ :
                    Σ i : Fin m, Fin (P₁.N_cnt (j.val + 1) i)) = (P₁.shotEquiv (j.val + 1)).symm q := by
                  unfold FeedbackProtocol.shotCoord
                  rcases h : (P₁.shotEquiv (j.val + 1)).symm q with ⟨i', ⟨v, hv⟩⟩
                  have h1 : P₁.N_cnt (j.val + 1) i' = 1 := rfl
                  have hv0 : v = 0 := by omega
                  subst hv0; rfl
                dsimp only; rw [heq, Equiv.apply_symm_apply]
              right_inv := fun i => by
                unfold FeedbackProtocol.shotCoord
                exact congrArg Sigma.fst ((P₁.shotEquiv (j.val + 1)).symm_apply_apply _) }
          have hle_s : j.val + 1 ≤ rotStep (pauliR a) 1 := by omega
          have hlaw : P₁.shotLaw ⟨j.val + 1, by omega⟩ (P₁.yPastOf (truncH h) ⟨j.val + 1, by omega⟩) =
              probMap (fun (y : QubitVec m) (q : Fin (P₁.S_shot (j.val + 1))) => boolToQubit.symm (y (eM1 q)))
                ((pairWeakMeasPOVM (pairLossField bun.P_pos u (pathPred (rotp (pauliR a) 1 1)
                  (fun k l => if hk : k.val < j.val + 1 then P₁.yPastOf (truncH h) ⟨j.val + 1, by omega⟩ ⟨k.val, hk⟩ l else 0)
                  ⟨j.val + 1, by omega⟩)) (fun l => pairTestOp (bun.P_pos l)) u).measure (ρ ⊗ᴹ ρ)) := by
            dsimp only [P₁, pairFeedbackProto]; simp only [Nat.succ_ne_zero, ↓reduceDIte, hle_s, ↓reduceIte]; rfl
          rw [hlaw, probExpect_map, pairWeakMeasPOVM_measure]
          have hss : ∀ y : QubitVec m,
              P₁.shotSignSum (j.val + 1) (fun q => boolToQubit.symm (y (eM1 q))) i =
                WUP.WeakMeasurement.qubitSign (y i) := fun y => by
            unfold FeedbackProtocol.shotSignSum
            have hN1 : P₁.N_cnt (j.val + 1) i = 1 := rfl
            rw [hN1, Nat.cast_one, Real.sqrt_one, div_one, one_mul]
            rw [Finset.sum_eq_single (eM1.symm i)]
            · rw [signVal_boolToQubit_symm, eM1.apply_symm_apply]
            · intro q hq hne; exfalso; apply hne
              have hc : eM1 q = i := (Finset.mem_filter.mp hq).2
              exact eM1.injective (hc.trans (eM1.apply_symm_apply i).symm)
            · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eM1.apply_symm_apply i⟩)
          simp_rw [hss]
          rw [one_div, mul_comm (2 * u)⁻¹, ← div_eq_mul_inv]; congr 1
          unfold probExpect; rw [probeYMean_eq_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [probeYProb_eq_povm]; ring
        rw [hval]
        have hpred : pathPred (rotp (pauliR a) 2 1) (fun k l => pairStepReading a u bun p_pos z_prev k.val (depGet k.val k.isLt h) l) ⟨j.val + 1, by omega⟩ =
            pathPred (rotp (pauliR a) 1 1) (fun k l => if hk : k.val < j.val + 1 then P₁.yPastOf (truncH h) ⟨j.val + 1, by omega⟩ ⟨k.val, hk⟩ l else 0)
              ⟨j.val + 1, by omega⟩ := by
          have h1 := pathPred_prefix_one_two (r := pauliR a) (γ := 1)
            (fun k l => pairStepReading a u bun p_pos z_prev k.val (depGet k.val (by omega) h) l)
            (fun k l => pairStepReading a u bun p_pos z_prev k.val (depGet k.val k.isLt h) l)
            (fun k => rfl) ⟨j.val + 1, by omega⟩
          rw [h1]
          funext l; unfold pathPred
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k.val < j.val + 1 := (Finset.mem_filter.mp hk).2
          simp only [hlt, ↓reduceDIte]
          congr 1
          dsimp only [FeedbackProtocol.yPastOf, FeedbackProtocol.yOf, truncH]
          have htake : depGet k.val (by omega) (depTake (1 * s + 1) (by omega) h) = depGet k.val (by omega) h :=
            depGet_depTake (α := P₂.StepOut) k.val k.isLt (by omega) h
          exact (pairStepReading_eq_stepReadout 1 a u hu bun p_pos z_prev hhd0 ρ k (depGet k.val (by omega) h) l).trans
            (congrArg (fun x => P₁.stepReadout k x l) htake.symm)
        rw [hpred])
  let m2 : ∀ j : Fin (2 * s + 1), (Fin j.val → Fin m → ℝ) → Fin m → ℝ := fun j y_past =>
    if j.val = 0 then b
    else
      let y_ext : Fin (2 * s + 1) → Fin m → ℝ := fun k l => if hk : k.val < j.val then y_past ⟨k.val, hk⟩ l else 0
      let cHat := pathPred (rotp (pauliR a) 2 1) y_ext j
      if j.val ≤ s then
        fun l => (WUP.WeakMeasurement.replayState (pairLossField bun.P_pos u cHat)
          (fun q => pairTestOp (bun.P_pos q)) u (ρ ⊗ᴹ ρ)).exp_val (pairTestOp (bun.P_pos l))
      else
        fun l => (WUP.WeakMeasurement.replayState (singleLossField bun.P_pos u cHat)
          (fun q => singleTestOp (bun.P_pos q)) u ρ).exp_val (singleTestOp (bun.P_pos l))
  have hv_eq : ∀ h : DepPrefix P₂.StepOut (2 * s + 1),
      (fun i => ((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) =
      fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val), P₂.piWeight j * m2 j (P₂.yPastOf h j) i := fun h => by
    funext i
    dsimp only [pairTransitionBuildCircuits, PairVerifCircuit.replayState]
    rw [mixMState_exp_val]
    have hsplit : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val), P₂.piWeight j * m2 j (P₂.yPastOf h j) i =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val ∧ j.val ≤ s), P₂.piWeight j * m2 j (P₂.yPastOf h j) i) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val ∧ ¬ j.val ≤ s), P₂.piWeight j * m2 j (P₂.yPastOf h j) i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun j : Fin (2 * s + 1) => 0 < j.val)
        (fun j : Fin (2 * s + 1) => j.val ≤ s)]
      simp only [Finset.filter_filter]
    rw [hsplit]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val ∧ j.val ≤ s), P₂.piWeight j * m2 j (P₂.yPastOf h j) i = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [piWeight_two_eq_zero_of_le P₂ j (Finset.mem_filter.mp hj).2.2, zero_mul]
    rw [hz, zero_add]
    refine Finset.sum_bij (fun j _ => (⟨s + j.val + 1, by omega⟩ : Fin (2 * s + 1)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
      (fun a _ b _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun j hj => ⟨⟨j.val - s - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun j _ => by
        have hne0 : s + j.val + 1 ≠ 0 := by omega
        have hnotle : ¬ s + j.val + 1 ≤ s := by omega
        dsimp only [m2]
        simp only [hne0, hnotle, ↓reduceIte]
        have hpred : pathPred (rotp (pauliR a) 2 1) (fun k l => pairStepReading a u bun p_pos z_prev k.val (depGet k.val k.isLt h) l) ⟨s + j.val + 1, by omega⟩ =
            pathPred (rotp (pauliR a) 2 1) (fun k l => if hk : k.val < s + j.val + 1 then P₂.yPastOf h ⟨s + j.val + 1, by omega⟩ ⟨k.val, hk⟩ l else 0)
              ⟨s + j.val + 1, by omega⟩ := by
          funext l; unfold pathPred
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k.val < s + j.val + 1 := (Finset.mem_filter.mp hk).2
          simp only [hlt, ↓reduceDIte]
          congr 1
        rw [hpred]; rfl)
  rw [probExpect_add]
  have hE1 : probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
        ((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).1.hMean ρ i - b i) ^ 2) ≤
      20 * ((1 : ℝ) / (pauliR a : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) + 68 * vecNormSq (fun i => P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) := by
    have h1 : probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
          ((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).1.hMean ρ i - b i) ^ 2) =
        probExpect P₂.stepLaw (fun h => vecNormSq (fun i => P₁.hBar (truncH h) i - b i)) := by
      unfold probExpect
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1; unfold vecNormSq
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x => (x - b i) ^ 2) (congrFun (htr_eq h) i)
    rw [h1]
    dsimp only [FeedbackProtocol.stepLaw, truncH]
    rw [probExpect_depPathLaw_take P₂.stepKernel (1 * s + 1) (by omega) (fun h₁ => vecNormSq (fun i => P₁.hBar h₁ i - b i)),
      hlaw_prefix]
    have hr1 : probExpect P₁.stepLaw (fun h => vecNormSq (fun i => P₁.hBar h i - b i)) ≤
        20 * (((1 : ℕ) : ℝ) / (pauliR a : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) +
        68 * vecNormSq (fun i => P₁.hVal 0 (fun j => Fin.elim0 j) i - b i) := hrates1.2
    simp only [hβ0_eq1, Nat.cast_one] at hr1
    exact hr1
  have hE2 : probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
        (((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2) ≤
      9 * ((2 : ℝ) / (pauliR a : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) + 32 * vecNormSq (fun i => P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) := by
    have h2 : probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
          (((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2) =
        probExpect P₂.stepLaw (fun h => vecNormSq (fun i =>
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val), P₂.piWeight j * m2 j (P₂.yPastOf h j) i) - b i)) := by
      unfold probExpect
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1; unfold vecNormSq
      exact Finset.sum_congr rfl fun i _ => congrArg (fun x => (x - b i) ^ 2) (congrFun (hv_eq h) i)
    rw [h2]
    have hr2 : probExpect P₂.stepLaw (fun h => vecNormSq (fun i =>
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * s + 1) => 0 < j.val), P₂.piWeight j * m2 j (P₂.yPastOf h j) i) - b i)) ≤
        9 * (((2 : ℕ) : ℝ) / (pauliR a : ℝ)) * ((5 / 4 : ℝ) * (m : ℝ)) +
        32 * vecNormSq (fun i => P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) := hrates2.1
    simp only [Nat.cast_ofNat] at hr2
    exact hr2
  have hterm1 : (20 * ((1 : ℝ) / (pauliR a : ℝ)) + 9 * ((2 : ℝ) / (pauliR a : ℝ))) * ((5 / 4 : ℝ) * (m : ℝ)) ≤
      a ^ 2 * (m : ℝ) / 2000 := by
    rw [show (20 * ((1 : ℝ) / (pauliR a : ℝ)) + 9 * ((2 : ℝ) / (pauliR a : ℝ))) * ((5 / 4 : ℝ) * (m : ℝ)) =
      (95 / 2 : ℝ) * (m : ℝ) / (pauliR a : ℝ) by ring, hpb.2.1]
    have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
    have hrew : (95 / 2 : ℝ) * (m : ℝ) / ((2 : ℝ) ^ 18 / a ^ 2) = (95 / (2 * (2 : ℝ) ^ 18)) * (a ^ 2 * (m : ℝ)) := by
      field_simp [ha2_ne]
    rw [hrew]; nlinarith [show 0 ≤ a ^ 2 * (m : ℝ) by positivity]
  have hterm2 : 100 * vecNormSq (fun i => P₂.hVal 0 (fun j => Fin.elim0 j) i - b i) ≤
      a ^ 2 * ((m : ℝ) + D_in) / 2000 := by
    have hc : 100 * (16 * pauliEta0 ^ 2) ≤ 1 / 2000 := by unfold pauliEta0; norm_num
    have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
    nlinarith [hβ0_bound, show 0 ≤ a ^ 2 * ((m : ℝ) + D_in) by positivity]
  have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
  nlinarith [hE1, hE2, hterm1, hterm2, show 0 ≤ a ^ 2 * D_in by positivity]

private lemma pair_probExpect_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (p : ProbDistribution α) (f : ι → α → ℝ) :
    probExpect p (fun x => ∑ i : ι, f i x) = ∑ i : ι, probExpect p (fun x => f i x) := by
  unfold probExpect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

private lemma pairTransition_expected_misses {n M m d G E : ℕ}
    (hE : 1 ≤ E)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    {a t u : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (ht_pos : 0 < t) (ht_le : t ≤ u) (hu_le : u ≤ pauliC1 * a)
    (bun : PairSavedBundle n m G) (hbun_t : bun.t = t)
    (hbun_P : ∀ i : Fin m, ∃ j : Fin M, bun.P_pos i = P_all j)
    (p_pos z_prev : Fin m → ℝ) (hpass_prev : ∀ i : Fin m, p_pos i / 2 ≤ |z_prev i|)
    (hmode : u = 2 * t ∨ (2 * t < u ∧ pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (m : ℝ) * t ^ 2))
    (isFinal : Bool) (ρ : MState (QubitVec n))
    (hpilot : ∀ i : Fin m, |p_pos i - (ρ.exp_val (singleTestOp (bun.P_pos i))) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i)
    (hfin_u : isFinal = true → u = pauliC1 * a) :
    let hu : 0 < u := lt_of_lt_of_le ht_pos ht_le
    let prot := pairTransitionProto a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev
    let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
    let mbar_prev : Fin m → ℝ := fun i =>
      ((bun.circ (bun.grp i)).replayState ρ).exp_val (singleTestOp (bun.P_pos i))
    let D_in : ℝ := ∑ i : Fin m, excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)
    probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∑ i : Fin m, if (AdaptiveBatchProtocol.transcriptOut τ).passed i = false then (1 : ℝ) else 0) ≤
      ((m : ℝ) + D_in) / 32 := by
  classical
  intro hu prot b mbar_prev D_in
  have hhd0 : ∀ i : Fin m, |p_pos i / z_prev i| ≤ 2 := fun i => by
    have hp_pos : 0 < p_pos i := by linarith [(hpilot i).2, sq_pos_of_pos ha_pos]
    have hz_pos : 0 < |z_prev i| := lt_of_lt_of_le (by linarith) (hpass_prev i)
    rw [abs_div, abs_of_pos hp_pos, div_le_iff₀ hz_pos]; linarith [hpass_prev i]
  have hb_ge : ∀ i : Fin m, a ≤ |b i| := fun i => by
    have h1 : (b i) ^ 2 ≥ p_pos i - pauliEta0 * a ^ 2 := by linarith [(abs_sub_le_iff.mp (hpilot i).1).1]
    have h2 : a ^ 2 ≤ (b i) ^ 2 := by unfold pauliEta0 at h1; nlinarith [sq_pos_of_pos ha_pos, (hpilot i).2]
    nlinarith [sq_abs (b i), abs_nonneg (b i), ha_pos]
  let P₂ := pairFeedbackProto 2 a u hu bun (fun i => p_pos i / z_prev i) hhd0 ρ
  have htrain_law : AdaptiveBatchProtocol.outputLaw
      (depPathBatchProto (pairTransitionStepV a u bun) (pairTransitionStepProto a u bun p_pos z_prev) (2 * rotStep (pauliR a) 1 + 1))
      (AdaptiveBatchProtocol.iidSupply ρ) = P₂.stepLaw :=
    (pairTransition_train_law a u hu bun p_pos z_prev hhd0 ρ).1
  have hdrift_1000 : probExpect P₂.stepLaw (fun h =>
      let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
      (∑ i : Fin m, (circuits.1.hMean ρ i - b i) ^ 2) +
      (∑ i : Fin m, ((circuits.2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2)) ≤
      a ^ 2 * ((m : ℝ) + D_in) / 1000 :=
    pairTransition_drift_1000 P_all hrank ha_pos ha_le ha_pow ht_pos ht_le hu_le
      bun hbun_t hbun_P p_pos z_prev hpass_prev hmode ρ hpilot hhd0
  let g_miss : PairTransitionOut n m → ℝ := fun o =>
    ∑ i : Fin m, if o.passed i = false then (1 : ℝ) else 0
  cases isFinal
  · -- Non-final (`isFinal = false`): miss iff `|zNew i| < p_pos i / 2`!
    unfold prot pairTransitionProto
    rw [protoBind_probExpect_out (g := g_miss)]
    refine (probExpect_mono _ (g := fun τh =>
      let C_v := (pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)).2
      (9 / a ^ 2) * (∑ i : Fin m, ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2) +
        (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ)))) fun τh => ?_).trans ?_
    · dsimp only
      set C_v := (pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)).2
      rw [protoBind_probExpect_out (g := g_miss)]
      refine (probExpect_mono _ (g := fun (τb : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.bellCompareProto)) =>
        ∑ i : Fin m,
          ((9 / a ^ 2) * ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2 +
           (if 0 < excessCharge pauliEta0 a
             ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4)
             (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) then (1 : ℝ) else 0))) fun τb => ?_).trans ?_
      · rw [halt_probExpect]
        dsimp only [g_miss]
        refine Finset.sum_le_sum fun i _ => ?_
        set z_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4
        split_ifs with hmiss hD
        · have : 0 ≤ (9 / a ^ 2) * ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2 := by positivity
          linarith
        · have hD0 : bellCharge pauliEta0 a (b i) ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) z_i = 0 :=
            le_antisymm (not_lt.mp hD) (bellCharge_nonneg _ _ _ _ _)
          have hdet := (pair_nocap_deterministic_vote_costs pauliEta0_pos (by unfold pauliEta0; norm_num) ha_pos
            (hb_ge i) (hpilot i).1 (hv := (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) (by simp)
            (u := 0) (by unfold pauliEta0; nlinarith [ha_pos]) hD0 (hv_hat := (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))
            (by simp; positivity) (htr := b i) (htr_hat := b i) (by simp; positivity)).1
            (not_le.mp (decide_eq_false_iff_not.mp hmiss))
          have hmul := mul_le_mul_of_nonneg_left hdet (show 0 ≤ 9 / a ^ 2 by positivity)
          have h1 : (9 / a ^ 2) * (a ^ 2 / 9) = 1 := by field_simp [(sq_pos_of_pos ha_pos).ne']
          linarith
        · positivity
        · positivity
      · rw [pair_probExpect_sum]
        have hsum_le : ∑ i : Fin m, probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a E) C_v.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τb => (9 / a ^ 2) * ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2 +
              (if 0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4)
                (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))) then (1 : ℝ) else 0)) ≤
            ∑ i : Fin m, ((9 / a ^ 2) * ((C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2 +
              (2 : ℝ) ^ (-(100 * (E : ℝ)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [probExpect_add, probExpect_const, ← probEvent_eq_expect,
            probEvent_transcript_eq_output (E := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
              0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
                (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))))]
          have hbc := (pairTransition_bell_cond hE ha_pos ha_le ha_pow bun ρ C_v i).2
          have hexp_nn : 0 ≤ probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_v.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun xs => excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
                (b i * (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) :=
            probExpect_nonneg _ fun _ => excessCharge_nonneg _ _ _ _
          linarith
        refine hsum_le.trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [probExpect_add, probExpect_const, probExpect_smul,
        probExpect_transcript_eq_output (f := fun h => ∑ i : Fin m,
          (((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2),
        htrain_law]
      have hle_sum : probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
            (((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2) ≤
          a ^ 2 * ((m : ℝ) + D_in) / 1000 :=
        (probExpect_mono _ fun h => le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hdrift_1000
      have hE1 : (2 : ℝ) ^ (-(100 * (E : ℝ))) ≤ (2 : ℝ) ^ (-100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have hE' : (1 : ℝ) ≤ (E : ℝ) := Nat.one_le_cast.mpr hE; linarith)
      have h9 : (9 / a ^ 2) * (a ^ 2 * ((m : ℝ) + D_in) / 1000) = 9 * ((m : ℝ) + D_in) / 1000 := by
        field_simp [(sq_pos_of_pos ha_pos).ne']
      have h2t : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 1000 := by
        rw [show (-100 : ℝ) = ((-100 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmul1 : (9 / a ^ 2) * probExpect P₂.stepLaw (fun h => ∑ i : Fin m,
            (((pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h).2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2) ≤
          9 * ((m : ℝ) + D_in) / 1000 :=
        (mul_le_mul_of_nonneg_left hle_sum (show 0 ≤ 9 / a ^ 2 by positivity)).trans_eq h9
      have hmul2 : (m : ℝ) * (2 : ℝ) ^ (-(100 * (E : ℝ))) ≤ (m : ℝ) * (1 / 1000) :=
        mul_le_mul_of_nonneg_left (hE1.trans h2t) hm_nn
      exact (add_le_add hmul1 hmul2).trans (by linarith)
  · -- Final (`isFinal = true`, `u = pauliC1 * a`): peel `protoBind`s directly!
    have hu_eq : u = pauliC1 * a := hfin_u rfl
    have h2u_le : 2 * u ^ 2 ≤ pauliEta0 * a := by
      rw [hu_eq]; unfold pauliC1 pauliEta0; nlinarith [ha_pos, ha_le]
    unfold prot pairTransitionProto
    rw [protoBind_probExpect_out (g := g_miss)]
    refine (probExpect_mono _ (g := fun τh =>
      let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)
      (9 / a ^ 2) * ((∑ i : Fin m, (circuits.1.hMean ρ i - b i) ^ 2) +
        (∑ i : Fin m, ((circuits.2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2)) +
        (m : ℝ) * ((2 : ℝ) ^ (-(100 * (E : ℝ))) + 4 * Real.exp (-128 * (E : ℝ)))) fun τh => ?_).trans ?_
    · dsimp only
      set circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev (AdaptiveBatchProtocol.transcriptOut τh)
      set C_tr := circuits.1
      set C_v := circuits.2
      set m_v : Fin m → ℝ := fun i => (C_v.replayState ρ).exp_val (singleTestOp (bun.P_pos i))
      set h_v : Fin m → ℝ := fun i => C_v.hMean ρ i
      set h_tr : Fin m → ℝ := fun i => C_tr.hMean ρ i
      rw [protoBind_probExpect_out (g := g_miss)]
      refine (probExpect_mono _ (g := fun (τb : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.bellCompareProto)) =>
        ∑ i : Fin m,
          ((9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
           (if 0 < excessCharge pauliEta0 a
             ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4)
             (b i * m_v i) then (1 : ℝ) else 0) +
           4 * Real.exp (-128 * (E : ℝ)))) fun τb => ?_).trans ?_
      · set z_i : Fin m → ℝ := fun i => (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4
        rw [protoBind_probExpect_out (g := g_miss)]
        refine (probExpect_mono _ (g := fun (τtr : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_tr.readoutProto)) =>
          ∑ i : Fin m,
            ((9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
             (if 0 < excessCharge pauliEta0 a (z_i i) (b i * m_v i) then (1 : ℝ) else 0) +
             2 * Real.exp (-128 * (E : ℝ)) +
             (if a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
               WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τtr r' i) / (2 * u) - h_tr i| then (1 : ℝ) else 0)))
          fun τtr => ?_).trans ?_
        · set htr_i : Fin m → ℝ := fun i => (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τtr r' i) / (2 * u)
          rw [protoMap_probExpect_out (h := g_miss)]
          refine (probExpect_mono _ (g := fun (τvr : AdaptiveBatchProtocol.Transcript (protoRepeat (pauliV a E) C_v.readoutProto)) =>
            ∑ i : Fin m,
              ((9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
               (if 0 < excessCharge pauliEta0 a (z_i i) (b i * m_v i) then (1 : ℝ) else 0) +
               (if a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E),
                 WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τvr r' i) / (2 * u) - h_v i| then (1 : ℝ) else 0) +
               (if a / 8 < |htr_i i - h_tr i| then (1 : ℝ) else 0))) fun τvr => ?_).trans ?_
          · dsimp only [g_miss]
            refine Finset.sum_le_sum fun i _ => ?_
            set hv_i := (pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (AdaptiveBatchProtocol.transcriptOut τvr r' i) / (2 * u)
            change (if decide (p_pos i / 2 ≤ |z_i i| ∧ 0 < htr_i i * ((p_pos i / z_i i) * hv_i)) = false then (1 : ℝ) else 0) ≤
              (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
              (if 0 < excessCharge pauliEta0 a (z_i i) (b i * m_v i) then (1 : ℝ) else 0) +
              (if a / 8 < |hv_i - h_v i| then (1 : ℝ) else 0) +
              (if a / 8 < |htr_i i - h_tr i| then (1 : ℝ) else 0)
            by_cases hM : decide (p_pos i / 2 ≤ |z_i i| ∧ 0 < htr_i i * ((p_pos i / z_i i) * hv_i)) = false
            · simp only [hM, ↓reduceIte]
              by_cases hD : 0 < excessCharge pauliEta0 a (z_i i) (b i * m_v i)
              · simp only [hD, ↓reduceIte]
                have h1 : 0 ≤ (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) := by positivity
                have h2 : 0 ≤ (if a / 8 < |hv_i - h_v i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
                have h3 : 0 ≤ (if a / 8 < |htr_i i - h_tr i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
                linarith
              · by_cases hV : a / 8 < |hv_i - h_v i|
                · simp only [hD, hV, ↓reduceIte]
                  have h1 : 0 ≤ (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) := by positivity
                  have h3 : 0 ≤ (if a / 8 < |htr_i i - h_tr i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
                  linarith
                · by_cases hT : a / 8 < |htr_i i - h_tr i|
                  · simp only [hD, hV, hT, ↓reduceIte]
                    have h1 : 0 ≤ (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) := by positivity
                    linarith
                  · simp only [hD, hV, hT, ↓reduceIte, add_zero]
                    have hD0 : bellCharge pauliEta0 a (b i) (m_v i) (z_i i) = 0 :=
                      le_antisymm (not_lt.mp hD) (bellCharge_nonneg _ _ _ _ _)
                    have hdet := pair_nocap_deterministic_vote_costs pauliEta0_pos (by unfold pauliEta0; norm_num) ha_pos
                      (hb_ge i) (hpilot i).1 (C_v.readoutProto_bias ρ i) h2u_le hD0 (not_lt.mp hV) (not_lt.mp hT)
                    have hM' : |z_i i| < p_pos i / 2 ∨ htr_i i * ((p_pos i / z_i i) * hv_i) ≤ 0 := by
                      rw [decide_eq_false_iff_not, not_and_or, not_le, not_lt] at hM; exact hM
                    have hcost : a ^ 2 / 9 ≤ (h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2 := by
                      rcases hM' with hcomp | hdis
                      · have hmv : a ^ 2 / 9 ≤ (m_v i - b i) ^ 2 := hdet.1 hcomp
                        nlinarith [sq_nonneg (h_tr i - b i)]
                      · by_cases hcomp : |z_i i| < p_pos i / 2
                        · have hmv : a ^ 2 / 9 ≤ (m_v i - b i) ^ 2 := hdet.1 hcomp
                          nlinarith [sq_nonneg (h_tr i - b i)]
                        · have hsign := hdet.2.1 (not_lt.mp hcomp)
                          have htr_b : htr_i i * b i ≤ 0 := by
                            have hv_ne : (p_pos i / z_i i) * hv_i ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsign; linarith
                            have hprod : (htr_i i * b i) * ((p_pos i / z_i i) * hv_i) ^ 2 ≤ 0 := by
                              have hmul := mul_nonpos_of_nonpos_of_nonneg hdis hsign.le
                              linarith [show (htr_i i * ((p_pos i / z_i i) * hv_i)) * (((p_pos i / z_i i) * hv_i) * b i) =
                                (htr_i i * b i) * ((p_pos i / z_i i) * hv_i) ^ 2 by ring]
                            have hv2_pos : 0 < ((p_pos i / z_i i) * hv_i) ^ 2 := sq_pos_of_ne_zero hv_ne
                            nlinarith
                          have := hdet.2.2 htr_b; nlinarith [sq_nonneg (m_v i - b i)]
                    have hmul := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 9 / a ^ 2 by positivity)
                    have h1 : (9 / a ^ 2) * (a ^ 2 / 9) = 1 := by field_simp [(sq_pos_of_pos ha_pos).ne']
                    linarith
            · rw [ite_eq_right hM]
              have h1 : 0 ≤ (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) := by positivity
              have h2 : 0 ≤ (if 0 < excessCharge pauliEta0 a (z_i i) (b i * m_v i) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              have h3 : 0 ≤ (if a / 8 < |hv_i - h_v i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              have h4 : 0 ≤ (if a / 8 < |htr_i i - h_tr i| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              linarith
          · rw [pair_probExpect_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const, probExpect_const,
              ← probEvent_eq_expect,
              probEvent_transcript_eq_output (E := fun vReads : Fin (pauliV a E) → QubitVec m =>
                a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (vReads r' i) / (2 * u) - h_v i|)]
            have hhv : probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) circuits.2.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
                (fun vReads : Fin (pauliV a E) → QubitVec m =>
                  a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (vReads r' i) / (2 * u) - h_v i|) ≤
                2 * Real.exp (-128 * (E : ℝ)) := C_v.readoutProto_hoeffding ρ ha_pos hu_eq hE i
            dsimp only [htr_i]
            linarith
        · rw [pair_probExpect_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [probExpect_add, probExpect_add, probExpect_add, probExpect_const, probExpect_const, probExpect_const,
            ← probEvent_eq_expect,
            probEvent_transcript_eq_output (E := fun trReads : Fin (pauliV a E) → QubitVec m =>
              a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u) - h_tr i|)]
          have hhtr : probEvent (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) circuits.1.readoutProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun trReads : Fin (pauliV a E) → QubitVec m =>
                a / 8 < |(pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), WUP.WeakMeasurement.qubitSign (trReads r' i) / (2 * u) - h_tr i|) ≤
              2 * Real.exp (-128 * (E : ℝ)) := C_tr.readoutProto_hoeffding ρ ha_pos hu_eq hE i
          dsimp only [z_i]
          linarith
      · rw [pair_probExpect_sum]
        have hsum_le : ∑ i : Fin m, probExpect (AdaptiveBatchProtocol.transcriptLaw (protoRepeat (pauliV a E) C_v.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
            (fun τb => (9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
              (if 0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (AdaptiveBatchProtocol.transcriptOut τb r') / 4)
                (b i * m_v i) then (1 : ℝ) else 0) + 4 * Real.exp (-128 * (E : ℝ))) ≤
            ∑ i : Fin m, ((9 / a ^ 2) * ((h_tr i - b i) ^ 2 + (m_v i - b i) ^ 2) +
              ((2 : ℝ) ^ (-(100 * (E : ℝ))) + 4 * Real.exp (-128 * (E : ℝ)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [probExpect_add, probExpect_add, probExpect_const, probExpect_const, ← probEvent_eq_expect,
            probEvent_transcript_eq_output (E := fun xs : Fin (pauliV a E) → (Fin n → Qubit × Qubit) =>
              0 < excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
                (b i * m_v i))]
          have hbc := (pairTransition_bell_cond hE ha_pos ha_le ha_pow bun ρ C_v i).2
          have hexp_nn : 0 ≤ probExpect (AdaptiveBatchProtocol.outputLaw (protoRepeat (pauliV a E) C_v.bellCompareProto) (AdaptiveBatchProtocol.iidSupply ρ))
              (fun xs => excessCharge pauliEta0 a ((pauliV a E : ℝ)⁻¹ * ∑ r' : Fin (pauliV a E), bellPauliSign (bun.P_pos i) (xs r') / 4)
                (b i * m_v i)) := probExpect_nonneg _ fun _ => excessCharge_nonneg _ _ _ _
          linarith
        refine hsum_le.trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [probExpect_add, probExpect_const, probExpect_smul,
        probExpect_transcript_eq_output (f := fun h =>
          let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
          (∑ i : Fin m, (circuits.1.hMean ρ i - b i) ^ 2) +
          (∑ i : Fin m, ((circuits.2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2)),
        htrain_law]
      have hE1 : (2 : ℝ) ^ (-(100 * (E : ℝ))) ≤ (2 : ℝ) ^ (-100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by have hE' : (1 : ℝ) ≤ (E : ℝ) := Nat.one_le_cast.mpr hE; linarith)
      have hE2 : Real.exp (-128 * (E : ℝ)) ≤ Real.exp (-128) :=
        Real.exp_le_exp.mpr (by have hE' : (1 : ℝ) ≤ (E : ℝ) := Nat.one_le_cast.mpr hE; linarith)
      have h9 : (9 / a ^ 2) * (a ^ 2 * ((m : ℝ) + D_in) / 1000) = 9 * ((m : ℝ) + D_in) / 1000 := by
        field_simp [(sq_pos_of_pos ha_pos).ne']
      have h2t : (2 : ℝ) ^ (-100 : ℝ) ≤ 1 / 1000 := by
        rw [show (-100 : ℝ) = ((-100 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
      have hexp64 : (65 : ℝ) ≤ Real.exp 64 := by linarith [Real.add_one_le_exp (64 : ℝ)]
      have hexp128 : (4225 : ℝ) ≤ Real.exp 128 := by
        rw [show (128 : ℝ) = 64 + 64 by norm_num, Real.exp_add]; nlinarith
      have hexp_neg : Real.exp (-128) ≤ 1 / 4225 := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hexp128
      have hD_nn : 0 ≤ D_in := Finset.sum_nonneg fun _ _ => excessCharge_nonneg _ _ _ _
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsum_tail : (2 : ℝ) ^ (-(100 * (E : ℝ))) + 4 * Real.exp (-128 * (E : ℝ)) ≤ 1 / 500 := by
        have h1 : (2 : ℝ) ^ (-(100 * (E : ℝ))) ≤ 1 / 1000 := hE1.trans h2t
        have h2 : Real.exp (-128 * (E : ℝ)) ≤ 1 / 4225 := hE2.trans hexp_neg
        calc (2 : ℝ) ^ (-(100 * (E : ℝ))) + 4 * Real.exp (-128 * (E : ℝ))
            ≤ 1 / 1000 + 4 * (1 / 4225) := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
          _ ≤ 1 / 500 := by norm_num
      have hmul1 : (9 / a ^ 2) * probExpect P₂.stepLaw (fun h =>
            let circuits := pairTransitionBuildCircuits a u hu ha_pos ha_le ha_pow bun p_pos z_prev h
            (∑ i : Fin m, (circuits.1.hMean ρ i - b i) ^ 2) +
            (∑ i : Fin m, ((circuits.2.replayState ρ).exp_val (singleTestOp (bun.P_pos i)) - b i) ^ 2)) ≤
          9 * ((m : ℝ) + D_in) / 1000 :=
        (mul_le_mul_of_nonneg_left hdrift_1000 (show 0 ≤ 9 / a ^ 2 by positivity)).trans_eq h9
      have hmul2 : (m : ℝ) * ((2 : ℝ) ^ (-(100 * (E : ℝ))) + 4 * Real.exp (-128 * (E : ℝ))) ≤ (m : ℝ) * (1 / 500) :=
        mul_le_mul_of_nonneg_left hsum_tail hm_nn
      exact (add_le_add hmul1 hmul2).trans (by linarith)

/-- **Two-turn PairNoCap one-transition theorem (`app_full_pair.tex:26–51`):**
    1. Deterministic copy cap `≤ (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E`,
    2. Expected misses `≤ (m + D_in) / 32` (for both non-final comparison and final verified vote!),
    3. Per-position comparison charge tail `probEvent (0 < D_new) + probExpect D_new ≤ 2 ^ (-(100 * E))`,
    4. When `isFinal = true ∧ u = pauliC1 * a`, per-position wrong-vote prob `≤ 6 * exp(-128 * E)`! -/
theorem prop_pair_one_transition {n M m d G E : ℕ}
    (hE : 1 ≤ E)
    (P_all : Fin M → PauliString n) (hrank : (pauliCommMatrix P_all).rank = 2 * d)
    {a t u : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1 / 8)
    (ha_pow : ∃ e : ℕ, a = (2 : ℝ) ^ (-(e : ℤ)))
    (ht_pos : 0 < t) (ht_le : t ≤ u) (hu_le : u ≤ pauliC1 * a)
    (bun : PairSavedBundle n m G) (hbun_t : bun.t = t)
    (hbun_P : ∀ i : Fin m, ∃ j : Fin M, bun.P_pos i = P_all j)
    (p_pos z_prev : Fin m → ℝ) (hpass_prev : ∀ i : Fin m, p_pos i / 2 ≤ |z_prev i|)
    (hmode : u = 2 * t ∨ (2 * t < u ∧ pauliC1 ^ 2 * (d : ℝ) / 16 ≤ (m : ℝ) * t ^ 2))
    (isFinal : Bool) :
    let prot := pairTransitionProto a u (lt_of_lt_of_le ht_pos ht_le) E isFinal ha_pos ha_le ha_pow bun p_pos z_prev
    (∀ τ : AdaptiveBatchProtocol.Transcript prot,
      AdaptiveBatchProtocol.transcriptCopies τ ≤ (G + 3) * pairN a + (if isFinal then 5 else 2) * pauliV a E) ∧
    ∀ (ρ : MState (QubitVec n)),
      let b : Fin m → ℝ := fun i => ρ.exp_val (singleTestOp (bun.P_pos i))
      let mbar_prev : Fin m → ℝ := fun i =>
        ((bun.circ (bun.grp i)).replayState ρ).exp_val (singleTestOp (bun.P_pos i))
      let D_in : ℝ := ∑ i : Fin m, excessCharge pauliEta0 a (z_prev i) (b i * mbar_prev i)
      (∀ i : Fin m, |p_pos i - (b i) ^ 2| ≤ pauliEta0 * a ^ 2 ∧ 2 * a ^ 2 ≤ p_pos i) →
      (isFinal = true → u = pauliC1 * a) →
      probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∑ i : Fin m, if (AdaptiveBatchProtocol.transcriptOut τ).passed i = false then (1 : ℝ) else 0) ≤
        ((m : ℝ) + D_in) / 32 ∧
      (∀ i : Fin m,
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => 0 < excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
            (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) +
        probExpect (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => excessCharge pauliEta0 a ((AdaptiveBatchProtocol.transcriptOut τ).zNew i)
            (b i * ((AdaptiveBatchProtocol.transcriptOut τ).outVerif.replayState ρ).exp_val (singleTestOp (bun.P_pos i)))) ≤
          (2 : ℝ) ^ (-(100 * (E : ℝ)))) ∧
      (isFinal = true → ∀ i : Fin m,
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => (AdaptiveBatchProtocol.transcriptOut τ).voteSign i = some (decide (b i < 0))) ≤
          6 * Real.exp (-128 * (E : ℝ))) := by
  intro prot
  have hu : 0 < u := lt_of_lt_of_le ht_pos ht_le
  refine ⟨pairTransitionProto_copies_le a u hu E isFinal ha_pos ha_le ha_pow bun p_pos z_prev,
    fun ρ hpilot hfin_u => ⟨?_, ?_, ?_⟩⟩
  · exact pairTransition_expected_misses hE P_all hrank ha_pos ha_le ha_pow ht_pos ht_le hu_le
      bun hbun_t hbun_P p_pos z_prev hpass_prev hmode isFinal ρ hpilot hfin_u
  · exact (pairTransitionProto_charge_and_wrong_vote hE hu ha_pos ha_le ha_pow bun p_pos z_prev isFinal ρ).1
  · intro hfin_t
    exact (pairTransitionProto_charge_and_wrong_vote hE hu ha_pos ha_le ha_pow bun p_pos z_prev isFinal ρ).2 hpilot hfin_t (hfin_u hfin_t)

end PairOneTransition

end WUP.PauliTomography
