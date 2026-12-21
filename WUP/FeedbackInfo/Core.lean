import WUP.Foundations
import WUP.WeakMeasurement.Core
import WUP.WeakMeasurement.CountSketch
import WUP.InfoGain

/-!
# Feedback Information, Feedback Rates, and Fresh-Input L² Engine (`WUP.FeedbackInfo`)

Formalizes the feedback-information and fresh-input tomography engine of
*What Uncertainty Protects* using genuine `MState`, `HermitianMat`, `POVM`,
`QuantumTest`, `unitaryEvol`, `weakMeasH`, `probeYPOVM`, `replayState`,
`Sᵥₙ`, `replayRisk`, `replayGain`, and `lem_gain` from `WUP.Foundations`,
`WUP.WeakMeasurement`, and `WUP.InfoGain`:

1. **Section 1 — Schedule Row-Support, Quadratic-Form Bilinearity, Causality, & `ReplayStepSpec`:**
   Row-support geometry of the circular rotation schedule `rotp r g γ`,
   `HasPSDBilin` inequalities (Cauchy–Schwarz, finite-sum, three-term, midpoint,
   constant/zero invariance), `evolveState_add_scalar`, exact factorization
   `pgmRisk_factor_indep` and causality vanishing `replayGain_future_sign_eq_zero`,
   and the heterogeneous `ReplayStepSpec` / `prefixAvg` framework unifying
   continuous uniform-stop field replays and discrete Holevo replays.
2. **Section 2 — Lemma D.1 (`lem_feedback_noise`, `sec_information.tex:104–273`):**
   Full proof of `eq:shared-correlation` (`C ≲ γ √((A + γ² D) D / Λ)`) supporting
   both Option (i) (uniform-stop field `H_j^0 + (32 ξ_j² / γ) ĉ_j · T_j` up to
   a scalar) and Option (ii) (Holevo bound `E I(χ : B_j) ≲ ξ_j² E_j`), plus the
   martingale remainder bound and `eq:row-noise` (`N ≤ δ₀ (A + γ² D)`).
3. **Section 3 — Proposition C.2 (`prop_feedback_rates_general`, `prop_feedback_rates`,
   `sec_estimator.tex:156–287`):**
   Full sub-Gaussian MGF from `n_spin_subgaussian_mgf`, dependent adaptive
   transcripts `depPathLaw` and Azuma sub-Gaussian tail, exact finite
   breakpoint-partition uniform-interval coupling `finiteUnifCoupling`,
   general Protocol C.2 readout interface (`prop_feedback_rates_general`), and
   concrete `N`-parallel-probe instantiation (`prop_feedback_rates`) proving
   `eq:engine-guarantee` and `eq:path-tail`.
4. **Section 4 — Theorem A.1 Fresh-Inputs Half (`thm_l2_engine_fresh`,
   `app_measurement.tex:38–56`, `sec_estimator.tex:288–312`):**
   Cold-start step 0 via `lem_start_pulse`, `O((γ η)⁻² log³ X)` single-copy
   budget, explicit positive-integer cell counts `√N / τ_j ∈ ℕ⁺`, and
   `eq:replay-guarantee` for both `N = 4^⌈log₄ X⌉` and single-probe `N = 1`.
-/

noncomputable section

namespace WUP.FeedbackInfo

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1: Schedule Row-Support, Bilinear Forms, Causality, and `ReplayStepSpec` -/

section ScheduleAndHelpers

/-- Bridge between `WUP.InfoGain.holevoInfo` and `WUP.WeakMeasurement.holevoInfo` so
    `CountSketch.hashed_dimension_holevo_bound` feeds directly into Option (ii) of
    `lem_feedback_noise`. -/
lemma holevoInfo_eq_weakMeas_holevoInfo {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) :
    WUP.InfoGain.holevoInfo p ρ = WUP.WeakMeasurement.holevoInfo p ρ := by
  unfold WUP.InfoGain.holevoInfo WUP.WeakMeasurement.holevoInfo
  have hmix : mixState p ρ = WUP.WeakMeasurement.mixMState p ρ := by
    apply MState.ext_m
    rw [mixState_mat]
    rfl
  rw [hmix]

/-! ### 1A. Circular Rotation Schedule Row-Support & Coupling Bounds -/

lemma rotp_zero_coord (r g : ℕ) (γ : ℝ) (c : Fin (g + 1)) :
    rotp r g γ 0 c = if c.val = 0 then 4 * (r : ℝ) else 0 := by
  simp only [rotp, Fin.val_zero, ↓reduceDIte, rotP, ↓reduceIte]

lemma rotp_zero_normSq (r g : ℕ) (γ : ℝ) :
    vecNormSq (rotp r g γ 0) = 16 * (r : ℝ) ^ 2 := by
  unfold vecNormSq
  rw [Finset.sum_eq_single (0 : Fin (g + 1))]
  · rw [rotp_zero_coord]; simp; ring
  · intro c _ hc
    have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
    rw [rotp_zero_coord]; simp [hcv]
  · simp

/-- Support set `S_q = {k : p_{kq} ≠ 0}` of row `q` in the circular rotation schedule. -/
def rowSupp (r g : ℕ) (γ : ℝ) (q : Fin (g + 1)) : Finset (Fin (g * rotStep r γ + 1)) :=
  Finset.univ.filter fun k => rotp r g γ k q ≠ 0

/-- Last step `r_q = min((q + 1) s, T)` touching row `q`. -/
def rowLast (r g : ℕ) (γ : ℝ) (q : Fin (g + 1)) : Fin (g * rotStep r γ + 1) :=
  ⟨min ((q.val + 1) * rotStep r γ) (g * rotStep r γ),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma rotp_row_support_iff {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) (c : Fin (g + 1)) :
    rotp r g γ j c ≠ 0 ↔
      c.val = (j.val - 1) / rotStep r γ ∨ c.val = (j.val - 1) / rotStep r γ + 1 := by
  obtain ⟨_, _, _, _, _, _, hcoord, hneg1, hpos2⟩ :=
    rotp_step_coords hg hgr hγ0 hγ1 j hj
  rw [hcoord c]
  by_cases h1 : c.val = (j.val - 1) / rotStep r γ
  · simp only [eq_true h1, ↓reduceIte, true_or, iff_true]
    exact hneg1.ne
  · by_cases h2 : c.val = (j.val - 1) / rotStep r γ + 1
    · simp only [eq_false h1, eq_true h2, ↓reduceIte, or_true, iff_true]
      exact hpos2.ne'
    · simp only [eq_false h1, eq_false h2, ↓reduceIte, ne_eq, not_true_eq_false, or_self]

lemma rotp_step_row_card_le_two {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (k : Fin (g * rotStep r γ + 1)) :
    (Finset.univ.filter fun q : Fin (g + 1) => rotp r g γ k q ≠ 0).card ≤ 2 := by
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    have hsub : (Finset.univ.filter fun q : Fin (g + 1) => rotp r g γ 0 q ≠ 0) ⊆ {0} := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rotp_zero_coord] at hq
      simp only [Finset.mem_singleton]
      by_contra hne
      have hv : q.val ≠ 0 := fun h => hne (Fin.ext h)
      simp [hv] at hq
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    obtain ⟨hq_lt, _, _, _, _, _, _, _, _⟩ := rotp_step_coords hg hgr hγ0 hγ1 k hkpos
    let q := (k.val - 1) / rotStep r γ
    let c0 : Fin (g + 1) := ⟨q, by omega⟩
    let c1 : Fin (g + 1) := ⟨q + 1, by omega⟩
    have hsub : (Finset.univ.filter fun c : Fin (g + 1) => rotp r g γ k c ≠ 0) ⊆ {c0, c1} := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [rotp_row_support_iff hg hgr hγ0 hγ1 k hkpos c] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hc with h1 | h2
      · left; exact Fin.ext h1
      · right; exact Fin.ext h2
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- Any two distinct steps `k < j` that share a nonzero row coordinate have `K_{jk} = p_jᵀ p_k ≠ 0`
    (`sec_information.tex:202–203`). -/
lemma rotp_row_share_gram_ne_zero {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {k j : Fin (g * rotStep r γ + 1)} (hkj : k < j)
    (hshare : ∃ q : Fin (g + 1), rotp r g γ k q ≠ 0 ∧ rotp r g γ j q ≠ 0) :
    pathGram (rotp r g γ) j k ≠ 0 := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hkj
  obtain ⟨q, hkq, hjq⟩ := hshare
  obtain ⟨hqj_lt, _, _, _, _, _, hcoord_j, hneg_j, hpos_j⟩ :=
    rotp_step_coords hg hgr hγ0 hγ1 j hjpos
  by_cases hk0 : k.val = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    have hq0 : q.val = 0 := by
      rw [rotp_zero_coord] at hkq
      by_contra hne; simp [hne] at hkq
    have hqj0 : (j.val - 1) / rotStep r γ = 0 := by
      rw [rotp_row_support_iff hg hgr hγ0 hγ1 j hjpos q] at hjq
      rw [hq0] at hjq
      rcases hjq with h | h
      · exact h.symm
      · exact absurd h.symm (Nat.succ_ne_zero _)
    have hgram : pathGram (rotp r g γ) j 0 = rotp r g γ j 0 * (4 * (r : ℝ)) := by
      unfold pathGram vecDot
      rw [Finset.sum_eq_single (0 : Fin (g + 1))]
      · rw [rotp_zero_coord]; simp
      · intro c _ hc
        have hcv : c.val ≠ 0 := fun h => hc (Fin.ext h)
        rw [rotp_zero_coord]; simp [hcv]
      · simp
    rw [hgram, hcoord_j 0]
    simp only [Fin.val_zero, hqj0, ↓reduceIte]
    have hr_pos : (0 : ℝ) < 4 * (r : ℝ) := by positivity
    rw [hqj0] at hneg_j
    exact (mul_neg_of_neg_of_pos hneg_j hr_pos).ne
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    obtain ⟨hqk_lt, _, _, _, _, _, hcoord_k, hneg_k, hpos_k⟩ :=
      rotp_step_coords hg hgr hγ0 hγ1 k hkpos
    have hqk_le_qj : (k.val - 1) / rotStep r γ ≤ (j.val - 1) / rotStep r γ :=
      Nat.div_le_div_right (by omega)
    have hkq_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 k hkpos q).mp hkq
    have hjq_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 j hjpos q).mp hjq
    by_cases heq : (k.val - 1) / rotStep r γ = (j.val - 1) / rotStep r γ
    · -- Same turn: both coordinates give strictly positive products
      let c0 : Fin (g + 1) := ⟨(j.val - 1) / rotStep r γ, by omega⟩
      let c1 : Fin (g + 1) := ⟨(j.val - 1) / rotStep r γ + 1, by omega⟩
      have hc_ne : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
      have hgram : pathGram (rotp r g γ) j k =
          rotp r g γ j c0 * rotp r g γ k c0 + rotp r g γ j c1 * rotp r g γ k c1 := by
        unfold pathGram vecDot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
        have hmem1 : c1 ∈ Finset.univ.erase c0 := Finset.mem_erase.mpr ⟨hc_ne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hrest : ∑ c ∈ (Finset.univ.erase c0).erase c1, rotp r g γ j c * rotp r g γ k c = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne1 : c.val ≠ (j.val - 1) / rotStep r γ + 1 := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
          have hne0 : c.val ≠ (j.val - 1) / rotStep r γ := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1 (Fin.ext h)
          rw [hcoord_j c]; simp [hne0, hne1]
        rw [hrest, add_zero]
      rw [hgram, hcoord_j c0, hcoord_k c0, hcoord_j c1, hcoord_k c1]
      have hne_s : (j.val - 1) / rotStep r γ + 1 ≠ (j.val - 1) / rotStep r γ := by omega
      simp only [c0, c1, heq, ↓reduceIte, eq_false hne_s]
      rw [heq] at hneg_k hpos_k
      exact (add_pos (mul_pos_of_neg_of_neg hneg_j hneg_k) (mul_pos hpos_j hpos_k)).ne'
    · -- Adjacent turns: qk + 1 = qj, unique shared coordinate qj with opposite signs
      have hadj : (k.val - 1) / rotStep r γ + 1 = (j.val - 1) / rotStep r γ := by omega
      let c0 : Fin (g + 1) := ⟨(j.val - 1) / rotStep r γ, by omega⟩
      have hgram : pathGram (rotp r g γ) j k = rotp r g γ j c0 * rotp r g γ k c0 := by
        unfold pathGram vecDot
        rw [Finset.sum_eq_single c0]
        · intro c _ hc
          have hcv : c.val ≠ (j.val - 1) / rotStep r γ := fun h => hc (Fin.ext h)
          by_cases hcj : c.val = (j.val - 1) / rotStep r γ + 1
          · rw [hcoord_k c]
            have h1 : c.val ≠ (k.val - 1) / rotStep r γ := by omega
            have h2 : c.val ≠ (k.val - 1) / rotStep r γ + 1 := by omega
            simp [h1, h2]
          · rw [hcoord_j c]; simp [hcv, hcj]
        · simp
      rw [hgram, hcoord_j c0, hcoord_k c0]
      have h1 : (j.val - 1) / rotStep r γ ≠ (k.val - 1) / rotStep r γ := by omega
      simp only [c0, ↓reduceIte, eq_false h1, eq_true hadj.symm]
      exact (mul_neg_of_neg_of_pos hneg_j hpos_k).ne

lemma mem_rowSupp_le_rowLast {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (q : Fin (g + 1)) {k : Fin (g * rotStep r γ + 1)} (hk : k ∈ rowSupp r g γ q) :
    k ≤ rowLast r g γ q := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rw [Fin.le_def]
  dsimp only [rowLast]
  refine le_min ?_ (Nat.lt_succ_iff.mp k.isLt)
  by_cases hk0 : k.val = 0
  · omega
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hsupp := (rotp_row_support_iff hg hgr hγ0 hγ1 k hkpos q).mp hk
    have hdiv : (k.val - 1) / rotStep r γ * rotStep r γ + (k.val - 1) % rotStep r γ = k.val - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (k.val - 1) (rotStep r γ)
    have hmod : (k.val - 1) % rotStep r γ < rotStep r γ := Nat.mod_lt _ hs_pos
    rcases hsupp with h1 | h2
    · rw [← h1] at hdiv
      have : k.val ≤ q.val * rotStep r γ + rotStep r γ := by omega
      simpa [Nat.succ_mul] using this
    · have hq : (k.val - 1) / rotStep r γ + 1 = q.val := h2.symm
      have hlt : (k.val - 1) / rotStep r γ < q.val := by omega
      have hmul : (k.val - 1) / rotStep r γ * rotStep r γ + rotStep r γ ≤ q.val * rotStep r γ := by
        have := Nat.mul_le_mul_right (rotStep r γ) (show (k.val - 1) / rotStep r γ + 1 ≤ q.val by omega)
        simpa [Nat.succ_mul] using this
      have : k.val ≤ (q.val + 1) * rotStep r γ := by
        have hle2 : q.val * rotStep r γ ≤ (q.val + 1) * rotStep r γ :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega
      exact this

lemma rowLast_mem_rowSupp {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (q : Fin (g + 1)) :
    rowLast r g γ q ∈ rowSupp r g γ q := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos : 0 < (rowLast r g γ q).val := by
    dsimp [rowLast]
    exact lt_min (Nat.mul_pos (Nat.succ_pos _) hs_pos) (Nat.mul_pos (by omega) hs_pos)
  rw [rotp_row_support_iff hg hgr hγ0 hγ1 (rowLast r g γ q) hpos q]
  by_cases hqg : q.val < g
  · left
    have hmin : (rowLast r g γ q).val = (q.val + 1) * rotStep r γ := by
      dsimp [rowLast]; exact min_eq_left (Nat.mul_le_mul_right _ (by omega))
    rw [hmin]
    have hsub : (q.val + 1) * rotStep r γ - 1 = rotStep r γ * q.val + (rotStep r γ - 1) := by
      rw [Nat.succ_mul, mul_comm q.val]; omega
    rw [hsub, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), add_zero]
  · right
    have hq_eq : q.val = g := by omega
    have hmin : (rowLast r g γ q).val = g * rotStep r γ := by
      dsimp [rowLast]; exact min_eq_right (Nat.mul_le_mul_right _ (by omega))
    rw [hmin, hq_eq]
    have hsub : g * rotStep r γ - 1 = rotStep r γ * (g - 1) + (rotStep r γ - 1) := by
      have : g = (g - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.succ_mul, mul_comm (g - 1)]
      omega
    rw [hsub, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), add_zero]
    omega

/-- Scale ratio along any shared row (`sec_information.tex:203`):
    for `k ∈ S_q` and `j ≤ r_q`, `ξ_j ≤ ξ_{r_q} ≤ 2 ξ_k`. -/
lemma scale_le_two_mul_of_mem_rowSupp {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {ξ : Fin (g * rotStep r γ + 1) → ℝ}
    (hξ_pos : ∀ k, 0 < ξ k)
    (hξ_mono : Monotone ξ)
    (hξ_step : ∀ k j, k < j → pathGram (rotp r g γ) j k ≠ 0 → ξ j ≤ 2 * ξ k)
    (q : Fin (g + 1)) {k j : Fin (g * rotStep r γ + 1)}
    (hk : k ∈ rowSupp r g γ q) (hj : j ≤ rowLast r g γ q) :
    ξ j ≤ 2 * ξ k := by
  have hk_le : k ≤ rowLast r g γ q := mem_rowSupp_le_rowLast hg hgr hγ0 hγ1 q hk
  have h1 : ξ j ≤ ξ (rowLast r g γ q) := hξ_mono hj
  have h2 : ξ (rowLast r g γ q) ≤ 2 * ξ k := by
    by_cases hkeq : k = rowLast r g γ q
    · rw [hkeq]; linarith [hξ_pos (rowLast r g γ q)]
    · have hlt : k < rowLast r g γ q := lt_of_le_of_ne hk_le hkeq
      have hlast := rowLast_mem_rowSupp hg hgr hγ0 hγ1 q
      simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hk hlast
      exact hξ_step k (rowLast r g γ q) hlt
        (rotp_row_share_gram_ne_zero hg hgr hγ0 hγ1 hlt ⟨q, hk, hlast⟩)
  exact h1.trans h2

lemma rotp_rowSupp_pos_card_le {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (q : Fin (g + 1)) :
    ((rowSupp r g γ q).filter fun k => 0 < k.val).card ≤ 2 * rotStep r γ := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  let s := rotStep r γ
  let S_pos := (rowSupp r g γ q).filter fun k => 0 < k.val
  let f : Fin (g * rotStep r γ + 1) → ℕ := fun k => k.val
  have hinj : Set.InjOn f S_pos := fun a _ b _ hab => Fin.ext hab
  let lo : ℕ := if q.val = 0 then 1 else (q.val - 1) * s + 1
  let hi : ℕ := (q.val + 1) * s + 1
  have hsub : S_pos.image f ⊆ Finset.Ico lo hi := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [S_pos, rowSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hsupp := (rotp_row_support_iff hg hgr hγ0 hγ1 k hk.2 q).mp hk.1
    have hdiv : (k.val - 1) / s * s + (k.val - 1) % s = k.val - 1 := by
      dsimp only [s]; rw [mul_comm]; exact Nat.div_add_mod (k.val - 1) (rotStep r γ)
    have hmod : (k.val - 1) % s < s := Nat.mod_lt _ hs_pos
    simp only [Finset.mem_Ico, f]
    constructor
    · by_cases hq0 : q.val = 0
      · dsimp [lo]; simp only [hq0, ↓reduceIte]; omega
      · dsimp [lo]; simp only [hq0, ↓reduceIte]
        have hqge : q.val - 1 ≤ (k.val - 1) / s := by dsimp only [s]; omega
        have hmul := Nat.mul_le_mul_right s hqge
        omega
    · dsimp [hi]
      have hqle : (k.val - 1) / s ≤ q.val := by dsimp only [s]; omega
      have hmul := Nat.mul_le_mul_right s hqle
      have hsucc : (q.val + 1) * s = q.val * s + s := Nat.succ_mul q.val s
      omega
  have hcard_le : S_pos.card ≤ (Finset.Ico lo hi).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hico : (Finset.Ico lo hi).card ≤ 2 * s := by
    rw [Nat.card_Ico]
    dsimp [lo, hi]
    by_cases hq0 : q.val = 0
    · simp only [hq0, ↓reduceIte]; omega
    · simp only [hq0, ↓reduceIte]
      have h1 : (q.val + 1) * s = (q.val - 1) * s + 2 * s := by
        have : q.val + 1 = (q.val - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      omega
  exact hcard_le.trans hico

/-- Key row-sum bound (`sec_information.tex:207–214`):
    `∑_{k ∈ S_q} p_{kq}^2 / B_k ≤ γ^2 / (256 Λ)` whenever `B ≥ Λ s` (`Λ ≥ 1`), `B_0 = s B`, `B_k = B`. -/
lemma rotp_row_sum_sq_div_B {r g : ℕ} {γ Λ : ℝ} {B : ℕ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hΛ : 0 < Λ) (hB : Λ * (rotStep r γ : ℝ) ≤ (B : ℝ))
    (q : Fin (g + 1)) :
    let s := rotStep r γ
    let Bk : Fin (g * s + 1) → ℕ := fun k => if k.val = 0 then s * B else B
    ∑ k ∈ rowSupp r g γ q, (rotp r g γ k q) ^ 2 / (Bk k : ℝ) ≤ γ ^ 2 / (256 * Λ) := by
  intro s Bk
  have hr1 : 1 ≤ r := le_trans hg hgr
  obtain ⟨hs_pos_nat, hs_ge, _⟩ := rotStep_bounds hr1 hγ0 hγ1
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos_nat
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (mul_pos hΛ hs_pos) hB
  let S_pos := (rowSupp r g γ q).filter fun k => 0 < k.val
  have hsplit : ∑ k ∈ rowSupp r g γ q, (rotp r g γ k q) ^ 2 / (Bk k : ℝ) ≤
      (rotp r g γ 0 q) ^ 2 / ((s * B : ℕ) : ℝ) +
      ∑ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (B : ℝ) := by
    have hunion : rowSupp r g γ q ⊆ insert (0 : Fin (g * s + 1)) S_pos := by
      intro k hk
      by_cases hk0 : k.val = 0
      · have hk' : k = 0 := Fin.ext hk0
        rw [hk']; exact Finset.mem_insert_self 0 S_pos
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hk0⟩)
    have hnn : ∀ k ∈ insert (0 : Fin (g * s + 1)) S_pos,
        0 ≤ (rotp r g γ k q) ^ 2 / (Bk k : ℝ) := fun k _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hunion (fun k hk _ => hnn k hk)
    have hnot0 : (0 : Fin (g * s + 1)) ∉ S_pos := by simp [S_pos]
    rw [Finset.sum_insert hnot0] at h1
    refine h1.trans (le_of_eq ?_)
    have hterm0 : (rotp r g γ 0 q) ^ 2 / (Bk 0 : ℝ) = (rotp r g γ 0 q) ^ 2 / ((s * B : ℕ) : ℝ) := by
      simp [Bk]
    have hterm_pos : ∑ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (Bk k : ℝ) =
        ∑ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (B : ℝ) :=
      Finset.sum_congr rfl fun k hk => by
        have hne : k.val ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
        have hk0 : k ≠ 0 := fun h => hne (congrArg Fin.val h)
        simp [Bk, hk0]
    rw [hterm0, hterm_pos]
  have h0_bound : (rotp r g γ 0 q) ^ 2 / ((s * B : ℕ) : ℝ) ≤ γ ^ 2 / (4096 * Λ) := by
    have hp0 : (rotp r g γ 0 q) ^ 2 ≤ 16 * (r : ℝ) ^ 2 := by
      rw [rotp_zero_coord]
      split_ifs
      · nlinarith
      · have : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [this]; positivity
    have hs2 : 65536 * (r : ℝ) ^ 2 ≤ γ ^ 2 * (s : ℝ) ^ 2 := by
      have h1 : 256 * (r : ℝ) ≤ γ * (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left hs_ge hγ0.le
        have hmul : γ * (256 * ((r : ℝ) / γ)) = 256 * (r : ℝ) := by field_simp [hγ0.ne']
        linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hden : Λ * (s : ℝ) ^ 2 ≤ ((s * B : ℕ) : ℝ) := by
      push_cast; nlinarith
    calc (rotp r g γ 0 q) ^ 2 / ((s * B : ℕ) : ℝ)
        ≤ (16 * (r : ℝ) ^ 2) / (Λ * (s : ℝ) ^ 2) :=
          div_le_div₀ (by positivity) hp0 (by positivity) hden
      _ ≤ (16 * (γ ^ 2 * (s : ℝ) ^ 2 / 65536)) / (Λ * (s : ℝ) ^ 2) := by
          gcongr; linarith
      _ = γ ^ 2 / (4096 * Λ) := by field_simp [hΛ.ne', hs_pos.ne']; ring
  have hpos_bound : ∑ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (B : ℝ) ≤ γ ^ 2 / (512 * Λ) := by
    have hterm : ∀ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (B : ℝ) ≤ (γ ^ 2 / 1024) / (B : ℝ) := by
      intro k hk
      have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
      have hnorm := (rotp_step_geom hg hgr hγ0 hγ1 k hkpos).2.2.2.1
      have hsq : vecNormSq (rotp r g γ k) ≤ (γ / 32) ^ 2 := by
        have hnn : 0 ≤ vecNormSq (rotp r g γ k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (vecNormSq (rotp r g γ k))]) hnorm
        rwa [Real.sq_sqrt hnn] at h1
      have hcoord_sq : (rotp r g γ k q) ^ 2 ≤ vecNormSq (rotp r g γ k) :=
        Finset.single_le_sum (f := fun c : Fin (g + 1) => (rotp r g γ k c) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
      have hle : (rotp r g γ k q) ^ 2 ≤ γ ^ 2 / 1024 := by linarith
      exact div_le_div_of_nonneg_right hle hB_pos.le
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard : (S_pos.card : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast rotp_rowSupp_pos_card_le hg hgr hγ0 hγ1 q
    calc ∑ k ∈ S_pos, (rotp r g γ k q) ^ 2 / (B : ℝ)
        ≤ (S_pos.card : ℝ) * ((γ ^ 2 / 1024) / (B : ℝ)) := hsum1
      _ ≤ (2 * (s : ℝ)) * ((γ ^ 2 / 1024) / (Λ * (s : ℝ))) := by
          gcongr
      _ = γ ^ 2 / (512 * Λ) := by field_simp [hΛ.ne', hs_pos.ne']; ring
  have hsum_const : γ ^ 2 / (4096 * Λ) + γ ^ 2 / (512 * Λ) ≤ γ ^ 2 / (256 * Λ) := by
    have : γ ^ 2 / (4096 * Λ) + γ ^ 2 / (512 * Λ) = 9 * (γ ^ 2 / (4096 * Λ)) := by ring
    have : γ ^ 2 / (256 * Λ) = 16 * (γ ^ 2 / (4096 * Λ)) := by ring
    have hnn : 0 ≤ γ ^ 2 / (4096 * Λ) := by positivity
    linarith
  linarith

/-- Number of earlier neighbors `k < j` with `K_{jk} ≠ 0` is at most `2 s`. -/
lemma rotp_prev_neighbors_card_le {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    (Finset.univ.filter fun k : Fin (g * rotStep r γ + 1) =>
      k < j ∧ pathGram (rotp r g γ) j k ≠ 0).card ≤ 2 * rotStep r γ := by
  have hr1 : 1 ≤ r := le_trans hg hgr
  have hs_pos : 0 < rotStep r γ := (rotStep_bounds hr1 hγ0 hγ1).1
  obtain ⟨hqj_lt, _, _, _, _, _, _, _, _⟩ := rotp_step_coords hg hgr hγ0 hγ1 j hj
  let S := Finset.univ.filter fun k : Fin (g * rotStep r γ + 1) => k < j ∧ pathGram (rotp r g γ) j k ≠ 0
  have hinj : Set.InjOn (fun k : Fin (g * rotStep r γ + 1) => k.val) S := fun a _ b _ hab => Fin.ext hab
  let lo : ℕ := if (j.val - 1) / rotStep r γ = 0 then 0 else ((j.val - 1) / rotStep r γ - 1) * rotStep r γ + 1
  have hsub : S.image (fun k => k.val) ⊆ Finset.Ico lo j.val := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_Ico]
    refine ⟨?_, hk.1⟩
    by_cases hqj0 : (j.val - 1) / rotStep r γ = 0
    · dsimp [lo]; simp [hqj0]
    · dsimp [lo]; simp only [hqj0, ↓reduceIte]
      have hex : ∃ c : Fin (g + 1), rotp r g γ j c ≠ 0 ∧ rotp r g γ k c ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hk.2
        unfold pathGram vecDot
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : rotp r g γ j c = 0
        · simp [h1]
        · simp [hall c h1]
      rcases hex with ⟨c, hcj, hck⟩
      have hj_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 j hj c).mp hcj
      have hkpos : 0 < k.val := by
        by_contra h0
        have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
        subst hk0
        rw [rotp_zero_coord] at hck
        have hc0 : c.val = 0 := by by_contra hne; simp [hne] at hck
        rw [hc0] at hj_supp
        rcases hj_supp with h | h
        · exact hqj0 h.symm
        · exact Nat.succ_ne_zero _ h.symm
      have hk_supp := (rotp_row_support_iff hg hgr hγ0 hγ1 k hkpos c).mp hck
      have hqk_ge : (j.val - 1) / rotStep r γ - 1 ≤ (k.val - 1) / rotStep r γ := by
        generalize (j.val - 1) / rotStep r γ = qj at hj_supp ⊢
        generalize (k.val - 1) / rotStep r γ = qk at hk_supp ⊢
        rcases hj_supp with h1 | h1 <;> rcases hk_supp with h2 | h2 <;> omega
      have hdiv : (k.val - 1) / rotStep r γ * rotStep r γ + (k.val - 1) % rotStep r γ = k.val - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (k.val - 1) (rotStep r γ)
      have hmul := Nat.mul_le_mul_right (rotStep r γ) hqk_ge
      omega
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hico : (Finset.Ico lo j.val).card ≤ 2 * rotStep r γ := by
    rw [Nat.card_Ico]
    have hdivj : (j.val - 1) / rotStep r γ * rotStep r γ + (j.val - 1) % rotStep r γ = j.val - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (j.val - 1) (rotStep r γ)
    have hmodj : (j.val - 1) % rotStep r γ < rotStep r γ := Nat.mod_lt _ hs_pos
    dsimp [lo]
    by_cases hqj0 : (j.val - 1) / rotStep r γ = 0
    · simp only [hqj0, ↓reduceIte]
      rw [hqj0, zero_mul, zero_add] at hdivj
      omega
    · simp only [hqj0, ↓reduceIte]
      have h1 : (j.val - 1) / rotStep r γ * rotStep r γ =
          ((j.val - 1) / rotStep r γ - 1) * rotStep r γ + rotStep r γ := by
        have hpos : 0 < (j.val - 1) / rotStep r γ := Nat.pos_of_ne_zero hqj0
        have : (j.val - 1) / rotStep r γ = ((j.val - 1) / rotStep r γ - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        conv_lhs => rw [this, Nat.succ_mul]
      omega
  exact hcard.trans hico

/-- Bound `|a_{jk}| ≤ ‖p_k‖` from `‖p_j‖ ≤ w_j` and Cauchy–Schwarz. -/
lemma rotp_abs_pathCoeff_le_norm {r g : ℕ} {γ : ℝ}
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (j k : Fin (g * rotStep r γ + 1)) (hj : 0 < j.val) :
    |pathCoeff (rotp r g γ) j k| ≤ Real.sqrt (vecNormSq (rotp r g γ k)) := by
  have hgeom := rotp_step_geom hg hgr hγ0 hγ1 j hj
  have hw_pos : 0 < pathWeight (rotp r g γ) j := lt_of_lt_of_le (by positivity) hgeom.2.2.2.2.1
  have hnorm_le_w : Real.sqrt (vecNormSq (rotp r g γ j)) ≤ pathWeight (rotp r g γ) j :=
    hgeom.2.2.2.2.2.2.1
  have hcs : |pathGram (rotp r g γ) j k| ≤
      Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k)) := by
    unfold pathGram vecDot vecNormSq
    have hsq : (∑ c : Fin (g + 1), rotp r g γ j c * rotp r g γ k c) ^ 2 ≤
        (∑ c : Fin (g + 1), (rotp r g γ j c) ^ 2) * (∑ c : Fin (g + 1), (rotp r g γ k c) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hnn1 : 0 ≤ ∑ c : Fin (g + 1), (rotp r g γ j c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ c : Fin (g + 1), (rotp r g γ k c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
    exact Real.sqrt_le_sqrt hsq
  unfold pathCoeff
  rw [abs_div, abs_neg, abs_of_pos hw_pos]
  calc |pathGram (rotp r g γ) j k| / pathWeight (rotp r g γ) j
      ≤ (Real.sqrt (vecNormSq (rotp r g γ j)) * Real.sqrt (vecNormSq (rotp r g γ k))) /
          pathWeight (rotp r g γ) j := div_le_div_of_nonneg_right hcs hw_pos.le
    _ ≤ (pathWeight (rotp r g γ) j * Real.sqrt (vecNormSq (rotp r g γ k))) /
          pathWeight (rotp r g γ) j := by
        gcongr
    _ = Real.sqrt (vecNormSq (rotp r g γ k)) := by field_simp [hw_pos.ne']

/-- Final row of the drift matrix `F_T` recovers `L (m̄ - b)` (`sec_estimator.tex:270`). -/
lemma rotp_final_row_mean_sq_le {r g : ℕ} {γ : ℝ} {ι : Type*} [Fintype ι]
    (hg : 1 ≤ g) (hgr : g ≤ r) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (b : ι → ℝ) (m : Fin (g * rotStep r γ + 1) → ι → ℝ) :
    let s := rotStep r γ
    let T := g * s
    let p := rotp r g γ
    let L := rotP r g γ ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩
    let π : Fin (T + 1) → ℝ := fun j => p j ⟨g, Nat.lt_succ_self g⟩ / L
    let mBar : ι → ℝ := fun i =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), π j * m j i
    L ^ 2 * vecNormSq (fun i => mBar i - b i) ≤
      frobSq (driftMatrix p (fun k i => m k i - b i) ⟨T, Nat.lt_succ_self T⟩) := by
  intro s T p L π mBar
  have hsched := circular_rotation_schedule r g γ hg hgr hγ0 hγ1
  have hL_ge : (2 * r : ℝ) ≤ L := hsched.2.2.2.1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hπ_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), π j = 1 :=
    hsched.2.2.2.2.2.2
  have hrow : ∀ i : ι,
      driftMatrix p (fun k i => m k i - b i) ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ i =
        L * (mBar i - b i) := by
    intro i
    unfold driftMatrix
    have hall : Finset.univ.filter (· ≤ (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1))) = Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.lt_succ_iff.mp k.isLt
    rw [hall]
    have hsplit : (Finset.univ : Finset (Fin (T + 1))) =
        insert 0 (Finset.univ.filter fun j : Fin (T + 1) => 0 < j.val) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
        Fin.ext_iff, Fin.val_zero]; exact Nat.eq_zero_or_pos j.val
    have hnot0 : (0 : Fin (T + 1)) ∉ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val) := by simp
    rw [hsplit, Finset.sum_insert hnot0]
    have hp0g : p 0 ⟨g, Nat.lt_succ_self g⟩ = 0 := by
      dsimp only [p]; rw [rotp_zero_coord]; simp [show g ≠ 0 by omega]
    rw [hp0g, zero_mul, zero_add]
    have hb_eq : b i = (∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val), π j) * b i := by
      rw [hπ_sum, one_mul]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            p j ⟨g, Nat.lt_succ_self g⟩ * (m j i - b i)
        = L * ∑ j ∈ Finset.univ.filter (fun j : Fin (T + 1) => 0 < j.val),
            π j * (m j i - b i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [π]; field_simp [hL_pos.ne']
      _ = L * (mBar i - b i) := by
          congr 1
          dsimp [mBar]
          conv_rhs => rw [hb_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  unfold frobSq vecNormSq
  have hsingle : ∑ i : ι, (driftMatrix p (fun k i => m k i - b i)
      ⟨T, Nat.lt_succ_self T⟩ ⟨g, Nat.lt_succ_self g⟩ i) ^ 2 ≤
      ∑ q : Fin (g + 1), ∑ i : ι, (driftMatrix p (fun k i => m k i - b i)
      ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2 :=
    Finset.single_le_sum (f := fun q : Fin (g + 1) =>
        ∑ i : ι, (driftMatrix p (fun k i => m k i - b i) ⟨T, Nat.lt_succ_self T⟩ q i) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  refine le_trans ?_ hsingle
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [hrow i]; ring

/-! ### 1B. PSD Bilinear Quadratic-Form Helpers & Constant-Shift Invariance -/

/-- A PSD quadratic form `Q` witnessed by an explicit symmetric bilinear form `B`. -/
structure HasPSDBilin {S : Type*} (Q : (S → ℝ) → ℝ) (B : (S → ℝ) → (S → ℝ) → ℝ) : Prop where
  diag : ∀ x, B x x = Q x
  nonneg : ∀ x, 0 ≤ Q x
  symm : ∀ x y, B x y = B y x
  add_left : ∀ x y z, B (fun s => x s + y s) z = B x z + B y z
  smul_left : ∀ (c : ℝ) x y, B (fun s => c * x s) y = c * B x y

namespace HasPSDBilin

variable {S : Type*} {Q : (S → ℝ) → ℝ} {B : (S → ℝ) → (S → ℝ) → ℝ}

lemma add_right (h : HasPSDBilin Q B) (x y z : S → ℝ) :
    B x (fun s => y s + z s) = B x y + B x z := by
  rw [h.symm, h.add_left, h.symm y x, h.symm z x]

lemma smul_right (h : HasPSDBilin Q B) (c : ℝ) (x y : S → ℝ) :
    B x (fun s => c * y s) = c * B x y := by
  rw [h.symm, h.smul_left, h.symm]

lemma zero_left (h : HasPSDBilin Q B) (y : S → ℝ) : B (fun _ => 0) y = 0 := by
  have h1 := h.smul_left 0 (fun _ => 0) y
  simpa using h1

lemma zero (h : HasPSDBilin Q B) : Q (fun _ => 0) = 0 := by
  rw [← h.diag, h.zero_left]

lemma scale (h : HasPSDBilin Q B) (c : ℝ) (x : S → ℝ) :
    Q (fun s => c * x s) = c ^ 2 * Q x := by
  rw [← h.diag, h.smul_left, h.smul_right, h.diag]; ring

lemma neg (h : HasPSDBilin Q B) (x : S → ℝ) : Q (fun s => -x s) = Q x := by
  have h1 := h.scale (-1) x
  simpa using h1

lemma expand_add (h : HasPSDBilin Q B) (x y : S → ℝ) :
    Q (fun s => x s + y s) = Q x + 2 * B x y + Q y := by
  rw [← h.diag, h.add_left, h.add_right, h.add_right, h.diag, h.diag, h.symm y x]; ring

lemma expand_sub (h : HasPSDBilin Q B) (x y : S → ℝ) :
    Q (fun s => x s - y s) = Q x - 2 * B x y + Q y := by
  have hsub : (fun s => x s - y s) = fun s => x s + (-1) * y s := by funext s; ring
  rw [hsub, h.expand_add, h.smul_right, h.scale]; ring

lemma cauchy_schwarz_sq (h : HasPSDBilin Q B) (x y : S → ℝ) :
    (B x y) ^ 2 ≤ Q x * Q y := by
  by_cases hQx : Q x = 0
  · have hB0 : B x y = 0 := by
      by_contra hne
      let t : ℝ := -(Q y + 1) / (2 * B x y)
      have hnn : 0 ≤ Q (fun s => t * x s + y s) := h.nonneg _
      rw [h.expand_add, h.scale, h.smul_left, hQx] at hnn
      have hval : 2 * (t * B x y) = -(Q y + 1) := by dsimp [t]; field_simp [hne]
      linarith
    rw [hB0, hQx]; simp
  · have hQx_pos : 0 < Q x := lt_of_le_of_ne (h.nonneg x) (Ne.symm hQx)
    let t : ℝ := -B x y / Q x
    have hnn : 0 ≤ Q (fun s => t * x s + y s) := h.nonneg _
    rw [h.expand_add, h.scale, h.smul_left] at hnn
    have hsimp : t ^ 2 * Q x + 2 * (t * B x y) + Q y = Q y - (B x y) ^ 2 / Q x := by
      dsimp [t]; field_simp [hQx_pos.ne']; ring
    rw [hsimp] at hnn
    have hmul := mul_le_mul_of_nonneg_left (show (B x y) ^ 2 / Q x ≤ Q y by linarith) hQx_pos.le
    have hcancel : Q x * ((B x y) ^ 2 / Q x) = (B x y) ^ 2 := by field_simp [hQx_pos.ne']
    linarith

lemma abs_bilin_le (h : HasPSDBilin Q B) (x y : S → ℝ) :
    |B x y| ≤ Real.sqrt (Q x) * Real.sqrt (Q y) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (h.nonneg x)]
  exact Real.sqrt_le_sqrt (h.cauchy_schwarz_sq x y)

lemma add_eq_of_zero (h : HasPSDBilin Q B) {x : S → ℝ} (hx : Q x = 0) (y : S → ℝ) :
    Q (fun s => x s + y s) = Q y := by
  have hcs := h.cauchy_schwarz_sq x y
  rw [hx, zero_mul] at hcs
  have hB0 : B x y = 0 := by nlinarith [sq_nonneg (B x y)]
  rw [h.expand_add, hx, hB0]; ring

lemma finset_sum_left {ι : Type*} (h : HasPSDBilin Q B) (s : Finset ι)
    (f : ι → S → ℝ) (y : S → ℝ) :
    B (fun a => ∑ i ∈ s, f i a) y = ∑ i ∈ s, B (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero_left]
  | insert i s hi ih =>
    have heq : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq, h.add_left, ih, Finset.sum_insert hi]

lemma finset_sum_right {ι : Type*} (h : HasPSDBilin Q B) (s : Finset ι)
    (x : S → ℝ) (f : ι → S → ℝ) :
    B x (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, B x (f i) := by
  rw [h.symm, h.finset_sum_left]
  exact Finset.sum_congr rfl fun i _ => h.symm _ _

/-- Cauchy–Schwarz in a PSD quadratic form:
    `Q(∑_{i ∈ s} c_i x_i) ≤ (∑_{i ∈ s} c_i^2) (∑_{i ∈ s} Q(x_i))` (`sec_information.tex:217`). -/
lemma finset_sum_weighted_le {ι : Type*} (h : HasPSDBilin Q B) (s : Finset ι)
    (c : ι → ℝ) (x : ι → S → ℝ) :
    Q (fun a => ∑ i ∈ s, c i * x i a) ≤ (∑ i ∈ s, (c i) ^ 2) * ∑ i ∈ s, Q (x i) := by
  have hexp : Q (fun a => ∑ i ∈ s, c i * x i a) =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * B (x i) (x j) := by
    rw [← h.diag, h.finset_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.finset_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.smul_left, h.smul_right]; ring
  rw [hexp]
  have hle1 : ∑ i ∈ s, ∑ j ∈ s, c i * c j * B (x i) (x j) ≤
      (∑ i ∈ s, |c i| * Real.sqrt (Q (x i))) ^ 2 := by
    have hrhs : (∑ i ∈ s, |c i| * Real.sqrt (Q (x i))) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (|c i| * Real.sqrt (Q (x i))) * (|c j| * Real.sqrt (Q (x j))) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hrhs]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc c i * c j * B (x i) (x j)
        ≤ |c i * c j * B (x i) (x j)| := le_abs_self _
      _ = |c i| * |c j| * |B (x i) (x j)| := by rw [abs_mul, abs_mul]
      _ ≤ |c i| * |c j| * (Real.sqrt (Q (x i)) * Real.sqrt (Q (x j))) := by
          gcongr; exact h.abs_bilin_le (x i) (x j)
      _ = (|c i| * Real.sqrt (Q (x i))) * (|c j| * Real.sqrt (Q (x j))) := by ring
  have hle2 : (∑ i ∈ s, |c i| * Real.sqrt (Q (x i))) ^ 2 ≤
      (∑ i ∈ s, (c i) ^ 2) * ∑ i ∈ s, Q (x i) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |c i|) (fun i => Real.sqrt (Q (x i)))
    refine hcs.trans (le_of_eq ?_)
    congr 1
    · exact Finset.sum_congr rfl fun i _ => sq_abs (c i)
    · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (h.nonneg (x i))
  exact hle1.trans hle2

lemma three_sum_le (h : HasPSDBilin Q B) (x y z : S → ℝ) :
    Q (fun s => x s + y s + z s) ≤ 3 * Q x + 3 * Q y + 3 * Q z := by
  have h1 := h.nonneg (fun s => x s - y s)
  have h2 := h.nonneg (fun s => y s - z s)
  have h3 := h.nonneg (fun s => z s - x s)
  have hsum : Q (fun s => x s + y s + z s) + Q (fun s => x s - y s) +
      Q (fun s => y s - z s) + Q (fun s => z s - x s) = 3 * Q x + 3 * Q y + 3 * Q z := by
    have hxy := h.expand_add x y
    have hxyz : Q (fun s => x s + y s + z s) =
        Q (fun s => x s + y s) + 2 * B (fun s => x s + y s) z + Q z :=
      h.expand_add (fun s => x s + y s) z
    rw [hxyz, hxy, h.add_left, h.expand_sub x y, h.expand_sub y z, h.expand_sub z x, h.symm z x]
    ring
  linarith

/-- Midpoint convexity `2 Q(z) ≤ Q(a) + Q(2 z - a)` (`sec_information.tex:265`). -/
lemma midpoint_le (h : HasPSDBilin Q B) (a z : S → ℝ) :
    2 * Q z ≤ Q a + Q (fun s => 2 * z s - a s) := by
  have hnn := h.nonneg (fun s => z s - a s)
  have heq : (fun s => 2 * z s - a s) = fun s => z s + (z s - a s) := by funext s; ring
  rw [heq, h.expand_add z (fun s => z s - a s)]
  have hsub := h.expand_sub z a
  have hB : B z (fun s => z s - a s) = Q z - B z a := by
    have h1 : (fun s => z s - a s) = fun s => z s + (-1) * a s := by funext s; ring
    rw [h1, h.add_right, h.smul_right, h.diag]; ring
  rw [hB] at *
  linarith

lemma zero_of_finset_sum {ι : Type*} (h : HasPSDBilin Q B) (s : Finset ι)
    (c : ι → ℝ) (x : ι → S → ℝ) (h0 : ∀ i ∈ s, Q (x i) = 0) :
    Q (fun a => ∑ i ∈ s, c i * x i a) = 0 := by
  have hle := h.finset_sum_weighted_le s c x
  have hsum0 : ∑ i ∈ s, Q (x i) = 0 := Finset.sum_eq_zero h0
  rw [hsum0, mul_zero] at hle
  exact le_antisymm hle (h.nonneg _)

end HasPSDBilin

/-- Exact bilinear form underlying `pgmRisk`. -/
def pgmBilin {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x y : S → ℝ) : ℝ :=
  probExpect p (fun s => x s * y s) -
    ((weightedMoment p ρ_s x).mat *
      (invSqrtMat (mixState p ρ_s) * (weightedMoment p ρ_s y).mat *
        invSqrtMat (mixState p ρ_s))).trace.re

lemma pgmBilin_hasPSDBilin {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) :
    HasPSDBilin (pgmRisk p ρ_s) (pgmBilin p ρ_s) where
  diag := fun x => by
    unfold pgmBilin
    rw [pgmRisk_eq_sub_trace]
    congr 1; unfold probExpect; exact Finset.sum_congr rfl fun s _ => by ring
  nonneg := fun x => pgmRisk_nonneg p ρ_s x
  symm := fun x y => by
    unfold pgmBilin
    congr 1
    · unfold probExpect; exact Finset.sum_congr rfl fun s _ => by ring
    · apply congrArg Complex.re
      let Iρ := invSqrtMat (mixState p ρ_s)
      calc ((weightedMoment p ρ_s x).mat * (Iρ * (weightedMoment p ρ_s y).mat * Iρ)).trace
          = ((weightedMoment p ρ_s x).mat * Iρ * ((weightedMoment p ρ_s y).mat * Iρ)).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((weightedMoment p ρ_s y).mat * Iρ * ((weightedMoment p ρ_s x).mat * Iρ)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((weightedMoment p ρ_s y).mat * (Iρ * (weightedMoment p ρ_s x).mat * Iρ)).trace := by
              simp only [Matrix.mul_assoc]
  add_left := fun x y z => by
    unfold pgmBilin
    have hMx : (weightedMoment p ρ_s (fun s => x s + y s)).mat =
        (weightedMoment p ρ_s x).mat + (weightedMoment p ρ_s y).mat := by
      simp only [weightedMoment_mat, mul_add, Complex.ofReal_add, add_smul,
        Finset.sum_add_distrib]
    rw [hMx, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hE : probExpect p (fun s => (x s + y s) * z s) =
        probExpect p (fun s => x s * z s) + probExpect p (fun s => y s * z s) := by
      unfold probExpect; simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    rw [hE]; ring
  smul_left := fun c x y => by
    unfold pgmBilin
    have hMx : (weightedMoment p ρ_s (fun s => c * x s)).mat =
        (c : ℂ) • (weightedMoment p ρ_s x).mat := by
      simp only [weightedMoment_mat, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1; push_cast; ring
    rw [hMx, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hE : probExpect p (fun s => (c * x s) * y s) = c * probExpect p (fun s => x s * y s) := by
      unfold probExpect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [hE]; ring

/-- Polarization identity expressing `pgmBilin` purely from `pgmRisk` (giving integrability for free). -/
lemma pgmBilin_eq_polar {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (x y : S → ℝ) :
    pgmBilin p ρ_s x y =
      (pgmRisk p ρ_s (fun s => x s + y s) - pgmRisk p ρ_s (fun s => x s - y s)) / 4 := by
  have h := pgmBilin_hasPSDBilin p ρ_s
  rw [h.expand_add, h.expand_sub]; ring

/-- Bilinear form for `replayRisk`. -/
def replayRiskBilin {k : ℕ} {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x y : SignVec k → ℝ) : ℝ :=
  (replayRisk p τ_prev (fun s => x s + y s) - replayRisk p τ_prev (fun s => x s - y s)) / 4

/-- Bilinear form for `replayGain`. -/
def replayGainBilin {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) (x y : SignVec k → ℝ) : ℝ :=
  replayRiskBilin p τ_prev x y - replayRiskBilin p (fun s => τ_prev s ⊗ᴹ τ_B s) x y

lemma replayRiskBilin_eq_integral {k : ℕ} {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x y : SignVec k → ℝ) :
    replayRiskBilin p τ_prev x y =
      ∫ h in (0 : ℝ)..1, 3 * h ^ 2 * pgmBilin p (fun s => recState k h s ⊗ᴹ τ_prev s) x y := by
  unfold replayRiskBilin replayRisk
  have h1 := intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s + y s)
  have h2 := intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s - y s)
  rw [← intervalIntegral.integral_sub h1 h2, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun h _ => ?_
  rw [pgmBilin_eq_polar]; ring

lemma intervalIntegrable_pgmBilin {k : ℕ} {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (x y : SignVec k → ℝ) :
    IntervalIntegrable (fun h => 3 * h ^ 2 * pgmBilin p (fun s => recState k h s ⊗ᴹ τ_prev s) x y)
      MeasureTheory.volume 0 1 := by
  have heq : (fun h => 3 * h ^ 2 * pgmBilin p (fun s => recState k h s ⊗ᴹ τ_prev s) x y) =
      fun h => (3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) (fun s => x s + y s) -
        3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ τ_prev s) (fun s => x s - y s)) / 4 := by
    funext h; rw [pgmBilin_eq_polar]; ring
  rw [heq]
  exact ((intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s + y s)).sub
    (intervalIntegrable_replayRisk_integrand p τ_prev (fun s => x s - y s))).div_const 4

lemma replayRisk_hasPSDBilin {k : ℕ} {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev) :
    HasPSDBilin (replayRisk p τ_prev) (replayRiskBilin p τ_prev) where
  diag := fun x => by
    rw [replayRiskBilin_eq_integral]
    unfold replayRisk
    exact intervalIntegral.integral_congr fun h _ => by
      rw [(pgmBilin_hasPSDBilin p _).diag]
  nonneg := fun x => (lem_gain_quad_form p τ_prev (fun _ => unitMState)).1.nonneg x
  symm := fun x y => by
    rw [replayRiskBilin_eq_integral, replayRiskBilin_eq_integral]
    exact intervalIntegral.integral_congr fun h _ => by
      rw [(pgmBilin_hasPSDBilin p _).symm]
  add_left := fun x y z => by
    rw [replayRiskBilin_eq_integral, replayRiskBilin_eq_integral, replayRiskBilin_eq_integral,
      ← intervalIntegral.integral_add (intervalIntegrable_pgmBilin p τ_prev x z)
        (intervalIntegrable_pgmBilin p τ_prev y z)]
    exact intervalIntegral.integral_congr fun h _ => by
      rw [(pgmBilin_hasPSDBilin p _).add_left]; ring
  smul_left := fun c x y => by
    rw [replayRiskBilin_eq_integral, replayRiskBilin_eq_integral,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun h _ => by
      rw [(pgmBilin_hasPSDBilin p _).smul_left]; ring

lemma replayGain_hasPSDBilin {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) :
    HasPSDBilin (replayGain p τ_prev τ_B) (replayGainBilin p τ_prev τ_B) := by
  have h1 := replayRisk_hasPSDBilin p τ_prev
  have h2 := replayRisk_hasPSDBilin p (fun s => τ_prev s ⊗ᴹ τ_B s)
  exact
    { diag := fun x => by unfold replayGainBilin replayGain; rw [h1.diag, h2.diag]
      nonneg := fun x => (lem_gain_quad_form p τ_prev τ_B).2.1.nonneg x
      symm := fun x y => by unfold replayGainBilin; rw [h1.symm, h2.symm]
      add_left := fun x y z => by unfold replayGainBilin; rw [h1.add_left, h2.add_left]; ring
      smul_left := fun c x y => by unfold replayGainBilin; rw [h1.smul_left, h2.smul_left]; ring }

/-- Constant targets have zero PGM risk: `pgmRisk p ρ (fun _ => c) = 0`. -/
lemma pgmRisk_const_eq_zero {S d : Type} [Fintype S] [Fintype d] [DecidableEq d]
    (p : ProbDistribution S) (ρ_s : S → MState d) (c : ℝ) :
    pgmRisk p ρ_s (fun _ => c) = 0 := by
  rw [pgmRisk_eq_sub_trace]
  have hE : probExpect p (fun _ => c ^ 2) = c ^ 2 := probExpect_const p (c ^ 2)
  have hM : (weightedMoment p ρ_s (fun _ => c)).mat = (c : ℂ) • (mixState p ρ_s).m := by
    rw [weightedMoment_mat, mixState_mat, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1; push_cast; ring
  rw [hE, hM]
  let ρ := mixState p ρ_s
  have hmul : ((c : ℂ) • ρ.m) * (invSqrtMat ρ * ((c : ℂ) • ρ.m) * invSqrtMat ρ) =
      ((c ^ 2 : ℝ) : ℂ) • (ρ.m * suppProjMat ρ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      invSqrtMat_mul_self_mul_invSqrtMat]
    congr 1; push_cast; ring
  have hρ_supp : ρ.m * suppProjMat ρ = ρ.m := by
    rw [mixState_mat, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul]
    by_cases hps : (p s : ℝ) = 0
    · simp [hps]
    · congr 1
      have h1 := suppProjMat_mul_component p ρ_s hps
      have hconj := congrArg Matrix.conjTranspose h1
      have hsuppH : (suppProjMat ρ)ᴴ = suppProjMat ρ := by
        unfold suppProjMat
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hdiagH : (Matrix.diagonal (fun i => if ρ.M.H.eigenvalues i = 0 then (0 : ℂ) else 1))ᴴ =
            Matrix.diagonal (fun i => if ρ.M.H.eigenvalues i = 0 then (0 : ℂ) else 1) := by
          ext a b; by_cases hab : a = b
          · subst hab; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]; split_ifs <;> simp
          · simp [Matrix.conjTranspose_apply, hab, Ne.symm hab]
        rw [hdiagH, Matrix.mul_assoc]
      have hρH : (ρ_s s).mᴴ = (ρ_s s).m := (ρ_s s).M.H
      rw [Matrix.conjTranspose_mul, hsuppH, hρH] at hconj
      exact hconj
  rw [hmul, hρ_supp, Matrix.trace_smul, smul_eq_mul, ρ.tr', mul_one, Complex.ofReal_re, sub_self]

lemma replayRisk_const_eq_zero {k : ℕ} {d_prev : Type} [Fintype d_prev] [DecidableEq d_prev]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev) (c : ℝ) :
    replayRisk p τ_prev (fun _ => c) = 0 := by
  unfold replayRisk
  simp_rw [pgmRisk_const_eq_zero, mul_zero, intervalIntegral.integral_zero]

lemma replayGain_const_eq_zero {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) (c : ℝ) :
    replayGain p τ_prev τ_B (fun _ => c) = 0 := by
  unfold replayGain
  rw [replayRisk_const_eq_zero, replayRisk_const_eq_zero, sub_self]

lemma replayGain_add_const {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (p : ProbDistribution (SignVec k)) (τ_prev : SignVec k → MState d_prev)
    (τ_B : SignVec k → MState dB) (x : SignVec k → ℝ) (c : ℝ) :
    replayGain p τ_prev τ_B (fun s => x s + c) = replayGain p τ_prev τ_B x := by
  have h := (replayGain_hasPSDBilin p τ_prev τ_B).add_eq_of_zero
    (replayGain_const_eq_zero p τ_prev τ_B c) x
  simpa [add_comm] using h

/-! ### 1C. Scalar-Shift Invariance of `evolveState` -/

/-- Shifting a Hamiltonian by any real multiple of the identity leaves `evolveState` unchanged
    (`sec_information.tex:114`). -/
lemma evolveState_add_scalar {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (α t : ℝ) (σ₀ : MState d) :
    evolveState (H + α • (1 : HermitianMat d ℂ)) t σ₀ = evolveState H t σ₀ := by
  apply MState.ext_m
  rw [evolveState_mat, evolveState_mat]
  have hcomm : H.mat * (α • (1 : HermitianMat d ℂ)).mat =
      (α • (1 : HermitianMat d ℂ)).mat * H.mat := by
    rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  rw [WUP.WeakMeasurement.unitaryEvol_add_of_commute H (α • 1) hcomm t,
    WUP.WeakMeasurement.unitaryEvol_smul_one α t]
  set φ : ℂ := Complex.exp (-Complex.I * ((t * α : ℝ) : ℂ))
  have hφ : φ * star φ = 1 := by
    have hstar : star φ = Complex.exp (Complex.I * ((t * α : ℝ) : ℂ)) := by
      dsimp only [φ]
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar, ← Complex.exp_add]
    have h0 : -Complex.I * ((t * α : ℝ) : ℂ) + Complex.I * ((t * α : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star φ), hφ, one_smul]

/-! ### 1D. Product Factorization of `pgmRisk` & Causality Vanishing (`sec_information.tex:230–234`) -/

/-- Exact factorization of `pgmRisk` when both the ensemble and prior split as an independent
    product and the target depends only on the first factor. -/
lemma pgmRisk_factor_indep {S₁ S₂ d₁ d₂ : Type}
    [Fintype S₁] [Fintype S₂] [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (p₁ : ProbDistribution S₁) (p₂ : ProbDistribution S₂)
    (ρ₁ : S₁ → MState d₁) (ρ₂ : S₂ → MState d₂) (x₁ : S₁ → ℝ) :
    pgmRisk (probBind p₁ (fun _ => p₂)) (fun s => ρ₁ s.1 ⊗ᴹ ρ₂ s.2) (fun s => x₁ s.1) =
      pgmRisk p₁ ρ₁ x₁ := by
  let p := probBind p₁ (fun _ => p₂)
  let ρ : S₁ × S₂ → MState (d₁ × d₂) := fun s => ρ₁ s.1 ⊗ᴹ ρ₂ s.2
  let x : S₁ × S₂ → ℝ := fun s => x₁ s.1
  let σ₂ : MState d₂ := mixState p₂ ρ₂
  have htr_σ₂ : σ₂.m.trace = 1 := σ₂.tr'
  -- Partial contraction `Tr₂((1 ⊗ σ₂) B)` mapping operators on `d₁ × d₂` to operators on `d₁`.
  let pTr : Matrix (d₁ × d₂) (d₁ × d₂) ℂ → Matrix d₁ d₁ ℂ :=
    fun B => Matrix.of fun i j => ∑ a : d₂, ∑ b : d₂, σ₂.m b a * B (i, a) (j, b)
  have htr_kron_mul : ∀ (A : Matrix d₁ d₁ ℂ) (B : Matrix (d₁ × d₂) (d₁ × d₂) ℂ),
      ((A ⊗ₖ σ₂.m) * B).trace = (A * pTr B).trace := by
    intro A B
    have hL : ((A ⊗ₖ σ₂.m) * B).trace =
        ∑ i : d₁, ∑ b : d₂, ∑ j : d₁, ∑ a : d₂, (A i j * σ₂.m b a) * B (j, a) (i, b) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply]
    have hR : (A * pTr B).trace =
        ∑ i : d₁, ∑ j : d₁, ∑ a : d₂, ∑ b : d₂, A i j * (σ₂.m b a * B (j, a) (i, b)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pTr, Matrix.of_apply, Finset.mul_sum]
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have htr_pTr_conj : ∀ (B : Matrix (d₁ × d₂) (d₁ × d₂) ℂ), (pTr B)ᴴ = pTr (Bᴴ) := by
    intro B
    ext i j
    simp only [pTr, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hσH : star (σ₂.m a b) = σ₂.m b a := by
      have hσmH : σ₂.mᴴ = σ₂.m := σ₂.M.H
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hσmH b a
    rw [hσH]
  have hmix_eq : (mixState p ρ).m = (mixState p₁ ρ₁).m ⊗ₖ σ₂.m := by
    rw [mixState_mat]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, σ₂, mixState_mat]
    have hterm : ∀ s₁ : S₁, ∀ s₂ : S₂,
        ((p (s₁, s₂) : ℝ) : ℂ) * ((ρ₁ s₁).m i₁ j₁ * (ρ₂ s₂).m i₂ j₂) =
        (((p₁ s₁ : ℝ) : ℂ) * (ρ₁ s₁).m i₁ j₁) * (((p₂ s₂ : ℝ) : ℂ) * (ρ₂ s₂).m i₂ j₂) := by
      intro s₁ s₂
      change ((((p₁ s₁ : ℝ) * (p₂ s₂ : ℝ) : ℝ) : ℂ)) * ((ρ₁ s₁).m i₁ j₁ * (ρ₂ s₂).m i₂ j₂) = _
      push_cast; ring
    have hL : ∑ x : S₁, ∑ y : S₂, ((p (x, y) : ℝ) : ℂ) * (ρ (x, y)).m (i₁, i₂) (j₁, j₂) =
        ∑ x : S₁, ∑ y : S₂, (((p₁ x : ℝ) : ℂ) * (ρ₁ x).m i₁ j₁) * (((p₂ y : ℝ) : ℂ) * (ρ₂ y).m i₂ j₂) :=
      Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => hterm s₁ s₂
    rw [hL]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hmom_eq : (weightedMoment p ρ x).mat = (weightedMoment p₁ ρ₁ x₁).mat ⊗ₖ σ₂.m := by
    rw [weightedMoment_mat]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, σ₂, mixState_mat, weightedMoment_mat]
    have hterm : ∀ s₁ : S₁, ∀ s₂ : S₂,
        (((p (s₁, s₂) : ℝ) * x₁ s₁ : ℝ) : ℂ) * ((ρ₁ s₁).m i₁ j₁ * (ρ₂ s₂).m i₂ j₂) =
        ((((p₁ s₁ : ℝ) * x₁ s₁ : ℝ) : ℂ) * (ρ₁ s₁).m i₁ j₁) *
          (((p₂ s₂ : ℝ) : ℂ) * (ρ₂ s₂).m i₂ j₂) := by
      intro s₁ s₂
      change ((((p₁ s₁ : ℝ) * (p₂ s₂ : ℝ)) * x₁ s₁ : ℝ) : ℂ) *
        ((ρ₁ s₁).m i₁ j₁ * (ρ₂ s₂).m i₂ j₂) = _
      push_cast; ring
    have hL : ∑ s₁ : S₁, ∑ s₂ : S₂, (((p (s₁, s₂) : ℝ) * x (s₁, s₂) : ℝ) : ℂ) * (ρ (s₁, s₂)).m (i₁, i₂) (j₁, j₂) =
        ∑ s₁ : S₁, ∑ s₂ : S₂, ((((p₁ s₁ : ℝ) * x₁ s₁ : ℝ) : ℂ) * (ρ₁ s₁).m i₁ j₁) *
          (((p₂ s₂ : ℝ) : ℂ) * (ρ₂ s₂).m i₂ j₂) :=
      Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => hterm s₁ s₂
    rw [hL]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  -- For any `A : Matrix d₁ d₁ ℂ` and `B : Matrix (d₁ × d₂) (d₁ × d₂) ℂ`, check inner products!
  have hinner_id : ∀ (θ : ℝ) (A : Matrix d₁ d₁ ℂ) (B : Matrix (d₁ × d₂) (d₁ × d₂) ℂ),
      pairInner p ρ
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) s).2))
        (J_theta θ B) =
      pairInner p₁ ρ₁
        (fun s₁ => ((J_theta_target θ x₁ s₁).1 - (J_theta θ A s₁).1,
                    (J_theta_target θ x₁ s₁).2 - (J_theta θ A s₁).2))
        (J_theta θ (pTr B)) := by
    intro θ A B
    have hlin : ∀ {S' d' : Type} [Fintype S'] [Fintype d'] [DecidableEq d']
        (p' : ProbDistribution S') (ρ' : S' → MState d') (x' : S' → ℝ)
        (P' Q' : Matrix d' d' ℂ),
        pairInner p' ρ'
          (fun s => ((J_theta_target θ x' s).1 - (J_theta θ P' s).1,
                     (J_theta_target θ x' s).2 - (J_theta θ P' s).2))
          (J_theta θ Q') =
        (Real.sin θ) ^ 2 * (((weightedMoment p' ρ' x').mat * Q').trace.re -
          ((mixState p' ρ').m * P'ᴴ * Q').trace.re) +
        (Real.cos θ) ^ 2 * (((weightedMoment p' ρ' x').mat * Q'ᴴ).trace.re -
          ((mixState p' ρ').m * P' * Q'ᴴ).trace.re) := by
      intro S' d' _ _ _ p' ρ' x' P' Q'
      unfold pairInner J_theta_target J_theta
      have hterm : ∀ s : S',
          (p' s : ℝ) * (((ρ' s).m * ((((Real.sin θ * x' s : ℝ) : ℂ) • 1 - (Real.sin θ : ℂ) • P')ᴴ *
              ((Real.sin θ : ℂ) • Q'))).trace.re +
            ((ρ' s).m * ((((Real.cos θ * x' s : ℝ) : ℂ) • 1 - (Real.cos θ : ℂ) • P'ᴴ)ᴴ *
              ((Real.cos θ : ℂ) • Q'ᴴ))).trace.re) =
          (Real.sin θ) ^ 2 * (((((p' s : ℝ) * x' s : ℝ) : ℂ) • (ρ' s).m * Q').trace.re -
              ((((p' s : ℝ) : ℂ) • (ρ' s).m) * P'ᴴ * Q').trace.re) +
          (Real.cos θ) ^ 2 * (((((p' s : ℝ) * x' s : ℝ) : ℂ) • (ρ' s).m * Q'ᴴ).trace.re -
              ((((p' s : ℝ) : ℂ) • (ρ' s).m) * P' * Q'ᴴ).trace.re) := by
        intro s
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]
        ring
      have hsum_eq : ∑ s : S', (p' s : ℝ) *
          (((ρ' s).m * ((((Real.sin θ * x' s : ℝ) : ℂ) • 1 - (Real.sin θ : ℂ) • P')ᴴ *
              ((Real.sin θ : ℂ) • Q'))).trace.re +
            ((ρ' s).m * ((((Real.cos θ * x' s : ℝ) : ℂ) • 1 - (Real.cos θ : ℂ) • P'ᴴ)ᴴ *
              ((Real.cos θ : ℂ) • Q'ᴴ))).trace.re) =
          ∑ s : S', ((Real.sin θ) ^ 2 * (((((p' s : ℝ) * x' s : ℝ) : ℂ) • (ρ' s).m * Q').trace.re -
              ((((p' s : ℝ) : ℂ) • (ρ' s).m) * P'ᴴ * Q').trace.re) +
            (Real.cos θ) ^ 2 * (((((p' s : ℝ) * x' s : ℝ) : ℂ) • (ρ' s).m * Q'ᴴ).trace.re -
              ((((p' s : ℝ) : ℂ) • (ρ' s).m) * P' * Q'ᴴ).trace.re)) :=
        Finset.sum_congr rfl fun s _ => hterm s
      simp only [Matrix.mul_assoc] at hsum_eq ⊢
      rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1; congr 1
        · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← weightedMoment_mat]
        · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← mixState_mat]
      · congr 1; congr 1
        · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← weightedMoment_mat]
        · rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← mixState_mat]
    rw [hlin p ρ x (A ⊗ₖ 1) B, hlin p₁ ρ₁ x₁ A (pTr B), hmom_eq, hmix_eq]
    have hmul1 : ((mixState p₁ ρ₁).m ⊗ₖ σ₂.m) * (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ =
        ((mixState p₁ ρ₁).m * Aᴴ) ⊗ₖ σ₂.m := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one]
    have hmul2 : ((mixState p₁ ρ₁).m ⊗ₖ σ₂.m) * (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) =
        ((mixState p₁ ρ₁).m * A) ⊗ₖ σ₂.m := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hmul1, hmul2, htr_kron_mul, htr_kron_mul, htr_kron_mul, htr_kron_mul, htr_pTr_conj]
  have hnorm_id : ∀ (θ : ℝ) (A : Matrix d₁ d₁ ℂ),
      pairNormSq p ρ
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) s).1,
                   (J_theta_target θ x s).2 - (J_theta θ (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) s).2)) =
      pairNormSq p₁ ρ₁
        (fun s₁ => ((J_theta_target θ x₁ s₁).1 - (J_theta θ A s₁).1,
                    (J_theta_target θ x₁ s₁).2 - (J_theta θ A s₁).2)) := by
    intro θ A
    unfold pairNormSq pairInner J_theta_target J_theta
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    have hterm : ∀ s₂ : S₂,
        (p (s₁, s₂) : ℝ) *
          (((ρ (s₁, s₂)).m *
              ((((Real.sin θ * x (s₁, s₂) : ℝ) : ℂ) • (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) -
                (Real.sin θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)))ᴴ *
              (((Real.sin θ * x (s₁, s₂) : ℝ) : ℂ) • 1 -
                (Real.sin θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))))).trace.re +
           ((ρ (s₁, s₂)).m *
              ((((Real.cos θ * x (s₁, s₂) : ℝ) : ℂ) • 1 -
                (Real.cos θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ)ᴴ *
              (((Real.cos θ * x (s₁, s₂) : ℝ) : ℂ) • 1 -
                (Real.cos θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ))).trace.re) =
        (p₂ s₂ : ℝ) * ((p₁ s₁ : ℝ) *
          (((ρ₁ s₁).m * ((((Real.sin θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.sin θ : ℂ) • A)ᴴ *
              (((Real.sin θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.sin θ : ℂ) • A))).trace.re +
           ((ρ₁ s₁).m * ((((Real.cos θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.cos θ : ℂ) • Aᴴ)ᴴ *
              (((Real.cos θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.cos θ : ℂ) • Aᴴ))).trace.re)) := by
      intro s₂
      have h1 : ((Real.sin θ * x (s₁, s₂) : ℝ) : ℂ) • (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) -
          (Real.sin θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ)) =
          (((Real.sin θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.sin θ : ℂ) • A) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h : i₂ = j₂ <;> by_cases h' : i₁ = j₁ <;>
          simp [x, h, h', Prod.mk.injEq]
      have h2 : ((Real.cos θ * x (s₁, s₂) : ℝ) : ℂ) • (1 : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) -
          (Real.cos θ : ℂ) • (A ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ =
          (((Real.cos θ * x₁ s₁ : ℝ) : ℂ) • 1 - (Real.cos θ : ℂ) • Aᴴ) ⊗ₖ (1 : Matrix d₂ d₂ ℂ) := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h : i₂ = j₂
        · subst h; by_cases h' : i₁ = j₁ <;>
            simp [x, Matrix.conjTranspose_apply, h']
        · by_cases h' : i₁ = j₁ <;>
            simp [x, Matrix.conjTranspose_apply, h, Ne.symm h, h', Prod.mk.injEq]
      have htrK : ∀ M : Matrix d₁ d₁ ℂ,
          ((ρ (s₁, s₂)).m * ((M ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ * (M ⊗ₖ (1 : Matrix d₂ d₂ ℂ)))).trace =
            ((ρ₁ s₁).m * (Mᴴ * M)).trace := by
        intro M
        change (((ρ₁ s₁).m ⊗ₖ (ρ₂ s₂).m) *
          ((M ⊗ₖ (1 : Matrix d₂ d₂ ℂ))ᴴ * (M ⊗ₖ (1 : Matrix d₂ d₂ ℂ)))).trace = _
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker,
          (ρ₂ s₂).tr', mul_one]
      rw [h1, h2, htrK, htrK]
      change (p₁ s₁ : ℝ) * (p₂ s₂ : ℝ) * _ = _; ring
    simp only [Matrix.mul_assoc] at hterm ⊢
    have hsum_s2 := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun s₂ _ => hterm s₂
    rw [hsum_s2, ← Finset.sum_mul, p₂.normalized, one_mul]
  rw [(two_kernels_pgm_identity p ρ x).2, (two_kernels_pgm_identity p₁ ρ₁ x₁).2]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  let P₁ := optPred p₁ ρ₁ θ x₁
  let Q₀ : Matrix (d₁ × d₂) (d₁ × d₂) ℂ := P₁ ⊗ₖ (1 : Matrix d₂ d₂ ℂ)
  let P := optPred p ρ θ x
  have hle : pairNormSq p ρ
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                 (J_theta_target θ x s).2 - (J_theta θ P s).2)) ≤
      pairNormSq p₁ ρ₁
      (fun s₁ => ((J_theta_target θ x₁ s₁).1 - (J_theta θ P₁ s₁).1,
                  (J_theta_target θ x₁ s₁).2 - (J_theta θ P₁ s₁).2)) := by
    have hmin := (adjoint_pair_normal_eq p ρ θ x).2.2.2 Q₀
    rw [hnorm_id θ P₁] at hmin
    linarith [pairNormSq_nonneg p ρ (J_theta θ (P - Q₀))]
  have hge : pairNormSq p₁ ρ₁
      (fun s₁ => ((J_theta_target θ x₁ s₁).1 - (J_theta θ P₁ s₁).1,
                  (J_theta_target θ x₁ s₁).2 - (J_theta θ P₁ s₁).2)) ≤
      pairNormSq p ρ
      (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                 (J_theta_target θ x s).2 - (J_theta θ P s).2)) := by
    have horth : pairInner p ρ
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ Q₀ s).1,
                   (J_theta_target θ x s).2 - (J_theta θ Q₀ s).2))
        (J_theta θ (Q₀ - P)) = 0 := by
      rw [hinner_id θ P₁ (Q₀ - P)]
      exact (adjoint_pair_normal_eq p₁ ρ₁ θ x₁).2.1 (pTr (Q₀ - P))
    let U₁ : S₁ × S₂ → Matrix (d₁ × d₂) (d₁ × d₂) ℂ × Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
      fun s => ((J_theta_target θ x s).1 - (J_theta θ Q₀ s).1,
                (J_theta_target θ x s).2 - (J_theta θ Q₀ s).2)
    let U₂ : S₁ × S₂ → Matrix (d₁ × d₂) (d₁ × d₂) ℂ × Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
      J_theta θ (Q₀ - P)
    have hsplit : (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                             (J_theta_target θ x s).2 - (J_theta θ P s).2)) =
        fun s => ((U₁ s).1 + (U₂ s).1, (U₁ s).2 + (U₂ s).2) := by
      funext s
      simp only [U₁, U₂, J_theta, Matrix.conjTranspose_sub, smul_sub]
      ext <;> simp
    have hpyth : pairNormSq p ρ
        (fun s => ((J_theta_target θ x s).1 - (J_theta θ P s).1,
                   (J_theta_target θ x s).2 - (J_theta θ P s).2)) =
        pairNormSq p ρ U₁ + pairNormSq p ρ U₂ := by
      rw [hsplit]
      unfold pairNormSq
      rw [pairInner_add_left p ρ U₁ U₂, pairInner_add_right p ρ U₁ U₁ U₂,
        pairInner_add_right p ρ U₂ U₁ U₂, pairInner_symm p ρ U₂ U₁, horth]
      ring
    linarith [hpyth, pairNormSq_nonneg p ρ U₂, hnorm_id θ P₁]
  exact le_antisymm hle hge

/-- Flipping sign coordinate `a : Fin k` in `SignVec k`. -/
def flipSign {k : ℕ} (a : Fin k) (s : SignVec k) : SignVec k :=
  Function.update s a (!s a)

/-- **Causality vanishing (`sec_information.tex:230–234`)**:
    If neither `τ_prev` nor `τ_B` depends on sign coordinate `a : Fin k`, then bit `a`'s record
    qubit factors out of both square-root measurements and `Γ(χ_a) = 0`. -/
lemma replayGain_future_sign_eq_zero {k : ℕ} {d_prev dB : Type}
    [Fintype d_prev] [DecidableEq d_prev] [Fintype dB] [DecidableEq dB]
    (τ_prev : SignVec k → MState d_prev) (τ_B : SignVec k → MState dB) (a : Fin k)
    (hprev : ∀ s : SignVec k, τ_prev (flipSign a s) = τ_prev s)
    (hB : ∀ s : SignVec k, τ_B (flipSign a s) = τ_B s) :
    replayGain (uniformSigns k) τ_prev τ_B (signCoord a) = 0 := by
  let RestIdx := { b : Fin k // b ≠ a }
  let eSign : Bool × (RestIdx → Bool) ≃ SignVec k :=
    { toFun := fun p b => if h : b = a then p.1 else p.2 ⟨b, h⟩
      invFun := fun s => (s a, fun b => s b.1)
      left_inv := fun ⟨b₀, r⟩ => Prod.ext (by simp) (funext fun ⟨c, hc⟩ => by simp [hc])
      right_inv := fun s => by funext c; by_cases hc : c = a <;> simp [hc] }
  let eQubit : Qubit × (RestIdx → Qubit) ≃ QubitVec k :=
    { toFun := fun p b => if h : b = a then p.1 else p.2 ⟨b, h⟩
      invFun := fun q => (q a, fun b => q b.1)
      left_inv := fun ⟨q₀, r⟩ => Prod.ext (by simp) (funext fun ⟨c, hc⟩ => by simp [hc])
      right_inv := fun q => by funext c; by_cases hc : c = a <;> simp [hc] }
  let pBool : ProbDistribution Bool := ProbDistribution.uniform
  let pRest : ProbDistribution (RestIdx → Bool) := ProbDistribution.uniform
  have h1bit : ∀ {d_side : Type} [Fintype d_side] [DecidableEq d_side]
      (τ : SignVec k → MState d_side) (hτ : ∀ s, τ (flipSign a s) = τ s) (h : ℝ),
      pgmRisk (uniformSigns k) (fun s => recState k h s ⊗ᴹ τ s) (signCoord a) =
        pgmRisk pBool (fun b => MState.pure (recKet1 h b)) signVal := by
    intro d_side _ _ τ hτ h
    -- Construct the `a`-independent factor state on `(RestIdx → Qubit) × d_side`
    let recRest : (RestIdx → Bool) → MState (RestIdx → Qubit) := fun r =>
      MState.pure
        { vec := fun x => ∏ b : RestIdx, (recKet1 h (r b)).vec (x b)
          normalized' := by
            have hnorm : ∀ x : RestIdx → Qubit,
                ‖∏ b : RestIdx, (recKet1 h (r b)).vec (x b)‖ ^ 2 =
                  ∏ b : RestIdx, ‖(recKet1 h (r b)).vec (x b)‖ ^ 2 := fun x => by
              rw [Finset.prod_pow]; congr 1; exact Complex.norm_prod _ _
            simp_rw [hnorm]
            rw [← Fintype.prod_sum (fun (b : RestIdx) (q : Qubit) => ‖(recKet1 h (r b)).vec q‖ ^ 2)]
            exact Finset.prod_eq_one fun b _ => (recKet1 h (r b)).normalized' }
    let τRest : (RestIdx → Bool) → MState ((RestIdx → Qubit) × d_side) :=
      fun r => recRest r ⊗ᴹ τ (eSign (false, r))
    have hτ_indep : ∀ (b₀ : Bool) (r : RestIdx → Bool),
        τ (eSign (b₀, r)) = τ (eSign (false, r)) := by
      intro b₀ r
      cases b₀
      · rfl
      · have hfl : flipSign a (eSign (false, r)) = eSign (true, r) := by
          funext c
          by_cases hc : c = a
          · subst hc; simp [flipSign, eSign]
          · simp [flipSign, eSign, hc]
        rw [← hfl, hτ]
    -- Re-index both `SignVec k` via `eSign` and `QubitVec k × d_side` via `eQubit × id`
    have hprob_eq : ∀ p' : Bool × (RestIdx → Bool),
        (uniformSigns k (eSign p') : ℝ) = (probBind pBool (fun _ => pRest) p' : ℝ) := by
      intro ⟨b₀, r⟩
      rw [probBind_apply]
      have hcard : Fintype.card (SignVec k) = Fintype.card Bool * Fintype.card (RestIdx → Bool) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eSign.symm
      have hcard2 : (2 ^ k : ℝ) = (Fintype.card Bool : ℝ) * (Fintype.card (RestIdx → Bool) : ℝ) := by
        have h2 : (2 ^ k : ℕ) = Fintype.card (SignVec k) := by
          simp [SignVec, Fintype.card_bool, Fintype.card_fin]
        exact_mod_cast h2.trans hcard
      have hL : (uniformSigns k (eSign (b₀, r)) : ℝ) = (2 ^ k : ℝ)⁻¹ := rfl
      have hR1 : (pBool b₀ : ℝ) = (Fintype.card Bool : ℝ)⁻¹ := by
        change (1 : ℝ) / ((Finset.univ : Finset Bool).card : ℝ) = _; simp [one_div]
      have hR2 : (pRest r : ℝ) = (Fintype.card (RestIdx → Bool) : ℝ)⁻¹ := by
        change (1 : ℝ) / ((Finset.univ : Finset (RestIdx → Bool)).card : ℝ) = _; simp [one_div]
      rw [hL, hR1, hR2, hcard2, mul_inv]
    let eHilb : Qubit × ((RestIdx → Qubit) × d_side) ≃ QubitVec k × d_side :=
      (Equiv.prodAssoc Qubit (RestIdx → Qubit) d_side).symm.trans (eQubit.prodCongr (Equiv.refl d_side))
    have hmat_eq : ∀ (p' : Bool × (RestIdx → Bool)) (i j : Qubit × ((RestIdx → Qubit) × d_side)),
        ((MState.pure (recKet1 h p'.1)) ⊗ᴹ τRest p'.2).m i j =
          (recState k h (eSign p') ⊗ᴹ τ (eSign p')).m (eHilb i) (eHilb j) := by
      intro ⟨b₀, r⟩ ⟨q₀, ⟨qr, x⟩⟩ ⟨q₁, ⟨qr', y⟩⟩
      rw [hτ_indep b₀ r]
      change ((recKet1 h b₀).vec q₀ * star ((recKet1 h b₀).vec q₁)) *
          (((∏ b : RestIdx, (recKet1 h (r b)).vec (qr b)) *
            star (∏ b : RestIdx, (recKet1 h (r b)).vec (qr' b))) * (τ (eSign (false, r))).m x y) =
        ((∏ c : Fin k, (recKet1 h (eSign (b₀, r) c)).vec (eQubit (q₀, qr) c)) *
          star (∏ c : Fin k, (recKet1 h (eSign (b₀, r) c)).vec (eQubit (q₁, qr') c))) *
          (τ (eSign (false, r))).m x y
      have hprod : ∀ (q : Qubit) (f : RestIdx → Qubit),
          ∏ c : Fin k, (recKet1 h (eSign (b₀, r) c)).vec (eQubit (q, f) c) =
            (recKet1 h b₀).vec q * ∏ b : RestIdx, (recKet1 h (r b)).vec (f b) := by
        intro q f
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        congr 1
        · simp [eSign, eQubit]
        · refine Finset.prod_bij (fun (c : Fin k) (hc : c ∈ Finset.univ.erase a) =>
              (⟨c, (Finset.mem_erase.mp hc).1⟩ : RestIdx))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨c, hc⟩ _ => ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩)
            (fun c hc => by
              have hne : c ≠ a := (Finset.mem_erase.mp hc).1
              simp [eSign, eQubit, hne])
      rw [hprod q₀ qr, hprod q₁ qr', star_mul']; ring
    -- First switch prior/state to `Bool × (RestIdx → Bool)` via `eSign`
    have hreidx_S : pgmRisk (uniformSigns k) (fun s => recState k h s ⊗ᴹ τ s) (signCoord a) =
        pgmRisk (probBind pBool (fun _ => pRest))
          (fun p' => recState k h (eSign p') ⊗ᴹ τ (eSign p'))
          (fun p' => signVal p'.1) := by
      rw [pgmRisk_eq_sub_trace, pgmRisk_eq_sub_trace]
      have hE : probExpect (uniformSigns k) (fun s => (signCoord a s) ^ 2) =
          probExpect (probBind pBool (fun _ => pRest)) (fun p' => (signVal p'.1) ^ 2) := by
        unfold probExpect
        rw [← Equiv.sum_comp eSign]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [hprob_eq p']; simp [signCoord, eSign]
      have hmix : mixState (uniformSigns k) (fun s => recState k h s ⊗ᴹ τ s) =
          mixState (probBind pBool (fun _ => pRest))
            (fun p' => recState k h (eSign p') ⊗ᴹ τ (eSign p')) := by
        apply MState.ext_m
        rw [mixState_mat, mixState_mat, ← Equiv.sum_comp eSign]
        exact Finset.sum_congr rfl fun p' _ => by rw [hprob_eq p']
      have hmom : (weightedMoment (uniformSigns k) (fun s => recState k h s ⊗ᴹ τ s) (signCoord a)).mat =
          (weightedMoment (probBind pBool (fun _ => pRest))
            (fun p' => recState k h (eSign p') ⊗ᴹ τ (eSign p')) (fun p' => signVal p'.1)).mat := by
        rw [weightedMoment_mat, weightedMoment_mat, ← Equiv.sum_comp eSign]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [hprob_eq p']; simp [signCoord, eSign]
      rw [hE, hmix, hmom]
    rw [hreidx_S]
    rw [← pgmRisk_of_equiv eHilb (probBind pBool (fun _ => pRest)) _ _ hmat_eq (fun p' => signVal p'.1)]
    exact pgmRisk_factor_indep pBool pRest (fun b => MState.pure (recKet1 h b)) τRest signVal
  rw [replayGain_eq_integral_sub]
  have hzero : ∀ h : ℝ,
      3 * h ^ 2 *
        (pgmRisk (uniformSigns k) (fun s => recState k h s ⊗ᴹ τ_prev s) (signCoord a) -
         pgmRisk (uniformSigns k) (fun s => (recState k h s ⊗ᴹ τ_prev s) ⊗ᴹ τ_B s) (signCoord a)) = 0 := by
    intro h
    rw [← pgmRisk_assoc (uniformSigns k) (recState k h) τ_prev τ_B (signCoord a)]
    have hboth : ∀ s : SignVec k, (τ_prev (flipSign a s) ⊗ᴹ τ_B (flipSign a s)) = (τ_prev s ⊗ᴹ τ_B s) :=
      fun s => by rw [hprev s, hB s]
    rw [h1bit τ_prev hprev h, h1bit (fun s => τ_prev s ⊗ᴹ τ_B s) hboth h, sub_self, mul_zero]
  simp_rw [hzero, intervalIntegral.integral_zero]

/-! ### 1E. Unified `ReplayStepSpec`, `StopPrefix`, `prefixAvg`, & Joint Continuity -/

/-- A single replay step in `lem_feedback_noise`: either Option (i) (uniform-stop Hamiltonian
    evolution on `[0, 1]` with `H₀ + ∑_i (lam · x_i) T_i + α · 1`) or Option (ii) (discrete
    stop distribution `q` with Holevo bound). -/
inductive ReplayStepSpec (k m : ℕ) (d : Type) [Fintype d] [DecidableEq d] where
  | field (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (lam : ℝ)
          (x : Fin m → SignVec k → ℝ) (T_op : Fin m → HermitianMat d ℂ)
          (α : SignVec k → ℝ)
  | holevo (Stop : Type) (instFin : Fintype Stop) (q : @ProbDistribution Stop instFin)
           (τ : Stop → SignVec k → MState d)

namespace ReplayStepSpec

variable {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]

/-- Stop-parameter space for one replay step (`ℝ` for `.field`, `Stop` for `.holevo`). -/
@[reducible] def StopType : ReplayStepSpec k m d → Type
  | .field _ _ _ _ _ _ => ℝ
  | .holevo Stop _ _ _ => Stop

/-- Topological space on `StopType`: standard topology on `ℝ`, discrete topology on `Stop`. -/
instance instTopStopType (spec : ReplayStepSpec k m d) : TopologicalSpace spec.StopType :=
  match spec with
  | .field _ _ _ _ _ _ => inferInstanceAs (TopologicalSpace ℝ)
  | .holevo _ _ _ _ => ⊥

/-- First-countable instance on `StopType`. -/
instance instFirstCountableStopType (spec : ReplayStepSpec k m d) :
    FirstCountableTopology spec.StopType := by
  cases spec with
  | field _ _ _ _ _ _ => exact inferInstanceAs (FirstCountableTopology ℝ)
  | holevo Stop _ _ _ =>
    let : TopologicalSpace Stop := ⊥
    let : DiscreteTopology Stop := ⟨rfl⟩
    exact inferInstance

/-- Effective Hamiltonian (without scalar shift) for `.field`. -/
def fieldH (σ₀ : MState d) (H₀ : HermitianMat d ℂ) (lam : ℝ)
    (x : Fin m → SignVec k → ℝ) (T_op : Fin m → HermitianMat d ℂ)
    (α : SignVec k → ℝ) (s : SignVec k) : HermitianMat d ℂ :=
  let _ := σ₀
  H₀ + (∑ i : Fin m, (lam * x i s) • T_op i) + α s • (1 : HermitianMat d ℂ)

/-- Replay state at stop `t` and sign vector `s`. -/
def stateAt : (spec : ReplayStepSpec k m d) → spec.StopType → SignVec k → MState d
  | .field σ₀ H₀ lam x T_op α, t, s => evolveState (fieldH σ₀ H₀ lam x T_op α s) t σ₀
  | .holevo _ _ _ τ, t, s => τ t s

/-- Expectation over the single-step stop (`∫_0^1 · dt` for `.field`, `∑ q t ·` for `.holevo`). -/
def stepAvg : (spec : ReplayStepSpec k m d) → (spec.StopType → ℝ) → ℝ
  | .field _ _ _ _ _ _, f => ∫ t in (0 : ℝ)..1, f t
  | .holevo Stop instFin q _, f =>
    letI := instFin
    ∑ t : Stop, (q t : ℝ) * f t

/-- Relative unitary connecting `stateAt spec t s` to `stateAt spec t₀ s` when discrete stops agree. -/
def relUnitary : (spec : ReplayStepSpec k m d) → spec.StopType → spec.StopType → SignVec k → Matrix d d ℂ
  | .field σ₀ H₀ lam x T_op α, t, t₀, s => unitaryEvol (fieldH σ₀ H₀ lam x T_op α s) (t - t₀)
  | .holevo _ _ _ _, _, _, _ => 1

/-- Open neighborhood of `t₀` where `.holevo` stops are pinned to `t₀`. -/
def stepNbhd : (spec : ReplayStepSpec k m d) → spec.StopType → Set spec.StopType
  | .field _ _ _ _ _ _, _ => Set.univ
  | .holevo _ _ _ _, t₀ => {t₀}

end ReplayStepSpec

/-- Prefix of replay stops for steps `0, ..., r - 1`. -/
def StopPrefix {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) : ℕ → Type
  | 0 => Unit
  | r + 1 => StopPrefix specs r × (specs r).StopType

instance instTopStopPrefix {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) : ∀ r, TopologicalSpace (StopPrefix specs r)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | r + 1 =>
    letI := instTopStopPrefix specs r
    inferInstanceAs (TopologicalSpace (StopPrefix specs r × (specs r).StopType))

instance instFirstCountableStopPrefix {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r, FirstCountableTopology (StopPrefix specs r)
  | 0 => inferInstanceAs (FirstCountableTopology Unit)
  | r + 1 =>
    letI := instFirstCountableStopPrefix specs r
    inferInstanceAs (FirstCountableTopology (StopPrefix specs r × (specs r).StopType))

/-- Product replay state of the first `r` replays at stop prefix `tp` and signs `s`. -/
def prefixState {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r, StopPrefix specs r → SignVec k → MState (ReplayReg d r)
  | 0 => fun _ _ => unitMState
  | r + 1 => fun tp s => prefixState specs r tp.1 s ⊗ᴹ (specs r).stateAt tp.2 s

/-- Iterated expectation over the first `r` independent stops (`∫_0^1` for `.field`, `∑ q` for `.holevo`). -/
def prefixAvg {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r, (StopPrefix specs r → ℝ) → ℝ
  | 0 => fun f => f ()
  | r + 1 => fun f => prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t)))

/-- Continuity of `tp ↦ (specs r).stepAvg (fun t => f (tp, t))` for continuous `f`. -/
lemma continuous_stepAvg_param {k m : ℕ} {X d : Type} [TopologicalSpace X]
    [Fintype d] [DecidableEq d] (spec : ReplayStepSpec k m d)
    (f : X × spec.StopType → ℝ) (hf : Continuous f) :
    Continuous (fun x : X => spec.stepAvg (fun t => f (x, t))) := by
  cases spec with
  | field σ₀ H₀ lam x T_op α =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f (x, t)) hf 0 1
  | holevo Stop instFin q τ =>
    let : Fintype Stop := instFin
    let : TopologicalSpace Stop := ⊥
    change Continuous (fun x : X => ∑ t : Stop, (q t : ℝ) * f (x, t))
    exact continuous_finsetSum Finset.univ fun t _ =>
      continuous_const.mul (hf.comp (continuous_id.prodMk continuous_const))

lemma stepAvg_const {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (c : ℝ) :
    spec.stepAvg (fun _ => c) = c := by
  cases spec with
  | field _ _ _ _ _ _ => simp [ReplayStepSpec.stepAvg]
  | holevo Stop instFin q _ =>
    let : Fintype Stop := instFin
    change ∑ t : Stop, (q t : ℝ) * c = c
    rw [← Finset.sum_mul, q.normalized, one_mul]

lemma stepAvg_smul {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (c : ℝ) (f : spec.StopType → ℝ) :
    spec.stepAvg (fun t => c * f t) = c * spec.stepAvg f := by
  cases spec with
  | field _ _ _ _ _ _ => exact intervalIntegral.integral_const_mul c f
  | holevo Stop instFin q _ =>
    let : Fintype Stop := instFin
    change ∑ t : Stop, (q t : ℝ) * (c * f t) = c * ∑ t : Stop, (q t : ℝ) * f t
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma stepAvg_mul_const {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (f : spec.StopType → ℝ) (c : ℝ) :
    spec.stepAvg (fun t => f t * c) = spec.stepAvg f * c := by
  have heq : (fun t => f t * c) = fun t => c * f t := funext fun t => mul_comm _ _
  rw [heq, stepAvg_smul, mul_comm]

lemma stepAvg_add {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (f g : spec.StopType → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    spec.stepAvg (fun t => f t + g t) = spec.stepAvg f + spec.stepAvg g := by
  cases spec with
  | field _ _ _ _ _ _ =>
    exact intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  | holevo Stop instFin q _ =>
    let : Fintype Stop := instFin
    change ∑ t : Stop, (q t : ℝ) * (f t + g t) =
      (∑ t : Stop, (q t : ℝ) * f t) + ∑ t : Stop, (q t : ℝ) * g t
    simp_rw [mul_add, Finset.sum_add_distrib]

lemma stepAvg_sub {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (f g : spec.StopType → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    spec.stepAvg (fun t => f t - g t) = spec.stepAvg f - spec.stepAvg g := by
  have heq : (fun t => f t - g t) = fun t => f t + (-1) * g t := by funext t; ring
  rw [heq, stepAvg_add spec f (fun t => (-1) * g t) hf (continuous_const.mul hg), stepAvg_smul]; ring

lemma stepAvg_finsetSum {k m : ℕ} {d : Type} {ι : Type*} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (s : Finset ι)
    (f : ι → spec.StopType → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    spec.stepAvg (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, spec.stepAvg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stepAvg_const]
  | insert i s hi ih =>
    have heq : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      funext t; exact Finset.sum_insert hi
    rw [heq, stepAvg_add spec (f i) (fun t => ∑ j ∈ s, f j t)
      (hf i (Finset.mem_insert_self i s))
      (continuous_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma stepAvg_mono {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (f g : spec.StopType → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ t, f t ≤ g t) :
    spec.stepAvg f ≤ spec.stepAvg g := by
  cases spec with
  | field _ _ _ _ _ _ =>
    exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun t _ => hfg t
  | holevo Stop instFin q _ =>
    let : Fintype Stop := instFin
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hfg t) (prob_nonneg q t)

lemma stepAvg_nonneg {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (f : spec.StopType → ℝ)
    (hf : Continuous f) (hnn : ∀ t, 0 ≤ f t) :
    0 ≤ spec.stepAvg f := by
  have h := stepAvg_mono spec (fun _ => 0) f continuous_const hf hnn
  rwa [stepAvg_const] at h

lemma prefixAvg_const {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ (r : ℕ) (c : ℝ), prefixAvg specs r (fun _ => c) = c
  | 0, _ => rfl
  | r + 1, c => by
    change prefixAvg specs r (fun _ => (specs r).stepAvg (fun _ => c)) = c
    simp_rw [stepAvg_const]
    exact prefixAvg_const specs r c

lemma prefixAvg_ignore_last {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ)
    (g : StopPrefix specs r → ℝ) :
    prefixAvg specs (r + 1) (fun tp => g tp.1) = prefixAvg specs r g := by
  change prefixAvg specs r (fun tp => (specs r).stepAvg (fun _ => g tp)) = prefixAvg specs r g
  congr 1; funext tp
  exact stepAvg_const (specs r) (g tp)

lemma prefixAvg_add {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ (r : ℕ) (f g : StopPrefix specs r → ℝ), Continuous f → Continuous g →
      prefixAvg specs r (fun tp => f tp + g tp) = prefixAvg specs r f + prefixAvg specs r g
  | 0, _, _, _, _ => rfl
  | r + 1, f, g, hf, hg => by
    change prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t) + g (tp, t))) =
      prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t))) +
        prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => g (tp, t)))
    have hstep : ∀ tp : StopPrefix specs r,
        (specs r).stepAvg (fun t => f (tp, t) + g (tp, t)) =
          (specs r).stepAvg (fun t => f (tp, t)) + (specs r).stepAvg (fun t => g (tp, t)) := fun tp =>
      stepAvg_add (specs r) (fun t => f (tp, t)) (fun t => g (tp, t))
        (hf.comp (continuous_const.prodMk continuous_id))
        (hg.comp (continuous_const.prodMk continuous_id))
    simp_rw [hstep]
    exact prefixAvg_add specs r _ _
      (continuous_stepAvg_param (specs r) f hf)
      (continuous_stepAvg_param (specs r) g hg)

lemma prefixAvg_smul {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ (r : ℕ) (c : ℝ) (f : StopPrefix specs r → ℝ),
      prefixAvg specs r (fun tp => c * f tp) = c * prefixAvg specs r f
  | 0, _, _ => rfl
  | r + 1, c, f => by
    change prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => c * f (tp, t))) =
      c * prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t)))
    simp_rw [stepAvg_smul]
    exact prefixAvg_smul specs r c _

lemma prefixAvg_sub {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ)
    (f g : StopPrefix specs r → ℝ) (hf : Continuous f) (hg : Continuous g) :
    prefixAvg specs r (fun tp => f tp - g tp) = prefixAvg specs r f - prefixAvg specs r g := by
  have heq : (fun tp => f tp - g tp) = fun tp => f tp + (-1) * g tp := by funext tp; ring
  rw [heq, prefixAvg_add specs r f (fun tp => (-1) * g tp) hf (continuous_const.mul hg),
    prefixAvg_smul specs r (-1) g]
  ring

lemma prefixAvg_finsetSum {k m : ℕ} {d : ℕ → Type} {ι : Type*}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ) (s : Finset ι)
    (f : ι → StopPrefix specs r → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    prefixAvg specs r (fun tp => ∑ i ∈ s, f i tp) = ∑ i ∈ s, prefixAvg specs r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prefixAvg_const]
  | insert i s hi ih =>
    have heq : (fun tp => ∑ j ∈ insert i s, f j tp) = fun tp => f i tp + ∑ j ∈ s, f j tp := by
      funext tp; exact Finset.sum_insert hi
    rw [heq, prefixAvg_add specs r (f i) (fun tp => ∑ j ∈ s, f j tp)
      (hf i (Finset.mem_insert_self i s))
      (continuous_finsetSum s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

lemma prefixAvg_mono {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ (r : ℕ) (f g : StopPrefix specs r → ℝ), Continuous f → Continuous g →
      (∀ tp, f tp ≤ g tp) → prefixAvg specs r f ≤ prefixAvg specs r g
  | 0, _, _, _, _, hfg => hfg ()
  | r + 1, f, g, hf, hg, hfg => by
    change prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => f (tp, t))) ≤
      prefixAvg specs r (fun tp => (specs r).stepAvg (fun t => g (tp, t)))
    refine prefixAvg_mono specs r _ _
      (continuous_stepAvg_param (specs r) f hf)
      (continuous_stepAvg_param (specs r) g hg) fun tp => ?_
    exact stepAvg_mono (specs r) (fun t => f (tp, t)) (fun t => g (tp, t))
      (hf.comp (continuous_const.prodMk continuous_id))
      (hg.comp (continuous_const.prodMk continuous_id))
      fun t => hfg (tp, t)

lemma prefixAvg_nonneg {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ)
    (f : StopPrefix specs r → ℝ) (hf : Continuous f) (hnn : ∀ tp, 0 ≤ f tp) :
    0 ≤ prefixAvg specs r f := by
  have h := prefixAvg_mono specs r (fun _ => 0) f continuous_const hf hnn
  rwa [prefixAvg_const] at h

/-- Linear-envelope Cauchy–Schwarz for `prefixAvg` + finite `pub` expectation:
    avoids any `Real.sqrt` integrability or product-measure boilerplate! -/
lemma pub_prefixAvg_sq_le_mul {k m : ℕ} {Ω : Type} [Fintype Ω]
    {d : Ω → ℕ → Type} [∀ ω j, Fintype (d ω j)] [∀ ω j, DecidableEq (d ω j)]
    (pub : ProbDistribution Ω) (specs : ∀ ω j, ReplayStepSpec k m (d ω j)) (r : ℕ)
    (a b c : ∀ ω, StopPrefix (specs ω) r → ℝ)
    (ha : ∀ ω, Continuous (a ω)) (hb : ∀ ω, Continuous (b ω)) (hc : ∀ ω, Continuous (c ω))
    (hb_nn : ∀ ω tp, 0 ≤ b ω tp) (hc_nn : ∀ ω tp, 0 ≤ c ω tp)
    (C : ℝ) (hC : 0 ≤ C)
    (hpt : ∀ ω tp, (a ω tp) ^ 2 ≤ C * b ω tp * c ω tp) :
    (∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (a ω)) ^ 2 ≤
      C * (∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (b ω)) *
        (∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (c ω)) := by
  set EA := ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (a ω)
  set EB := ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (b ω)
  set EC := ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (c ω)
  have hEB_nn : 0 ≤ EB := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (prob_nonneg pub ω) (prefixAvg_nonneg (specs ω) r (b ω) (hb ω) (hb_nn ω))
  have hEC_nn : 0 ≤ EC := Finset.sum_nonneg fun ω _ =>
    mul_nonneg (prob_nonneg pub ω) (prefixAvg_nonneg (specs ω) r (c ω) (hc ω) (hc_nn ω))
  have hlin : ∀ t : ℝ, 0 < t → |EA| ≤ (t / 2) * (C * EB) + (1 / (2 * t)) * EC := by
    intro t ht
    have hpt_lin : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 → ∀ ω tp,
        sg * a ω tp ≤ (t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp := by
      intro sg hsg ω tp
      have hsq : (sg * a ω tp) ^ 2 ≤ (t * (C * b ω tp)) * ((1 / t) * c ω tp) := by
        have hsg2 : sg ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
        rw [mul_pow, hsg2, one_mul]
        have hrhs : (t * (C * b ω tp)) * ((1 / t) * c ω tp) = C * b ω tp * c ω tp := by
          field_simp [ht.ne']
        rw [hrhs]; exact hpt ω tp
      have ham : (t * (C * b ω tp)) * ((1 / t) * c ω tp) ≤
          ((t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp) ^ 2 := by
        have hid : ((t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp) ^ 2 -
            (t * (C * b ω tp)) * ((1 / t) * c ω tp) =
            ((t / 2) * (C * b ω tp) - (1 / (2 * t)) * c ω tp) ^ 2 := by
          field_simp [ht.ne']; ring
        linarith [sq_nonneg ((t / 2) * (C * b ω tp) - (1 / (2 * t)) * c ω tp)]
      have hnn : 0 ≤ (t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp :=
        add_nonneg (mul_nonneg (by positivity) (mul_nonneg hC (hb_nn ω tp)))
          (mul_nonneg (by positivity) (hc_nn ω tp))
      have habs_le : |sg * a ω tp| ≤ |(t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp| :=
        sq_le_sq.mp (hsq.trans ham)
      rw [abs_of_nonneg hnn] at habs_le
      exact (le_abs_self _).trans habs_le
    have hbound_sg : ∀ (sg : ℝ), sg = 1 ∨ sg = -1 →
        sg * EA ≤ (t / 2) * (C * EB) + (1 / (2 * t)) * EC := by
      intro sg hsg
      have hsum : sg * EA = ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (fun tp => sg * a ω tp) := by
        dsimp [EA]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [prefixAvg_smul]; ring
      rw [hsum]
      calc ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r (fun tp => sg * a ω tp)
          ≤ ∑ ω : Ω, (pub ω : ℝ) * prefixAvg (specs ω) r
              (fun tp => (t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp) := by
            refine Finset.sum_le_sum fun ω _ =>
              mul_le_mul_of_nonneg_left
                (prefixAvg_mono (specs ω) r _ _
                  (continuous_const.mul (ha ω))
                  ((continuous_const.mul (continuous_const.mul (hb ω))).add
                    (continuous_const.mul (hc ω)))
                  (hpt_lin sg hsg ω))
                (prob_nonneg pub ω)
        _ = (t / 2) * (C * EB) + (1 / (2 * t)) * EC := by
            have hterm : ∀ ω : Ω,
                (pub ω : ℝ) * prefixAvg (specs ω) r
                    (fun tp => (t / 2) * (C * b ω tp) + (1 / (2 * t)) * c ω tp) =
                (t / 2) * C * ((pub ω : ℝ) * prefixAvg (specs ω) r (b ω)) +
                  (1 / (2 * t)) * ((pub ω : ℝ) * prefixAvg (specs ω) r (c ω)) := by
              intro ω
              rw [prefixAvg_add (specs ω) r (fun tp => (t / 2) * (C * b ω tp))
                  (fun tp => (1 / (2 * t)) * c ω tp)
                  (continuous_const.mul (continuous_const.mul (hb ω)))
                  (continuous_const.mul (hc ω)),
                prefixAvg_smul, prefixAvg_smul, prefixAvg_smul]
              ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            dsimp [EB, EC]; ring
    exact abs_le.mpr ⟨by linarith [hbound_sg (-1) (Or.inr rfl)], by linarith [hbound_sg 1 (Or.inl rfl)]⟩
  by_cases hCB : C * EB = 0
  · have hEA0 : EA = 0 := by
      by_contra hne
      have habs : 0 < |EA| := abs_pos.mpr hne
      let t : ℝ := (EC + 1) / |EA|
      have ht : 0 < t := div_pos (by linarith) habs
      have h1 := hlin t ht
      rw [hCB, mul_zero, zero_add] at h1
      have h2 : 1 / (2 * t) * EC = EC / (2 * (EC + 1)) * |EA| := by
        dsimp [t]; field_simp [habs.ne', (show EC + 1 ≠ 0 by linarith)]
      rw [h2] at h1
      have hfrac : EC / (2 * (EC + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      nlinarith
    rw [hEA0, hCB]; simp
  · have hCB_pos : 0 < C * EB := lt_of_le_of_ne (mul_nonneg hC hEB_nn) (Ne.symm hCB)
    by_cases hEC0 : EC = 0
    · have hEA0 : EA = 0 := by
        by_contra hne
        have habs : 0 < |EA| := abs_pos.mpr hne
        let t : ℝ := |EA| / (C * EB)
        have ht : 0 < t := div_pos habs hCB_pos
        have h1 := hlin t ht
        rw [hEC0, mul_zero, add_zero] at h1
        have h2 : t / 2 * (C * EB) = |EA| / 2 := by
          calc t / 2 * (C * EB) = (|EA| / (C * EB) * (C * EB)) / 2 := by dsimp [t]; ring
            _ = |EA| / 2 := by rw [div_mul_cancel₀ _ hCB_pos.ne']
        linarith
      rw [hEA0, hEC0]; simp
    · have hEC_pos : 0 < EC := lt_of_le_of_ne hEC_nn (Ne.symm hEC0)
      let t : ℝ := Real.sqrt (EC / (C * EB))
      have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hEC_pos hCB_pos)
      have h1 := hlin t ht
      have hval : (t / 2) * (C * EB) + (1 / (2 * t)) * EC = Real.sqrt (C * EB * EC) := by
        have ht2 : t ^ 2 = EC / (C * EB) := Real.sq_sqrt (div_nonneg hEC_nn hCB_pos.le)
        have hsqrt : t * (C * EB) = Real.sqrt (C * EB * EC) := by
          rw [← Real.sqrt_sq (mul_nonneg ht.le hCB_pos.le), mul_pow, ht2]
          congr 1
          rw [sq, ← mul_assoc, div_mul_cancel₀ _ hCB_pos.ne']; ring
        have hinv : EC / t = Real.sqrt (C * EB * EC) := by
          rw [div_eq_iff ht.ne', ← hsqrt]
          calc EC = (EC / (C * EB)) * (C * EB) := (div_mul_cancel₀ EC hCB_pos.ne').symm
            _ = t ^ 2 * (C * EB) := by rw [ht2]
            _ = t * (C * EB) * t := by ring
        calc (t / 2) * (C * EB) + (1 / (2 * t)) * EC
            = (t * (C * EB)) / 2 + (EC / t) / 2 := by ring
          _ = Real.sqrt (C * EB * EC) / 2 + Real.sqrt (C * EB * EC) / 2 := by rw [hsqrt, hinv]
          _ = Real.sqrt (C * EB * EC) := by ring
      rw [hval] at h1
      have hsq : EA ^ 2 ≤ (Real.sqrt (C * EB * EC)) ^ 2 := by
        refine sq_le_sq.mpr ?_
        rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
      rwa [Real.sq_sqrt (mul_nonneg hCB_pos.le hEC_nn)] at hsq

/-! ### 1F. Joint Continuity of `prefixState`, `pgmRisk`, and `replayRisk` on `StopPrefix` -/

lemma continuous_unitaryEvol_entrywise {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) : Continuous (fun t : ℝ => unitaryEvol H t) :=
  WUP.WeakMeasurement.continuous_unitaryEvol H

lemma continuousOn_matrix_mul' {α d : Type*} [TopologicalSpace α] [Fintype d]
    {S : Set α} {A B : α → Matrix d d ℂ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) :
    ContinuousOn (fun x => A x * B x) S := by
  intro u hu
  refine continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => ?_
  have hfn : (fun v => (A v * B v) i j) = fun v => ∑ k : d, A v i k * B v k j := by
    funext v; exact Matrix.mul_apply
  rw [hfn]
  exact tendsto_finsetSum Finset.univ fun k _ =>
    (((continuous_apply k).comp (continuous_apply i : Continuous fun X : Matrix d d ℂ => X i)).continuousAt.comp_continuousWithinAt (hA u hu)).mul
      (((continuous_apply j).comp (continuous_apply k : Continuous fun X : Matrix d d ℂ => X k)).continuousAt.comp_continuousWithinAt (hB u hu))

lemma continuousOn_matrix_trace' {α d : Type*} [TopologicalSpace α] [Fintype d]
    {S : Set α} {A : α → Matrix d d ℂ} (hA : ContinuousOn A S) :
    ContinuousOn (fun x => (A x).trace) S := by
  have hfn : (fun x => (A x).trace) = fun x => ∑ i : d, A x i i := funext fun _ => rfl
  rw [hfn]
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    ((continuous_apply i).comp (continuous_apply i : Continuous fun X : Matrix d d ℂ => X i)).comp_continuousOn hA

private def signToQubit' {k : ℕ} (s : SignVec k) : QubitVec k := fun a => if s a then 0 else 1
private def qubitToSign' {k : ℕ} (q : QubitVec k) : SignVec k := fun a => q a == 0

private lemma qubitToSign'_signToQubit' {k : ℕ} (s : SignVec k) :
    qubitToSign' (signToQubit' s) = s := by
  funext a; unfold qubitToSign' signToQubit'; cases s a <;> decide

private noncomputable def recBasis1' (h : ℝ) : Matrix Qubit Qubit ℂ :=
  !![(recC h : ℂ), (recC h : ℂ); (recD h : ℂ), -(recD h : ℂ)]

private noncomputable def recBasis1Inv' (h : ℝ) : Matrix Qubit Qubit ℂ :=
  (((2 * recC h * recD h : ℝ) : ℂ)⁻¹) • !![(recD h : ℂ), (recC h : ℂ); (recD h : ℂ), -(recC h : ℂ)]

private noncomputable def recBasisN' (k : ℕ) (h : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.of fun x y => ∏ a : Fin k, recBasis1' h (x a) (y a)

private noncomputable def recBasisNInv' (k : ℕ) (h : ℝ) : Matrix (QubitVec k) (QubitVec k) ℂ :=
  Matrix.of fun x y => ∏ a : Fin k, recBasis1Inv' h (x a) (y a)

private lemma recBasis1'_mul_inv {h : ℝ} (hh : 0 < h) : recBasis1' h * recBasis1Inv' h = 1 := by
  have hc : (recC h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h).ne'
  have hd : (recD h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [recBasis1', recBasis1Inv', Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc, hd] <;> ring

private lemma recBasis1Inv'_mul {h : ℝ} (hh : 0 < h) : recBasis1Inv' h * recBasis1' h = 1 := by
  have hc : (recC h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recC_pos h).ne'
  have hd : (recD h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (recD_pos hh).ne'
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [recBasis1', recBasis1Inv', Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc, hd] <;> ring

private lemma recBasisN'_mul_inv (k : ℕ) {h : ℝ} (hh : 0 < h) :
    recBasisN' k h * recBasisNInv' k h = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisN' k h x z * recBasisNInv' k h z y =
        ∏ a : Fin k, recBasis1' h (x a) (z a) * recBasis1Inv' h (z a) (y a) := fun z => by
    simp only [recBasisN', recBasisNInv', Matrix.of_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (a : Fin k) (q : Qubit) => recBasis1' h (x a) q * recBasis1Inv' h q (y a)).symm]
  have h1 : ∀ a : Fin k,
      ∑ q : Qubit, recBasis1' h (x a) q * recBasis1Inv' h q (y a) = if x a = y a then 1 else 0 := fun a => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (recBasis1'_mul_inv hh) (x a) (y a)
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have ⟨a, ha⟩ : ∃ a, x a ≠ y a := by by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma recBasisNInv'_mul (k : ℕ) {h : ℝ} (hh : 0 < h) :
    recBasisNInv' k h * recBasisN' k h = 1 := by
  ext x y; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisNInv' k h x z * recBasisN' k h z y =
        ∏ a : Fin k, recBasis1Inv' h (x a) (z a) * recBasis1' h (z a) (y a) := fun z => by
    simp only [recBasisN', recBasisNInv', Matrix.of_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun (a : Fin k) (q : Qubit) => recBasis1Inv' h (x a) q * recBasis1' h q (y a)).symm]
  have h1 : ∀ a : Fin k,
      ∑ q : Qubit, recBasis1Inv' h (x a) q * recBasis1' h q (y a) = if x a = y a then 1 else 0 := fun a => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (recBasis1Inv'_mul hh) (x a) (y a)
  simp_rw [h1]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have ⟨a, ha⟩ : ∃ a, x a ≠ y a := by by_contra hall; push Not at hall; exact hxy (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

private lemma recBasisNInv'_mul_recState_row {k : ℕ} {h : ℝ} (hh : 0 < h) (s : SignVec k)
    (q y : QubitVec k) :
    (recBasisNInv' k h * (recState k h s).m) q y =
      if q = signToQubit' s then star ((recKetN k h s).vec y) else 0 := by
  have hcol : ∀ x : QubitVec k, (recKetN k h s).vec x = recBasisN' k h x (signToQubit' s) := fun x => by
    change ∏ a : Fin k, (recKet1 h (s a)).vec (x a) = ∏ a : Fin k, recBasis1' h (x a) (signToQubit' s a)
    refine Finset.prod_congr rfl fun a _ => ?_
    generalize hxa : x a = xa
    cases hsa : s a <;> fin_cases xa <;> simp [recKet1, recBasis1', signToQubit', signVal, hsa]
  rw [Matrix.mul_apply]
  have hterm : ∀ z : QubitVec k,
      recBasisNInv' k h q z * (recState k h s).m z y =
        (recBasisNInv' k h q z * recBasisN' k h z (signToQubit' s)) * star ((recKetN k h s).vec y) := fun z => by
    change recBasisNInv' k h q z * ((recKetN k h s).vec z * star ((recKetN k h s).vec y)) = _
    rw [hcol z]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Matrix.mul_apply, recBasisNInv'_mul k hh, Matrix.one_apply]
  split_ifs <;> simp

/-- Relative product unitary connecting `prefixState specs r tp s` to `prefixState specs r tp₀ s`. -/
private def prefixRelUnitary {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r, StopPrefix specs r → StopPrefix specs r → SignVec k → Matrix (ReplayReg d r) (ReplayReg d r) ℂ
  | 0 => fun _ _ _ => 1
  | r + 1 => fun tp tp₀ s =>
      prefixRelUnitary specs r tp.1 tp₀.1 s ⊗ₖ (specs r).relUnitary tp.2 tp₀.2 s

/-- Open neighborhood of `tp₀` in `StopPrefix specs r` pinning all `.holevo` stops. -/
private def prefixNbhd {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r, StopPrefix specs r → Set (StopPrefix specs r)
  | 0 => fun _ => Set.univ
  | r + 1 => fun tp₀ => prefixNbhd specs r tp₀.1 ×ˢ (specs r).stepNbhd tp₀.2

private lemma stepNbhd_isOpen {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (t₀ : spec.StopType) : IsOpen (spec.stepNbhd t₀) := by
  cases spec with
  | field _ _ _ _ _ _ => exact isOpen_univ
  | holevo Stop _ _ _ =>
    let : TopologicalSpace Stop := ⊥
    let : DiscreteTopology Stop := ⟨rfl⟩
    exact isOpen_discrete _

private lemma self_mem_stepNbhd {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (t₀ : spec.StopType) : t₀ ∈ spec.stepNbhd t₀ := by
  cases spec with
  | field _ _ _ _ _ _ => trivial
  | holevo _ _ _ _ => rfl

private lemma stepRelUnitary_props {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (spec : ReplayStepSpec k m d) (t₀ : spec.StopType) (s : SignVec k) :
    spec.relUnitary t₀ t₀ s = 1 ∧
    Continuous (fun t : spec.StopType => spec.relUnitary t t₀ s) ∧
    (∀ t, spec.relUnitary t t₀ s * (spec.relUnitary t t₀ s)ᴴ = 1) ∧
    (∀ t ∈ spec.stepNbhd t₀,
      (spec.stateAt t s).m =
        spec.relUnitary t t₀ s * (spec.stateAt t₀ s).m * (spec.relUnitary t t₀ s)ᴴ) := by
  cases spec with
  | field σ₀ H₀ lam x T_op α =>
    let H := ReplayStepSpec.fieldH σ₀ H₀ lam x T_op α s
    refine ⟨?_, ?_, ?_, ?_⟩
    · change unitaryEvol H (t₀ - t₀) = 1
      rw [sub_self, unitaryEvol_zero]
    · exact (continuous_unitaryEvol_entrywise H).comp (continuous_id.sub continuous_const)
    · intro t
      exact (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H (t - t₀))
    · intro t _
      change (evolveState H t σ₀).m =
        unitaryEvol H (t - t₀) * (evolveState H t₀ σ₀).m * (unitaryEvol H (t - t₀))ᴴ
      rw [evolveState_mat, evolveState_mat]
      have hadd : unitaryEvol H (t - t₀) * unitaryEvol H t₀ = unitaryEvol H t := by
        rw [← unitaryEvol_add]; congr 1; ring
      have haddH : (unitaryEvol H t₀)ᴴ * (unitaryEvol H (t - t₀))ᴴ = (unitaryEvol H t)ᴴ := by
        rw [← Matrix.conjTranspose_mul, hadd]
      calc unitaryEvol H t * σ₀.m * (unitaryEvol H t)ᴴ
          = (unitaryEvol H (t - t₀) * unitaryEvol H t₀) * σ₀.m *
              ((unitaryEvol H t₀)ᴴ * (unitaryEvol H (t - t₀))ᴴ) := by rw [hadd, haddH]
        _ = unitaryEvol H (t - t₀) * (unitaryEvol H t₀ * σ₀.m * (unitaryEvol H t₀)ᴴ) *
              (unitaryEvol H (t - t₀))ᴴ := by simp only [Matrix.mul_assoc]
  | holevo Stop _ _ τ =>
    refine ⟨rfl, ?_, fun _ => by simp [ReplayStepSpec.relUnitary], ?_⟩
    · let : TopologicalSpace Stop := ⊥
      let : DiscreteTopology Stop := ⟨rfl⟩
      exact continuous_of_discreteTopology
    · intro t ht
      have heq : t = t₀ := ht
      subst heq
      simp [ReplayStepSpec.relUnitary]

private lemma prefixNbhd_isOpen {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r (tp₀ : StopPrefix specs r), IsOpen (prefixNbhd specs r tp₀)
  | 0, _ => isOpen_univ
  | r + 1, tp₀ => (prefixNbhd_isOpen specs r tp₀.1).prod (stepNbhd_isOpen (specs r) tp₀.2)

private lemma self_mem_prefixNbhd {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r (tp₀ : StopPrefix specs r), tp₀ ∈ prefixNbhd specs r tp₀
  | 0, _ => trivial
  | r + 1, tp₀ => ⟨self_mem_prefixNbhd specs r tp₀.1, self_mem_stepNbhd (specs r) tp₀.2⟩

private lemma prefixRelUnitary_props {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r (tp₀ : StopPrefix specs r) (s : SignVec k),
      prefixRelUnitary specs r tp₀ tp₀ s = 1 ∧
      Continuous (fun tp : StopPrefix specs r => prefixRelUnitary specs r tp tp₀ s) ∧
      (∀ tp, prefixRelUnitary specs r tp tp₀ s * (prefixRelUnitary specs r tp tp₀ s)ᴴ = 1) ∧
      (∀ tp ∈ prefixNbhd specs r tp₀,
        (prefixState specs r tp s).m =
          prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m *
            (prefixRelUnitary specs r tp tp₀ s)ᴴ)
  | 0, _, _ => ⟨rfl, continuous_const, fun _ => by simp [prefixRelUnitary],
      fun _ _ => by simp [prefixRelUnitary, prefixState]⟩
  | r + 1, ⟨tp₀1, t₀⟩, s => by
    obtain ⟨h1, hcont1, hunit1, hconj1⟩ := prefixRelUnitary_props specs r tp₀1 s
    obtain ⟨h2, hcont2, hunit2, hconj2⟩ := stepRelUnitary_props (specs r) t₀ s
    refine ⟨?_, ?_, ?_, ?_⟩
    · change prefixRelUnitary specs r tp₀1 tp₀1 s ⊗ₖ (specs r).relUnitary t₀ t₀ s = 1
      rw [h1, h2, Matrix.one_kronecker_one]
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      change Continuous (fun tp : StopPrefix specs r × (specs r).StopType =>
        prefixRelUnitary specs r tp.1 tp₀1 s i.1 j.1 * (specs r).relUnitary tp.2 t₀ s i.2 j.2)
      exact (((continuous_apply j.1).comp ((continuous_apply i.1).comp hcont1)).comp continuous_fst).mul
        (((continuous_apply j.2).comp ((continuous_apply i.2).comp hcont2)).comp continuous_snd)
    · rintro ⟨tp1, t⟩
      change (prefixRelUnitary specs r tp1 tp₀1 s ⊗ₖ (specs r).relUnitary t t₀ s) *
          (prefixRelUnitary specs r tp1 tp₀1 s ⊗ₖ (specs r).relUnitary t t₀ s)ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hunit1, hunit2,
        Matrix.one_kronecker_one]
    · rintro ⟨tp1, t⟩ ⟨htp1, ht⟩
      change (prefixState specs r tp1 s).m ⊗ₖ ((specs r).stateAt t s).m =
        (prefixRelUnitary specs r tp1 tp₀1 s ⊗ₖ (specs r).relUnitary t t₀ s) *
          ((prefixState specs r tp₀1 s).m ⊗ₖ ((specs r).stateAt t₀ s).m) *
          (prefixRelUnitary specs r tp1 tp₀1 s ⊗ₖ (specs r).relUnitary t t₀ s)ᴴ
      rw [hconj1 tp1 htp1, hconj2 t ht, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

lemma continuous_prefixState_mat {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ r (s : SignVec k), Continuous (fun tp : StopPrefix specs r => (prefixState specs r tp s).m) := by
  intro r s
  rw [continuous_iff_continuousAt]
  intro tp₀
  obtain ⟨_, hcontU, _, hconj⟩ := prefixRelUnitary_props specs r tp₀ s
  have hcontUH : Continuous (fun tp => (prefixRelUnitary specs r tp tp₀ s)ᴴ) :=
    continuous_pi fun a => continuous_pi fun b =>
      Complex.continuous_conj.comp ((continuous_apply a).comp ((continuous_apply b).comp hcontU))
  have hcont_rhs : Continuous (fun tp =>
      prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m *
        (prefixRelUnitary specs r tp tp₀ s)ᴴ) :=
    continuousOn_univ.mp (continuousOn_matrix_mul'
      (continuousOn_matrix_mul' hcontU.continuousOn continuousOn_const) hcontUH.continuousOn)
  have hev : (fun tp => (prefixState specs r tp s).m) =ᶠ[nhds tp₀]
      fun tp => prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m *
        (prefixRelUnitary specs r tp tp₀ s)ᴴ := by
    filter_upwards [(prefixNbhd_isOpen specs r tp₀).mem_nhds (self_mem_prefixNbhd specs r tp₀)] with tp htp
    exact hconj tp htp
  exact (hcont_rhs.continuousAt).congr hev.symm

/-- Joint continuity of `(h, tp) ↦ pgmRisk p (recState k h ⊗ prefixState specs r tp) x`
    on `(0, ∞) × StopPrefix specs r` via `recBasisN'` block-diagonal congruence. -/
lemma continuousOn_pgmRisk_rec_prefixState {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, ReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    ContinuousOn (fun htp : ℝ × StopPrefix specs r =>
      pgmRisk p (fun s => recState k htp.1 s ⊗ᴹ prefixState specs r htp.2 s) x)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let S : ℝ × StopPrefix specs r → SignVec k → MState (QubitVec k × ReplayReg d r) :=
    fun htp s => recState k htp.1 s ⊗ᴹ prefixState specs r htp.2 s
  have hcont_S : ∀ s : SignVec k, Continuous (fun htp : ℝ × StopPrefix specs r => (S htp s).m) := fun s =>
    continuous_pi fun a => continuous_pi fun b => by
      change Continuous (fun htp : ℝ × StopPrefix specs r =>
        (recState k htp.1 s).m a.1 b.1 * (prefixState specs r htp.2 s).m a.2 b.2)
      exact (((continuous_apply b.1).comp ((continuous_apply a.1).comp
          (continuous_recState_mat k s))).comp continuous_fst).mul
        (((continuous_apply b.2).comp ((continuous_apply a.2).comp
          (continuous_prefixState_mat specs r s))).comp continuous_snd)
  have hcont_M : Continuous (fun htp => (weightedMoment p (S htp) x).mat) := by
    have heq : (fun htp => (weightedMoment p (S htp) x).mat) =
        fun htp => ∑ s : SignVec k, (((p s : ℝ) * x s : ℝ) : ℂ) • (S htp s).m :=
      funext fun htp => weightedMoment_mat p (S htp) x
    rw [heq]
    refine continuous_finsetSum Finset.univ fun s _ =>
      continuous_pi fun a => continuous_pi fun b =>
        continuous_const.mul ((continuous_apply b).comp ((continuous_apply a).comp (hcont_S s)))
  -- Prove `ContinuousOn` of `invSqrtMat (mixState p (S htp))` locally around each `(h₀, tp₀)`!
  have hcont_inv : ContinuousOn (fun htp => invSqrtMat (mixState p (S htp)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨⟨h₀, tp₀⟩, ⟨hh₀, _⟩⟩
    let Uopen : Set (ℝ × StopPrefix specs r) := Set.Ioi (0 : ℝ) ×ˢ prefixNbhd specs r tp₀
    have hUopen : IsOpen Uopen := isOpen_Ioi.prod (prefixNbhd_isOpen specs r tp₀)
    have hmemU : (h₀, tp₀) ∈ Uopen := ⟨hh₀, self_mem_prefixNbhd specs r tp₀⟩
    let B1 : Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      recBasisN' k 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)
    let B1inv : Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      recBasisNInv' k 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)
    let Ublk : StopPrefix specs r →
        Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      fun tp => Matrix.of fun i j =>
        if i.1 = j.1 then prefixRelUnitary specs r tp tp₀ (qubitToSign' i.1) i.2 j.2 else 0
    let Gh : ℝ → Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      fun h => recDiagN k h 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)
    let Ghtp : ℝ × StopPrefix specs r →
        Matrix (QubitVec k × ReplayReg d r) (QubitVec k × ReplayReg d r) ℂ :=
      fun htp => Gh htp.1 * (B1 * Ublk htp.2 * B1inv)
    have hB1_mul : B1 * B1inv = 1 := by
      dsimp only [B1, B1inv]
      rw [← Matrix.mul_kronecker_mul, recBasisN'_mul_inv k zero_lt_one, Matrix.mul_one,
        Matrix.one_kronecker_one]
    have hU_cont : Continuous Ublk := continuous_pi fun i => continuous_pi fun j => by
      by_cases h1 : i.1 = j.1
      · simp only [Ublk, Matrix.of_apply, h1, ↓reduceIte]
        exact (continuous_apply j.2).comp ((continuous_apply i.2).comp
          (prefixRelUnitary_props specs r tp₀ (qubitToSign' j.1)).2.1)
      · simp only [Ublk, Matrix.of_apply, h1, ↓reduceIte]; exact continuous_const
    have hGh_cont : Continuous Gh := continuous_pi fun i => continuous_pi fun j => by
      change Continuous (fun h : ℝ =>
        recDiagN k h 1 i.1 j.1 * (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ) i.2 j.2)
      exact ((continuous_apply j.1).comp ((continuous_apply i.1).comp
        (continuous_recDiagN k 1))).mul continuous_const
    have hcontOnU : ContinuousOn (fun htp => invSqrtMat (mixState p (S htp))) Uopen := by
      refine continuousOn_invSqrtMat_of_congruence (fun htp => mixState p (S htp))
        Ghtp Uopen (1, tp₀) ?_ ?_ ?_ ?_
      · have hU0 : Ublk tp₀ = 1 := by
          ext i j
          simp only [Ublk, Matrix.of_apply, (prefixRelUnitary_props specs r tp₀ _).1, Matrix.one_apply]
          by_cases h1 : i.1 = j.1
          · by_cases h2 : i.2 = j.2
            · have hp : i = j := Prod.ext h1 h2; simp [hp]
            · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc); simp [h1, h2, hp]
          · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc); simp [h1, hp]
        dsimp only [Ghtp, Gh]
        rw [recDiagN_self k zero_lt_one, Matrix.one_kronecker_one, hU0, Matrix.mul_one,
          hB1_mul, Matrix.mul_one]
      · exact continuousOn_matrix_mul' (hGh_cont.comp continuous_fst).continuousOn
          (continuousOn_matrix_mul' (continuousOn_matrix_mul' continuousOn_const
            (hU_cont.comp continuous_snd).continuousOn) continuousOn_const)
      · rintro ⟨h, tp⟩ ⟨hh, _⟩
        have hGh_inv : Gh h * (recDiagN k 1 h ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)) = 1 := by
          dsimp only [Gh]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
          have h1 : recDiagN k h 1 * recDiagN k 1 h = 1 := by
            unfold recDiagN; rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Finset.prod_mul_distrib]
              refine Finset.prod_eq_one fun i _ => ?_
              unfold recDiag1; simp only [Matrix.diagonal_apply_eq]
              split_ifs
              · rw [← Complex.ofReal_mul]; field_simp [(recC_pos h).ne', (recC_pos 1).ne']; exact Complex.ofReal_one
              · rw [← Complex.ofReal_mul]; field_simp [(recD_pos hh).ne', (recD_pos zero_lt_one).ne']; exact Complex.ofReal_one
            · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
          rw [h1, Matrix.one_kronecker_one]
        have hU_inv : Ublk tp * (Ublk tp)ᴴ = 1 := by
          ext i j; rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
          by_cases h1 : i.1 = j.1
          · rw [Finset.sum_eq_single i.1]
            · simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, h1]
              have hunit := congrFun₂ ((prefixRelUnitary_props specs r tp₀ (qubitToSign' j.1)).2.2.1 tp) i.2 j.2
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hunit
              rw [hunit]
              by_cases h2 : i.2 = j.2
              · have hp : i = j := Prod.ext h1 h2; simp [hp]
              · have hp : i ≠ j := fun hc => h2 (congrArg Prod.snd hc); simp [hp, h2]
            · intro q _ hq; refine Finset.sum_eq_zero fun _ _ => ?_
              simp [Ublk, hq.symm]
            · simp
          · have hp : i ≠ j := fun hc => h1 (congrArg Prod.fst hc)
            simp only [hp, ↓reduceIte]
            refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun _ _ => ?_
            by_cases hqi : i.1 = q
            · have hqj : j.1 ≠ q := fun hc => h1 (hqi.trans hc.symm)
              simp [Ublk, Matrix.conjTranspose_apply, hqi, hqj]
            · simp [Ublk, hqi]
        have hdetGh : (Gh h).det ≠ 0 := fun h0 => by
          have hd := congrArg Matrix.det hGh_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
          exact zero_ne_one hd
        have hdetB : B1.det * B1inv.det = 1 := by rw [← Matrix.det_mul, hB1_mul, Matrix.det_one]
        have hdetU : (Ublk tp).det ≠ 0 := fun h0 => by
          have hd := congrArg Matrix.det hU_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
          exact zero_ne_one hd
        dsimp only [Ghtp]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
        intro h0
        have : (Gh h).det * (B1.det * B1inv.det) * (Ublk tp).det = 0 := by linear_combination h0
        rw [hdetB, mul_one] at this
        exact mul_ne_zero hdetGh hdetU this
      · rintro ⟨h, tp⟩ ⟨_, htp⟩
        rw [mixState_mat, mixState_mat, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        -- Key block-diagonal action on `S (1, tp₀) s`
        have hblk : (B1 * Ublk tp * B1inv) * (S (1, tp₀) s).m =
            ((recState k 1 s).m ⊗ₖ (prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m)) := by
          have h1 : B1inv * (S (1, tp₀) s).m =
              (recBasisNInv' k 1 * (recState k 1 s).m) ⊗ₖ (prefixState specs r tp₀ s).m := by
            dsimp only [B1inv, S]
            change (recBasisNInv' k 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)) *
              ((recState k 1 s).m ⊗ₖ (prefixState specs r tp₀ s).m) = _
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
          have h2 : Ublk tp * (B1inv * (S (1, tp₀) s).m) =
              (recBasisNInv' k 1 * (recState k 1 s).m) ⊗ₖ
                (prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m) := by
            rw [h1]
            ext ⟨q, x⟩ ⟨y, z⟩
            rw [Matrix.mul_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single q]
            · simp only [Ublk, Matrix.of_apply, ↓reduceIte, Matrix.kroneckerMap_apply]
              rw [recBasisNInv'_mul_recState_row zero_lt_one s q y]
              by_cases hq : q = signToQubit' s
              · subst hq
                simp only [↓reduceIte, qubitToSign'_signToQubit', Matrix.mul_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => by ring
              · simp [hq]
            · intro q' _ hq'; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Ublk, hq'.symm]
            · simp
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h2]
          dsimp only [B1]
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc,
            recBasisN'_mul_inv k zero_lt_one, Matrix.one_mul]
        have hblkH : (S (1, tp₀) s).m * (B1 * Ublk tp * B1inv)ᴴ =
            ((recState k 1 s).m ⊗ₖ ((prefixState specs r tp₀ s).m * (prefixRelUnitary specs r tp tp₀ s)ᴴ)) := by
          have hSH : (S (1, tp₀) s).mᴴ = (S (1, tp₀) s).m := (S (1, tp₀) s).M.H
          have hrecH : (recState k 1 s).mᴴ = (recState k 1 s).m := (recState k 1 s).M.H
          have hpreH : (prefixState specs r tp₀ s).mᴴ = (prefixState specs r tp₀ s).m :=
            (prefixState specs r tp₀ s).M.H
          have h := congrArg Matrix.conjTranspose hblk
          rw [Matrix.conjTranspose_mul (B1 * Ublk tp * B1inv), hSH, Matrix.conjTranspose_kronecker,
            hrecH, Matrix.conjTranspose_mul (prefixRelUnitary specs r tp tp₀ s), hpreH] at h
          exact h
        have hblk2 : (B1 * Ublk tp * B1inv) * (S (1, tp₀) s).m * (B1 * Ublk tp * B1inv)ᴴ =
            (recState k 1 s).m ⊗ₖ (prefixState specs r tp s).m := by
          have hstep1 : (B1 * Ublk tp * B1inv) * (S (1, tp₀) s).m * (B1 * Ublk tp * B1inv)ᴴ =
              ((recState k 1 s).m ⊗ₖ (prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m)) *
                (B1 * Ublk tp * B1inv)ᴴ := by rw [hblk]
          have h3 : ((recState k 1 s).m ⊗ₖ (prefixRelUnitary specs r tp tp₀ s * (prefixState specs r tp₀ s).m)) *
              (B1 * Ublk tp * B1inv)ᴴ =
              (((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ prefixRelUnitary specs r tp tp₀ s) * (S (1, tp₀) s).m) *
                (B1 * Ublk tp * B1inv)ᴴ := by
            congr 1; dsimp only [S]
            change (recState k 1 s).m ⊗ₖ _ =
              ((1 : Matrix (QubitVec k) (QubitVec k) ℂ) ⊗ₖ _) * ((recState k 1 s).m ⊗ₖ _)
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]; rfl
          rw [hstep1, h3, Matrix.mul_assoc, hblkH, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            ← Matrix.mul_assoc, ← (prefixRelUnitary_props specs r tp₀ s).2.2.2 tp htp]
        symm
        calc Ghtp (h, tp) * (S (1, tp₀) s).m * (Ghtp (h, tp))ᴴ
            = Gh h * ((B1 * Ublk tp * B1inv) * (S (1, tp₀) s).m * (B1 * Ublk tp * B1inv)ᴴ) * (Gh h)ᴴ := by
              dsimp only [Ghtp]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = Gh h * ((recState k 1 s).m ⊗ₖ (prefixState specs r tp s).m) * (Gh h)ᴴ := by rw [hblk2]
          _ = (S (h, tp) s).m := by
              dsimp only [Gh, S]
              change (recDiagN k h 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ)) *
                  ((recState k 1 s).m ⊗ₖ (prefixState specs r tp s).m) *
                  (recDiagN k h 1 ⊗ₖ (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ))ᴴ =
                (recState k h s).m ⊗ₖ (prefixState specs r tp s).m
              rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
                ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
                ← recDiagN_congruence k zero_lt_one h s]
    have hcontAt : ContinuousAt (fun htp => invSqrtMat (mixState p (S htp))) (h₀, tp₀) :=
      hcontOnU.continuousAt (hUopen.mem_nhds hmemU)
    exact ContinuousAt.comp (f := Subtype.val)
      (x := (⟨(h₀, tp₀), ⟨hh₀, trivial⟩⟩ : Set.Ioi (0 : ℝ) ×ˢ Set.univ))
      hcontAt continuous_subtype_val.continuousAt
  have heq : (fun htp : ℝ × StopPrefix specs r => pgmRisk p (S htp) x) =
      fun htp => probExpect p (fun s => (x s) ^ 2) -
        ((weightedMoment p (S htp) x).mat *
          (invSqrtMat (mixState p (S htp)) * (weightedMoment p (S htp) x).mat *
            invSqrtMat (mixState p (S htp)))).trace.re :=
    funext fun htp => pgmRisk_eq_sub_trace p (S htp) x
  rw [heq]
  exact continuousOn_const.sub (Complex.continuous_re.comp_continuousOn
    (continuousOn_matrix_trace' (continuousOn_matrix_mul' hcont_M.continuousOn
      (continuousOn_matrix_mul' (continuousOn_matrix_mul' hcont_inv hcont_M.continuousOn)
        hcont_inv))))

/-- Continuity of `tp ↦ replayRisk p (prefixState specs r tp) x` on ALL of `StopPrefix specs r`. -/
lemma continuous_replayRisk_prefixState {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, ReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    Continuous (fun tp : StopPrefix specs r => replayRisk p (prefixState specs r tp) x) := by
  have hjoint := continuousOn_pgmRisk_rec_prefixState p specs r x
  have heq : (fun tp : StopPrefix specs r => replayRisk p (prefixState specs r tp) x) =
      fun tp => ∫ h in Set.Ioc (0 : ℝ) 1,
        3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x :=
    funext fun tp => intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
  rw [heq]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : StopPrefix specs r → ℝ → ℝ := fun tp h =>
    3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x
  have hE_nn : 0 ≤ probExpect p (fun s => (x s) ^ 2) := probExpect_nonneg p fun _ => sq_nonneg _
  refine MeasureTheory.continuous_of_dominated (μ := μ)
    (bound := fun _ : ℝ => 3 * probExpect p (fun s => (x s) ^ 2)) ?_ ?_ ?_ ?_
  · intro tp
    exact ((intervalIntegrable_replayRisk_integrand p (prefixState specs r tp) x).1).aestronglyMeasurable
  · intro tp
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun h hh => ?_)
    have hnn := pgmRisk_nonneg p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x
    have hle := pgmRisk_le_expect_sq p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x
    have hh2 : h ^ 2 ≤ 1 := by nlinarith [hh.1, hh.2]
    change ‖3 * h ^ 2 * pgmRisk p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
    nlinarith [sq_nonneg h]
  · have : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
    exact MeasureTheory.integrable_const _
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun h hh => ?_)
    have hslice : Continuous (fun tp : StopPrefix specs r =>
        pgmRisk p (fun s => recState k h s ⊗ᴹ prefixState specs r tp s) x) := by
      rw [continuous_iff_continuousAt]
      intro tp
      have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (StopPrefix specs r))) :=
        isOpen_Ioi.prod isOpen_univ
      have hcat := hjoint.continuousAt (x := (h, tp)) (hopen.mem_nhds ⟨hh.1, trivial⟩)
      exact hcat.comp (continuous_const.prodMk continuous_id).continuousAt
    exact continuous_const.mul hslice

lemma continuous_replayGain_prefixState {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k)) (specs : ∀ j, ReplayStepSpec k m (d j))
    (r : ℕ) (x : SignVec k → ℝ) :
    Continuous (fun tp : StopPrefix specs (r + 1) =>
      replayGain p (prefixState specs r tp.1) ((specs r).stateAt tp.2) x) := by
  have heq : (fun tp : StopPrefix specs (r + 1) =>
        replayGain p (prefixState specs r tp.1) ((specs r).stateAt tp.2) x) =
      fun tp => replayRisk p (prefixState specs r tp.1) x -
        replayRisk p (prefixState specs (r + 1) tp) x := by
    funext tp; rfl
  rw [heq]
  exact ((continuous_replayRisk_prefixState p specs r x).comp continuous_fst).sub
    (continuous_replayRisk_prefixState p specs (r + 1) x)

lemma continuous_trace_prefixState {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ) (s : SignVec k)
    (Q : Matrix (ReplayReg d r) (ReplayReg d r) ℂ) :
    Continuous (fun tp : StopPrefix specs r => ((prefixState specs r tp s).m * Q).trace.re) :=
  Complex.continuous_re.comp (continuousOn_univ.mp
    (continuousOn_matrix_trace' (continuousOn_matrix_mul'
      (continuous_prefixState_mat specs r s).continuousOn continuousOn_const)))

/-- Embedding a single-factor observable `A` at replay slot `j < r` into `ReplayReg d r`. -/
def liftReplayOp {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (j : ℕ) (A : Matrix (d j) (d j) ℂ) :
    ∀ r, j < r → Matrix (ReplayReg d r) (ReplayReg d r) ℂ
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj =>
      if h : j = r then
        (1 : Matrix (ReplayReg d r) (ReplayReg d r) ℂ) ⊗ₖ (h ▸ A)
      else
        liftReplayOp j A r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ)

lemma liftReplayOp_succ_eq {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (j : ℕ) (A : Matrix (d j) (d j) ℂ) (hj : j < j + 1) :
    (liftReplayOp j A (j + 1) hj : Matrix (ReplayReg d j × d j) (ReplayReg d j × d j) ℂ) =
      (1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ A := dite_eq_left rfl

lemma liftReplayOp_succ_ne {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (j : ℕ) (A : Matrix (d j) (d j) ℂ) {r : ℕ} (hj : j < r + 1) (h : j ≠ r) :
    (liftReplayOp j A (r + 1) hj : Matrix (ReplayReg d r × d r) (ReplayReg d r × d r) ℂ) =
      liftReplayOp j A r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ) := dite_eq_right h

lemma liftReplayOp_herm {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (j : ℕ) (A : Matrix (d j) (d j) ℂ) (hA : Aᴴ = A) :
    ∀ r (hj : j < r), (liftReplayOp j A r hj)ᴴ = liftReplayOp j A r hj
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj => by
    by_cases h : j = r
    · subst h
      have h1 := liftReplayOp_succ_eq j A hj
      have h2 : ((1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ A)ᴴ =
          (1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ A := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hA]
      exact (congrArg Matrix.conjTranspose h1).trans (h2.trans h1.symm)
    · have h1 := liftReplayOp_succ_ne j A hj h
      have h2 : (liftReplayOp j A r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ))ᴴ =
          liftReplayOp j A r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          liftReplayOp_herm j A hA r (by omega)]
      exact (congrArg Matrix.conjTranspose h1).trans (h2.trans h1.symm)

lemma liftReplayOp_mul_self {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (j : ℕ) (A B : Matrix (d j) (d j) ℂ) :
    ∀ r (hj : j < r), liftReplayOp j A r hj * liftReplayOp j B r hj =
      liftReplayOp j (A * B) r hj
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj => by
    by_cases h : j = r
    · subst h
      have hA := liftReplayOp_succ_eq j A hj
      have hB := liftReplayOp_succ_eq j B hj
      have hAB := liftReplayOp_succ_eq j (A * B) hj
      have h2 : ((1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ A) *
          ((1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ B) =
          (1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) ⊗ₖ (A * B) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      exact (congrArg₂ (· * ·) hA hB).trans (h2.trans hAB.symm)
    · have hA := liftReplayOp_succ_ne j A hj h
      have hB := liftReplayOp_succ_ne j B hj h
      have hAB := liftReplayOp_succ_ne j (A * B) hj h
      have h2 : (liftReplayOp j A r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ)) *
          (liftReplayOp j B r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ)) =
          liftReplayOp j (A * B) r (by omega) ⊗ₖ (1 : Matrix (d r) (d r) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, liftReplayOp_mul_self j A B r (by omega)]
      exact (congrArg₂ (· * ·) hA hB).trans (h2.trans hAB.symm)

/-- Default state witness for any `ReplayStepSpec` (used only for out-of-range padding `j ≥ r`). -/
def ReplayStepSpec.defaultState {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d] :
    ReplayStepSpec k m d → MState d
  | .field σ₀ _ _ _ _ _ => σ₀
  | .holevo Stop instFin q τ =>
    letI := instFin
    have hne : Nonempty Stop := by
      by_contra h
      have : IsEmpty Stop := not_nonempty_iff.mp h
      have h1 := q.normalized
      simp at h1
    τ (Classical.choice hne) (fun _ => false)

/-- Predicate identifying Option (ii) (discrete Holevo) replay steps. -/
def ReplayStepSpec.isHolevo {k m : ℕ} {d : Type} [Fintype d] [DecidableEq d] :
    ReplayStepSpec k m d → Prop
  | .field _ _ _ _ _ _ => False
  | .holevo _ _ _ _ => True

/-- Truncate a `StopPrefix specs r` to length `j ≤ r`. -/
def prefixTake {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ {r : ℕ} (j : ℕ), j ≤ r → StopPrefix specs r → StopPrefix specs j
  | 0, j, hj, tp =>
      have h0 : j = 0 := by omega
      h0 ▸ tp
  | r + 1, j, hj, tp =>
      if h : j = r + 1 then h ▸ tp
      else prefixTake specs j (by omega) tp.1

lemma prefixTake_succ_eq {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (r : ℕ) (hj : r + 1 ≤ r + 1)
    (tp : StopPrefix specs (r + 1)) :
    prefixTake specs (r + 1) hj tp = tp := dite_eq_left rfl

lemma prefixTake_succ_ne {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) {r : ℕ} (j : ℕ) (hj : j ≤ r + 1) (h : j ≠ r + 1)
    (tp1 : StopPrefix specs r) (t : (specs r).StopType) :
    prefixTake specs j hj (tp1, t) = prefixTake specs j (by omega) tp1 := dite_eq_right h

lemma prefixTake_self {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ (j : ℕ) (tp : StopPrefix specs j), prefixTake specs j (le_refl j) tp = tp
  | 0, _ => rfl
  | j + 1, tp => prefixTake_succ_eq specs j (le_refl (j + 1)) tp

lemma continuous_prefixTake {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ {r : ℕ} (j : ℕ) (hj : j ≤ r), Continuous (prefixTake specs j hj)
  | 0, j, hj => by
      have h0 : j = 0 := by omega
      subst h0; exact continuous_id
  | r + 1, j, hj => by
      by_cases h : j = r + 1
      · subst h
        have heq : prefixTake specs (r + 1) hj = id :=
          funext fun tp => prefixTake_succ_eq specs r hj tp
        rw [heq]; exact continuous_id
      · have heq : (prefixTake specs j hj : StopPrefix specs r × (specs r).StopType → StopPrefix specs j) =
            fun tp => prefixTake specs j (by omega) tp.1 :=
          funext fun ⟨tp1, t⟩ => prefixTake_succ_ne specs j hj h tp1 t
        change Continuous (prefixTake specs j hj : StopPrefix specs r × (specs r).StopType → StopPrefix specs j)
        rw [heq]; exact (continuous_prefixTake specs j (by omega)).comp continuous_fst

lemma prefixAvg_prefixTake {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ {r : ℕ} (j : ℕ) (hj : j ≤ r) (f : StopPrefix specs j → ℝ),
      prefixAvg specs r (fun tp => f (prefixTake specs j hj tp)) = prefixAvg specs j f
  | 0, j, hj, f => by
      have h0 : j = 0 := by omega
      subst h0; rfl
  | r + 1, j, hj, f => by
      by_cases h : j = r + 1
      · subst h
        have heq : (fun tp => f (prefixTake specs (r + 1) hj tp)) = f :=
          funext fun tp => by rw [prefixTake_succ_eq]
        rw [heq]
      · have heq : (fun tp : StopPrefix specs (r + 1) => f (prefixTake specs j hj tp)) =
            fun tp : StopPrefix specs (r + 1) => f (prefixTake specs j (by omega) tp.1) :=
          funext fun ⟨tp1, t⟩ => by rw [prefixTake_succ_ne specs j hj h tp1 t]
        rw [heq, prefixAvg_ignore_last specs r (fun tp1 => f (prefixTake specs j (by omega) tp1)),
          prefixAvg_prefixTake specs j (by omega) f]

/-- Project the stop parameter at slot `j < r` from `StopPrefix specs r`. -/
def slotStop {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) :
    ∀ r, j < r → StopPrefix specs r → (specs j).StopType
  | 0, hj, _ => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj, tp =>
      if h : j = r then h ▸ tp.2
      else slotStop specs j r (by omega) tp.1

lemma slotStop_succ_eq {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) (hj : j < j + 1)
    (tp1 : StopPrefix specs j) (t : (specs j).StopType) :
    slotStop specs j (j + 1) hj (tp1, t) = t := dite_eq_left rfl

lemma slotStop_succ_ne {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) {r : ℕ} (hj : j < r + 1) (h : j ≠ r)
    (tp1 : StopPrefix specs r) (t : (specs r).StopType) :
    slotStop specs j (r + 1) hj (tp1, t) = slotStop specs j r (by omega) tp1 := dite_eq_right h

/-- Convert a fixed `StopPrefix specs r` into a sequence `∀ j, SignVec k → MState (d j)` matching
    `prefixState` on all prefixes `≤ r`. -/
def slotStateAt {k m : ℕ} {d : ℕ → Type} [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) {r : ℕ} (tp : StopPrefix specs r)
    (j : ℕ) (s : SignVec k) : MState (d j) :=
  if h : j < r then (specs j).stateAt (slotStop specs j r h tp) s
  else (specs j).defaultState

lemma prefixTake_succ {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) :
    ∀ {r : ℕ} (j : ℕ) (hj : j + 1 ≤ r) (tp : StopPrefix specs r),
      prefixTake specs (j + 1) hj tp =
        (prefixTake specs j (by omega) tp, slotStop specs j r hj tp)
  | 0, _, hj, _ => absurd hj (by omega)
  | r + 1, j, hj, ⟨tp1, t⟩ => by
      by_cases h : j = r
      · subst h
        have h1 : prefixTake specs (j + 1) hj (tp1, t) = (tp1, t) :=
          prefixTake_succ_eq specs j hj (tp1, t)
        have h2 : prefixTake specs (r := j + 1) j (Nat.le_succ j) (tp1, t) = tp1 := by
          rw [prefixTake_succ_ne specs j (Nat.le_succ j) (Nat.ne_of_lt (Nat.lt_succ_self j)) tp1 t, prefixTake_self]
        have h3 : slotStop specs j (j + 1) hj (tp1, t) = t := slotStop_succ_eq specs j hj tp1 t
        exact h1.trans (Prod.ext h2.symm h3.symm)
      · rw [prefixTake_succ_ne specs (j + 1) hj (by omega) tp1 t,
          prefixTake_succ_ne specs j (by omega) (by omega) tp1 t,
          slotStop_succ_ne specs j hj h tp1 t]
        exact prefixTake_succ specs j (by omega) tp1

lemma replayPrefix_slotStateAt {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) {r : ℕ} (tp : StopPrefix specs r) :
    ∀ (j : ℕ) (hj : j ≤ r) (s : SignVec k),
      replayPrefix (slotStateAt specs tp) j s = prefixState specs j (prefixTake specs j hj tp) s
  | 0, _, _ => rfl
  | j + 1, hj, s => by
      apply MState.ext_m
      change (replayPrefix (slotStateAt specs tp) j s).m ⊗ₖ (slotStateAt specs tp j s).m =
        (prefixState specs j (prefixTake specs (j + 1) hj tp).1 s).m ⊗ₖ
          ((specs j).stateAt (prefixTake specs (j + 1) hj tp).2 s).m
      rw [replayPrefix_slotStateAt specs tp j (by omega) s, prefixTake_succ specs j hj tp]
      have hj' : j < r := hj
      simp only [slotStateAt, hj', ↓reduceDIte]

lemma replayGamma_slotStateAt {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (p : ProbDistribution (SignVec k))
    (specs : ∀ j, ReplayStepSpec k m (d j)) {r : ℕ} (tp : StopPrefix specs r)
    (j : ℕ) (hj : j < r) (x : SignVec k → ℝ) :
    replayGamma p (slotStateAt specs tp) j x =
      replayGain p (prefixState specs j (prefixTake specs j (by omega) tp))
        ((specs j).stateAt (slotStop specs j r hj tp)) x := by
  unfold replayGamma
  have h1 : replayPrefix (slotStateAt specs tp) j =
      prefixState specs j (prefixTake specs j (by omega) tp) :=
    funext fun s => replayPrefix_slotStateAt specs tp j (by omega) s
  have h2 : slotStateAt specs tp j = (specs j).stateAt (slotStop specs j r hj tp) :=
    funext fun s => by unfold slotStateAt; simp [hj]
  rw [h1, h2]

lemma continuous_slotFun {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) :
    ∀ r (hj : j < r), Continuous (slotStop specs j r hj)
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj => by
      by_cases h : j = r
      · subst h
        have heq : (slotStop specs j (j + 1) hj :
            StopPrefix specs j × (specs j).StopType → (specs j).StopType) = Prod.snd :=
          funext fun ⟨tp1, t⟩ => slotStop_succ_eq specs j hj tp1 t
        change Continuous (slotStop specs j (j + 1) hj :
          StopPrefix specs j × (specs j).StopType → (specs j).StopType)
        rw [heq]; exact continuous_snd
      · have heq : (slotStop specs j (r + 1) hj :
            StopPrefix specs r × (specs r).StopType → (specs j).StopType) =
            fun tp => slotStop specs j r (by omega) tp.1 :=
          funext fun ⟨tp1, t⟩ => slotStop_succ_ne specs j hj h tp1 t
        change Continuous (slotStop specs j (r + 1) hj :
          StopPrefix specs r × (specs r).StopType → (specs j).StopType)
        rw [heq]; exact (continuous_slotFun specs j r (by omega)).comp continuous_fst

private lemma trace_prod_mul_eq {α β : Type} [Fintype α] [Fintype β]
    {X Y : Matrix (α × β) (α × β) ℂ} (A₁ B₁ : Matrix α α ℂ) (A₂ B₂ : Matrix β β ℂ)
    (hX : X = A₁ ⊗ₖ A₂) (hY : Y = B₁ ⊗ₖ B₂) :
    (X * Y).trace = (A₁ * B₁).trace * (A₂ * B₂).trace := by
  rw [hX, hY, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma trace_prod_mul3_eq {α β : Type} [Fintype α] [Fintype β]
    {X Y Z : Matrix (α × β) (α × β) ℂ} (A₁ B₁ C₁ : Matrix α α ℂ) (A₂ B₂ C₂ : Matrix β β ℂ)
    (hX : X = A₁ ⊗ₖ A₂) (hY : Y = B₁ ⊗ₖ B₂) (hZ : Z = C₁ ⊗ₖ C₂) :
    (X * (Y * Z)).trace = (A₁ * (B₁ * C₁)).trace * (A₂ * (B₂ * C₂)).trace := by
  rw [hX, hY, hZ, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

lemma trace_prefixState_liftOp {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) (A : Matrix (d j) (d j) ℂ) :
    ∀ r (hj : j < r) (tp : StopPrefix specs r) (s : SignVec k),
      ((prefixState specs r tp s).m * liftReplayOp j A r hj).trace =
        (((specs j).stateAt (slotStop specs j r hj tp) s).m * A).trace
  | 0, hj, _, _ => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj, ⟨tp1, t⟩, s => by
    by_cases h : j = r
    · subst h
      have hS : ((prefixState specs (j + 1) (tp1, t) s).m :
          Matrix (ReplayReg d j × d j) (ReplayReg d j × d j) ℂ) =
          (prefixState specs j tp1 s).m ⊗ₖ ((specs j).stateAt t s).m := rfl
      have htr := trace_prod_mul_eq _ (1 : Matrix (ReplayReg d j) (ReplayReg d j) ℂ) _ A
        hS (liftReplayOp_succ_eq j A hj)
      rw [Matrix.mul_one, (prefixState specs j tp1 s).tr', one_mul] at htr
      exact htr.trans (by rw [slotStop_succ_eq])
    · have hS : ((prefixState specs (r + 1) (tp1, t) s).m :
          Matrix (ReplayReg d r × d r) (ReplayReg d r × d r) ℂ) =
          (prefixState specs r tp1 s).m ⊗ₖ ((specs r).stateAt t s).m := rfl
      have htr := trace_prod_mul_eq _ (liftReplayOp j A r (by omega)) _ (1 : Matrix (d r) (d r) ℂ)
        hS (liftReplayOp_succ_ne j A hj h)
      rw [Matrix.mul_one, ((specs r).stateAt t s).tr', mul_one] at htr
      exact htr.trans (by rw [slotStop_succ_ne specs j hj h tp1 t,
        trace_prefixState_liftOp specs j A r (by omega) tp1 s])

/-- Trace of `prefixState` against two lifted slot operators at distinct slots `j₁ ≠ j₂` factors! -/
lemma trace_prefixState_liftOp_mul_ne {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j))
    {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) (A₁ : Matrix (d j₁) (d j₁) ℂ) (A₂ : Matrix (d j₂) (d j₂) ℂ) :
    ∀ r (hj₁ : j₁ < r) (hj₂ : j₂ < r) (tp : StopPrefix specs r) (s : SignVec k),
      ((prefixState specs r tp s).m * (liftReplayOp j₁ A₁ r hj₁ * liftReplayOp j₂ A₂ r hj₂)).trace =
        (((specs j₁).stateAt (slotStop specs j₁ r hj₁ tp) s).m * A₁).trace *
        (((specs j₂).stateAt (slotStop specs j₂ r hj₂ tp) s).m * A₂).trace
  | 0, hj₁, _, _, _ => absurd hj₁ (Nat.not_lt_zero j₁)
  | r + 1, hj₁, hj₂, ⟨tp1, t⟩, s => by
    have hS : ((prefixState specs (r + 1) (tp1, t) s).m :
        Matrix (ReplayReg d r × d r) (ReplayReg d r × d r) ℂ) =
        (prefixState specs r tp1 s).m ⊗ₖ ((specs r).stateAt t s).m := rfl
    by_cases h1 : j₁ = r
    · have h2 : j₂ ≠ r := fun hc => hne (h1.trans hc.symm)
      subst h1
      have htr := trace_prod_mul3_eq _ (1 : Matrix (ReplayReg d j₁) (ReplayReg d j₁) ℂ)
        (liftReplayOp j₂ A₂ j₁ (by omega)) _ A₁ (1 : Matrix (d j₁) (d j₁) ℂ)
        hS (liftReplayOp_succ_eq j₁ A₁ hj₁) (liftReplayOp_succ_ne j₂ A₂ hj₂ h2)
      rw [Matrix.one_mul, Matrix.mul_one] at htr
      exact htr.trans (by
        rw [slotStop_succ_eq, slotStop_succ_ne specs j₂ hj₂ h2 tp1 t,
          trace_prefixState_liftOp specs j₂ A₂ j₁ (by omega) tp1 s, mul_comm])
    · by_cases h2 : j₂ = r
      · subst h2
        have htr := trace_prod_mul3_eq _ (liftReplayOp j₁ A₁ j₂ (by omega))
          (1 : Matrix (ReplayReg d j₂) (ReplayReg d j₂) ℂ) _ (1 : Matrix (d j₂) (d j₂) ℂ) A₂
          hS (liftReplayOp_succ_ne j₁ A₁ hj₁ h1) (liftReplayOp_succ_eq j₂ A₂ hj₂)
        rw [Matrix.mul_one, Matrix.one_mul] at htr
        exact htr.trans (by
          rw [slotStop_succ_ne specs j₁ hj₁ h1 tp1 t, slotStop_succ_eq,
            trace_prefixState_liftOp specs j₁ A₁ j₂ (by omega) tp1 s])
      · have htr := trace_prod_mul3_eq _ (liftReplayOp j₁ A₁ r (by omega))
          (liftReplayOp j₂ A₂ r (by omega)) _ (1 : Matrix (d r) (d r) ℂ) (1 : Matrix (d r) (d r) ℂ)
          hS (liftReplayOp_succ_ne j₁ A₁ hj₁ h1) (liftReplayOp_succ_ne j₂ A₂ hj₂ h2)
        rw [Matrix.mul_one, Matrix.mul_one, ((specs r).stateAt t s).tr', mul_one] at htr
        exact htr.trans (by
          rw [slotStop_succ_ne specs j₁ hj₁ h1 tp1 t, slotStop_succ_ne specs j₂ hj₂ h2 tp1 t,
            trace_prefixState_liftOp_mul_ne specs hne A₁ A₂ r (by omega) (by omega) tp1 s])

lemma prefixAvg_slotFun {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) (j : ℕ) (f : (specs j).StopType → ℝ) :
    ∀ r (hj : j < r),
      prefixAvg specs r (fun tp => f (slotStop specs j r hj tp)) = (specs j).stepAvg f
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | r + 1, hj => by
    change prefixAvg specs r (fun tp => (specs r).stepAvg
      (fun t => f (slotStop specs j (r + 1) hj (tp, t)))) = (specs j).stepAvg f
    by_cases h : j = r
    · subst h
      simp_rw [slotStop_succ_eq]
      exact prefixAvg_const specs j ((specs j).stepAvg f)
    · simp_rw [slotStop_succ_ne specs j hj h, stepAvg_const]
      exact prefixAvg_slotFun specs j f r (by omega)

lemma prefixAvg_slotFun_mul_ne {k m : ℕ} {d : ℕ → Type}
    [∀ j, Fintype (d j)] [∀ j, DecidableEq (d j)]
    (specs : ∀ j, ReplayStepSpec k m (d j)) {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (f₁ : (specs j₁).StopType → ℝ) (f₂ : (specs j₂).StopType → ℝ) :
    ∀ r (hj₁ : j₁ < r) (hj₂ : j₂ < r),
      prefixAvg specs r (fun tp => f₁ (slotStop specs j₁ r hj₁ tp) * f₂ (slotStop specs j₂ r hj₂ tp)) =
        (specs j₁).stepAvg f₁ * (specs j₂).stepAvg f₂
  | 0, hj₁, _ => absurd hj₁ (Nat.not_lt_zero j₁)
  | r + 1, hj₁, hj₂ => by
    change prefixAvg specs r (fun tp => (specs r).stepAvg
      (fun t => f₁ (slotStop specs j₁ (r + 1) hj₁ (tp, t)) *
        f₂ (slotStop specs j₂ (r + 1) hj₂ (tp, t)))) =
      (specs j₁).stepAvg f₁ * (specs j₂).stepAvg f₂
    by_cases h1 : j₁ = r
    · have h2 : j₂ ≠ r := fun hc => hne (h1.trans hc.symm)
      subst h1
      simp_rw [slotStop_succ_eq, slotStop_succ_ne specs j₂ hj₂ h2, stepAvg_mul_const]
      rw [prefixAvg_smul, prefixAvg_slotFun specs j₂ f₂ j₁ (by omega)]
    · by_cases h2 : j₂ = r
      · subst h2
        simp_rw [slotStop_succ_ne specs j₁ hj₁ h1, slotStop_succ_eq, stepAvg_smul]
        have hcomm : (fun tp => f₁ (slotStop specs j₁ j₂ (by omega) tp) * (specs j₂).stepAvg f₂) =
            fun tp => (specs j₂).stepAvg f₂ * f₁ (slotStop specs j₁ j₂ (by omega) tp) :=
          funext fun _ => mul_comm _ _
        rw [hcomm, prefixAvg_smul, prefixAvg_slotFun specs j₁ f₁ j₂ (by omega), mul_comm]
      · simp_rw [slotStop_succ_ne specs j₁ hj₁ h1, slotStop_succ_ne specs j₂ hj₂ h2, stepAvg_const]
        exact prefixAvg_slotFun_mul_ne specs hne f₁ f₂ r (by omega) (by omega)

end ScheduleAndHelpers

end WUP.FeedbackInfo
