import WUP.Foundations
import WUP.WeakMeasurement.Core
import QuantumInfo.Entropy.VonNeumann

/-!
# CountSketch Probe Hashing (`WUP.WeakMeasurement.CountSketch`)

Formalizes Appendix F (`sec_pauli_sharp.tex` — *Reading many tests with few probes*)
and the rational denominator bound from Appendix G (`app_pauli_gates.tex` L51–52)
of *What Uncertainty Protects*, using genuine `MState`, `HermitianMat`, `POVM`,
`unitaryEvol`, `lem_conservation`, `lem_occupation`, and `QuantumInfo.Entropy.VonNeumann`:

1. **`psi_recurrence_bounds` (`eq:psi-recurrence`):**
   Collision-correction recurrence `ψ(0) = 1`, `(k + 1 - j) ψ(j) = k + 1 + j ψ(j - 1)`
   for `1 ≤ j < ℓ := 1 + ⌊(k + 1) / 6⌋`, proving `0 ≤ ψ(j) ≤ 3 / 2`, exact rational
   denominator dividing `k!`, and coin-probability denominator dividing `6 * k!`,
   plus the exact collision-cancellation symmetry identity (`|E_corr - 1| ≤ 5 / 2`,
   and `E_corr = 1` when fewer than `ℓ` other flips occur).
2. **`countsketch_intertwining` (`sec:sparse-hash`):**
   CountSketch hash `Z_i ↦ g_i Z_{b(i)}` on `4k` physical bins (`3k` `Y`-bins,
   `k` `X`-counters), deferred virtual-probe isometry `|S⟩ ↦ |S⟩_virtual |⊕_{i ∈ S} e_{b(i)}⟩_bins`,
   evolution intertwining (including arbitrary earlier probes/environment), exact
   unread data-channel invariance, and operator pullbacks for `X_i`, `X_c`, `Z_i Y_{b(i)}`.
3. **`hash_tail_bound` (`eq:hash-tail`):**
   Graded flip-count occupation bound `D_ℓ(1) ≤ (u √(W / L))^ℓ / √(ℓ!) ≤ (192 e ζ)^(ℓ / 2) ≤ u^2 / 4`
   proved via `lem_occupation` from `WUP.WeakMeasurement.Core`.
4. **`hashed_readout_and_field` (`eq:two-circuits`):**
   Multi-slot readout bias `|E[Y^{out}_i] / (2 u) - Tr(σ R_i)| ≤ 2 u^2 √q_i` and
   field conservation `|Tr((σ - ω) F)| ≤ u^2 W` via `lem_conservation`,
   `psi_recurrence_bounds`, and `hash_tail_bound`.
5. **`hashed_slot_prediction_and_subgaussian` (`eq:slot-prediction`):**
   Deferred-measurement Kraus Bloch-sphere conditional prediction bound
   `E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 λ^2 q_{ti}`, `E[E(Y^{out}_i | Y^{out}_{-i})^2] ≤ 16 u^2 q_i`,
   sum `≤ 4 u^2 W` (`eq:noise-condition` with `d' = 0`), and sub-Gaussian variance proxy `4`
   for `Y^{out}_i` (including mixtures with common `L`).
6. **`hashed_dimension_holevo_bound` (`sec:sharp-progress`):**
   When `L > 1` is the least power of four with `W u^2 / L ≤ 32 ζ k` and the data register
   fits in `≤ 8k` qubits, the Holevo information `I(χ : B) = qMutualInfo (cqState p ρ)`
   satisfies `I ≤ 8k ln 2 < (ln 2 / (4 ζ)) W u^2` (`eq:pauli-rank-moment`).
-/

noncomputable section

namespace WUP.WeakMeasurement

open BigOperators Matrix MeasureTheory Set WUP.Foundations
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace

/-! ## Section 1: Collision-Correction Recurrence (`eq:psi-recurrence`) -/

/-- Cutoff `ℓ := 1 + ⌊(k + 1) / 6⌋` in `eq:psi-recurrence`. -/
def psiCutoff (k : ℕ) : ℕ := 1 + (k + 1) / 6

/-- Exact rational recurrence `ψ(j) ∈ ℚ` defined in `eq:psi-recurrence`:
    `ψ(0) = 1`, `(k + 1 - j) ψ(j) = k + 1 + j ψ(j - 1)` for `1 ≤ j < ℓ`,
    and `ψ(j) = 0` for `j ≥ ℓ`. -/
def psiRat (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | j + 1 =>
      if j + 1 < psiCutoff k then
        ((k + 1 : ℚ) + ((j + 1 : ℕ) : ℚ) * psiRat k j) / (((k + 1 - (j + 1) : ℕ) : ℚ))
      else
        0

/-- Real-valued collision-correction weight `ψ(j)` from `eq:psi-recurrence`. -/
def psi (k j : ℕ) : ℝ := (psiRat k j : ℝ)

/-- Exact rational coin probability `(1 + (2/3) ψ(j)) / 2 ∈ [0, 1]` for the independent
    `±1` sign of conditional mean `2 ψ(j) / 3` (`app_pauli_gates.tex` L51–52). -/
def psiCoinProbRat (k j : ℕ) : ℚ := (1 + (2 / 3 : ℚ) * psiRat k j) / 2

/-- Falling factorial `P(k, j) = k * (k - 1) * ... * (k + 1 - j)` used to clear denominators
    in `psiRat k j`. -/
private def fallingFact (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (k + 1 - (j + 1)) * fallingFact k j

private lemma fallingFact_mul_factorial (k : ℕ) :
    ∀ j : ℕ, j ≤ k → fallingFact k j * Nat.factorial (k - j) = Nat.factorial k
  | 0, _ => by simp [fallingFact]
  | j + 1, hj => by
      have hsub : k + 1 - (j + 1) = k - j := by omega
      have hpos : k - j = (k - (j + 1)) + 1 := by omega
      have ih := fallingFact_mul_factorial k j (by omega)
      calc fallingFact k (j + 1) * Nat.factorial (k - (j + 1))
          = (k - j) * fallingFact k j * Nat.factorial (k - (j + 1)) := by
            simp [fallingFact, hsub]
        _ = fallingFact k j * ((k - (j + 1) + 1) * Nat.factorial (k - (j + 1))) := by
            rw [← hpos]; ring
        _ = fallingFact k j * Nat.factorial (k - j) := by
            rw [← Nat.factorial_succ, ← hpos]
        _ = Nat.factorial k := ih

private lemma fallingFact_dvd_factorial (k j : ℕ) (hj : j ≤ k) :
    fallingFact k j ∣ Nat.factorial k :=
  ⟨Nat.factorial (k - j), (fallingFact_mul_factorial k j hj).symm⟩

private lemma lt_psiCutoff_bounds {k j : ℕ} (hj : j < psiCutoff k) :
    6 * j ≤ k + 1 ∧ (1 ≤ j → j ≤ k) := by
  unfold psiCutoff at hj
  have h1 : j ≤ (k + 1) / 6 := by omega
  have h6 : 6 * ((k + 1) / 6) ≤ k + 1 := Nat.mul_div_le (k + 1) 6
  constructor
  · omega
  · intro hj1
    omega

private lemma psiRat_bounds_aux (k : ℕ) :
    ∀ j : ℕ, j < psiCutoff k →
      (1 : ℚ) ≤ psiRat k j ∧ psiRat k j ≤ 3 / 2 ∧
      ∃ n : ℕ, (fallingFact k j : ℚ) * psiRat k j = (n : ℚ)
  | 0, _ => ⟨by simp [psiRat], by norm_num [psiRat], ⟨1, by simp [fallingFact, psiRat]⟩⟩
  | j + 1, hj => by
      have hj_lt : j < psiCutoff k := by omega
      obtain ⟨hlo_prev, hhi_prev, n_prev, hn_prev⟩ := psiRat_bounds_aux k j hj_lt
      have ⟨h6, _⟩ := lt_psiCutoff_bounds hj
      have hden_nat_pos : 0 < k + 1 - (j + 1) := by omega
      have hden_pos : (0 : ℚ) < ((k + 1 - (j + 1) : ℕ) : ℚ) := by exact_mod_cast hden_nat_pos
      have hden_cast : ((k + 1 - (j + 1) : ℕ) : ℚ) = (k + 1 : ℚ) - ((j + 1 : ℕ) : ℚ) := by
        have hle : j + 1 ≤ k + 1 := by omega
        rw [Nat.cast_sub hle]
        push_cast
        ring
      have hdef : psiRat k (j + 1) =
          ((k + 1 : ℚ) + ((j + 1 : ℕ) : ℚ) * psiRat k j) / ((k + 1 - (j + 1) : ℕ) : ℚ) := by
        simp [psiRat, hj]
      refine ⟨?_, ?_, ?_⟩
      · rw [hdef, one_le_div hden_pos, hden_cast]
        have hjpos : (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by positivity
        nlinarith
      · rw [hdef, div_le_iff₀ hden_pos, hden_cast]
        have h6q : (6 : ℚ) * ((j + 1 : ℕ) : ℚ) ≤ (k + 1 : ℚ) := by exact_mod_cast h6
        have hjpos : (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by positivity
        nlinarith
      · refine ⟨fallingFact k j * (k + 1) + (j + 1) * n_prev, ?_⟩
        rw [hdef]
        have hff : (fallingFact k (j + 1) : ℚ) =
            ((k + 1 - (j + 1) : ℕ) : ℚ) * (fallingFact k j : ℚ) := by
          simp [fallingFact]
        rw [hff]
        have hcancel :
            ((k + 1 - (j + 1) : ℕ) : ℚ) * (fallingFact k j : ℚ) *
              (((k + 1 : ℚ) + ((j + 1 : ℕ) : ℚ) * psiRat k j) / ((k + 1 - (j + 1) : ℕ) : ℚ)) =
            (fallingFact k j : ℚ) * ((k + 1 : ℚ) + ((j + 1 : ℕ) : ℚ) * psiRat k j) := by
          field_simp [hden_pos.ne']
        rw [hcancel]
        have hmul : (fallingFact k j : ℚ) * ((k + 1 : ℚ) + ((j + 1 : ℕ) : ℚ) * psiRat k j) =
            (fallingFact k j : ℚ) * (k + 1 : ℚ) +
              ((j + 1 : ℕ) : ℚ) * ((fallingFact k j : ℚ) * psiRat k j) := by ring
        rw [hmul, hn_prev]
        push_cast
        ring

private lemma rat_den_dvd_of_mul_eq_nat {q : ℚ} {D n : ℕ} (hD : 0 < D)
    (h : (D : ℚ) * q = (n : ℚ)) : q.den ∣ D := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h1 : q = (n : ℚ) / (D : ℚ) := eq_div_of_mul_eq hD' (by linarith)
  have hnum : q.num * (D : ℤ) = (n : ℤ) * (q.den : ℤ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (D : ℚ) := by
      rw [Rat.num_div_den, h1]
    have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have hcross : (q.num : ℚ) * (D : ℚ) = (n : ℚ) * (q.den : ℚ) := by
      field_simp [hqden, hD'] at hq
      linarith
    exact_mod_cast hcross
  have habs : q.num.natAbs * D = n * q.den := by
    have := congrArg Int.natAbs hnum
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ q.num.natAbs * D := ⟨n, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd

/-- **Theorem F.1 (`psi_recurrence_bounds`, `eq:psi-recurrence` & `app_pauli_gates.tex` L51–52):**
    For any `k : ℕ`, with cutoff `ℓ := psiCutoff k = 1 + ⌊(k + 1) / 6⌋`:
    1. `ψ(0) = 1`,
    2. `(k + 1 - j) ψ(j) = k + 1 + j ψ(j - 1)` for `1 ≤ j < ℓ`,
    3. `ψ(j) = 0` for `j ≥ ℓ`,
    4. `0 ≤ ψ(j) ≤ 3 / 2` for all `j`,
    5. The exact rational denominator of `psiRat k j` divides `k!`,
    6. The coin probability `(1 + (2/3) ψ(j)) / 2` lies in `[0, 1]` and its rational
       denominator divides `6 * k!`. -/
theorem psi_recurrence_bounds (k : ℕ) :
    psi k 0 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → j < psiCutoff k →
      ((k + 1 - j : ℝ)) * psi k j = (k + 1 : ℝ) + (j : ℝ) * psi k (j - 1)) ∧
    (∀ j : ℕ, psiCutoff k ≤ j → psi k j = 0) ∧
    (∀ j : ℕ, 0 ≤ psi k j ∧ psi k j ≤ 3 / 2) ∧
    (∀ j : ℕ, (psiRat k j).den ∣ Nat.factorial k) ∧
    (∀ j : ℕ, 0 ≤ psiCoinProbRat k j ∧ psiCoinProbRat k j ≤ 1 ∧
      (psiCoinProbRat k j).den ∣ 6 * Nat.factorial k) := by
  have hfact_mul : ∀ j : ℕ, ∃ m : ℕ, (Nat.factorial k : ℚ) * psiRat k j = (m : ℚ) := by
    intro j
    by_cases hj : j < psiCutoff k
    · obtain ⟨_, _, n, hn⟩ := psiRat_bounds_aux k j hj
      have hj_le : j ≤ k := by
        rcases eq_or_ne j 0 with rfl | hne
        · exact Nat.zero_le k
        · exact (lt_psiCutoff_bounds hj).2 (Nat.pos_of_ne_zero hne)
      obtain ⟨c, hc⟩ := fallingFact_dvd_factorial k j hj_le
      refine ⟨c * n, ?_⟩
      have hcq : (Nat.factorial k : ℚ) = (c : ℚ) * (fallingFact k j : ℚ) := by
        have := congrArg (fun x : ℕ => (x : ℚ)) hc
        simpa [mul_comm] using this
      rw [hcq, mul_assoc, hn]
      push_cast; ring
    · refine ⟨0, ?_⟩
      cases j with
      | zero => exact False.elim (hj (by unfold psiCutoff; omega))
      | succ j' => simp [psiRat, hj]
  refine ⟨by simp [psi, psiRat], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj1 hjlt
    cases j with
    | zero => omega
    | succ j' =>
        have hle : j' + 1 ≤ k + 1 := by
          have := (lt_psiCutoff_bounds hjlt).1; omega
        have hden_pos : (0 : ℚ) < ((k + 1 - (j' + 1) : ℕ) : ℚ) := by
          have : 0 < k + 1 - (j' + 1) := by
            have := (lt_psiCutoff_bounds hjlt).1; omega
          exact_mod_cast this
        have hq : ((k + 1 - (j' + 1) : ℕ) : ℚ) * psiRat k (j' + 1) =
            (k + 1 : ℚ) + ((j' + 1 : ℕ) : ℚ) * psiRat k j' := by
          simp only [psiRat, hjlt, ↓reduceIte]
          exact mul_div_cancel₀ _ hden_pos.ne'
        have hreal := congrArg (fun q : ℚ => (q : ℝ)) hq
        simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] at hreal
        have hcast : ((k + 1 - (j' + 1) : ℕ) : ℝ) = (k : ℝ) + 1 - ((j' + 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hle]; push_cast; ring
        rw [hcast] at hreal
        simpa [psi, Nat.succ_sub_one] using hreal
  · intro j hj
    cases j with
    | zero => unfold psiCutoff at hj; omega
    | succ j' =>
        have hnot : ¬ (j' + 1 < psiCutoff k) := by omega
        simp [psi, psiRat, hnot]
  · intro j
    by_cases hj : j < psiCutoff k
    · obtain ⟨hlo, hhi, _⟩ := psiRat_bounds_aux k j hj
      unfold psi
      constructor
      · exact_mod_cast (le_trans zero_le_one hlo)
      · have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
        rw [← h32]
        exact_mod_cast hhi
    · cases j with
      | zero => exact False.elim (hj (by unfold psiCutoff; omega))
      | succ j' =>
          simp only [psi, psiRat, hj, ↓reduceIte, Rat.cast_zero]
          norm_num
  · intro j
    obtain ⟨m, hm⟩ := hfact_mul j
    exact rat_den_dvd_of_mul_eq_nat (Nat.factorial_pos k) hm
  · intro j
    have hbounds : (0 : ℚ) ≤ psiRat k j ∧ psiRat k j ≤ 3 / 2 := by
      by_cases hj : j < psiCutoff k
      · obtain ⟨hlo, hhi, _⟩ := psiRat_bounds_aux k j hj
        exact ⟨le_trans zero_le_one hlo, hhi⟩
      · cases j with
        | zero => exact False.elim (hj (by unfold psiCutoff; omega))
        | succ j' =>
            simp only [psiRat, hj, ↓reduceIte]
            norm_num
    refine ⟨by unfold psiCoinProbRat; linarith, by unfold psiCoinProbRat; linarith, ?_⟩
    obtain ⟨m, hm⟩ := hfact_mul j
    have h6fact : ((6 * Nat.factorial k : ℕ) : ℚ) * psiCoinProbRat k j =
        ((3 * Nat.factorial k + 2 * m : ℕ) : ℚ) := by
      unfold psiCoinProbRat
      have h1 : ((6 * Nat.factorial k : ℕ) : ℚ) * ((1 + (2 / 3 : ℚ) * psiRat k j) / 2) =
          3 * (Nat.factorial k : ℚ) + 2 * ((Nat.factorial k : ℚ) * psiRat k j) := by
        push_cast; ring
      rw [h1, hm]
      push_cast; ring
    have h6pos : 0 < 6 * Nat.factorial k := Nat.mul_pos (by norm_num) (Nat.factorial_pos k)
    exact rat_den_dvd_of_mul_eq_nat h6pos h6fact

/-- Exact collision-correction mean when `j` bins among `{b} ∪ C` (`k + 1` bins total) are odd:
    `E_corr(k, j) = ((k + 1 - j) / (k + 1)) * ψ(j) - (j / (k + 1)) * ψ(j - 1)`. -/
def psiCollisionMean (k j : ℕ) : ℝ :=
  (((k + 1 - j : ℕ) : ℝ) * psi k j - (j : ℝ) * (if j = 0 then 0 else psi k (j - 1))) / (k + 1 : ℝ)

lemma psiCollisionMean_eq_one_of_lt {k j : ℕ} (hj : j < psiCutoff k) :
    psiCollisionMean k j = 1 := by
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  unfold psiCollisionMean
  cases j with
  | zero =>
      simp [(psi_recurrence_bounds k).1, div_self hk1]
  | succ j' =>
      have hle : j' + 1 ≤ k + 1 := by have := (lt_psiCutoff_bounds hj).1; omega
      have hrec := (psi_recurrence_bounds k).2.1 (j' + 1) (Nat.succ_pos j') hj
      simp only [Nat.succ_sub_one] at hrec
      have hsub : ((k + 1 - (j' + 1) : ℕ) : ℝ) = (k : ℝ) + 1 - ((j' + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hsub]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      have hnum : ((k : ℝ) + 1 - ((j' + 1 : ℕ) : ℝ)) * psi k (j' + 1) -
          ((j' + 1 : ℕ) : ℝ) * psi k j' = (k + 1 : ℝ) := by
        linarith
      rw [hnum, div_self hk1]

lemma psiCollisionMean_sub_one_abs_le {k j : ℕ} (hj : j ≤ k + 1) :
    |psiCollisionMean k j - 1| ≤ 5 / 2 := by
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hpsi_j := (psi_recurrence_bounds k).2.2.2.1 j
  have hpsi_prev : 0 ≤ (if j = 0 then (0 : ℝ) else psi k (j - 1)) ∧
      (if j = 0 then (0 : ℝ) else psi k (j - 1)) ≤ 3 / 2 := by
    split_ifs
    · exact ⟨le_rfl, by norm_num⟩
    · exact (psi_recurrence_bounds k).2.2.2.1 (j - 1)
  have hle_r : (j : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hj
  have hsub_r : ((k + 1 - j : ℕ) : ℝ) = (k + 1 : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hj]; push_cast; ring
  have hcm_abs : |psiCollisionMean k j| ≤ 3 / 2 := by
    unfold psiCollisionMean
    rw [abs_div, abs_of_pos hk1_pos, div_le_iff₀ hk1_pos, hsub_r]
    rw [abs_le]
    constructor <;> nlinarith [hpsi_j.1, hpsi_j.2, hpsi_prev.1, hpsi_prev.2]
  calc |psiCollisionMean k j - 1|
      ≤ |psiCollisionMean k j| + |(-1 : ℝ)| := by
        simpa [sub_eq_add_neg] using abs_add_le (psiCollisionMean k j) (-1)
    _ ≤ 3 / 2 + 1 := by norm_num; linarith
    _ = 5 / 2 := by norm_num

/-- Parity in `Qubit = Fin 2` of a finite subset of `Fin M` mapped into a bin `c : Fin (4 * k)`:
    counts how many flipped indices `r` (`S r = 1`) hash to `c` modulo `2`. -/
def binParity {M k : ℕ} (b : Fin M → Fin (4 * k)) (S : QubitVec M) (c : Fin (4 * k)) : Qubit :=
  ∑ r : Fin M, if b r = c then S r else 0

/-- Parity of the *other* flips (`r ≠ i`) hashing to bin `c`. -/
def otherBinParity {M k : ℕ} (i : Fin M) (h : {r : Fin M // r ≠ i} → Fin (4 * k))
    (S : QubitVec M) (c : Fin (4 * k)) : Qubit :=
  ∑ r : {r : Fin M // r ≠ i}, if h r = c then S r.1 else 0

/-- Number of odd counter bins (`3 * k ≤ c < 4 * k`) among the other flips (`r ≠ i`). -/
def otherOddCounterCount {M k : ℕ} (i : Fin M) (h : {r : Fin M // r ≠ i} → Fin (4 * k))
    (S : QubitVec M) : ℕ :=
  (Finset.univ.filter fun c : Fin (4 * k) => 3 * k ≤ c.val ∧ otherBinParity i h S c = 1).card

/-- Signed collision-correction factor for a fixed `Y`-bin `b₀` (`b₀ < 3k`), other-probe hash `h`,
    and flip set `S`: `qubitSign (parity(b₀)) * ψ(J')`. -/
def signedCorrection {M k : ℕ} (i : Fin M) (b₀ : Fin (4 * k))
    (h : {r : Fin M // r ≠ i} → Fin (4 * k)) (S : QubitVec M) : ℝ :=
  qubitSign (otherBinParity i h S b₀) * psi k (otherOddCounterCount i h S)

/-- Hamming weight (number of flipped probes `S r = 1`) of a flip vector `S : QubitVec M`. -/
def hammingWeight {M : ℕ} (S : QubitVec M) : ℕ :=
  (Finset.univ.filter fun r : Fin M => S r = 1).card

/-- Number of other flipped probes (`r ≠ i` with `S r = 1`). -/
def otherFlipCount {M : ℕ} (i : Fin M) (S : QubitVec M) : ℕ :=
  (Finset.univ.filter fun r : {r : Fin M // r ≠ i} => S r.1 = 1).card

lemma otherFlipCount_eq_hammingWeight_of_zero {M : ℕ} (i : Fin M) (S : QubitVec M) (h0 : S i = 0) :
    otherFlipCount i S = hammingWeight S := by
  unfold otherFlipCount hammingWeight
  refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr
  · intro r₁ _ r₂ _ heq
    exact Subtype.ext heq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hne : r ≠ i := by intro h; subst h; simp [h0] at hr
    exact ⟨⟨r, hne⟩, by simp [hr], rfl⟩

/-- **Exact CountSketch collision-cancellation symmetry (`sec_pauli_sharp.tex` L67–75):**
    Averaging `signedCorrection i b₀ h S` uniformly over all hashes `h : {r // r ≠ i} → Fin (4k)`
    (with `b₀ < 3k` a fixed `Y`-bin and `k ≥ 1`) equals `1` whenever `otherFlipCount i S < ℓ`,
    and ALWAYS differs from `1` by at most `5 / 2`. -/
theorem signedCorrection_hash_avg {M k : ℕ} (hk : 1 ≤ k) (i : Fin M)
    (b₀ : Fin (4 * k)) (hb₀ : b₀.val < 3 * k) (S : QubitVec M) :
    let N : ℝ := (Fintype.card ({r : Fin M // r ≠ i} → Fin (4 * k)) : ℝ)
    let avg : ℝ := N⁻¹ * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S
    (otherFlipCount i S < psiCutoff k → avg = 1) ∧ |avg - 1| ≤ 5 / 2 := by
  intro N avg
  have h4k_pos : 0 < 4 * k := by omega
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, h4k_pos⟩⟩
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := {r : Fin M // r ≠ i} → Fin (4 * k))
  let Cset : Finset (Fin (4 * k)) := Finset.univ.filter fun c => 3 * k ≤ c.val
  let Bset : Finset (Fin (4 * k)) := insert b₀ Cset
  have hb₀_not_C : b₀ ∉ Cset := by simp [Cset]; omega
  have hC_card : Cset.card = k := by
    have hbij : Cset.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun c hc => ⟨c.val - 3 * k, by
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega)
      · intro j _
        refine ⟨⟨3 * k + j.val, by omega⟩, by simp [Cset], Fin.ext (by simp)⟩
    simpa using hbij
  have hB_card : Bset.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hb₀_not_C, hC_card]
  let J : ({r : Fin M // r ≠ i} → Fin (4 * k)) → ℕ :=
    fun h => (Bset.filter fun c => otherBinParity i h S c = 1).card
  have hswap_parity : ∀ (c : Fin (4 * k)) (h : {r : Fin M // r ≠ i} → Fin (4 * k))
      (x : Fin (4 * k)),
      otherBinParity i (fun r => Equiv.swap b₀ c (h r)) S x =
        otherBinParity i h S (Equiv.swap b₀ c x) := by
    intro c h x
    unfold otherBinParity
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hEq : h r = Equiv.swap b₀ c x
    · have h1 : Equiv.swap b₀ c (h r) = x := by rw [hEq, Equiv.swap_apply_self]
      simp [hEq]
    · have h1 : Equiv.swap b₀ c (h r) ≠ x := by
        intro heq; apply hEq; rw [← heq, Equiv.swap_apply_self]
      simp [hEq, h1]
  have hswap_Bset : ∀ (c : Fin (4 * k)), c ∈ Bset →
      ∀ x : Fin (4 * k), Equiv.swap b₀ c x ∈ Bset ↔ x ∈ Bset := by
    intro c hc x
    by_cases hxb : x = b₀
    · subst hxb; simp [hc, Bset]
    · by_cases hxc : x = c
      · subst hxc; simp [hc, Bset]
      · rw [Equiv.swap_apply_of_ne_of_ne hxb hxc]
  have hswap_J : ∀ (c : Fin (4 * k)), c ∈ Bset →
      ∀ h : {r : Fin M // r ≠ i} → Fin (4 * k),
        J (fun r => Equiv.swap b₀ c (h r)) = J h := by
    intro c hc h
    dsimp [J]
    refine Finset.card_bij (fun x _ => Equiv.swap b₀ c x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨(hswap_Bset c hc x).mpr hx.1, ?_⟩
      simpa [hswap_parity c h x] using hx.2
    · intro x₁ _ x₂ _ heq
      exact (Equiv.swap b₀ c).injective heq
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨Equiv.swap b₀ c y, ?_, Equiv.swap_apply_self b₀ c y⟩
      simp only [Finset.mem_filter]
      refine ⟨(hswap_Bset c hc y).mpr hy.1, ?_⟩
      rw [hswap_parity c h (Equiv.swap b₀ c y), Equiv.swap_apply_self]
      exact hy.2
  have hJ_split : ∀ h : {r : Fin M // r ≠ i} → Fin (4 * k),
      J h = otherOddCounterCount i h S + (if otherBinParity i h S b₀ = 1 then 1 else 0) := by
    intro h
    dsimp [J, Bset, otherOddCounterCount]
    rw [Finset.filter_insert]
    have hfilt : Finset.univ.filter (fun c : Fin (4 * k) => 3 * k ≤ c.val ∧ otherBinParity i h S c = 1) =
        Cset.filter (fun c => otherBinParity i h S c = 1) := by
      ext c; simp [Cset]
    rw [hfilt]
    split_ifs with h1
    · rw [Finset.card_insert_of_notMem]
      intro hm; exact hb₀_not_C (Finset.mem_filter.mp hm).1
    · omega
  have hcorr_eq : ∀ h : {r : Fin M // r ≠ i} → Fin (4 * k),
      signedCorrection i b₀ h S =
        if otherBinParity i h S b₀ = 1 then -(if J h = 0 then 0 else psi k (J h - 1))
        else psi k (J h) := by
    intro h
    have hsplit := hJ_split h
    unfold signedCorrection qubitSign
    generalize hp : otherBinParity i h S b₀ = b at hsplit ⊢
    fin_cases b
    · have hne01 : (0 : Qubit) ≠ 1 := by decide
      simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, one_mul, hne01] at hsplit ⊢
      rw [hsplit, add_zero]
    · have hne10 : (1 : Qubit) ≠ 0 := by decide
      simp only [Fin.isValue, Fin.mk_one, hne10, ↓reduceIte] at hsplit ⊢
      have hJpos : J h ≠ 0 := by omega
      have hJsub : J h - 1 = otherOddCounterCount i h S := by omega
      simp [hJpos, hJsub]
  have hsum_eq :
      ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S =
        ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), psiCollisionMean k (J h) := by
    have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
    have hscaled : ((k + 1 : ℝ)) * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S =
        ((k + 1 : ℝ)) * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), psiCollisionMean k (J h) := by
      calc ((k + 1 : ℝ)) * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S
          = ∑ _c ∈ Bset, ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S := by
            rw [Finset.sum_const, hB_card, nsmul_eq_mul]; push_cast; rfl
        _ = ∑ c ∈ Bset, ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
              signedCorrection i b₀ (fun r => Equiv.swap b₀ c (h r)) S := by
            refine Finset.sum_congr rfl fun c _ => ?_
            let e : ({r : Fin M // r ≠ i} → Fin (4 * k)) ≃ ({r : Fin M // r ≠ i} → Fin (4 * k)) :=
              Equiv.arrowCongr (Equiv.refl _) (Equiv.swap b₀ c)
            exact (Equiv.sum_comp e (fun h => signedCorrection i b₀ h S)).symm
        _ = ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), ∑ c ∈ Bset,
              (if otherBinParity i h S c = 1 then -(if J h = 0 then 0 else psi k (J h - 1))
               else psi k (J h)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun c hc => ?_
            rw [hcorr_eq, hswap_parity c h b₀, Equiv.swap_apply_left, hswap_J c hc h]
        _ = ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), (((k + 1 - J h : ℕ) : ℝ) * psi k (J h) -
              (J h : ℝ) * (if J h = 0 then 0 else psi k (J h - 1))) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have hcomp : (Bset.filter fun c => ¬ otherBinParity i h S c = 1).card = k + 1 - J h := by
              have hadd := Finset.sum_filter_add_sum_filter_not (s := Bset)
                (p := fun c => otherBinParity i h S c = 1) (f := fun _ => (1 : ℕ))
              simp only [Finset.sum_const, smul_eq_mul, mul_one, hB_card] at hadd
              change J h + (Bset.filter fun c => ¬ otherBinParity i h S c = 1).card = k + 1 at hadd
              omega
            rw [hcomp]
            change (J h : ℝ) * -(if J h = 0 then 0 else psi k (J h - 1)) +
              ((k + 1 - J h : ℕ) : ℝ) * psi k (J h) = _
            ring
        _ = ((k + 1 : ℝ)) * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), psiCollisionMean k (J h) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h _ => ?_
            unfold psiCollisionMean
            exact (mul_div_cancel₀ _ hk1_ne).symm
    exact mul_left_cancel₀ hk1_ne hscaled
  have hJ_le_k1 : ∀ h, J h ≤ k + 1 := fun h =>
    (Finset.card_filter_le _ _).trans (le_of_eq hB_card)
  have hJ_le_flips : ∀ h, J h ≤ otherFlipCount i S := by
    intro h
    have hex : ∀ c ∈ Bset.filter (fun c => otherBinParity i h S c = 1),
        ∃ r ∈ Finset.univ.filter (fun r : {r : Fin M // r ≠ i} => S r.1 = 1), h r = c := by
      intro c hc
      simp only [Finset.mem_filter] at hc
      by_contra hnone
      push Not at hnone
      have h0 : otherBinParity i h S c = 0 := by
        unfold otherBinParity
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrc : h r = c
        · have hne1 : S r.1 ≠ 1 := fun h1 => hnone r (by simp [h1]) hrc
          have h0' : S r.1 = 0 := by
            generalize hb : S r.1 = b at hne1 ⊢; fin_cases b <;> simp_all
          simp [hrc, h0']
        · simp [hrc]
      rw [h0] at hc
      exact absurd hc.2 (by decide)
    have hsub : Bset.filter (fun c => otherBinParity i h S c = 1) ⊆
        (Finset.univ.filter (fun r : {r : Fin M // r ≠ i} => S r.1 = 1)).image h := by
      intro c hc
      obtain ⟨r, hr, hrc⟩ := hex c hc
      exact Finset.mem_image.mpr ⟨r, hr, hrc⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have havg_eq : avg = N⁻¹ * ∑ h, psiCollisionMean k (J h) := by
    dsimp [avg]; rw [hsum_eq]
  constructor
  · intro hlt
    rw [havg_eq]
    have hall1 : ∀ h, psiCollisionMean k (J h) = 1 :=
      fun h => psiCollisionMean_eq_one_of_lt (lt_of_le_of_lt (hJ_le_flips h) hlt)
    simp_rw [hall1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN_pos.ne'
  · rw [havg_eq]
    have hdiff : N⁻¹ * ∑ h, psiCollisionMean k (J h) - 1 =
        N⁻¹ * ∑ h, (psiCollisionMean k (J h) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        mul_sub, inv_mul_cancel₀ hN_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    calc N⁻¹ * |∑ h, (psiCollisionMean k (J h) - 1)|
        ≤ N⁻¹ * ∑ h, |psiCollisionMean k (J h) - 1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
      _ ≤ N⁻¹ * ∑ _h : {r : Fin M // r ≠ i} → Fin (4 * k), (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun h _ => psiCollisionMean_sub_one_abs_le (hJ_le_k1 h))
            (inv_nonneg.mpr hN_pos.le)
      _ = 5 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]

/-! ## Section 2: Hadamard Transform & CountSketch Intertwining (`sec:sparse-hash`) -/

lemma qubitSign_add (a b : Qubit) : qubitSign (a + b) = qubitSign a * qubitSign b := by
  fin_cases a <;> fin_cases b <;> simp [qubitSign]

lemma qubitSign_sq (a : Qubit) : qubitSign a ^ 2 = 1 := by
  fin_cases a <;> simp [qubitSign]

lemma qubitSign_mul_self (a : Qubit) : qubitSign a * qubitSign a = 1 := by
  fin_cases a <;> simp [qubitSign]

lemma qubit_add_self (a : Qubit) : a + a = 0 := by
  fin_cases a <;> decide

lemma qubit_add_cancel_right (a b : Qubit) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> decide

lemma qubitSign_sum {ι : Type*} (s : Finset ι) (f : ι → Qubit) :
    qubitSign (∑ i ∈ s, f i) = ∏ i ∈ s, qubitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qubitSign]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, qubitSign_add, ih]

/-- Computational-basis `|0^{⊗ n}⟩` ket on `QubitVec n`. -/
def ketZeroAll (n : ℕ) : Ket (QubitVec n) where
  vec := fun x => if x = 0 then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single (0 : QubitVec n)]
    · simp
    · intro x _ hx; simp [hx]
    · simp

/-- `n`-qubit Hadamard transform `H^{⊗ n}` mapping the `X`-basis flip-set index `S : QubitVec n`
    to `|S⟩_X = 2^{-n/2} ∑_z (-1)^{z · S} |z⟩`. -/
def hadamardAll (n : ℕ) : Matrix (QubitVec n) (QubitVec n) ℂ :=
  Matrix.of fun x s =>
    (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * ∏ i : Fin n, (qubitSign (x i * s i) : ℂ)

lemma hadamardAll_hermitian (n : ℕ) : (hadamardAll n)ᴴ = hadamardAll n := by
  ext x y
  simp only [hadamardAll, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_prod,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by rw [mul_comm]

lemma hadamardAll_mul_self (n : ℕ) : hadamardAll n * hadamardAll n = 1 := by
  ext x y
  simp only [hadamardAll, Matrix.mul_apply, Matrix.of_apply]
  have hnorm : (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) =
      (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
    norm_cast
    rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hterm : ∀ z : QubitVec n,
      ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * ∏ i : Fin n, (qubitSign (x i * z i) : ℂ)) *
      ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * ∏ i : Fin n, (qubitSign (z i * y i) : ℂ)) =
      ∏ i : Fin n, ((1 / 2 : ℝ) : ℂ) * (qubitSign ((x i + y i) * z i) : ℂ) := by
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hprod : (∏ i : Fin n, (qubitSign (x i * z i) : ℂ)) *
        (∏ i : Fin n, (qubitSign (z i * y i) : ℂ)) =
        ∏ i : Fin n, (qubitSign ((x i + y i) * z i) : ℂ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [add_mul, qubitSign_add, mul_comm (z i) (y i)]
      push_cast; rfl
    calc (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * (∏ i : Fin n, (qubitSign (x i * z i) : ℂ)) *
          ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * (∏ i : Fin n, (qubitSign (z i * y i) : ℂ)))
        = ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ)) *
          ((∏ i : Fin n, (qubitSign (x i * z i) : ℂ)) * (∏ i : Fin n, (qubitSign (z i * y i) : ℂ))) := by ring
      _ = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) * ∏ i : Fin n, (qubitSign ((x i + y i) * z i) : ℂ) := by
          rw [hnorm, hprod]
      _ = (((1 / 2 : ℝ) : ℂ) ^ n) * ∏ i : Fin n, (qubitSign ((x i + y i) * z i) : ℂ) := by
          push_cast; rfl
  simp_rw [hterm]
  have hfp : (∑ z : QubitVec n, ∏ i : Fin n, ((1 / 2 : ℝ) : ℂ) * (qubitSign ((x i + y i) * z i) : ℂ)) =
      ∏ i : Fin n, ∑ b : Qubit, ((1 / 2 : ℝ) : ℂ) * (qubitSign ((x i + y i) * b) : ℂ) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin n) (b : Qubit) =>
        ((1 / 2 : ℝ) : ℂ) * (qubitSign ((x i + y i) * b) : ℂ))).symm
  rw [hfp]
  have h1bit : ∀ i : Fin n,
      (∑ b : Qubit, ((1 / 2 : ℝ) : ℂ) * (qubitSign ((x i + y i) * b) : ℂ)) =
        if x i = y i then 1 else 0 := by
    intro i
    rw [Fin.sum_univ_two]
    generalize ha : x i = a; generalize hb : y i = b
    fin_cases a <;> fin_cases b <;> simp [qubitSign] <;> ring
  simp_rw [h1bit]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [Matrix.one_apply, hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma hadamardAll_unitary (n : ℕ) : hadamardAll n ∈ Matrix.unitaryGroup (QubitVec n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (hadamardAll n)ᴴ * hadamardAll n = 1
  rw [hadamardAll_hermitian, hadamardAll_mul_self]

lemma hadamardAll_mulVec_ketZeroAll (n : ℕ) :
    hadamardAll n *ᵥ (ketZeroAll n).vec = (ketPlusAll n).vec := by
  ext x
  simp only [Matrix.mulVec, dotProduct, ketZeroAll, ketPlusAll, hadamardAll, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : QubitVec n)]
  · simp [qubitSign]
  · intro y _ hy; simp [hy]
  · simp

lemma hadamardAll_mulVec_ketPlusAll (n : ℕ) :
    hadamardAll n *ᵥ (ketPlusAll n).vec = (ketZeroAll n).vec := by
  rw [← hadamardAll_mulVec_ketZeroAll, Matrix.mulVec_mulVec, hadamardAll_mul_self, Matrix.one_mulVec]

/-- Flip bit `i` of a `QubitVec n`. -/
def flipBit {n : ℕ} (x : QubitVec n) (i : Fin n) : QubitVec n :=
  fun j => if j = i then x j + 1 else x j

lemma flipBit_invol {n : ℕ} (x : QubitVec n) (i : Fin n) : flipBit (flipBit x i) i = x := by
  funext j
  unfold flipBit
  by_cases h : j = i
  · subst h; simp only [↓reduceIte]; exact qubit_add_cancel_right (x j) 1
  · simp [h]

lemma probeX_apply {n : ℕ} (i : Fin n) (x y : QubitVec n) :
    probeX n i x y = if y = flipBit x i then 1 else 0 := by
  simp only [probeX, pauliMat_apply, probePauli]
  by_cases hy : y = flipBit x i
  · subst hy
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, pauli1Mat, flipBit]
      generalize hb : x j = b; fin_cases b <;> simp [Qubit.X]
    · simp [hji, pauli1Mat, flipBit, Matrix.one_apply]
  · simp only [hy, ↓reduceIte]
    have hex : ∃ j : Fin n, y j ≠ flipBit x i j := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, pauli1Mat, flipBit] at hj ⊢
      generalize ha : x j = a at hj ⊢; generalize hb : y j = b at hj ⊢
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.X]
    · simp only [hji, ↓reduceIte, pauli1Mat, flipBit] at hj ⊢
      have : x j ≠ y j := Ne.symm hj
      simp [this]

lemma hadamardAll_conj_probeZ {n : ℕ} (i : Fin n) :
    hadamardAll n * probeZ n i * hadamardAll n = probeX n i := by
  have hmul : probeZ n i * hadamardAll n = hadamardAll n * probeX n i := by
    ext x s
    simp only [Matrix.mul_apply, probeZ_apply, probeX_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single (flipBit s i)]
      · simp only [↓reduceIte, hadamardAll, Matrix.of_apply, flipBit_invol]
        have hprod_eq : (qubitSign (x i) : ℂ) * (∏ j : Fin n, (qubitSign (x j * s j) : ℂ)) =
            ∏ j : Fin n, (qubitSign (x j * flipBit s i j) : ℂ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest :
              (∏ j ∈ Finset.univ.erase i, (qubitSign (x j * s j) : ℂ)) =
              (∏ j ∈ Finset.univ.erase i, (qubitSign (x j * flipBit s i j) : ℂ)) :=
            Finset.prod_congr rfl fun j hj => by simp [flipBit, Finset.ne_of_mem_erase hj]
          rw [hrest, ← mul_assoc]
          congr 1
          simp only [flipBit, ↓reduceIte]
          rw [mul_add, mul_one, qubitSign_add]
          push_cast; ring
        calc (qubitSign (x i) : ℂ) *
              ((((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) * ∏ j : Fin n, (qubitSign (x j * s j) : ℂ))
            = (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) *
                ((qubitSign (x i) : ℂ) * ∏ j : Fin n, (qubitSign (x j * s j) : ℂ)) := by ring
          _ = (((1 / Real.sqrt 2 : ℝ) ^ n : ℝ) : ℂ) *
                (∏ j : Fin n, (qubitSign (x j * flipBit s i j) : ℂ)) * 1 := by
              rw [hprod_eq, mul_one]
      · intro t _ ht
        have hne : s ≠ flipBit t i := by
          intro heq; apply ht; rw [heq, flipBit_invol]
        simp [hne]
      · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  calc hadamardAll n * probeZ n i * hadamardAll n
      = hadamardAll n * (probeZ n i * hadamardAll n) := Matrix.mul_assoc _ _ _
    _ = hadamardAll n * (hadamardAll n * probeX n i) := by rw [hmul]
    _ = (hadamardAll n * hadamardAll n) * probeX n i := (Matrix.mul_assoc _ _ _).symm
    _ = probeX n i := by rw [hadamardAll_mul_self, Matrix.one_mul]

lemma hadamardAll_conj_probeX {n : ℕ} (i : Fin n) :
    hadamardAll n * probeX n i * hadamardAll n = probeZ n i := by
  rw [← hadamardAll_conj_probeZ i]
  calc hadamardAll n * (hadamardAll n * probeZ n i * hadamardAll n) * hadamardAll n
      = (hadamardAll n * hadamardAll n) * probeZ n i * (hadamardAll n * hadamardAll n) := by
        simp only [Matrix.mul_assoc]
    _ = probeZ n i := by rw [hadamardAll_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Multi-qubit `X`-string `∏_{r ∈ S} X_r` acting on a subset `S : Finset (Fin M)`. -/
def pauliXSubset {M : ℕ} (S : Finset (Fin M)) : Matrix (QubitVec M) (QubitVec M) ℂ :=
  pauliMat (fun r => if r ∈ S then .X else .I)

lemma pauliXSubset_apply {M : ℕ} (S : Finset (Fin M)) (x y : QubitVec M) :
    pauliXSubset S x y = if (∀ r : Fin M, y r = x r + (if r ∈ S then 1 else 0)) then 1 else 0 := by
  simp only [pauliXSubset, pauliMat_apply]
  split_ifs with h
  · refine Finset.prod_eq_one fun r _ => ?_
    specialize h r
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte, pauli1Mat] at h ⊢
      rw [h]; generalize hb : x r = b; fin_cases b <;> simp [Qubit.X]
    · simp only [hr, ↓reduceIte, add_zero, pauli1Mat] at h ⊢
      rw [h]; simp
  · push Not at h
    rcases h with ⟨r, hr⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    by_cases hmem : r ∈ S
    · simp only [hmem, ↓reduceIte, pauli1Mat] at hr ⊢
      generalize ha : x r = a at hr ⊢; generalize hb : y r = b at hr ⊢
      fin_cases a <;> fin_cases b <;> simp_all [Qubit.X]
    · simp only [hmem, ↓reduceIte, add_zero, pauli1Mat] at hr ⊢
      have : x r ≠ y r := Ne.symm hr
      simp [this]

lemma hadamardAll_conj_pauliXSubset {M : ℕ} (S : Finset (Fin M)) :
    hadamardAll M * pauliXSubset S * hadamardAll M =
      Matrix.diagonal (fun s : QubitVec M => (qubitSign (∑ r ∈ S, s r) : ℂ)) := by
  have hmul : pauliXSubset S * hadamardAll M =
      hadamardAll M * Matrix.diagonal (fun s : QubitVec M => (qubitSign (∑ r ∈ S, s r) : ℂ)) := by
    ext x s
    let x' : QubitVec M := fun r => x r + (if r ∈ S then 1 else 0)
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, pauliXSubset_apply]
    rw [Finset.sum_eq_single x']
    · have hx' : ∀ r : Fin M, x' r = x r + (if r ∈ S then 1 else 0) := fun _ => rfl
      have hite1 : (if ∀ r : Fin M, x' r = x r + (if r ∈ S then 1 else 0) then (1 : ℂ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h => False.elim (h hx')
      rw [hite1, one_mul]
      simp only [hadamardAll, Matrix.of_apply, x', qubitSign_sum]
      rw [mul_assoc]
      congr 1
      have hsplit : (∏ r : Fin M, (qubitSign ((x r + (if r ∈ S then 1 else 0)) * s r) : ℂ)) =
          (∏ r : Fin M, (qubitSign (x r * s r) : ℂ)) *
          (∏ r : Fin M, (qubitSign ((if r ∈ S then 1 else 0) * s r) : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [add_mul, qubitSign_add]; push_cast; rfl
      rw [hsplit]
      congr 1
      rw [Complex.ofReal_prod]
      have hite : ∀ r : Fin M,
          (qubitSign ((if r ∈ S then 1 else 0) * s r) : ℂ) =
            if r ∈ S then (qubitSign (s r) : ℂ) else 1 := by
        intro r; by_cases hr : r ∈ S <;> simp [hr, qubitSign]
      simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter]
    · intro y _ hy
      split_ifs with hcond
      · exact False.elim (hy (funext hcond))
      · simp
    · simp
  calc hadamardAll M * pauliXSubset S * hadamardAll M
      = hadamardAll M * (pauliXSubset S * hadamardAll M) := Matrix.mul_assoc _ _ _
    _ = (hadamardAll M * hadamardAll M) *
          Matrix.diagonal (fun s : QubitVec M => (qubitSign (∑ r ∈ S, s r) : ℂ)) := by
        rw [hmul, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun s : QubitVec M => (qubitSign (∑ r ∈ S, s r) : ℂ)) := by
        rw [hadamardAll_mul_self, Matrix.one_mul]

lemma probeY_eq_I_mul_probeX_probeZ {n : ℕ} (i : Fin n) :
    probeY n i = Complex.I • (probeX n i * probeZ n i) := by
  ext x z
  rw [probeY, probeX, probeZ, Matrix.smul_apply, pauliMat_apply, pauliMat_mul_apply, smul_eq_mul]
  have h1 : (Qubit.Y : Matrix Qubit Qubit ℂ) =
      Complex.I • ((Qubit.X : Matrix Qubit Qubit ℂ) * (Qubit.Z : Matrix Qubit Qubit ℂ)) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [Qubit.X, Qubit.Y, Qubit.Z]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, pauli1Mat (probePauli n i .Y j) (x j) (z j)) =
      (∏ j ∈ Finset.univ.erase i,
        (pauli1Mat (probePauli n i .X j) * pauli1Mat (probePauli n i .Z j)) (x j) (z j)) :=
    Finset.prod_congr rfl fun j hj => by simp [probePauli, Finset.ne_of_mem_erase hj, pauli1Mat]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [probePauli, ↓reduceIte, pauli1Mat, h1, Matrix.smul_apply, smul_eq_mul]

/-- **CountSketch deferred-virtual-probe isometry (`sec:sparse-hash`):**
    Maps logical flip-set basis states `|S⟩_X ↦ |S⟩_{virtual, X} |⊕_{i ∈ S} e_{b(i)}⟩_{bins, X}`.
    In the computational (`Z`) basis, entry `((g, z_bin), z)` equals `2^{-2k}` when
    `∀ i, z i = g i + z_bin (b i)` (in `Fin 2`), and `0` otherwise. -/
def countSketchIso (k M : ℕ) (b : Fin M → Fin (4 * k)) :
    Matrix (QubitVec M × QubitVec (4 * k)) (QubitVec M) ℂ :=
  Matrix.of fun p z =>
    if (∀ i : Fin M, z i = p.1 i + p.2 (b i)) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0

/-- Effective logical sign vector `z_i = g_i ⊕ z_bin(b(i))` determined by virtual signs `g`
    and physical bin signs `z_bin`. -/
def effectiveZ {M k : ℕ} (b : Fin M → Fin (4 * k)) (g : QubitVec M) (z_bin : QubitVec (4 * k)) :
    QubitVec M :=
  fun i => g i + z_bin (b i)

lemma countSketchIso_isometry (k M : ℕ) (b : Fin M → Fin (4 * k)) :
    (countSketchIso k M b)ᴴ * countSketchIso k M b = 1 := by
  ext z₁ z₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, countSketchIso, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hinner : ∀ z_bin : QubitVec (4 * k),
      ∑ g : QubitVec M,
        star (if ∀ i, z₁ i = g i + z_bin (b i) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) *
        (if ∀ i, z₂ i = g i + z_bin (b i) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) =
      if z₁ = z₂ then (((1 / (2 : ℝ) ^ (4 * k) : ℝ) : ℂ)) else 0 := by
    intro z_bin
    let g₀ : QubitVec M := fun i => z₁ i + z_bin (b i)
    rw [Finset.sum_eq_single g₀]
    · have h1 : ∀ i : Fin M, z₁ i = g₀ i + z_bin (b i) := fun i =>
        (qubit_add_cancel_right (z₁ i) (z_bin (b i))).symm
      have hite1 : (if ∀ i : Fin M, z₁ i = g₀ i + z_bin (b i) then
          (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) :=
        ite_eq_left_iff.mpr fun h => False.elim (h h1)
      have hiff2 : (∀ i : Fin M, z₂ i = g₀ i + z_bin (b i)) ↔ z₁ = z₂ := by
        constructor
        · intro hall; funext i; rw [h1 i, ← hall i]
        · intro heq; subst heq; exact h1
      rw [hite1]
      by_cases heq : z₁ = z₂
      · have hite2 : (if ∀ i : Fin M, z₂ i = g₀ i + z_bin (b i) then
            (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) :=
          ite_eq_left_iff.mpr fun h => False.elim (h (hiff2.mpr heq))
        rw [hite2, ite_eq_left_iff.mpr (fun h => False.elim (h heq))]
        simp only [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        push_cast
        rw [one_div_mul_one_div, ← pow_add, show 2 * k + 2 * k = 4 * k by ring]
      · have hite2 : (if ∀ i : Fin M, z₂ i = g₀ i + z_bin (b i) then
            (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => False.elim (heq (hiff2.mp h))
        rw [hite2, ite_eq_right_iff.mpr (fun h => False.elim (heq h)), mul_zero]
    · intro g _ hg
      have hite1 : (if ∀ i : Fin M, z₁ i = g i + z_bin (b i) then
          (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc1 => False.elim (hg (funext fun i => by dsimp [g₀]; rw [hc1 i, qubit_add_cancel_right]))
      rw [hite1, star_zero, zero_mul]
    · simp
  rw [Finset.sum_comm]
  simp_rw [hinner]
  by_cases heq : z₁ = z₂
  · subst heq
    simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, Matrix.one_apply_eq]
    norm_cast
    simp
  · simp [heq, Matrix.one_apply_ne heq]

lemma countSketchIso_ketPlusAll (k M : ℕ) (b : Fin M → Fin (4 * k)) :
    countSketchIso k M b *ᵥ (ketPlusAll M).vec =
      (ketPlusAll M ⊗ᵠ ketPlusAll (4 * k)).vec := by
  ext ⟨g, z_bin⟩
  simp only [Matrix.mulVec, dotProduct, countSketchIso, Matrix.of_apply]
  rw [Finset.sum_eq_single (effectiveZ b g z_bin)]
  · have hcond : ∀ i : Fin M, effectiveZ b g z_bin i = g i + z_bin (b i) := fun _ => rfl
    have hite : (if ∀ i : Fin M, effectiveZ b g z_bin i = g i + z_bin (b i) then
        (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) :=
      ite_eq_left_iff.mpr fun h => False.elim (h hcond)
    rw [hite]
    change (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) * (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) =
      (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ)
    rw [mul_comm]
    congr 1
    norm_cast
    push_cast
    have h4k : (1 / Real.sqrt 2 : ℝ) ^ (4 * k) = 1 / (2 : ℝ) ^ (2 * k) := by
      rw [show 4 * k = 2 * (2 * k) by ring, pow_mul, one_div, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow, one_div]
    exact h4k.symm
  · intro z _ hz
    have hite : (if ∀ i : Fin M, z i = g i + z_bin (b i) then
        (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc => False.elim (hz (funext hc))
    rw [hite, zero_mul]
  · simp

/-- **Exact `X`-basis flip-set action (`sec_pauli_sharp.tex` L33–34):**
    `countSketchIso |S⟩_X = |S⟩_{virtual, X} ⊗ |⊕_{i ∈ S} e_{b(i)}⟩_{bins, X}`. -/
lemma countSketchIso_X_basis_action (k M : ℕ) (b : Fin M → Fin (4 * k)) (S : QubitVec M) :
    countSketchIso k M b *ᵥ (hadamardAll M *ᵥ Pi.single S 1) =
      (hadamardAll M ⊗ₖ hadamardAll (4 * k)) *ᵥ
        Pi.single (S, binParity b S) 1 := by
  ext ⟨g, z_bin⟩
  simp only [Matrix.mulVec, dotProduct, countSketchIso, Matrix.of_apply]
  have hL : ∑ z : QubitVec M,
      (if ∀ i, z i = g i + z_bin (b i) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) *
        (∑ t : QubitVec M, hadamardAll M z t * Pi.single (M := fun _ => ℂ) S (1 : ℂ) t) =
      (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) * hadamardAll M (effectiveZ b g z_bin) S := by
    rw [Finset.sum_eq_single (effectiveZ b g z_bin)]
    · have hcond : ∀ i, effectiveZ b g z_bin i = g i + z_bin (b i) := fun _ => rfl
      have hite : (if ∀ i : Fin M, effectiveZ b g z_bin i = g i + z_bin (b i) then
          (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) :=
        ite_eq_left_iff.mpr fun h => False.elim (h hcond)
      rw [hite]
      congr 1
      rw [Finset.sum_eq_single S]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · simp
    · intro z _ hz
      have hite : (if ∀ i : Fin M, z i = g i + z_bin (b i) then
          (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hc => False.elim (hz (funext hc))
      rw [hite, zero_mul]
    · simp
  have hR : ∑ p : QubitVec M × QubitVec (4 * k),
      (hadamardAll M ⊗ₖ hadamardAll (4 * k)) (g, z_bin) p *
        Pi.single (M := fun _ => ℂ) (S, binParity b S) (1 : ℂ) p =
      hadamardAll M g S * hadamardAll (4 * k) z_bin (binParity b S) := by
    rw [Finset.sum_eq_single (S, binParity b S)]
    · simp [Matrix.kroneckerMap_apply]
    · intro p _ hp; simp [Pi.single_eq_of_ne hp]
    · simp
  rw [hL, hR]
  simp only [hadamardAll, Matrix.of_apply, effectiveZ]
  have h4k : (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) = (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) := by
    norm_cast
    push_cast
    rw [show 4 * k = 2 * (2 * k) by ring, pow_mul, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow, one_div]
  rw [h4k]
  have hprod_bin : (∏ c : Fin (4 * k), (qubitSign (z_bin c * binParity b S c) : ℂ)) =
      ∏ i : Fin M, (qubitSign (z_bin (b i) * S i) : ℂ) := by
    have hbin : ∀ c : Fin (4 * k),
        (qubitSign (z_bin c * binParity b S c) : ℂ) =
          ∏ i ∈ Finset.univ.filter (fun r : Fin M => b r = c), (qubitSign (z_bin c * S i) : ℂ) := by
      intro c
      unfold binParity
      rw [Finset.mul_sum, qubitSign_sum, Complex.ofReal_prod]
      have hite : ∀ r : Fin M,
          (qubitSign (z_bin c * if b r = c then S r else 0) : ℂ) =
            if b r = c then (qubitSign (z_bin c * S r) : ℂ) else 1 := by
        intro r; by_cases hrc : b r = c <;> simp [hrc, qubitSign]
      simp_rw [hite, ← Finset.prod_filter]
    simp_rw [hbin]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset (Fin (4 * k)))) (g := b)
      (fun _ _ => Finset.mem_univ _) (fun i => (qubitSign (z_bin (b i) * S i) : ℂ))
    rw [← hfib]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi]
  rw [hprod_bin]
  have hsplit : (∏ i : Fin M, (qubitSign ((g i + z_bin (b i)) * S i) : ℂ)) =
      (∏ i : Fin M, (qubitSign (g i * S i) : ℂ)) *
      (∏ i : Fin M, (qubitSign (z_bin (b i) * S i) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_mul, qubitSign_add]; push_cast; rfl
  rw [hsplit]
  ring

lemma countSketchIso_intertwine_Z (k M : ℕ) (b : Fin M → Fin (4 * k)) (i : Fin M) :
    (probeZ M i ⊗ₖ probeZ (4 * k) (b i)) * countSketchIso k M b =
      countSketchIso k M b * probeZ M i := by
  ext ⟨g, z_bin⟩ z
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, probeZ_apply, countSketchIso,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g, Finset.sum_eq_single z_bin, Finset.sum_eq_single z]
  · simp only [↓reduceIte]
    split_ifs with h
    · rw [h i, qubitSign_add]; push_cast; ring
    · simp
  · intro z' _ hz'; simp [hz']
  · simp
  · intro zb _ hzb; simp [Ne.symm hzb]
  · simp
  · intro g' _ hg'; refine Finset.sum_eq_zero fun zb _ => by simp [Ne.symm hg']
  · simp

lemma countSketchIso_intertwine_X_virt (k M : ℕ) (b : Fin M → Fin (4 * k)) (i : Fin M) :
    (probeX M i ⊗ₖ (1 : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ)) * countSketchIso k M b =
      countSketchIso k M b * probeX M i := by
  ext ⟨g, z_bin⟩ z
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, probeX_apply, Matrix.one_apply,
    countSketchIso, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (flipBit g i), Finset.sum_eq_single z_bin, Finset.sum_eq_single (flipBit z i)]
  · simp only [↓reduceIte, one_mul, mul_one, flipBit_invol]
    have hiff : (∀ r : Fin M, z r = flipBit g i r + z_bin (b r)) ↔
        (∀ r : Fin M, flipBit z i r = g r + z_bin (b r)) := by
      constructor <;> intro hall r <;> specialize hall r <;>
        by_cases hri : r = i
      · subst hri; simp only [flipBit, ↓reduceIte] at hall ⊢
        rw [hall]; generalize ha : g r = a; generalize hc : z_bin (b r) = c
        fin_cases a <;> fin_cases c <;> decide
      · simpa [flipBit, hri] using hall
      · subst hri; simp only [flipBit, ↓reduceIte] at hall ⊢
        generalize ha : z r = a at hall ⊢; generalize hg : g r = g' at hall ⊢
        generalize hc : z_bin (b r) = c at hall ⊢
        fin_cases a <;> fin_cases g' <;> fin_cases c <;> simp_all
      · simpa [flipBit, hri] using hall
    simp only [hiff]
  · intro z' _ hz'
    have hne : z ≠ flipBit z' i := fun heq => hz' (by rw [heq, flipBit_invol])
    simp [hne]
  · simp
  · intro zb _ hzb; simp [Ne.symm hzb]
  · simp
  · intro g' _ hg'; refine Finset.sum_eq_zero fun zb _ => by simp [hg']
  · simp

lemma countSketchIso_intertwine_X_bin (k M : ℕ) (b : Fin M → Fin (4 * k)) (c : Fin (4 * k)) :
    ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ probeX (4 * k) c) * countSketchIso k M b =
      countSketchIso k M b * pauliXSubset (Finset.univ.filter fun r : Fin M => b r = c) := by
  ext ⟨g, z_bin⟩ z
  let S : Finset (Fin M) := Finset.univ.filter fun r : Fin M => b r = c
  let z' : QubitVec M := fun r => z r + (if r ∈ S then 1 else 0)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, probeX_apply,
    pauliXSubset_apply, countSketchIso, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single g, Finset.sum_eq_single (flipBit z_bin c), Finset.sum_eq_single z']
  · have hz'cond : ∀ r : Fin M, z r = z' r + (if r ∈ S then 1 else 0) := fun r =>
      (qubit_add_cancel_right (z r) (if r ∈ S then 1 else 0)).symm
    have hiff : (∀ r : Fin M, z r = g r + flipBit z_bin c (b r)) ↔
        (∀ r : Fin M, z' r = g r + z_bin (b r)) := by
      constructor <;> intro hall r <;> specialize hall r
      · by_cases hbc : b r = c
        · have hrS : r ∈ S := by simp [S, hbc]
          simp only [z', hrS, ↓reduceIte, flipBit, hbc] at hall ⊢
          rw [hall]; generalize ha : g r = a; generalize hd : z_bin c = d
          fin_cases a <;> fin_cases d <;> decide
        · have hrS : r ∉ S := by simp [S, hbc]
          simpa [z', hrS, flipBit, hbc] using hall
      · by_cases hbc : b r = c
        · have hrS : r ∈ S := by simp [S, hbc]
          simp only [z', hrS, ↓reduceIte, flipBit, hbc] at hall ⊢
          generalize ha : z r = a at hall ⊢; generalize hg : g r = g' at hall ⊢
          generalize hd : z_bin c = d at hall ⊢
          fin_cases a <;> fin_cases g' <;> fin_cases d <;> simp_all
        · have hrS : r ∉ S := by simp [S, hbc]
          simpa [z', hrS, flipBit, hbc] using hall
    simp only [↓reduceIte, one_mul, mul_one]
    have hz'cond' : ∀ r : Fin M, z r = z' r + (if r ∈ Finset.univ.filter (fun r => b r = c) then 1 else 0) := hz'cond
    have hite_z : (if ∀ r : Fin M, z r = z' r + (if r ∈ Finset.univ.filter (fun r => b r = c) then 1 else 0)
        then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h => False.elim (h hz'cond')
    rw [hite_z, mul_one]
    simp only [hiff]
  · intro w _ hw
    have hite_w : (if ∀ r : Fin M, z r = w r + (if r ∈ Finset.univ.filter (fun r => b r = c) then 1 else 0)
        then (1 : ℂ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hc2 =>
        False.elim (hw (funext fun r => by dsimp [z']; rw [hc2 r, qubit_add_cancel_right]))
    rw [hite_w, mul_zero]
  · simp
  · intro zb _ hzb; simp [hzb]
  · simp
  · intro g' _ hg'; refine Finset.sum_eq_zero fun zb _ => by simp [Ne.symm hg']
  · simp

lemma countSketchIso_intertwine_ZY (k M : ℕ) (b : Fin M → Fin (4 * k)) (i : Fin M) :
    (probeZ M i ⊗ₖ probeY (4 * k) (b i)) * countSketchIso k M b =
      countSketchIso k M b *
        (probeY M i * pauliXSubset (Finset.univ.filter fun r : Fin M => r ≠ i ∧ b r = b i)) := by
  have hsplit : (probeZ M i ⊗ₖ probeY (4 * k) (b i)) =
      Complex.I • (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ probeX (4 * k) (b i)) *
        (probeZ M i ⊗ₖ probeZ (4 * k) (b i))) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, probeY_eq_I_mul_probeX_probeZ]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hXsplit :
      pauliXSubset (Finset.univ.filter fun r : Fin M => b r = b i) =
        probeX M i * pauliXSubset (Finset.univ.filter fun r : Fin M => r ≠ i ∧ b r = b i) := by
    ext x z
    simp only [pauliXSubset_apply, Matrix.mul_apply, probeX_apply]
    rw [Finset.sum_eq_single (flipBit x i)]
    · simp only [↓reduceIte, one_mul]
      have hiff : (∀ r : Fin M, z r = x r + (if r ∈ Finset.univ.filter (fun r => b r = b i) then 1 else 0)) ↔
          (∀ r : Fin M, z r = flipBit x i r + (if r ∈ Finset.univ.filter (fun r => r ≠ i ∧ b r = b i) then 1 else 0)) := by
        constructor <;> intro hall r <;> specialize hall r <;>
          by_cases hri : r = i
        · subst hri; simpa [flipBit] using hall
        · simpa [flipBit, hri] using hall
        · subst hri; simpa [flipBit] using hall
        · simpa [flipBit, hri] using hall
      simp only [hiff]
    · intro y _ hy; simp [hy]
    · simp
  have hcomm_Z :
      pauliXSubset (Finset.univ.filter fun r : Fin M => r ≠ i ∧ b r = b i) * probeZ M i =
        probeZ M i * pauliXSubset (Finset.univ.filter fun r : Fin M => r ≠ i ∧ b r = b i) := by
    refine pauliMat_comm_of_symplectic_zero ?_
    unfold pauliSymplectic
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hri : r = i
    · subst hri; simp [probePauli, pauli1Symplectic, pauli1X, pauli1Z]
    · simp [probePauli, hri, pauli1Symplectic, pauli1X, pauli1Z]
  calc (probeZ M i ⊗ₖ probeY (4 * k) (b i)) * countSketchIso k M b
      = Complex.I • (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ probeX (4 * k) (b i)) *
          ((probeZ M i ⊗ₖ probeZ (4 * k) (b i)) * countSketchIso k M b)) := by
        rw [hsplit, Matrix.smul_mul, Matrix.mul_assoc]
    _ = Complex.I • (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ probeX (4 * k) (b i)) *
          countSketchIso k M b * probeZ M i) := by
        rw [countSketchIso_intertwine_Z, Matrix.mul_assoc]
    _ = Complex.I • (countSketchIso k M b *
          (probeX M i * pauliXSubset (Finset.univ.filter fun r => r ≠ i ∧ b r = b i)) *
          probeZ M i) := by
        rw [countSketchIso_intertwine_X_bin, hXsplit]
    _ = countSketchIso k M b *
          (Complex.I • (probeX M i *
            (pauliXSubset (Finset.univ.filter fun r => r ≠ i ∧ b r = b i) * probeZ M i))) := by
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = countSketchIso k M b *
          (Complex.I • (probeX M i * probeZ M i) *
            pauliXSubset (Finset.univ.filter fun r => r ≠ i ∧ b r = b i)) := by
        rw [hcomm_Z]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = countSketchIso k M b *
          (probeY M i * pauliXSubset (Finset.univ.filter fun r => r ≠ i ∧ b r = b i)) := by
        rw [← probeY_eq_I_mul_probeX_probeZ]

/-- Physical CountSketch branch Hamiltonian for bin configuration `z_bin` and hash `(b, g)`:
    `F + λ ∑_i g_i (z_bin)_{b(i)} R_i = branchH F R lam (effectiveZ b g z_bin)`. -/
def hashedBranchH {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (z_bin : QubitVec (4 * k)) :
    HermitianMat d ℂ :=
  branchH F R lam (effectiveZ b g z_bin)

lemma hashedBranchH_eq_sum {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (z_bin : QubitVec (4 * k)) :
    hashedBranchH F R lam b g z_bin =
      F + ∑ i : Fin M, (lam * qubitSign (g i) * qubitSign (z_bin (b i))) • R i := by
  unfold hashedBranchH branchH effectiveZ
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qubitSign_add, mul_assoc]

/-- Physical CountSketch Hamiltonian on `4k` bin qubits and data `d` for fixed hash `(b, g)`:
    `I_{4k} ⊗ F + λ ∑_i g_i Z_{b(i)} ⊗ R_i`. -/
def hashedSlotHam {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    HermitianMat (QubitVec (4 * k) × d) ℂ :=
  ⟨blockDiag (fun z_bin => (hashedBranchH F R lam b g z_bin).mat), by
    show (blockDiag (fun z_bin => (hashedBranchH F R lam b g z_bin).mat))ᴴ = _
    rw [blockDiag_conjTranspose]; congr 1; funext z_bin; exact (hashedBranchH F R lam b g z_bin).H⟩

lemma hashedSlotHam_eq_sum {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    (hashedSlotHam F R lam b g).mat =
      (1 : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ) ⊗ₖ F.mat +
      ∑ i : Fin M, ((lam * qubitSign (g i) : ℝ) : ℂ) • (probeZ (4 * k) (b i) ⊗ₖ (R i).mat) := by
  ext ⟨z₁, x⟩ ⟨z₂, y⟩
  change blockDiag (fun z_bin => (hashedBranchH F R lam b g z_bin).mat) (z₁, x) (z₂, y) = _
  simp only [blockDiag, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, probeZ_apply, hashedBranchH_eq_sum,
    HermitianMat.mat_add, HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Complex.real_smul,
    smul_eq_mul]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte, one_mul, Complex.ofReal_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp [hz]

/-- Generic block-diagonal embedding over an arbitrary index type `ι`. -/
def blockDiagGen {ι d : Type} [DecidableEq ι] (B : ι → Matrix d d ℂ) : Matrix (ι × d) (ι × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0

lemma blockDiagGen_mul {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d]
    (B₁ B₂ : ι → Matrix d d ℂ) :
    blockDiagGen B₁ * blockDiagGen B₂ = blockDiagGen (fun i => B₁ i * B₂ i) := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  simp only [blockDiagGen, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i₁]
  · by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi]
  · intro i _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
  · simp

lemma blockDiagGen_one {ι d : Type} [DecidableEq ι] [DecidableEq d] :
    blockDiagGen (ι := ι) (fun _ => (1 : Matrix d d ℂ)) = 1 := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  by_cases hi : i₁ = i₂ <;> by_cases hxy : x = y <;> simp [blockDiagGen, hi, hxy, Matrix.one_apply]

lemma blockDiagGen_smul {ι d : Type} [DecidableEq ι] (c : ℂ) (B : ι → Matrix d d ℂ) :
    blockDiagGen (fun i => c • B i) = c • blockDiagGen B := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  by_cases hi : i₁ = i₂ <;> simp [blockDiagGen, hi]

lemma blockDiagGen_conjTranspose {ι d : Type} [DecidableEq ι] (B : ι → Matrix d d ℂ) :
    (blockDiagGen B)ᴴ = blockDiagGen (fun i => (B i)ᴴ) := by
  ext ⟨i₁, x⟩ ⟨i₂, y⟩
  by_cases hi : i₁ = i₂
  · subst hi; simp [blockDiagGen]
  · simp [blockDiagGen, hi, Ne.symm hi]

lemma unitaryEvol_blockDiagGen {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    (H : ι → HermitianMat d ℂ) (t : ℝ) :
    unitaryEvol ⟨blockDiagGen (fun i => (H i).mat), by
      show (blockDiagGen (fun i => (H i).mat))ᴴ = blockDiagGen (fun i => (H i).mat)
      rw [blockDiagGen_conjTranspose]; congr 1; funext i; exact (H i).H⟩ t =
      blockDiagGen (fun i => unitaryEvol (H i) t) := by
  let Hblk : HermitianMat (ι × d) ℂ :=
    ⟨blockDiagGen (fun i => (H i).mat), by
      show (blockDiagGen (fun i => (H i).mat))ᴴ = blockDiagGen (fun i => (H i).mat)
      rw [blockDiagGen_conjTranspose]; congr 1; funext i; exact (H i).H⟩
  symm
  refine unitaryEvol_unique_of_hasDerivAt Hblk
    (g := fun r => blockDiagGen (fun i => unitaryEvol (H i) r))
    (by simp [blockDiagGen_one]) ?_ t
  intro s
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := ι × d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := ι × d)
  let _ : NormedAlgebra ℝ (Matrix (ι × d) (ι × d) ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  refine hasDerivAt_pi.mpr fun ⟨i₁, x⟩ => hasDerivAt_pi.mpr fun ⟨i₂, y⟩ => ?_
  have hmul : ((-Complex.I) • Hblk.mat) * blockDiagGen (fun i => unitaryEvol (H i) s) =
      blockDiagGen (fun i => ((-Complex.I) • (H i).mat) * unitaryEvol (H i) s) := by
    change ((-Complex.I) • blockDiagGen (fun i => (H i).mat)) *
      blockDiagGen (fun i => unitaryEvol (H i) s) = _
    simp only [← blockDiagGen_smul, blockDiagGen_mul]
  by_cases hi : i₁ = i₂
  · subst hi
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
    let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
    have h1 := hasDerivAt_unitaryEvol (H i₁) s
    let eval_xy : Matrix d d ℂ →L[ℝ] ℂ :=
      ({ toFun := fun A => A x y
         map_add' := fun _ _ => rfl
         map_smul' := fun r A => by simp [Complex.real_smul] } :
        Matrix d d ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hd := eval_xy.hasFDerivAt.comp_hasDerivAt s h1
    have hfun : (fun r => blockDiagGen (fun i => unitaryEvol (H i) r) (i₁, x) (i₁, y)) =
        (eval_xy ∘ fun r => unitaryEvol (H i₁) r) := by
      funext r
      change blockDiagGen (fun i => unitaryEvol (H i) r) (i₁, x) (i₁, y) = unitaryEvol (H i₁) r x y
      simp [blockDiagGen]
    rw [hfun, hmul]
    refine hd.congr_deriv ?_
    change ((-Complex.I) • (H i₁).mat * unitaryEvol (H i₁) s) x y =
      blockDiagGen (fun i => (-Complex.I) • (H i).mat * unitaryEvol (H i) s) (i₁, x) (i₁, y)
    simp [blockDiagGen]
  · have hfun : (fun r => blockDiagGen (fun i => unitaryEvol (H i) r) (i₁, x) (i₂, y)) =
        fun _ => 0 := by funext r; simp [blockDiagGen, hi]
    rw [hfun, hmul]
    simp only [blockDiagGen, Matrix.of_apply, hi, ↓reduceIte]
    exact hasDerivAt_const s 0

/-- Deferred-virtual-probe CountSketch Hamiltonian on `(virtual × bins) × (E × d)`
    with an arbitrary earlier-probe / reference register `E`. -/
def virtualSlotHamWithEnv (E : Type) [Fintype E] [DecidableEq E]
    {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) :
    HermitianMat ((QubitVec M × QubitVec (4 * k)) × (E × d)) ℂ :=
  ⟨blockDiagGen (fun p : QubitVec M × QubitVec (4 * k) =>
      ((1 : HermitianMat E ℂ) ⊗ₖ hashedBranchH F R lam b p.1 p.2).mat), by
    show (blockDiagGen _)ᴴ = _
    rw [blockDiagGen_conjTranspose]; congr 1; funext p
    exact ((1 : HermitianMat E ℂ) ⊗ₖ hashedBranchH F R lam b p.1 p.2).H⟩

/-- Logical multi-probe Hamiltonian extended by identity on an arbitrary earlier-probe
    / reference register `E`: `QubitVec M × (E × d)`. -/
def weakMeasHWithEnv (E : Type) [Fintype E] [DecidableEq E]
    {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) :
    HermitianMat (QubitVec M × (E × d)) ℂ :=
  weakMeasH ((1 : HermitianMat E ℂ) ⊗ₖ F) (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam

private def mkHerm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : Aᴴ = A) : HermitianMat α ℂ :=
  ⟨A, h⟩

private lemma mkHerm_mat {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (h : Aᴴ = A) : (mkHerm A h).mat = A := rfl

/-- Unread physical CountSketch channel on `E × d` for a fixed bin hash `b` (averaging
    uniformly over fair signs `g : QubitVec M` and tracing out the `4k` bin qubits). -/
def hashedUnreadStateWithEnv (E : Type) [Fintype E] [DecidableEq E]
    {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (ρ : MState (E × d)) (t : ℝ) : MState (E × d) where
  M := mkHerm ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
      ∑ g : QubitVec M,
        (mstateConj
          (unitaryEvol (hashedSlotHam ((1 : HermitianMat E ℂ) ⊗ₖ F)
            (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam b g) t)
          (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.M.mat) (by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, map_div₀,
        Complex.conj_ofReal, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun g _ =>
        (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.M.H.eq)
  nonneg := by
    rw [HermitianMat.zero_le_iff, mkHerm_mat]
    have hsum : (∑ g : QubitVec M,
        (mstateConj
          (unitaryEvol (hashedSlotHam ((1 : HermitianMat E ℂ) ⊗ₖ F)
            (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam b g) t)
          (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.m).PosSemidef := by
      classical
      refine Finset.sum_induction _ (fun A : Matrix (E × d) (E × d) ℂ => A.PosSemidef)
        (fun _ _ ha hb => Matrix.PosSemidef.add ha hb) Matrix.PosSemidef.zero fun g _ => ?_
      exact HermitianMat.zero_le_iff.mp
        (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.nonneg
    have hsmul : (0 : ℂ) ≤ (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) := by
      exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 ^ M : ℝ))
    exact hsum.smul hsmul
  tr := by
    change RCLike.re ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) • ∑ g : QubitVec M,
      (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.m).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr1 : ∀ g : QubitVec M,
        (mstateConj
          (unitaryEvol (hashedSlotHam ((1 : HermitianMat E ℂ) ⊗ₖ F)
            (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam b g) t)
          (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft.m.trace = 1 := by
      intro g
      set τ := (mstateConj
        (unitaryEvol (hashedSlotHam ((1 : HermitianMat E ℂ) ⊗ₖ F)
          (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam b g) t)
        (unitaryEvol_unitary _ t)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).traceLeft
      have heq : (τ.M.trace : ℂ) = τ.m.trace := by simp
      rw [← heq, τ.tr]; simp
    simp_rw [htr1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
    have hprod : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ((2 : ℂ) ^ M) = 1 := by
      exact_mod_cast (one_div_mul_cancel h2)
    have hcast : ((2 ^ M : ℕ) : ℂ) = (2 : ℂ) ^ M := by push_cast; rfl
    rw [hcast, hprod]
    simp

/-- Unread physical CountSketch data state on `d` for fixed bin hash `b` (special case `E = Unit`). -/
def hashedUnreadDataState {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (ω : MState d) (t : ℝ) : MState d where
  M := mkHerm ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
      ∑ g : QubitVec M,
        (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.M.mat) (by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, map_div₀,
        Complex.conj_ofReal, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun g _ =>
        (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.M.H.eq)
  nonneg := by
    rw [HermitianMat.zero_le_iff, mkHerm_mat]
    have hsum : (∑ g : QubitVec M,
        (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.m).PosSemidef := by
      classical
      refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
        (fun _ _ ha hb => Matrix.PosSemidef.add ha hb) Matrix.PosSemidef.zero fun g _ => ?_
      exact HermitianMat.zero_le_iff.mp
        (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.nonneg
    have hsmul : (0 : ℂ) ≤ (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) := by
      exact_mod_cast (by positivity : (0 : ℝ) ≤ 1 / (2 ^ M : ℝ))
    exact hsum.smul hsmul
  tr := by
    change RCLike.re ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) • ∑ g : QubitVec M,
      (mstateConj _ _ (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.m).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr1 : ∀ g : QubitVec M,
        (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
          (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.m.trace = 1 := by
      intro g
      set τ := (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft
      have heq : (τ.M.trace : ℂ) = τ.m.trace := by simp
      rw [← heq, τ.tr]; simp
    simp_rw [htr1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
    have hprod : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ((2 : ℂ) ^ M) = 1 := by
      exact_mod_cast (one_div_mul_cancel h2)
    have hcast : ((2 ^ M : ℕ) : ℂ) = (2 : ℂ) ^ M := by push_cast; rfl
    rw [hcast, hprod]
    simp

private lemma hashedUnread_eq_avg {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (ω : MState d) (t : ℝ) :
    (hashedUnreadDataState F R lam b ω t).m =
      (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
        ∑ z : QubitVec M,
          unitaryEvol (branchH F R lam z) t * ω.m * (unitaryEvol (branchH F R lam z) t)ᴴ := by
  have hplus : ∀ z_bin : QubitVec (4 * k),
      (MState.pure (ketPlusAll (4 * k))).m z_bin z_bin = (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) := by
    intro z_bin
    change (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
        starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]
    norm_cast
    rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      inv_pow, one_div]
    push_cast; rfl
  have hfixed_g : ∀ g : QubitVec M,
      (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.m =
      (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) •
        ∑ z_bin : QubitVec (4 * k),
          unitaryEvol (hashedBranchH F R lam b g z_bin) t * ω.m *
            (unitaryEvol (hashedBranchH F R lam b g z_bin) t)ᴴ := by
    intro g
    have hU : unitaryEvol (hashedSlotHam F R lam b g) t =
        blockDiag (fun z_bin => unitaryEvol (hashedBranchH F R lam b g z_bin) t) :=
      unitaryEvol_blockDiag (hashedBranchH F R lam b g) t
    ext x y
    change ∑ z_bin : QubitVec (4 * k),
      (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).m (z_bin, x) (z_bin, y) = _
    simp only [mstateConj_m, hU, blockDiag_conjTranspose, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z_bin _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z_bin]
    · simp only [blockDiag, Matrix.of_apply, ↓reduceIte]
      have hinner : ∀ l : d,
          (∑ p : QubitVec (4 * k) × d,
            (if z_bin = p.1 then unitaryEvol (hashedBranchH F R lam b g z_bin) t x p.2 else 0) *
              (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω).m p (z_bin, l)) =
          (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) *
            ∑ j : d, unitaryEvol (hashedBranchH F R lam b g z_bin) t x j * ω.m j l := by
        intro l
        rw [Fintype.sum_prod_type, Finset.sum_eq_single z_bin]
        · simp only [↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hprod : (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω).m (z_bin, j) (z_bin, l) =
              (MState.pure (ketPlusAll (4 * k))).m z_bin z_bin * ω.m j l := rfl
          rw [hprod, hplus z_bin]; ring
        · intro zb' _ hzb'; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hzb']
        · simp
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun l _ => by ring
    · intro zb' _ hzb'; refine Finset.sum_eq_zero fun l _ => by simp [blockDiag, hzb']
    · simp
  change (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) • ∑ g : QubitVec M,
      (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) t) (unitaryEvol_unitary _ t)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ω)).traceLeft.m = _
  simp_rw [hfixed_g, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hbij : ∀ z_bin : QubitVec (4 * k),
      ∑ g : QubitVec M,
        unitaryEvol (hashedBranchH F R lam b g z_bin) t * ω.m *
          (unitaryEvol (hashedBranchH F R lam b g z_bin) t)ᴴ =
      ∑ z : QubitVec M,
        unitaryEvol (branchH F R lam z) t * ω.m * (unitaryEvol (branchH F R lam z) t)ᴴ := by
    intro z_bin
    let e : QubitVec M ≃ QubitVec M :=
      { toFun := fun g => effectiveZ b g z_bin
        invFun := fun z => effectiveZ b z z_bin
        left_inv := fun g => funext fun i => qubit_add_cancel_right (g i) (z_bin (b i))
        right_inv := fun z => funext fun i => qubit_add_cancel_right (z i) (z_bin (b i)) }
    exact Equiv.sum_comp e (fun z =>
      unitaryEvol (branchH F R lam z) t * ω.m * (unitaryEvol (branchH F R lam z) t)ᴴ)
  simp_rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  have h2 : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
  have hprod : (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) * ((2 ^ (4 * k) : ℕ) : ℂ) = 1 := by
    have hcast : ((2 ^ (4 * k) : ℕ) : ℂ) = ((2 ^ (4 * k) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact_mod_cast (one_div_mul_cancel h2)
  rw [mul_assoc, hprod, mul_one]

/-- **Theorem F.2 (`countsketch_intertwining`, `sec:sparse-hash`):**
    For any `k, M : ℕ`, hash `b : Fin M → Fin (4 * k)`, data Hamiltonian `F`, tests `R`,
    strength `lam`, and arbitrary earlier-probe / environment register `E`:
    1. `countSketchIso k M b` is an isometry sending `|+⟩^{⊗ M}` to `|+⟩^{⊗ M}_virtual ⊗ |+⟩^{⊗ 4k}_bins`
       and acting on `X`-basis flip sets as `|S⟩ ↦ |S⟩_virtual |⊕_{i ∈ S} e_{b(i)}⟩_bins`,
    2. It intertwines the deferred virtual-probe CountSketch evolution with the logical
       multi-probe evolution for all `t : ℝ` even in the presence of arbitrary earlier probes `E`,
    3. The unread physical CountSketch channel on `E × d` equals the logical multi-probe
       unread channel for every `b`, `ρ : MState (E × d)`, and `t : ℝ`,
    4. On the data register alone, `hashedUnreadDataState F R lam b ω t = reducedDataState F R lam ω t`. -/
theorem countsketch_intertwining (E : Type) [Fintype E] [DecidableEq E]
    {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) :
    (countSketchIso k M b)ᴴ * countSketchIso k M b = 1 ∧
    countSketchIso k M b *ᵥ (ketPlusAll M).vec = (ketPlusAll M ⊗ᵠ ketPlusAll (4 * k)).vec ∧
    (∀ S : QubitVec M,
      countSketchIso k M b *ᵥ (hadamardAll M *ᵥ Pi.single S 1) =
        (hadamardAll M ⊗ₖ hadamardAll (4 * k)) *ᵥ Pi.single (S, binParity b S) 1) ∧
    (∀ t : ℝ,
      unitaryEvol (virtualSlotHamWithEnv E F R lam b) t *
        (countSketchIso k M b ⊗ₖ (1 : Matrix (E × d) (E × d) ℂ)) =
      (countSketchIso k M b ⊗ₖ (1 : Matrix (E × d) (E × d) ℂ)) *
        unitaryEvol (weakMeasHWithEnv E F R lam) t) ∧
    (∀ (ρ : MState (E × d)) (t : ℝ),
      hashedUnreadStateWithEnv E F R lam b ρ t =
        reducedDataState ((1 : HermitianMat E ℂ) ⊗ₖ F)
          (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam ρ t) ∧
    (∀ (ω : MState d) (t : ℝ),
      hashedUnreadDataState F R lam b ω t = reducedDataState F R lam ω t) := by
  refine ⟨countSketchIso_isometry k M b, countSketchIso_ketPlusAll k M b,
    countSketchIso_X_basis_action k M b, ?_, ?_, ?_⟩
  · intro t
    have hUvirt : unitaryEvol (virtualSlotHamWithEnv E F R lam b) t =
        blockDiagGen (fun p : QubitVec M × QubitVec (4 * k) =>
          unitaryEvol ((1 : HermitianMat E ℂ) ⊗ₖ hashedBranchH F R lam b p.1 p.2) t) :=
      unitaryEvol_blockDiagGen _ t
    have hUlog : unitaryEvol (weakMeasHWithEnv E F R lam) t =
        blockDiag (fun z : QubitVec M =>
          unitaryEvol (branchH ((1 : HermitianMat E ℂ) ⊗ₖ F)
            (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam z) t) :=
      unitaryEvol_blockDiag _ t
    have hbr_eq : ∀ (g : QubitVec M) (z_bin : QubitVec (4 * k)),
        ((1 : HermitianMat E ℂ) ⊗ₖ hashedBranchH F R lam b g z_bin) =
          branchH ((1 : HermitianMat E ℂ) ⊗ₖ F)
            (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam (effectiveZ b g z_bin) := by
      intro g z_bin
      unfold hashedBranchH branchH
      apply Subtype.ext
      ext ⟨e₁, x⟩ ⟨e₂, y⟩
      change ((1 : HermitianMat E ℂ) ⊗ₖ (F + ∑ i : Fin M, (lam * qubitSign (effectiveZ b g z_bin i)) • R i)).mat (e₁, x) (e₂, y) =
        ((1 : HermitianMat E ℂ) ⊗ₖ F + ∑ i : Fin M, (lam * qubitSign (effectiveZ b g z_bin i)) • ((1 : HermitianMat E ℂ) ⊗ₖ R i)).mat (e₁, x) (e₂, y)
      simp only [HermitianMat.kronecker_mat, HermitianMat.mat_add, HermitianMat.mat_finset_sum,
        HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.kroneckerMap_apply, Matrix.add_apply,
        Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hUvirt, hUlog]
    ext ⟨⟨g, z_bin⟩, ex⟩ ⟨z, ey⟩
    simp only [Matrix.mul_apply, blockDiagGen, blockDiag, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, countSketchIso]
    rw [Fintype.sum_prod_type (f := fun p : (QubitVec M × QubitVec (4 * k)) × (E × d) => _),
      Fintype.sum_prod_type (f := fun p : QubitVec M × (E × d) => _)]
    rw [Finset.sum_eq_single (g, z_bin)]
    · rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single ey, Finset.sum_eq_single ex]
        · simp only [↓reduceIte, mul_one]
          split_ifs with h
          · have hz : z = effectiveZ b g z_bin := funext h
            subst hz
            rw [hbr_eq]
            ring
          · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
        · intro a _ ha; simp [ha]
        · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun _ _ => by simp [hz']
      · simp
    · intro p _ hp; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp]
    · simp
  · intro ρ t
    apply MState.ext_m
    have h1 := hashedUnread_eq_avg ((1 : HermitianMat E ℂ) ⊗ₖ F)
      (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam b ρ t
    have h2 := reducedDataState_eq_avg ((1 : HermitianMat E ℂ) ⊗ₖ F)
      (fun i => (1 : HermitianMat E ℂ) ⊗ₖ R i) lam ρ t
    exact h1.trans h2.symm
  · intro ω t
    apply MState.ext_m
    rw [hashedUnread_eq_avg, reducedDataState_eq_avg]

/-! ## Section 3: Occupation Tail Bound (`eq:hash-tail`) via `lem_occupation` -/

/-- Logical weak-measurement Hamiltonian conjugated into the `X`-basis of the `M` probes:
    `H_X = I_M ⊗ F + λ ∑_i X_i ⊗ R_i`. -/
def weakMeasH_Xbasis {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) :
    HermitianMat (QubitVec M × d) ℂ :=
  ⟨(hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R lam).mat *
      (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)), by
    show ((hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R lam).mat *
      (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)))ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      hadamardAll_hermitian, Matrix.conjTranspose_one, (weakMeasH F R lam).H, Matrix.mul_assoc]⟩

lemma weakMeasH_Xbasis_eq_sum {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) :
    (weakMeasH_Xbasis F R lam).mat =
      (1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ F.mat +
      ∑ i : Fin M, (lam : ℂ) • (probeX M i ⊗ₖ (R i).mat) := by
  change (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R lam).mat *
      (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) = _
  rw [weakMeasH_eq_sum]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    hadamardAll_mul_self, hadamardAll_conj_probeZ]

lemma unitaryEvol_weakMeasH_Xbasis {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam t : ℝ) :
    unitaryEvol (weakMeasH_Xbasis F R lam) t =
      (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * unitaryEvol (weakMeasH F R lam) t *
        (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) := by
  have hU : (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) ∈ Matrix.unitaryGroup (QubitVec M × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ))ᴴ * (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) = 1
    rw [Matrix.conjTranspose_kronecker, hadamardAll_hermitian,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hadamardAll_mul_self, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hH_eq : weakMeasH_Xbasis F R lam =
      ⟨(hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R lam).mat *
          (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ))ᴴ, by
        show ((hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)) * (weakMeasH F R lam).mat *
          (hadamardAll M ⊗ₖ (1 : Matrix d d ℂ))ᴴ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          (weakMeasH F R lam).H, Matrix.mul_assoc]⟩ := by
    apply Subtype.ext
    simp [weakMeasH_Xbasis, Matrix.conjTranspose_kronecker, hadamardAll_hermitian]
  rw [hH_eq, unitaryEvol_conj_unitary (weakMeasH F R lam) _ hU t]
  simp [Matrix.conjTranspose_kronecker, hadamardAll_hermitian]

/-- Norm `D_m(t)` of the purified logical state `U_log(t) (|+⟩^{⊗ M} ⊗ |φ⟩)` on the subspace
    with at least `m` flipped probes in the `X`-basis (`sec_pauli_sharp.tex` L77). -/
def logicalFlipTailNorm {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (φ : Ket d) (m : ℕ) (t : ℝ) : ℝ :=
  occNorm (fun p : QubitVec M × d => hammingWeight p.1) m
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (weakMeasH_Xbasis F R lam) t)
      (WithLp.toLp 2 (ketZeroAll M ⊗ᵠ φ).vec))

lemma hammingWeight_flipBit_of_one {M : ℕ} {s : QubitVec M} {i : Fin M} (hi : s i = 1) :
    hammingWeight (flipBit s i) + 1 = hammingWeight s := by
  unfold hammingWeight
  set A := Finset.univ.filter (fun r : Fin M => flipBit s i r = 1)
  set B := Finset.univ.filter (fun r : Fin M => s r = 1)
  have hB_eq : B = insert i A := by
    ext r
    simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hri : r = i
    · subst hri; simp [hi]
    · simp [hri, flipBit]
  have hi_not_A : i ∉ A := by
    intro hmem
    have h1 : flipBit s i i = 1 := (Finset.mem_filter.mp hmem).2
    simp only [flipBit, ↓reduceIte, hi] at h1
    exact absurd h1 (by decide)
  rw [hB_eq, Finset.card_insert_of_notMem hi_not_A]

lemma hammingWeight_flipBit_of_zero {M : ℕ} {s : QubitVec M} {i : Fin M} (hi : s i = 0) :
    hammingWeight (flipBit s i) = hammingWeight s + 1 := by
  have h1 : flipBit s i i = 1 := by simp [flipBit, hi]
  have h := hammingWeight_flipBit_of_one (s := flipBit s i) h1
  rw [flipBit_invol] at h
  exact h.symm

lemma hammingWeight_flipBit_diff {M : ℕ} (s : QubitVec M) (i : Fin M) :
    hammingWeight s ≤ hammingWeight (flipBit s i) + 1 ∧
    hammingWeight (flipBit s i) ≤ hammingWeight s + 1 := by
  generalize hb : s i = b
  fin_cases b
  · have h := hammingWeight_flipBit_of_zero hb; omega
  · have h := hammingWeight_flipBit_of_one hb; omega

open scoped Matrix.Norms.L2Operator in
/-- **Raising-block operator norm bound (`sec_pauli_sharp.tex` L78–81):**
    If `∑_i R_i^2 ≤ (W / 4) I`, then the `(m - 1) → m` flip-raising block of `weakMeasH_Xbasis`
    has L2 operator norm at most `λ √(m W / 4)`. -/
lemma weakMeasH_Xbasis_raising_block_norm {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {lam W : ℝ}
    (hlam : 0 ≤ lam) (hW : 0 ≤ W)
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    let level : QubitVec M × d → ℕ := fun p => hammingWeight p.1
    ‖projEq level m * (weakMeasH_Xbasis F R lam).mat * projEq level (m - 1)‖ ≤
      (lam * Real.sqrt (W / 4)) * Real.sqrt m := by
  intro level
  let B : Matrix (QubitVec M × d) (QubitVec M × d) ℂ :=
    projEq level m * (weakMeasH_Xbasis F R lam).mat * projEq level (m - 1)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  -- Entrywise formula for `(B *ᵥ v) (s, x)`:
  -- nonzero only when `hammingWeight s = m`, where it sums over the `m` parents `i` with `s i = 1`.
  have hBv : ∀ (s : QubitVec M) (x : d),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x) =
        if hammingWeight s = m then
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1),
            (lam : ℂ) * ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x
        else 0 := by
    intro s x
    simp only [Matrix.ofLp_toEuclideanCLM, B, projEq, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.mulVec, dotProduct, level]
    by_cases hsm : hammingWeight s = m
    · simp only [hsm, ↓reduceIte, one_mul, weakMeasH_Xbasis_eq_sum, Matrix.add_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        probeX_apply, smul_eq_mul, Fintype.sum_prod_type]
      have hstep :
          ∑ t : QubitVec M, ∑ y : d,
            (((if s = t then (1 : ℂ) else 0) * F.mat x y +
              ∑ i : Fin M, (lam : ℂ) * ((if t = flipBit s i then (1 : ℂ) else 0) * (R i).mat x y)) *
              (if hammingWeight t = m - 1 then (1 : ℂ) else 0)) * v.ofLp (t, y) =
          ∑ i : Fin M,
            ∑ t : QubitVec M,
              if hammingWeight t = m - 1 ∧ t = flipBit s i then
                (lam : ℂ) * ((R i).mat *ᵥ fun y => v.ofLp (t, y)) x
              else 0 := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases htm : hammingWeight t = m - 1
        · have hne : s ≠ t := by intro heq; subst heq; omega
          simp only [htm, hne, ↓reduceIte, zero_mul, zero_add, mul_one, true_and]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases htf : t = flipBit s i
          · simp only [htf, ↓reduceIte, one_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp [htf]
        · simp [htm]
      rw [hstep]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (flipBit s i)]
      · by_cases hsi : s i = 1
        · have hwt : hammingWeight (flipBit s i) = m - 1 := by
            have := hammingWeight_flipBit_of_one hsi; omega
          simp only [hsi, hwt, ↓reduceIte, and_self]
          rfl
        · have hsi0 : s i = 0 := by generalize hb : s i = b at hsi ⊢; fin_cases b <;> simp_all
          have hwt : hammingWeight (flipBit s i) ≠ m - 1 := by
            have := hammingWeight_flipBit_of_zero hsi0; omega
          simp only [hsi, hwt, ↓reduceIte, false_and]
      · intro t _ ht; simp [ht]
      · simp
    · simp [hsm]
  -- Bound `‖B v‖^2` by Cauchy-Schwarz on the `m` parents of each `s` and reindexing `t = flipBit s i`.
  have hnorm_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B v‖ ^ 2 ≤
        ((lam * Real.sqrt (W / 4)) * Real.sqrt m * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    let uvec : QubitVec M → Fin M → EuclideanSpace ℂ d := fun s i =>
      WithLp.toLp 2 ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y))
    have hslice : ∀ s : QubitVec M,
        ∑ x : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x)‖ ^ 2 ≤
          if hammingWeight s = m then
            (m : ℝ) * lam ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2
          else 0 := by
      intro s
      by_cases hsm : hammingWeight s = m
      · simp only [hsm, ↓reduceIte]
        have hx_le : ∀ x : d,
            ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x)‖ ^ 2 ≤
              (m : ℝ) * lam ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1),
                  ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2 := by
          intro x
          rw [hBv s x]
          simp only [hsm, ↓reduceIte]
          let S_s := Finset.univ.filter (fun i : Fin M => s i = 1)
          have hcard : S_s.card = m := hsm
          have htri : ‖∑ i ∈ S_s, (lam : ℂ) * ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ≤
              ∑ i ∈ S_s, lam * ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam]
          have hcs : (∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖) ^ 2 ≤
              (m : ℝ) * ∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2 := by
            have h1 := Real.sum_mul_le_sqrt_mul_sqrt S_s (fun _ => (1 : ℝ))
              (fun i => ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖)
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h1
            have hnn1 : 0 ≤ ∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ :=
              Finset.sum_nonneg fun i _ => norm_nonneg _
            have hsq1 := mul_self_le_mul_self hnn1 h1
            rw [← sq, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
              Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hsq1
            exact hsq1
          have hsum_nn : 0 ≤ ∑ i ∈ S_s, lam * ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ :=
            Finset.sum_nonneg fun i _ => mul_nonneg hlam (norm_nonneg _)
          calc ‖∑ i ∈ S_s, (lam : ℂ) * ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2
              ≤ (∑ i ∈ S_s, lam * ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖) ^ 2 := by
                nlinarith [norm_nonneg (∑ i ∈ S_s, (lam : ℂ) * ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x), htri, hsum_nn]
            _ = lam ^ 2 * (∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖) ^ 2 := by
                rw [← Finset.mul_sum, mul_pow]
            _ ≤ lam ^ 2 * ((m : ℝ) * ∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg lam)
            _ = (m : ℝ) * lam ^ 2 * ∑ i ∈ S_s, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2 := by ring
        calc ∑ x : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x)‖ ^ 2
            ≤ ∑ x : d, (m : ℝ) * lam ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1),
                  ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2 :=
              Finset.sum_le_sum fun x _ => hx_le x
          _ = (m : ℝ) * lam ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1),
                  ∑ x : d, ‖((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y)) x‖ ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = (m : ℝ) * lam ^ 2 *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2 := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              exact (EuclideanSpace.norm_sq_eq (uvec s i)).symm
      · simp only [hsm, ↓reduceIte]
        have hzero : ∀ x : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x)‖ ^ 2 = 0 := by
          intro x; rw [hBv s x]; simp [hsm]
        simp_rw [hzero, Finset.sum_const_zero, le_rfl]
    -- Reindex `(s, i)` with `wt s = m, s i = 1` via `t = flipBit s i` (`wt t = m - 1, t i = 0`).
    have hreindex :
        ∑ s : QubitVec M,
          (if hammingWeight s = m then
            ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2
          else 0) ≤
        ∑ t : QubitVec M, ∑ i : Fin M,
          ‖WithLp.toLp 2 ((R i).mat *ᵥ fun y => v.ofLp (t, y))‖ ^ 2 := by
      have hrewrite :
          ∑ s : QubitVec M,
            (if hammingWeight s = m then
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2
            else 0) =
          ∑ i : Fin M, ∑ s : QubitVec M,
            if hammingWeight s = m ∧ s i = 1 then
              ‖WithLp.toLp 2 ((R i).mat *ᵥ fun y => v.ofLp (flipBit s i, y))‖ ^ 2
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hsm : hammingWeight s = m
        · simp only [hsm, ↓reduceIte, true_and, Finset.sum_filter]; rfl
        · simp [hsm]
      rw [hrewrite]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      let e : QubitVec M ≃ QubitVec M :=
        { toFun := fun t => flipBit t i
          invFun := fun s => flipBit s i
          left_inv := fun t => flipBit_invol t i
          right_inv := fun s => flipBit_invol s i }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_le_sum fun t _ => ?_
      dsimp [e]
      rw [flipBit_invol]
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    -- Operator inequality `∑_i ‖R_i w_t‖^2 ≤ (W / 4) ‖w_t‖^2` for each slice `w_t`.
    have hW_slice : ∀ t : QubitVec M,
        ∑ i : Fin M, ‖WithLp.toLp 2 ((R i).mat *ᵥ fun y => v.ofLp (t, y))‖ ^ 2 ≤
          (W / 4) * ∑ y : d, ‖v.ofLp (t, y)‖ ^ 2 := by
      intro t
      let w : EuclideanSpace ℂ d := WithLp.toLp 2 (fun y => v.ofLp (t, y))
      have hterm : ∀ i : Fin M,
          ‖WithLp.toLp 2 ((R i).mat *ᵥ w.ofLp)‖ ^ 2 = (vecExpVal w (R i ^ 2).mat).re := by
        intro i
        have hv := congrArg Complex.re (vecExpVal_conjTranspose_mul_self w (R i).mat)
        rw [Complex.ofReal_re] at hv
        rw [← hv, show (R i).matᴴ = (R i).mat from (R i).H, HermitianMat.mat_pow, sq]
      simp_rw [show (fun y => v.ofLp (t, y)) = w.ofLp from rfl, hterm, ← Complex.re_sum]
      have hsum_vec : (∑ i : Fin M, vecExpVal w (R i ^ 2).mat) =
          vecExpVal w (∑ i : Fin M, (R i) ^ 2).mat := by
        simp only [vecExpVal, HermitianMat.mat_finset_sum, Matrix.sum_mulVec, dotProduct_sum]
      rw [hsum_vec]
      have hquad := (HermitianMat.le_iff_mulVec_le.mp hsum_le) w.ofLp
      have hre : (vecExpVal w (∑ i : Fin M, (R i) ^ 2).mat).re ≤
          (vecExpVal w (((W / 4) • (1 : HermitianMat d ℂ)).mat)).re := by
        exact (Complex.le_def.mp hquad).1
      have hrhs : (vecExpVal w (((W / 4) • (1 : HermitianMat d ℂ)).mat)).re =
          (W / 4) * ∑ y : d, ‖v.ofLp (t, y)‖ ^ 2 := by
        have h1 : (((W / 4) • (1 : HermitianMat d ℂ)).mat) = ((W / 4 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
          ext a b; simp [Complex.real_smul]
        rw [h1, vecExpVal_smul, Complex.re_ofReal_mul]
        congr 1
        have hnorm1 := congrArg Complex.re (vecExpVal_conjTranspose_mul_self w (1 : Matrix d d ℂ))
        rw [Matrix.conjTranspose_one, Matrix.one_mul, Complex.ofReal_re] at hnorm1
        have hw1 : WithLp.toLp 2 ((1 : Matrix d d ℂ) *ᵥ w.ofLp) = w := by ext y; simp
        rw [hw1, EuclideanSpace.norm_sq_eq] at hnorm1
        exact hnorm1
      linarith
    calc ∑ s : QubitVec M, ∑ x : d, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) B v).ofLp (s, x)‖ ^ 2
        ≤ ∑ s : QubitVec M,
            (if hammingWeight s = m then
              (m : ℝ) * lam ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2
            else 0) := Finset.sum_le_sum fun s _ => hslice s
      _ = (m : ℝ) * lam ^ 2 *
            ∑ s : QubitVec M,
              (if hammingWeight s = m then
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => s i = 1), ‖uvec s i‖ ^ 2
              else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
      _ ≤ (m : ℝ) * lam ^ 2 *
            ∑ t : QubitVec M, ∑ i : Fin M,
              ‖WithLp.toLp 2 ((R i).mat *ᵥ fun y => v.ofLp (t, y))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hreindex (by positivity)
      _ ≤ (m : ℝ) * lam ^ 2 * ∑ t : QubitVec M, ((W / 4) * ∑ y : d, ‖v.ofLp (t, y)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hW_slice t) (by positivity)
      _ = (m : ℝ) * lam ^ 2 * (W / 4) * ‖v‖ ^ 2 := by
            rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; ring
      _ = ((lam * Real.sqrt (W / 4)) * Real.sqrt m * ‖v‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ W / 4),
              Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  have hrhs_nn : 0 ≤ lam * Real.sqrt (W / 4) * Real.sqrt m * ‖v‖ := by positivity
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) B v), hrhs_nn]

/-- **Occupation tail bound for the logical multi-probe evolution (via `lem_occupation`):**
    `D_m(t) ≤ (λ √(W / 4) * t)^m / √(m!)`. -/
theorem logical_flip_tail_occ_bound {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {lam W : ℝ}
    (hlam : 0 ≤ lam) (hW : 0 ≤ W)
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (φ : Ket d) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    logicalFlipTailNorm F R lam φ m t ≤
      (lam * Real.sqrt (W / 4) * t) ^ m / Real.sqrt (Nat.factorial m) := by
  let level : QubitVec M × d → ℕ := fun p => hammingWeight p.1
  let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketZeroAll M ⊗ᵠ φ).vec
  have hψ_norm : ‖ψ‖ ≤ 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact (ketZeroAll M ⊗ᵠ φ).normalized'
    nlinarith [norm_nonneg ψ]
  have hψ_zero : ∀ p : QubitVec M × d, level p ≠ 0 → ψ.ofLp p = 0 := by
    intro ⟨s, x⟩ hne
    have hs0 : s ≠ 0 := by
      intro h; subst h; apply hne
      simp [level, hammingWeight]
    change (ketZeroAll M).vec s * φ.vec x = 0
    simp [ketZeroAll, hs0]
  have hH_tridiag : ∀ p q : QubitVec M × d,
      level p + 1 < level q ∨ level q + 1 < level p →
        (weakMeasH_Xbasis F R lam).mat p q = 0 := by
    intro ⟨s₁, x⟩ ⟨s₂, y⟩ hfar
    rw [weakMeasH_Xbasis_eq_sum]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, probeX_apply, smul_eq_mul]
    have hne : s₁ ≠ s₂ := by
      intro h; subst h; simp only [level] at hfar; omega
    simp only [hne, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnef : s₂ ≠ flipBit s₁ i := by
      intro h; subst h
      have hdiff := hammingWeight_flipBit_diff s₁ i
      simp only [level] at hfar; omega
    simp [hnef]
  exact lem_occupation (weakMeasH_Xbasis F R lam) level ψ hψ_norm hψ_zero hH_tridiag
    (mul_nonneg hlam (Real.sqrt_nonneg _))
    (fun m' hm' => weakMeasH_Xbasis_raising_block_norm F R hlam hW hsum_le hm') m ht

/-- Elementary Stirling lower bound `n^n ≤ n! * e^n` (`(n / e)^n ≤ n!`) proved by induction. -/
lemma pow_le_factorial_mul_exp : ∀ n : ℕ, (n : ℝ) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp n
  | 0 => by simp
  | n + 1 => by
      by_cases hn : n = 0
      · subst hn
        have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        simp [h1]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hstep : ((n + 1 : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 1 := by
          have h1 : (n + 1 : ℝ) / (n : ℝ) = 1 + (n : ℝ)⁻¹ := by
            field_simp [hn_pos.ne']
          have hle : 1 + (n : ℝ)⁻¹ ≤ Real.exp ((n : ℝ)⁻¹) := by
            linarith [Real.add_one_le_exp ((n : ℝ)⁻¹)]
          have hpow := pow_le_pow_left₀ (by positivity) hle n
          rw [← Real.exp_nat_mul, mul_inv_cancel₀ hn_pos.ne'] at hpow
          rwa [h1]
        have ih := pow_le_factorial_mul_exp n
        have hfact : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hexp : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp (n : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
        have hdecomp : ((n + 1 : ℕ) : ℝ) ^ (n + 1) =
            ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℝ) / (n : ℝ)) ^ n * (n : ℝ) ^ n) := by
          rw [pow_succ', Nat.cast_add, Nat.cast_one, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hn_pos.ne')]
        rw [hdecomp, hfact, hexp]
        have hmul : (((n + 1 : ℝ) / (n : ℝ)) ^ n * (n : ℝ) ^ n) ≤
            Real.exp 1 * ((Nat.factorial n : ℝ) * Real.exp (n : ℝ)) :=
          mul_le_mul hstep ih (by positivity) (Real.exp_pos 1).le
        have hn1_nn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
        nlinarith

/-- **Theorem F.3 (`hash_tail_bound`, `eq:hash-tail`):**
    Under the parameters of `sec_pauli_sharp.tex` (`k : ℕ`, `A_* ≥ 1`, `0 < u`,
    `log_2(1 / u) ≤ A_* k`, `0 < ζ`, `(192 e ζ)^(1/12) ≤ 2^(-2 A_* - 2)`,
    `W ≥ 0`, `L ≥ 1`, `W u^2 / L ≤ 32 ζ k`, `λ = 2 u / √L`, `∑_i R_i^2 ≤ (W / 4) I`),
    with `ℓ := psiCutoff k = 1 + ⌊(k + 1) / 6⌋`, any unit data ket `φ : Ket d` satisfies
    `D_ℓ(1) ≤ (u √(W / L))^ℓ / √(ℓ!) ≤ (192 e ζ)^(ℓ / 2) ≤ u^2 / 4`. -/
theorem hash_tail_bound {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    {u W ζ A_star lam : ℝ}
    (hA : 1 ≤ A_star) (hu : 0 < u) (hlog : Real.logb 2 (1 / u) ≤ A_star * (k : ℝ))
    (hζ : 0 < ζ)
    (hζ_bound : (192 * Real.exp 1 * ζ) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (-2 * A_star - 2))
    (hW : 0 ≤ W) (hL : 1 ≤ L)
    (hswitch : W * u ^ 2 / (L : ℝ) ≤ 32 * ζ * (k : ℝ))
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (φ : Ket d) :
    let ℓ := psiCutoff k
    logicalFlipTailNorm F R lam φ ℓ 1 ≤ (u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ) ∧
    (u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ) ≤
      (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) ∧
    (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) ≤ u ^ 2 / 4 := by
  intro ℓ
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlam_nn : 0 ≤ lam := by rw [hlam]; positivity
  have hlam_simp : lam * Real.sqrt (W / 4) * 1 = u * Real.sqrt (W / (L : ℝ)) := by
    rw [hlam, mul_one, Real.sqrt_div hW, Real.sqrt_div hW, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    field_simp [hsqL]
  have h1 : logicalFlipTailNorm F R lam φ ℓ 1 ≤
      (u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ) := by
    have hocc := logical_flip_tail_occ_bound F R hlam_nn hW hsum_le φ ℓ zero_le_one
    rwa [hlam_simp] at hocc
  have hℓ_pos : 0 < ℓ := by unfold ℓ psiCutoff; omega
  have hℓ_rpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
  have hk_le_6ℓ : (k : ℝ) ≤ 6 * (ℓ : ℝ) := by
    have hnat : k ≤ 6 * ℓ := by
      unfold ℓ psiCutoff
      have := Nat.div_add_mod (k + 1) 6
      have := Nat.mod_lt (k + 1) (by norm_num : 0 < 6)
      omega
    exact_mod_cast hnat
  have hbase_pos : 0 < 192 * Real.exp 1 * ζ := by positivity
  have h2 : (u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ) ≤
      (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) := by
    have hlhs_nn : 0 ≤ (u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ) := by positivity
    have hrhs_nn : 0 ≤ (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) := by positivity
    have hsq : ((u * Real.sqrt (W / (L : ℝ))) ^ ℓ / Real.sqrt (Nat.factorial ℓ)) ^ 2 ≤
        ((192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2)) ^ 2 := by
      rw [div_pow, ← pow_mul, mul_comm ℓ 2, pow_mul, mul_pow,
        Real.sq_sqrt (div_nonneg hW hL_pos.le),
        Real.sq_sqrt (Nat.cast_nonneg _),
        ← Real.rpow_natCast ((192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2)) 2,
        ← Real.rpow_mul hbase_pos.le, show ((ℓ : ℝ) / 2) * (2 : ℕ) = (ℓ : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      have hfact_pos : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      rw [div_le_iff₀ hfact_pos]
      have hstirl := pow_le_factorial_mul_exp ℓ
      have hexp_pow : Real.exp (ℓ : ℝ) = (Real.exp 1) ^ ℓ := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexp_pow] at hstirl
      have hW_step : u ^ 2 * (W / (L : ℝ)) ≤ 32 * ζ * (k : ℝ) := by
        have : u ^ 2 * (W / (L : ℝ)) = W * u ^ 2 / (L : ℝ) := by ring
        rwa [this]
      have hW_pow : (u ^ 2 * (W / (L : ℝ))) ^ ℓ ≤ (32 * ζ * (k : ℝ)) ^ ℓ :=
        pow_le_pow_left₀ (by positivity) hW_step ℓ
      have hk_pow : (32 * ζ * (k : ℝ)) ^ ℓ ≤ (192 * ζ * (ℓ : ℝ)) ^ ℓ :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) ℓ
      calc (u ^ 2 * (W / (L : ℝ))) ^ ℓ
          ≤ (32 * ζ * (k : ℝ)) ^ ℓ := hW_pow
        _ ≤ (192 * ζ * (ℓ : ℝ)) ^ ℓ := hk_pow
        _ = (192 * ζ) ^ ℓ * (ℓ : ℝ) ^ ℓ := mul_pow _ _ _
        _ ≤ (192 * ζ) ^ ℓ * ((Nat.factorial ℓ : ℝ) * (Real.exp 1) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hstirl (by positivity)
        _ = (192 * Real.exp 1 * ζ) ^ ℓ * (Nat.factorial ℓ : ℝ) := by
            rw [mul_pow, mul_pow]; ring
    nlinarith
  have h3 : (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) ≤ u ^ 2 / 4 := by
    have hpow6ℓ : (192 * Real.exp 1 * ζ) ^ ((ℓ : ℝ) / 2) =
        ((192 * Real.exp 1 * ζ) ^ ((1 : ℝ) / 12)) ^ (6 * ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      congr 1; push_cast; ring
    have hstep1 : ((192 * Real.exp 1 * ζ) ^ ((1 : ℝ) / 12)) ^ (6 * ℓ) ≤
        ((2 : ℝ) ^ (-2 * A_star - 2)) ^ (6 * ℓ) :=
      pow_le_pow_left₀ (by positivity) hζ_bound (6 * ℓ)
    have hstep2 : ((2 : ℝ) ^ (-2 * A_star - 2)) ^ (6 * ℓ) =
        (2 : ℝ) ^ ((-2 * A_star - 2) * ((6 * ℓ : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp_le : (-2 * A_star - 2) * ((6 * ℓ : ℕ) : ℝ) ≤ -2 * A_star * (k : ℝ) - 2 := by
      have h6ℓ_ge1 : (1 : ℝ) ≤ ((6 * ℓ : ℕ) : ℝ) := by
        have : 1 ≤ 6 * ℓ := by omega
        exact_mod_cast this
      have h6ℓ_gek : (k : ℝ) ≤ ((6 * ℓ : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hstep3 : (2 : ℝ) ^ ((-2 * A_star - 2) * ((6 * ℓ : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-2 * A_star * (k : ℝ) - 2) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    have hu_lb : (2 : ℝ) ^ (-(A_star * (k : ℝ))) ≤ u := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hln : Real.log (1 / u) ≤ A_star * (k : ℝ) * Real.log 2 := by
        rwa [Real.logb, div_le_iff₀ hlog2] at hlog
      have hexp := Real.exp_le_exp.mpr hln
      rw [Real.exp_log (one_div_pos.mpr hu)] at hexp
      have h2pow : Real.exp (A_star * (k : ℝ) * Real.log 2) = (2 : ℝ) ^ (A_star * (k : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [h2pow, one_div] at hexp
      have hpos2 : 0 < (2 : ℝ) ^ (A_star * (k : ℝ)) := by positivity
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (inv_le_comm₀ hu hpos2).mp hexp
    have hstep4 : (2 : ℝ) ^ (-2 * A_star * (k : ℝ) - 2) ≤ u ^ 2 / 4 := by
      have hsplit : (2 : ℝ) ^ (-2 * A_star * (k : ℝ) - 2) =
          ((2 : ℝ) ^ (-(A_star * (k : ℝ)))) ^ 2 / 4 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [hsplit]
      have hsq : ((2 : ℝ) ^ (-(A_star * (k : ℝ)))) ^ 2 ≤ u ^ 2 :=
        pow_le_pow_left₀ (by positivity) hu_lb 2
      linarith
    linarith [hpow6ℓ, hstep1, hstep2, hstep3, hstep4]
  exact ⟨h1, h2, h3⟩

/-! ## Section 4: Multi-Slot Hashed Readout & Field Conservation (`eq:two-circuits`) -/

/-- Uniform probability distribution on any nonempty finite type. -/
def unifProb {α : Type*} [Fintype α] [Nonempty α] : ProbDistribution α :=
  ProbDistribution.mk' (fun _ => (Fintype.card α : ℝ)⁻¹)
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos (α := α)
      exact mul_inv_cancel₀ hpos.ne')

/-- Classical mixture `∑ x, p(x) ρ_x` of mixed states `ρ : X → MState d` as a genuine `MState d`. -/
def mixMState {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) : MState d where
  M := mkHerm (∑ x : X, ((p x : ℝ) : ℂ) • (ρ x).M.mat) (by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (ρ x).M.H.eq])
  nonneg := by
    rw [HermitianMat.zero_le_iff, mkHerm_mat]
    classical
    refine Finset.sum_induction _ (fun A : Matrix d d ℂ => A.PosSemidef)
      (fun _ _ ha hb => Matrix.PosSemidef.add ha hb) Matrix.PosSemidef.zero fun x _ => ?_
    have hnn : (0 : ℂ) ≤ ((p x : ℝ) : ℂ) := by exact_mod_cast prob_nonneg p x
    exact (HermitianMat.zero_le_iff.mp (ρ x).nonneg).smul hnn
  tr := by
    change RCLike.re (∑ x : X, ((p x : ℝ) : ℂ) • (ρ x).m).trace = 1
    rw [Matrix.trace_sum]
    have hterm : ∀ x : X, (((p x : ℝ) : ℂ) • (ρ x).m).trace = ((p x : ℝ) : ℂ) := by
      intro x
      rw [Matrix.trace_smul, smul_eq_mul]
      have htr : (ρ x).m.trace = 1 := by
        have heq : ((ρ x).M.trace : ℂ) = (ρ x).m.trace := by simp
        rw [← heq, (ρ x).tr]; simp
      rw [htr, mul_one]
    simp_rw [hterm, ← Complex.ofReal_sum]
    change Complex.re ((∑ x : X, (p x : ℝ) : ℝ) : ℂ) = 1
    rw [Complex.ofReal_re]
    exact p.normalized

lemma mixMState_exp_val {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) (A : HermitianMat d ℂ) :
    (mixMState p ρ).exp_val A = ∑ x : X, (p x : ℝ) * (ρ x).exp_val A := by
  change Complex.re ((∑ x : X, ((p x : ℝ) : ℂ) • (ρ x).M.mat) * A.mat).trace = _
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

lemma mstate_exp_val_mono {d : Type} [Fintype d] [DecidableEq d]
    (τ : MState d) {A B : HermitianMat d ℂ} (h : A ≤ B) :
    τ.exp_val A ≤ τ.exp_val B := by
  have hnn := MState.exp_val_nonneg τ (sub_nonneg.mpr h)
  change 0 ≤ ⟪τ.M, B - A⟫ at hnn
  rw [inner_sub_right] at hnn
  change ⟪τ.M, A⟫ ≤ ⟪τ.M, B⟫
  linarith

lemma exp_val_sum_sq_le {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) {W : ℝ}
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (τ : MState d) :
    ∑ i : Fin M, τ.exp_val (R i ^ 2) ≤ W / 4 := by
  have hsum_exp : ∑ i : Fin M, τ.exp_val (R i ^ 2) = τ.exp_val (∑ i : Fin M, (R i) ^ 2) := by
    change ∑ i : Fin M, ⟪τ.M, (R i) ^ 2⟫ = ⟪τ.M, ∑ i : Fin M, (R i) ^ 2⟫
    rw [inner_sum]
  have hmono := mstate_exp_val_mono τ hsum_le
  have hrhs : τ.exp_val ((W / 4) • (1 : HermitianMat d ℂ)) = W / 4 := by
    change ⟪τ.M, (W / 4) • (1 : HermitianMat d ℂ)⟫ = W / 4
    rw [real_inner_smul_right]; simp
  linarith

open scoped Matrix.Norms.L2Operator in
lemma exp_val_R_sq_bounds {d : Type} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) (hA : ‖A.mat‖ ≤ 1 / 2) (τ : MState d) :
    0 ≤ τ.exp_val (A ^ 2) ∧ τ.exp_val (A ^ 2) ≤ 1 / 4 := by
  constructor
  · refine MState.exp_val_nonneg τ ?_
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_pow, sq]
    nth_rw 1 [← A.H]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · have hnorm2 : ‖(A ^ 2).mat‖ ≤ 1 / 4 := by
      rw [HermitianMat.mat_pow, sq]
      calc ‖A.mat * A.mat‖ ≤ ‖A.mat‖ * ‖A.mat‖ := norm_mul_le _ _
        _ ≤ (1 / 2) * (1 / 2) := mul_le_mul hA hA (norm_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hle1 : A ^ 2 ≤ ‖(A ^ 2).mat‖ • (1 : HermitianMat d ℂ) :=
      (hermitian_bounds_of_l2_opNorm (A ^ 2)).2
    have hle2 : ‖(A ^ 2).mat‖ • (1 : HermitianMat d ℂ) ≤ (1 / 4 : ℝ) • (1 : HermitianMat d ℂ) := by
      rw [HermitianMat.le_iff]
      have hdiff : ((1 / 4 : ℝ) • (1 : HermitianMat d ℂ) - ‖(A ^ 2).mat‖ • (1 : HermitianMat d ℂ)).mat =
          (((1 / 4 - ‖(A ^ 2).mat‖ : ℝ) : ℂ)) • (1 : Matrix d d ℂ) := by
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
        ring
      rw [hdiff]
      have hnn : (0 : ℂ) ≤ (((1 / 4 - ‖(A ^ 2).mat‖ : ℝ) : ℂ)) := by exact_mod_cast (by linarith : 0 ≤ 1 / 4 - ‖(A ^ 2).mat‖)
      exact Matrix.PosSemidef.one.smul hnn
    have hmono := mstate_exp_val_mono τ (hle1.trans hle2)
    have hrhs : τ.exp_val ((1 / 4 : ℝ) • (1 : HermitianMat d ℂ)) = 1 / 4 := by
      change ⟪τ.M, (1 / 4 : ℝ) • (1 : HermitianMat d ℂ)⟫ = 1 / 4
      rw [real_inner_smul_right]; simp
    linarith

set_option maxHeartbeats 800000 in
/-- **Single-slot endpoint field change bound (`sec_pauli_sharp.tex` L48–50):**
    Under `∑_i R_i^2 ≤ (W / 4) I`, the change in `Tr(· F)` across a full unit slot is at most
    `λ^2 W / 2`. -/
lemma reducedDataState_one_field_bound {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (ω : MState d) :
    |(reducedDataState F R lam ω 1).exp_val F - ω.exp_val F| ≤ lam ^ 2 * W / 2 := by
  have hpure : ∀ (φ : Ket d),
      |(reducedDataState F R lam (MState.pure φ) 1).exp_val F - (MState.pure φ).exp_val F| ≤
        lam ^ 2 * W / 2 := by
    intro φ
    let H := weakMeasH F R lam
    let ψ : EuclideanSpace ℂ (QubitVec M × d) := WithLp.toLp 2 (ketPlusAll M ⊗ᵠ φ).vec
    let I_M : Matrix (QubitVec M) (QubitVec M) ℂ := 1
    let I_d : Matrix d d ℂ := 1
    have hZ_comm_H : ∀ i : Fin M, H.mat * (probeZ M i ⊗ₖ I_d) = (probeZ M i ⊗ₖ I_d) * H.mat := by
      intro i
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [H, weakMeasH, blockDiag, I_d, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        probeZ_apply, Matrix.one_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
      · by_cases hz : z₁ = z₂
        · subst hz
          rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
          · simp [mul_comm]
          · intro k _ hkx; simp [Ne.symm hkx]
          · simp
          · intro k _ hky; simp [hky]
          · simp
        · simp [hz]
      · intro z' _ hz'; refine Finset.sum_eq_zero fun _ _ => by simp [hz']
      · simp
      · intro z' _ hz'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hz']
      · simp
    have hZ_heis : ∀ i : Fin M, heis H 1 (probeZ M i ⊗ₖ I_d) = probeZ M i ⊗ₖ I_d := by
      intro i
      have hcomm_U : unitaryEvol H 1 * (probeZ M i ⊗ₖ I_d) =
          (probeZ M i ⊗ₖ I_d) * unitaryEvol H 1 := by
        have hU : (probeZ M i ⊗ₖ I_d) ∈ Matrix.unitaryGroup (QubitVec M × d) ℂ := by
          rw [Matrix.mem_unitaryGroup_iff']
          change (probeZ M i ⊗ₖ I_d)ᴴ * (probeZ M i ⊗ₖ I_d) = 1
          rw [Matrix.conjTranspose_kronecker, show (probeZ M i)ᴴ = probeZ M i from pauliMat_hermitian _,
            show I_dᴴ = I_d from Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
            show probeZ M i * probeZ M i = 1 from pauliMat_sq_one _, Matrix.one_mul, Matrix.one_kronecker_one]
        have hHconj : (probeZ M i ⊗ₖ I_d) * H.mat * (probeZ M i ⊗ₖ I_d)ᴴ = H.mat := by
          rw [Matrix.conjTranspose_kronecker, show (probeZ M i)ᴴ = probeZ M i from pauliMat_hermitian _,
            show I_dᴴ = I_d from Matrix.conjTranspose_one, ← hZ_comm_H i, Matrix.mul_assoc,
            ← Matrix.mul_kronecker_mul, show probeZ M i * probeZ M i = 1 from pauliMat_sq_one _, Matrix.one_mul,
            Matrix.one_kronecker_one, Matrix.mul_one]
        have heq := unitaryEvol_conj_unitary H (probeZ M i ⊗ₖ I_d) hU 1
        have hsub : unitaryEvol H 1 =
            (probeZ M i ⊗ₖ I_d) * unitaryEvol H 1 * (probeZ M i ⊗ₖ I_d)ᴴ := by
          rw [← heq]
          congr 1
          exact Subtype.ext hHconj.symm
        have hmul := congrArg (· * (probeZ M i ⊗ₖ I_d)) hsub
        have hu1 : (probeZ M i ⊗ₖ I_d)ᴴ * (probeZ M i ⊗ₖ I_d) = 1 :=
          (Matrix.mem_unitaryGroup_iff').mp hU
        simpa [Matrix.mul_assoc, hu1] using hmul
      unfold heis
      have hu : (unitaryEvol H 1)ᴴ * unitaryEvol H 1 = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H 1)
      rw [Matrix.mul_assoc, ← hcomm_U, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    have hcov : ∀ (i : Fin M) (t : ℝ),
        (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H t (I_M ⊗ₖ (R i).mat))).re =
          -(2 * lam) * ∫ s in (0 : ℝ)..t,
            (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
              heis H t (I_M ⊗ₖ (R i).mat))).im := by
      intro i t
      have hνH : (probeZ M i ⊗ₖ I_d).IsHermitian := by
        show (probeZ M i ⊗ₖ I_d)ᴴ = probeZ M i ⊗ₖ I_d
        rw [Matrix.conjTranspose_kronecker, show (probeZ M i)ᴴ = probeZ M i from pauliMat_hermitian _,
          Matrix.conjTranspose_one]
      have hPH : (probeY M i ⊗ₖ I_d).IsHermitian := by
        show (probeY M i ⊗ₖ I_d)ᴴ = probeY M i ⊗ₖ I_d
        rw [Matrix.conjTranspose_kronecker, show (probeY M i)ᴴ = probeY M i from pauliMat_hermitian _,
          Matrix.conjTranspose_one]
      have hAH : (I_M ⊗ₖ (R i).mat).IsHermitian := by
        show (I_M ⊗ₖ (R i).mat)ᴴ = I_M ⊗ₖ (R i).mat
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (R i).H]
      have hrel : (probeZ M i ⊗ₖ I_d) *ᵥ ψ.ofLp =
          Complex.I • ((probeY M i ⊗ₖ I_d) *ᵥ ψ.ofLp) := by
        ext ⟨z, x⟩
        have hvec : ∀ a b, ψ.ofLp (a, b) = (ketPlusAll M).vec a * φ.vec b := fun _ _ => rfl
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, I_d, Matrix.one_apply,
          Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul, hvec]
        have hsimp : ∀ (P : Matrix (QubitVec M) (QubitVec M) ℂ),
            ∑ a : QubitVec M, ∑ b : d, (P z a * (if x = b then (1 : ℂ) else 0)) * ((ketPlusAll M).vec a * φ.vec b) =
              (P *ᵥ (ketPlusAll M).vec) z * φ.vec x := by
          intro P
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single x]
          · simp [mul_assoc]
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        rw [hsimp (probeZ M i), hsimp (probeY M i), probeZ_mulVec_ketPlusAll M i]
        simp [mul_assoc]
      have hcommPA : (probeY M i ⊗ₖ I_d) * (I_M ⊗ₖ (R i).mat) =
          (I_M ⊗ₖ (R i).mat) * (probeY M i ⊗ₖ I_d) := by
        simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
      have hc := cov_identity_conserve H ψ hνH hPH hAH hrel hcommPA t
      rw [hc.1, hc.2]
      have hcomm_s : ∀ s : ℝ,
          Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) - heis H s (probeY M i ⊗ₖ I_d) * H.mat) =
            ((2 * lam : ℝ) : ℂ) • heis H s (probeX M i ⊗ₖ (R i).mat) := by
        intro s
        rw [heis_comm_H, weakMeasH_comm_probeY]
        unfold heis; simp only [Matrix.mul_smul, Matrix.smul_mul]
      have hint_eq : ∀ s : ℝ,
          (vecExpVal ψ ((Complex.I • (H.mat * heis H s (probeY M i ⊗ₖ I_d) -
            heis H s (probeY M i ⊗ₖ I_d) * H.mat)) * heis H t (I_M ⊗ₖ (R i).mat))).im =
          (2 * lam) * (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
            heis H t (I_M ⊗ₖ (R i).mat))).im := by
        intro s
        rw [hcomm_s s, Matrix.smul_mul, vecExpVal_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      simp_rw [hint_eq]
      rw [intervalIntegral.integral_const_mul]
      ring
    -- Energy conservation at `t = 1`
    have hH_const : heis H 1 H.mat = H.mat := by
      unfold heis
      have hu : (unitaryEvol H 1)ᴴ * unitaryEvol H 1 = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary H 1)
      rw [Matrix.mul_assoc, ← unitaryEvol_comm_H H 1, ← Matrix.mul_assoc, hu, Matrix.one_mul]
    have hF1 : (reducedDataState F R lam (MState.pure φ) 1).exp_val F =
        (vecExpVal ψ (heis H 1 (I_M ⊗ₖ F.mat))).re := by
      rw [← weakMeasState_exp_val_data]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
    have hF0 : (MState.pure φ).exp_val F = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      have h0 := (weakMeasState_exp_val_data F R lam (MState.pure φ) 0 F).symm
      have hred0 : reducedDataState F R lam (MState.pure φ) 0 = MState.pure φ := by
        apply MState.ext_m
        rw [reducedDataState_eq_avg]
        simp only [unitaryEvol_zero, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
        have hprod : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ((2 ^ M : ℕ) : ℂ) = 1 := by
          have hc : ((2 ^ M : ℕ) : ℂ) = ((2 ^ M : ℝ) : ℂ) := by push_cast; rfl
          rw [hc]; exact_mod_cast (one_div_mul_cancel h2)
        rw [hprod, one_smul]
      rw [← hred0, h0]
      unfold weakMeasState
      rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]
      simp [ψ, I_M]
    have hH_split : H.mat = I_M ⊗ₖ F.mat +
        ∑ i : Fin M, (lam : ℂ) • (probeZ M i ⊗ₖ (R i).mat) := weakMeasH_eq_sum F R lam
    have hheis_H : heis H 1 H.mat = heis H 1 (I_M ⊗ₖ F.mat) +
        ∑ i : Fin M, (lam : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat)) := by
      rw [hH_split]; unfold heis
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Finset.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hprod : probeZ M i ⊗ₖ (R i).mat = (probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (R i).mat) := by
        simp [I_M, I_d, ← Matrix.mul_kronecker_mul]
      rw [hprod]
      have hu : unitaryEvol H 1 * (unitaryEvol H 1)ᴴ = 1 :=
        (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H 1)
      calc (unitaryEvol H 1)ᴴ * ((probeZ M i ⊗ₖ I_d) * (I_M ⊗ₖ (R i).mat)) * unitaryEvol H 1
          = ((unitaryEvol H 1)ᴴ * (probeZ M i ⊗ₖ I_d) * unitaryEvol H 1) *
            ((unitaryEvol H 1)ᴴ * (I_M ⊗ₖ (R i).mat) * unitaryEvol H 1) := by
            symm; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (unitaryEvol H 1) (unitaryEvol H 1)ᴴ, hu, Matrix.one_mul]
        _ = (probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat) := by
            change heis H 1 (probeZ M i ⊗ₖ I_d) * _ = _
            rw [hZ_heis i]; rfl
    have hE := congrArg (fun A => (vecExpVal ψ A).re) hH_const
    have hE_lhs : (vecExpVal ψ (heis H 1 H.mat)).re =
        (vecExpVal ψ (heis H 1 (I_M ⊗ₖ F.mat))).re +
        lam * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat))).re := by
      rw [hheis_H, vecExpVal_add, Complex.add_re]
      congr 1
      have hsum_v : vecExpVal ψ (∑ i : Fin M, (lam : ℂ) • ((probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat))) =
          ∑ i : Fin M, (lam : ℂ) * vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat)) := by
        simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hsum_v, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.re_ofReal_mul lam _
    have hE_rhs : (vecExpVal ψ H.mat).re = (vecExpVal ψ (I_M ⊗ₖ F.mat)).re := by
      rw [hH_split, vecExpVal_add, Complex.add_re]
      have hsum0 : (vecExpVal ψ (∑ i : Fin M, (lam : ℂ) • (probeZ M i ⊗ₖ (R i).mat))).re = 0 := by
        have hsum_v : vecExpVal ψ (∑ i : Fin M, (lam : ℂ) • (probeZ M i ⊗ₖ (R i).mat)) =
            ∑ i : Fin M, (lam : ℂ) * vecExpVal ψ (probeZ M i ⊗ₖ (R i).mat) := by
          simp only [vecExpVal, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [hsum_v, Complex.re_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Complex.re_ofReal_mul]
        have hprod : probeZ M i ⊗ₖ (R i).mat = (probeZ M i ⊗ₖ I_d) * heis H 0 (I_M ⊗ₖ (R i).mat) := by
          simp [I_M, I_d, heis_zero, ← Matrix.mul_kronecker_mul]
        rw [hprod, hcov i 0]; simp
      rw [hsum0, add_zero]
    have hcont_im : ∀ i : Fin M, Continuous (fun s : ℝ =>
        (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) * heis H 1 (I_M ⊗ₖ (R i).mat))).im) := by
      intro i
      let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec M × d)
      let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec M × d)
      let _ : NormedAlgebra ℝ (Matrix (QubitVec M × d) (QubitVec M × d) ℂ) :=
        NormedAlgebra.restrictScalars ℝ ℂ _
      let L_lin : Matrix (QubitVec M × d) (QubitVec M × d) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun A => (vecExpVal ψ (A * heis H 1 (I_M ⊗ₖ (R i).mat))).im
          map_add' := fun A B => by simp [Matrix.add_mul, vecExpVal_add]
          map_smul' := fun r A => by
            simp only [RingHom.id_apply, smul_eq_mul]
            have hr : (r • A) * heis H 1 (I_M ⊗ₖ (R i).mat) =
                (r : ℂ) • (A * heis H 1 (I_M ⊗ₖ (R i).mat)) := by
              ext a b
              simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hr, vecExpVal_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero] }
      exact L_lin.toContinuousLinearMap.continuous.comp (continuous_heis H _)
    have hF_int : (reducedDataState F R lam (MState.pure φ) 1).exp_val F - (MState.pure φ).exp_val F =
        2 * lam ^ 2 * ∫ s in (0 : ℝ)..1,
          ∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
            heis H 1 (I_M ⊗ₖ (R i).mat))).im := by
      have hdiff : (reducedDataState F R lam (MState.pure φ) 1).exp_val F - (MState.pure φ).exp_val F =
          -lam * ∑ i : Fin M, (vecExpVal ψ ((probeZ M i ⊗ₖ I_d) * heis H 1 (I_M ⊗ₖ (R i).mat))).re := by
        rw [hF1, hF0]; linarith [hE, hE_lhs, hE_rhs]
      rw [hdiff]
      simp_rw [hcov _ 1, ← Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont_im i).intervalIntegrable 0 1)]
      ring
    -- Pointwise integrand bound `≤ W / 4`
    have hintegrand : ∀ s : ℝ,
        |∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
          heis H 1 (I_M ⊗ₖ (R i).mat))).im| ≤ W / 4 := by
      intro s
      let uvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
        WithLp.toLp 2 (heis H s (probeX M i ⊗ₖ (R i).mat) *ᵥ ψ.ofLp)
      let vvec : Fin M → EuclideanSpace ℂ (QubitVec M × d) := fun i =>
        WithLp.toLp 2 (heis H 1 (I_M ⊗ₖ (R i).mat) *ᵥ ψ.ofLp)
      have hu_sq : ∀ i : Fin M, ‖uvec i‖ ^ 2 = (reducedDataState F R lam (MState.pure φ) s).exp_val (R i ^ 2) := by
        intro i
        have hv := vecExpVal_conjTranspose_mul_self ψ (heis H s (probeX M i ⊗ₖ (R i).mat))
        have hsq : (heis H s (probeX M i ⊗ₖ (R i).mat))ᴴ * heis H s (probeX M i ⊗ₖ (R i).mat) =
            heis H s (I_M ⊗ₖ (R i ^ 2).mat) := by
          unfold heis
          have hu1 : unitaryEvol H s * (unitaryEvol H s)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H s)
          calc ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s)ᴴ *
                ((unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s)
              = (unitaryEvol H s)ᴴ * (probeX M i ⊗ₖ (R i).mat)ᴴ *
                (unitaryEvol H s * (unitaryEvol H s)ᴴ) * (probeX M i ⊗ₖ (R i).mat) * unitaryEvol H s := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            _ = (unitaryEvol H s)ᴴ * ((probeX M i ⊗ₖ (R i).mat)ᴴ * (probeX M i ⊗ₖ (R i).mat)) * unitaryEvol H s := by
                rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (unitaryEvol H s)ᴴ * (I_M ⊗ₖ (R i ^ 2).mat) * unitaryEvol H s := by
                rw [Matrix.conjTranspose_kronecker, show (probeX M i)ᴴ = probeX M i from pauliMat_hermitian _,
                  (R i).H, ← Matrix.mul_kronecker_mul, show probeX M i * probeX M i = 1 from pauliMat_sq_one _,
                  HermitianMat.mat_pow, sq]
        rw [hsq] at hv
        have hre := congrArg Complex.re hv
        simp only [Complex.ofReal_re] at hre
        rw [← hre, ← weakMeasState_exp_val_data]
        unfold weakMeasState; rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
      have hv_sq : ∀ i : Fin M, ‖vvec i‖ ^ 2 = (reducedDataState F R lam (MState.pure φ) 1).exp_val (R i ^ 2) := by
        intro i
        have hv := vecExpVal_conjTranspose_mul_self ψ (heis H 1 (I_M ⊗ₖ (R i).mat))
        have hsq : (heis H 1 (I_M ⊗ₖ (R i).mat))ᴴ * heis H 1 (I_M ⊗ₖ (R i).mat) =
            heis H 1 (I_M ⊗ₖ (R i ^ 2).mat) := by
          unfold heis
          have hu1 : unitaryEvol H 1 * (unitaryEvol H 1)ᴴ = 1 :=
            (Matrix.mem_unitaryGroup_iff).mp (unitaryEvol_unitary H 1)
          calc ((unitaryEvol H 1)ᴴ * (I_M ⊗ₖ (R i).mat) * unitaryEvol H 1)ᴴ *
                ((unitaryEvol H 1)ᴴ * (I_M ⊗ₖ (R i).mat) * unitaryEvol H 1)
              = (unitaryEvol H 1)ᴴ * (I_M ⊗ₖ (R i).mat)ᴴ *
                (unitaryEvol H 1 * (unitaryEvol H 1)ᴴ) * (I_M ⊗ₖ (R i).mat) * unitaryEvol H 1 := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            _ = (unitaryEvol H 1)ᴴ * ((I_M ⊗ₖ (R i).mat)ᴴ * (I_M ⊗ₖ (R i).mat)) * unitaryEvol H 1 := by
                rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (unitaryEvol H 1)ᴴ * (I_M ⊗ₖ (R i ^ 2).mat) * unitaryEvol H 1 := by
                rw [Matrix.conjTranspose_kronecker, show I_Mᴴ = I_M from Matrix.conjTranspose_one,
                  (R i).H, ← Matrix.mul_kronecker_mul, Matrix.one_mul, HermitianMat.mat_pow, sq]
        rw [hsq] at hv
        have hre := congrArg Complex.re hv
        simp only [Complex.ofReal_re] at hre
        rw [← hre, ← weakMeasState_exp_val_data]
        unfold weakMeasState; rw [← MState.pure_prod_pure, mstateConj_exp_val, trace_pure_mul]; rfl
      have hterm : ∀ i : Fin M,
          |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) * heis H 1 (I_M ⊗ₖ (R i).mat))).im| ≤
            ‖uvec i‖ * ‖vvec i‖ := by
        intro i
        have hH_u : (heis H s (probeX M i ⊗ₖ (R i).mat))ᴴ = heis H s (probeX M i ⊗ₖ (R i).mat) := by
          unfold heis
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.conjTranspose_kronecker, show (probeX M i)ᴴ = probeX M i from pauliMat_hermitian _,
            (R i).H, Matrix.mul_assoc]
        have hinner : vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) * heis H 1 (I_M ⊗ₖ (R i).mat)) =
            inner ℂ (uvec i) (vvec i) := by
          rw [vecExpVal_mul, hH_u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        rw [hinner]
        exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)
      have hW_s : ∑ i : Fin M, ‖uvec i‖ ^ 2 ≤ W / 4 := by
        simp_rw [hu_sq]; exact exp_val_sum_sq_le R hsum_le _
      have hW_1 : ∑ i : Fin M, ‖vvec i‖ ^ 2 ≤ W / 4 := by
        simp_rw [hv_sq]; exact exp_val_sum_sq_le R hsum_le _
      calc |∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
              heis H 1 (I_M ⊗ₖ (R i).mat))).im|
          ≤ ∑ i : Fin M, |(vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
              heis H 1 (I_M ⊗ₖ (R i).mat))).im| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin M, ‖uvec i‖ * ‖vvec i‖ := Finset.sum_le_sum fun i _ => hterm i
        _ ≤ Real.sqrt (∑ i : Fin M, ‖uvec i‖ ^ 2) * Real.sqrt (∑ i : Fin M, ‖vvec i‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Real.sqrt (W / 4) * Real.sqrt (W / 4) :=
            mul_le_mul (Real.sqrt_le_sqrt hW_s) (Real.sqrt_le_sqrt hW_1)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = W / 4 := Real.mul_self_sqrt (by positivity)
    rw [hF_int, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam ^ 2)]
    have habs_int :
        |∫ s in (0 : ℝ)..1, ∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
          heis H 1 (I_M ⊗ₖ (R i).mat))).im| ≤
        ∫ s in (0 : ℝ)..1, |∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
          heis H 1 (I_M ⊗ₖ (R i).mat))).im| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1) zero_le_one
          (f := fun s => ∑ i : Fin M, (vecExpVal ψ (heis H s (probeX M i ⊗ₖ (R i).mat) *
            heis H 1 (I_M ⊗ₖ (R i).mat))).im)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_finsetSum _ fun i _ => hcont_im i).abs.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun s _ => hintegrand s)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hmono
    have h2l : 0 ≤ 2 * lam ^ 2 := by positivity
    nlinarith [habs_int, hmono]
  -- Extend to mixed `ω` via spectral decomposition
  obtain ⟨p, φ, hp_nn, hp_sum, hω_decomp⟩ := mstate_spectral_decomp ω
  have h1_lin : (reducedDataState F R lam ω 1).exp_val F =
      ∑ k : d, p k * (reducedDataState F R lam (MState.pure (φ k)) 1).exp_val F := by
    have hmat : (reducedDataState F R lam ω 1).m =
        ∑ k : d, (p k : ℂ) • (reducedDataState F R lam (MState.pure (φ k)) 1).m := by
      rw [reducedDataState_eq_avg]; simp_rw [reducedDataState_eq_avg]
      ext x y
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hconj : (unitaryEvol (branchH F R lam z) 1 * ω.m * (unitaryEvol (branchH F R lam z) 1)ᴴ) x y =
          ∑ k : d, (p k : ℂ) * (unitaryEvol (branchH F R lam z) 1 * (MState.pure (φ k)).m *
            (unitaryEvol (branchH F R lam z) 1)ᴴ) x y := by
        rw [hω_decomp, Matrix.mul_sum, Finset.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [hconj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    change Complex.re ((reducedDataState F R lam ω 1).m * F.mat).trace = _
    rw [hmat, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
  have h0_lin : ω.exp_val F = ∑ k : d, p k * (MState.pure (φ k)).exp_val F := by
    change Complex.re (ω.m * F.mat).trace = _
    rw [hω_decomp, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl
  rw [h1_lin, h0_lin, ← Finset.sum_sub_distrib]
  calc |∑ k : d, (p k * (reducedDataState F R lam (MState.pure (φ k)) 1).exp_val F -
          p k * (MState.pure (φ k)).exp_val F)|
      ≤ ∑ k : d, |p k * ((reducedDataState F R lam (MState.pure (φ k)) 1).exp_val F -
          (MState.pure (φ k)).exp_val F)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => by rw [← mul_sub]
    _ = ∑ k : d, p k * |(reducedDataState F R lam (MState.pure (φ k)) 1).exp_val F -
          (MState.pure (φ k)).exp_val F| :=
        Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hp_nn k)]
    _ ≤ ∑ k : d, p k * (lam ^ 2 * W / 2) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpure (φ k)) (hp_nn k)
    _ = lam ^ 2 * W / 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Data state `ω^{(t)}` entering slot `t` (starting at `ω^{(0)} = ω`, evolving by one unread
    CountSketch/logical unit slot at each step). -/
def slotInputState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (ω : MState d) : ℕ → MState d
  | 0 => ω
  | t + 1 => reducedDataState F R lam (slotInputState F R lam ω t) 1

/-- Time-averaged data state `σ_t = ∫_0^1 ω^{(t)}_x dx` of slot `t`. -/
def slotReplayState {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (ω : MState d) (t : ℕ) : MState d :=
  replayState F R lam (slotInputState F R lam ω t)

/-- Overall multi-slot replay state `σ = L⁻¹ ∑_{t=0}^{L-1} σ_t` (`sec_pauli_sharp.tex` L40–41). -/
def multiSlotReplay {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (L : ℕ) (hL : 1 ≤ L) (ω : MState d) : MState d :=
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  mixMState (unifProb (α := Fin L)) (fun t : Fin L => slotReplayState F R lam ω t.val)

lemma multiSlotReplay_exp_val {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (L : ℕ) (hL : 1 ≤ L) (ω : MState d) (A : HermitianMat d ℂ) :
    (multiSlotReplay F R lam L hL ω).exp_val A =
      (L : ℝ)⁻¹ * ∑ t : Fin L, (slotReplayState F R lam ω t.val).exp_val A := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  unfold multiSlotReplay
  rw [mixMState_exp_val]
  simp [unifProb, ProbDistribution.mk', ← Finset.mul_sum]

private lemma sum_fin_val_real : ∀ L : ℕ,
    ∑ t : Fin L, (t.val : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2
  | 0 => by simp
  | L + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [sum_fin_val_real L]
      ring

/-- **Multi-slot field conservation (`eq:two-circuits`, right half):**
    `|Tr((σ - ω) F)| ≤ u^2 W` when `λ = 2 u / √L` and `∑_i R_i^2 ≤ (W / 4) I`. -/
theorem hashed_field_bound {M L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    {u W lam : ℝ} (hW : 0 ≤ W) (hL : 1 ≤ L)
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (ω : MState d) :
    |(multiSlotReplay F R lam L hL ω).exp_val F - ω.exp_val F| ≤ u ^ 2 * W := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hslot_in : ∀ t : ℕ,
      |(slotInputState F R lam ω t).exp_val F - ω.exp_val F| ≤ (t : ℝ) * (lam ^ 2 * W / 2) := by
    intro t
    induction t with
    | zero => simp [slotInputState]
    | succ t ih =>
        have hstep := reducedDataState_one_field_bound F R lam hW hsum_le (slotInputState F R lam ω t)
        have htri : |(slotInputState F R lam ω (t + 1)).exp_val F - ω.exp_val F| ≤
            |(slotInputState F R lam ω (t + 1)).exp_val F - (slotInputState F R lam ω t).exp_val F| +
            |(slotInputState F R lam ω t).exp_val F - ω.exp_val F| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((slotInputState F R lam ω (t + 1)).exp_val F - (slotInputState F R lam ω t).exp_val F)
            ((slotInputState F R lam ω t).exp_val F - ω.exp_val F)
        push_cast
        dsimp only [slotInputState] at htri ⊢
        linarith
  have hslot_rep : ∀ t : ℕ,
      |(slotReplayState F R lam ω t).exp_val F - ω.exp_val F| ≤
        lam ^ 2 * W / 4 + (t : ℝ) * (lam ^ 2 * W / 2) := by
    intro t
    have hcons := lem_conservation_field F R lam (slotInputState F R lam ω t)
    have hvar_le : ∑ i : Fin M,
        ((slotReplayState F R lam ω t).exp_val (R i ^ 2) -
          ((slotReplayState F R lam ω t).exp_val (R i)) ^ 2) ≤ W / 4 := by
      calc ∑ i : Fin M, ((slotReplayState F R lam ω t).exp_val (R i ^ 2) -
              ((slotReplayState F R lam ω t).exp_val (R i)) ^ 2)
          ≤ ∑ i : Fin M, (slotReplayState F R lam ω t).exp_val (R i ^ 2) :=
            Finset.sum_le_sum fun i _ => by linarith [sq_nonneg ((slotReplayState F R lam ω t).exp_val (R i))]
        _ ≤ W / 4 := exp_val_sum_sq_le R hsum_le _
    have hwithin : |(slotReplayState F R lam ω t).exp_val F - (slotInputState F R lam ω t).exp_val F| ≤
        lam ^ 2 * W / 4 := by
      have h1 : lam ^ 2 * ∑ i : Fin M,
          ((slotReplayState F R lam ω t).exp_val (R i ^ 2) -
            ((slotReplayState F R lam ω t).exp_val (R i)) ^ 2) ≤ lam ^ 2 * (W / 4) :=
        mul_le_mul_of_nonneg_left hvar_le (sq_nonneg lam)
      dsimp only [slotReplayState] at h1 ⊢
      linarith
    have htri : |(slotReplayState F R lam ω t).exp_val F - ω.exp_val F| ≤
        |(slotReplayState F R lam ω t).exp_val F - (slotInputState F R lam ω t).exp_val F| +
        |(slotInputState F R lam ω t).exp_val F - ω.exp_val F| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        ((slotReplayState F R lam ω t).exp_val F - (slotInputState F R lam ω t).exp_val F)
        ((slotInputState F R lam ω t).exp_val F - ω.exp_val F)
    linarith [hslot_in t]
  rw [multiSlotReplay_exp_val]
  have hdiff : (L : ℝ)⁻¹ * (∑ t : Fin L, (slotReplayState F R lam ω t.val).exp_val F) - ω.exp_val F =
      (L : ℝ)⁻¹ * ∑ t : Fin L, ((slotReplayState F R lam ω t.val).exp_val F - ω.exp_val F) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
  calc (L : ℝ)⁻¹ * |∑ t : Fin L, ((slotReplayState F R lam ω t.val).exp_val F - ω.exp_val F)|
      ≤ (L : ℝ)⁻¹ * ∑ t : Fin L, |(slotReplayState F R lam ω t.val).exp_val F - ω.exp_val F| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL_pos.le)
    _ ≤ (L : ℝ)⁻¹ * ∑ t : Fin L, (lam ^ 2 * W / 4 + (t.val : ℝ) * (lam ^ 2 * W / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hslot_rep t.val) (inv_nonneg.mpr hL_pos.le)
    _ = lam ^ 2 * W * (L : ℝ) / 4 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, sum_fin_val_real L]
        field_simp [hL_pos.ne']
        ring
    _ = u ^ 2 * W := by
        rw [hlam, div_pow, Real.sq_sqrt hL_pos.le]
        field_simp [hL_pos.ne']
        ring

/-! ### Physical CountSketch Bin Measurement POVM, Kraus Operators, and Multi-Slot Law -/

/-- Single-qubit `X`-eigenstates `|±⟩` (`b = 0 ↦ |+⟩`, `b = 1 ↦ |-⟩`). -/
def ketX1 (b : Qubit) : Qubit → ℂ :=
  if b = 0 then ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  else ![((1 / Real.sqrt 2 : ℝ) : ℂ), -((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- `X`-basis rank-1 projector `|±⟩⟨±| = (I ± X) / 2` on one qubit. -/
def projX1 (b : Qubit) : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a c => ketX1 b a * star (ketX1 b c)

lemma projX1_sum : projX1 0 + projX1 1 = 1 := by
  ext a c
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) h2
    rw [sq]; simpa [one_div] using h2c
  fin_cases a <;> fin_cases c <;>
    simp [projX1, ketX1, ← sq] <;> linear_combination 2 * h2inv

lemma Qubit_Y_mul_projY1 (b : Qubit) :
    (Qubit.Y : Matrix Qubit Qubit ℂ) * projY1 b = (qubitSign b : ℂ) • projY1 b := by
  ext a c
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases b <;> fin_cases a <;> fin_cases c <;>
    simp [Qubit.Y, projY1, ketY1, qubitSign, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq, hI3]

lemma projX1_mulVec_hadamard (b p : Qubit) :
    projX1 b *ᵥ (fun z : Qubit => (qubitSign (z * p) : ℂ)) =
      if b = p then (fun z : Qubit => (qubitSign (z * p) : ℂ)) else 0 := by
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    have h2c : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
      simpa [Complex.ofReal_mul] using congrArg (fun r : ℝ => (r : ℂ)) h2
    rw [sq]; simpa [one_div] using h2c
  ext z
  fin_cases b <;> fin_cases p <;> fin_cases z <;>
    simp [projX1, ketX1, qubitSign, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sq] <;>
    first | linear_combination 2 * h2inv | linear_combination -2 * h2inv

/-- Product measurement ket on `4k` bin qubits: `Y`-eigenstate `|o_c⟩_Y` on the `3k` `Y`-bins
    (`c < 3k`) and `X`-eigenstate `|o_c⟩_X` on the `k` counter bins (`3k ≤ c < 4k`). -/
def binMeasKet (k : ℕ) (o : QubitVec (4 * k)) : QubitVec (4 * k) → ℂ :=
  fun z => ∏ c : Fin (4 * k), if c.val < 3 * k then ketY1 (o c) (z c) else ketX1 (o c) (z c)

/-- Rank-1 bin-measurement projector `|o⟩⟨o|` on `QubitVec (4 * k)`. -/
def binMeasProj (k : ℕ) (o : QubitVec (4 * k)) : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ :=
  Matrix.of fun z₁ z₂ => binMeasKet k o z₁ * star (binMeasKet k o z₂)

lemma binMeasProj_eq_prod (k : ℕ) (o z₁ z₂ : QubitVec (4 * k)) :
    binMeasProj k o z₁ z₂ =
      ∏ c : Fin (4 * k), if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c) := by
  simp only [binMeasProj, binMeasKet, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => by split_ifs <;> rfl

lemma binMeasProj_sum (k : ℕ) : ∑ o : QubitVec (4 * k), binMeasProj k o = 1 := by
  ext z₁ z₂
  simp only [Matrix.sum_apply, binMeasProj_eq_prod]
  have hprod : (∑ o : QubitVec (4 * k), ∏ c : Fin (4 * k),
      if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c)) =
      ∏ c : Fin (4 * k), ∑ b : Qubit,
        if c.val < 3 * k then projY1 b (z₁ c) (z₂ c) else projX1 b (z₁ c) (z₂ c) := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (c : Fin (4 * k)) (b : Qubit) =>
        if c.val < 3 * k then projY1 b (z₁ c) (z₂ c) else projX1 b (z₁ c) (z₂ c))).symm
  rw [hprod]
  have h1 : ∀ c : Fin (4 * k),
      (∑ b : Qubit, if c.val < 3 * k then projY1 b (z₁ c) (z₂ c) else projX1 b (z₁ c) (z₂ c)) =
        (1 : Matrix Qubit Qubit ℂ) (z₁ c) (z₂ c) := by
    intro c
    by_cases hc : c.val < 3 * k
    · simp only [hc, ↓reduceIte, Fin.sum_univ_two, ← Matrix.add_apply, projY1_sum]
    · simp only [hc, ↓reduceIte, Fin.sum_univ_two, ← Matrix.add_apply, projX1_sum]
  simp_rw [h1]
  by_cases hz : z₁ = z₂
  · subst hz; simp
  · simp only [Matrix.one_apply, hz, ↓reduceIte]
    have hex : ∃ c : Fin (4 * k), z₁ c ≠ z₂ c := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    rcases hex with ⟨c, hc⟩
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

private lemma binMeasProj_conjTranspose (k : ℕ) (o : QubitVec (4 * k)) :
    (binMeasProj k o)ᴴ = binMeasProj k o := by
  ext z₁ z₂; simp [binMeasProj, Matrix.conjTranspose_apply, star_mul', mul_comm]

/-- Genuine joint `Y`/`X` bin measurement POVM on the `4k` physical bin qubits (tensor `I_d`). -/
def binMeasPOVM (k : ℕ) (d : Type) [Fintype d] [DecidableEq d] :
    POVM (QubitVec (4 * k)) (QubitVec (4 * k) × d) where
  mats o := mkHerm (binMeasProj k o) (binMeasProj_conjTranspose k o) ⊗ₖ (1 : HermitianMat d ℂ)
  nonneg o := by
    rw [HermitianMat.zero_le_iff]
    have hpsd : (binMeasProj k o).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨binMeasProj_conjTranspose k o, fun v => ?_⟩
      have hval : star v ⬝ᵥ (binMeasProj k o *ᵥ v) =
          star (∑ z : QubitVec (4 * k), star (binMeasKet k o z) * v z) *
            (∑ z : QubitVec (4 * k), star (binMeasKet k o z) * v z) := by
        simp only [dotProduct, Matrix.mulVec, binMeasProj, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
      rw [hval, mul_comm, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
    exact hpsd.kronecker Matrix.PosSemidef.one
  normalized := by
    apply Subtype.ext
    change (∑ o : QubitVec (4 * k),
        (mkHerm (binMeasProj k o) (binMeasProj_conjTranspose k o) ⊗ₖ (1 : HermitianMat d ℂ))).mat =
      (1 : HermitianMat (QubitVec (4 * k) × d) ℂ).mat
    rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    ext ⟨z₁, x⟩ ⟨z₂, y⟩
    simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, mkHerm_mat, HermitianMat.mat_one,
      Matrix.kroneckerMap_apply]
    rw [← Finset.sum_mul, ← Matrix.sum_apply]
    change (∑ o : QubitVec (4 * k), binMeasProj k o) z₁ z₂ * (1 : Matrix d d ℂ) x y = _
    rw [binMeasProj_sum]
    by_cases hz : z₁ = z₂ <;> by_cases hxy : x = y <;> simp [hz, hxy, Matrix.one_apply]

/-- Number `J'` of counter bins (`3k ≤ c < 4k`) with outcome `X = -1` (`o c = 1`). -/
def oddCountersOfOutcome (k : ℕ) (o : QubitVec (4 * k)) : ℕ :=
  (Finset.univ.filter fun c : Fin (4 * k) => 3 * k ≤ c.val ∧ o c = 1).card

/-- Counter-weighted diagonal-in-`X` operator `∑_o f(J'(o)) |o⟩⟨o|` on `QubitVec (4 * k)`. -/
def counterMeasOp (k : ℕ) (f : ℕ → ℝ) : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ :=
  ∑ o : QubitVec (4 * k), (f (oddCountersOfOutcome k o) : ℂ) • binMeasProj k o

/-- Weighted `Y`-bin measurement operator `∑_o o_{b₀} f(J'(o)) |o⟩⟨o|` for `b₀ < 3k`. -/
def weightedYBinOp (k : ℕ) (b₀ : Fin (4 * k)) (f : ℕ → ℝ) :
    Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ :=
  ∑ o : QubitVec (4 * k), ((qubitSign (o b₀) * f (oddCountersOfOutcome k o) : ℝ) : ℂ) • binMeasProj k o

lemma weightedYBinOp_eq_mul (k : ℕ) (b₀ : Fin (4 * k)) (hb₀ : b₀.val < 3 * k) (f : ℕ → ℝ) :
    weightedYBinOp k b₀ f = probeY (4 * k) b₀ * counterMeasOp k f := by
  unfold weightedYBinOp counterMeasOp
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Matrix.mul_smul]
  have hY : probeY (4 * k) b₀ * binMeasProj k o = (qubitSign (o b₀) : ℂ) • binMeasProj k o := by
    ext z₁ z₂
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, probeY, pauliMat_apply,
      binMeasProj_eq_prod]
    have hprod :
        (∑ z : QubitVec (4 * k),
          (∏ c : Fin (4 * k), pauli1Mat (probePauli (4 * k) b₀ .Y c) (z₁ c) (z c)) *
          (∏ c : Fin (4 * k), if c.val < 3 * k then projY1 (o c) (z c) (z₂ c) else projX1 (o c) (z c) (z₂ c))) =
        ∏ c : Fin (4 * k), ∑ a : Qubit,
          pauli1Mat (probePauli (4 * k) b₀ .Y c) (z₁ c) a *
            (if c.val < 3 * k then projY1 (o c) a (z₂ c) else projX1 (o c) a (z₂ c)) := by
      simp_rw [← Finset.prod_mul_distrib]
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (c : Fin (4 * k)) (a : Qubit) =>
          pauli1Mat (probePauli (4 * k) b₀ .Y c) (z₁ c) a *
            (if c.val < 3 * k then projY1 (o c) a (z₂ c) else projX1 (o c) a (z₂ c)))).symm
    rw [hprod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀), ← mul_assoc]
    have hrest :
        (∏ c ∈ Finset.univ.erase b₀, ∑ a : Qubit,
          pauli1Mat (probePauli (4 * k) b₀ .Y c) (z₁ c) a *
            (if c.val < 3 * k then projY1 (o c) a (z₂ c) else projX1 (o c) a (z₂ c))) =
        (∏ c ∈ Finset.univ.erase b₀,
          if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c)) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hne : c ≠ b₀ := Finset.ne_of_mem_erase hc
      simp only [probePauli, hne, ↓reduceIte, pauli1Mat]
      rw [Finset.sum_eq_single (z₁ c)]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    rw [hrest]
    congr 1
    simp only [probePauli, ↓reduceIte, pauli1Mat, hb₀]
    simpa [Matrix.mul_apply] using congrFun₂ (Qubit_Y_mul_projY1 (o b₀)) (z₁ b₀) (z₂ b₀)
  rw [hY, smul_smul]
  congr 1; push_cast; ring

lemma counterMeasOp_mulVec_Xbasis (k : ℕ) (f : ℕ → ℝ) (p : QubitVec (4 * k)) :
    counterMeasOp k f *ᵥ (hadamardAll (4 * k) *ᵥ Pi.single p 1) =
      (f (oddCountersOfOutcome k p) : ℂ) • (hadamardAll (4 * k) *ᵥ Pi.single p 1) := by
  have hv_eq : hadamardAll (4 * k) *ᵥ Pi.single (M := fun _ => ℂ) p (1 : ℂ) =
      fun z => (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
        ∏ c : Fin (4 * k), (qubitSign (z c * p c) : ℂ) := by
    ext z
    simp only [Matrix.mulVec, dotProduct, hadamardAll, Matrix.of_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hq; simp [Pi.single_eq_of_ne hq]
    · simp
  have hper_o : ∀ o : QubitVec (4 * k),
      (f (oddCountersOfOutcome k o) : ℂ) • (binMeasProj k o *ᵥ (hadamardAll (4 * k) *ᵥ Pi.single p 1)) =
      (f (oddCountersOfOutcome k p) : ℂ) • (binMeasProj k o *ᵥ (hadamardAll (4 * k) *ᵥ Pi.single p 1)) := by
    intro o
    by_cases hmatch : ∀ c : Fin (4 * k), 3 * k ≤ c.val → o c = p c
    · have hcnt : oddCountersOfOutcome k o = oddCountersOfOutcome k p := by
        unfold oddCountersOfOutcome
        congr 1; ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hc, h1⟩
        · exact ⟨hc, by rw [← hmatch c hc]; exact h1⟩
        · exact ⟨hc, by rw [hmatch c hc]; exact h1⟩
      rw [hcnt]
    · push Not at hmatch
      rcases hmatch with ⟨c₀, hc₀_ge, hc₀_ne⟩
      have hzero : binMeasProj k o *ᵥ (hadamardAll (4 * k) *ᵥ Pi.single p 1) = 0 := by
        ext z₁
        rw [hv_eq]
        simp only [Matrix.mulVec, dotProduct, binMeasProj_eq_prod, Pi.zero_apply]
        have hfact :
            (∑ z₂ : QubitVec (4 * k),
              (∏ c : Fin (4 * k), if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c)) *
              ((((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) * ∏ c : Fin (4 * k), (qubitSign (z₂ c * p c) : ℂ))) =
            (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
              ∏ c : Fin (4 * k), ∑ a : Qubit,
                (if c.val < 3 * k then projY1 (o c) (z₁ c) a else projX1 (o c) (z₁ c) a) *
                  (qubitSign (a * p c) : ℂ) := by
          have hpull : ∀ z₂ : QubitVec (4 * k),
              (∏ c : Fin (4 * k), if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c)) *
              ((((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) * ∏ c : Fin (4 * k), (qubitSign (z₂ c * p c) : ℂ)) =
              (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
                ∏ c : Fin (4 * k),
                  (if c.val < 3 * k then projY1 (o c) (z₁ c) (z₂ c) else projX1 (o c) (z₁ c) (z₂ c)) *
                    (qubitSign (z₂ c * p c) : ℂ) := by
            intro z₂; rw [Finset.prod_mul_distrib]; ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          simpa [Fintype.piFinset_univ] using
            (Fintype.prod_sum (fun (c : Fin (4 * k)) (a : Qubit) =>
              (if c.val < 3 * k then projY1 (o c) (z₁ c) a else projX1 (o c) (z₁ c) a) *
                (qubitSign (a * p c) : ℂ))).symm
        rw [hfact]
        have hc₀_not_lt : ¬ (c₀.val < 3 * k) := by omega
        have hfactor0 :
            (∑ a : Qubit, (if c₀.val < 3 * k then projY1 (o c₀) (z₁ c₀) a else projX1 (o c₀) (z₁ c₀) a) *
              (qubitSign (a * p c₀) : ℂ)) = 0 := by
          simp only [hc₀_not_lt, ↓reduceIte]
          have h1 := congrFun (projX1_mulVec_hadamard (o c₀) (p c₀)) (z₁ c₀)
          simpa [Matrix.mulVec, dotProduct, hc₀_ne] using h1
        rw [Finset.prod_eq_zero (Finset.mem_univ c₀) hfactor0, mul_zero]
      rw [hzero, smul_zero, smul_zero]
  unfold counterMeasOp
  rw [Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, hper_o, ← Finset.smul_sum, ← Matrix.sum_mulVec, binMeasProj_sum,
    Matrix.one_mulVec]

/-- **Exact pullback of the CountSketch `Y`-bin / counter observable (`sec_pauli_sharp.tex` L65–72):**
    For `(b i).val < 3k`,
    `V_b† (Z_i^{virt} ⊗ weightedYBinOp k (b i) (psi k)) V_b = Y_i^{log} * D_{b, i}`,
    where `D_{b, i}` is diagonal in the logical `X`-basis with eigenvalue
    `signedCorrection i (b i) (fun r => b r.1) S` on `|S⟩_X`. -/
theorem countSketch_pullback_weightedYBin {M k : ℕ} (b : Fin M → Fin (4 * k))
    (i : Fin M) (hb : (b i).val < 3 * k) :
    (countSketchIso k M b)ᴴ * (probeZ M i ⊗ₖ weightedYBinOp k (b i) (psi k)) * countSketchIso k M b =
      probeY M i * (hadamardAll M *
        Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (b i) (fun r => b r.1) S : ℂ)) *
        hadamardAll M) := by
  let Lmat := (countSketchIso k M b)ᴴ * (probeZ M i ⊗ₖ weightedYBinOp k (b i) (psi k)) * countSketchIso k M b
  let Rmat := probeY M i * (hadamardAll M *
        Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (b i) (fun r => b r.1) S : ℂ)) *
        hadamardAll M)
  have hcol : ∀ S : QubitVec M,
      Lmat *ᵥ (hadamardAll M *ᵥ Pi.single S 1) = Rmat *ᵥ (hadamardAll M *ᵥ Pi.single S 1) := by
    intro S
    have hsplit_op : (probeZ M i ⊗ₖ weightedYBinOp k (b i) (psi k)) =
        (probeZ M i ⊗ₖ probeY (4 * k) (b i)) *
          ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ counterMeasOp k (psi k)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, weightedYBinOp_eq_mul k (b i) hb (psi k)]
    have hcnt_eq : oddCountersOfOutcome k (binParity b S) =
        otherOddCounterCount i (fun r => b r.1) S := by
      unfold oddCountersOfOutcome otherOddCounterCount
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hc => ?_
      have hpar : binParity b S c = otherBinParity i (fun r => b r.1) S c := by
        unfold binParity otherBinParity
        have hbi_ne : b i ≠ c := by intro h; rw [h] at hb; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [hbi_ne, ↓reduceIte, zero_add]
        exact Finset.sum_subtype (Finset.univ.erase i) (p := fun r : Fin M => r ≠ i)
          (fun x => by simp) (fun r => if b r = c then S r else 0)
      rw [hpar]
    have hstep1 :
        ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ counterMeasOp k (psi k)) *ᵥ
          (countSketchIso k M b *ᵥ (hadamardAll M *ᵥ Pi.single S 1)) =
        (psi k (otherOddCounterCount i (fun r => b r.1) S) : ℂ) •
          (countSketchIso k M b *ᵥ (hadamardAll M *ᵥ Pi.single S 1)) := by
      rw [countSketchIso_X_basis_action k M b S]
      have hkron_vec :
          (hadamardAll M ⊗ₖ hadamardAll (4 * k)) *ᵥ Pi.single (M := fun _ => ℂ) (S, binParity b S) (1 : ℂ) =
          fun p => (hadamardAll M *ᵥ Pi.single (M := fun _ => ℂ) S 1) p.1 *
            (hadamardAll (4 * k) *ᵥ Pi.single (M := fun _ => ℂ) (binParity b S) 1) p.2 := by
        ext ⟨g, z_bin⟩
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (S, binParity b S), Finset.sum_eq_single S,
          Finset.sum_eq_single (binParity b S)]
        · simp [Matrix.kroneckerMap_apply]
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · simp
        · intro q _ hq; simp [Pi.single_eq_of_ne hq]
        · simp
        · intro p _ hp; simp [Pi.single_eq_of_ne hp]
        · simp
      rw [hkron_vec]
      set v1 : QubitVec M → ℂ := hadamardAll M *ᵥ Pi.single (M := fun _ => ℂ) S 1
      set v2 : QubitVec (4 * k) → ℂ := hadamardAll (4 * k) *ᵥ Pi.single (M := fun _ => ℂ) (binParity b S) 1
      ext ⟨g, z_bin⟩
      change ∑ p : QubitVec M × QubitVec (4 * k),
          (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ counterMeasOp k (psi k)) (g, z_bin) p) *
            (v1 p.1 * v2 p.2) =
        (psi k (otherOddCounterCount i (fun r => b r.1) S) : ℂ) * (v1 g * v2 z_bin)
      rw [Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte, one_mul]
        have hpull :
            ∑ zb : QubitVec (4 * k), counterMeasOp k (psi k) z_bin zb * (v1 g * v2 zb) =
              v1 g * (counterMeasOp k (psi k) *ᵥ v2) z_bin := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun zb _ => by ring
        rw [hpull]
        have hact : (counterMeasOp k (psi k) *ᵥ v2) z_bin =
            (psi k (oddCountersOfOutcome k (binParity b S)) : ℂ) * v2 z_bin := by
          have h := congrFun (counterMeasOp_mulVec_Xbasis k (psi k) (binParity b S)) z_bin
          exact h
        rw [hact, hcnt_eq]; ring
      · intro g' _ hg'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hg']
      · simp
    have hpar_b : ∑ r ∈ Finset.univ.filter (fun r : Fin M => r ≠ i ∧ b r = b i), S r =
        otherBinParity i (fun r => b r.1) S (b i) := by
      unfold otherBinParity
      rw [Finset.sum_filter]
      symm
      calc ∑ r : {r : Fin M // r ≠ i}, (if b r.1 = b i then S r.1 else 0)
          = ∑ r ∈ Finset.univ.erase i, (if b r = b i then S r else 0) :=
            (Finset.sum_subtype (Finset.univ.erase i) (p := fun r : Fin M => r ≠ i)
              (fun x => by simp) (fun r => if b r = b i then S r else 0)).symm
        _ = ∑ r : Fin M, (if r ≠ i ∧ b r = b i then S r else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun r hr => by simp [Finset.ne_of_mem_erase hr]
    let Sset := Finset.univ.filter fun r : Fin M => r ≠ i ∧ b r = b i
    have hXsub_act :
        pauliXSubset Sset *ᵥ (hadamardAll M *ᵥ Pi.single S 1) =
        (qubitSign (otherBinParity i (fun r => b r.1) S (b i)) : ℂ) •
          (hadamardAll M *ᵥ Pi.single S 1) := by
      have hconj := hadamardAll_conj_pauliXSubset Sset
      have hmul : pauliXSubset Sset * hadamardAll M =
          hadamardAll M * Matrix.diagonal (fun t : QubitVec M =>
            (qubitSign (∑ r ∈ Sset, t r) : ℂ)) := by
        calc pauliXSubset Sset * hadamardAll M
            = (hadamardAll M * hadamardAll M) * pauliXSubset Sset * hadamardAll M := by
              rw [hadamardAll_mul_self, Matrix.one_mul]
          _ = hadamardAll M * (hadamardAll M * pauliXSubset Sset * hadamardAll M) := by
              simp only [Matrix.mul_assoc]
          _ = hadamardAll M * Matrix.diagonal _ := by rw [hconj]
      rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec]
      have hdiag : Matrix.diagonal (fun t : QubitVec M =>
            (qubitSign (∑ r ∈ Sset, t r) : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) S 1 =
          (qubitSign (otherBinParity i (fun r => b r.1) S (b i)) : ℂ) • Pi.single (M := fun _ => ℂ) S 1 := by
        ext t
        by_cases ht : t = S
        · subst ht; simp [Matrix.mulVec_diagonal, Sset, hpar_b]
        · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne ht]
      rw [hdiag, Matrix.mulVec_smul]
    calc Lmat *ᵥ (hadamardAll M *ᵥ Pi.single S 1)
        = (countSketchIso k M b)ᴴ *ᵥ ((probeZ M i ⊗ₖ probeY (4 * k) (b i)) *ᵥ
            (((1 : Matrix (QubitVec M) (QubitVec M) ℂ) ⊗ₖ counterMeasOp k (psi k)) *ᵥ
              (countSketchIso k M b *ᵥ (hadamardAll M *ᵥ Pi.single S 1)))) := by
          dsimp [Lmat]; rw [hsplit_op]
          simp only [← Matrix.mulVec_mulVec]
      _ = (psi k (otherOddCounterCount i (fun r => b r.1) S) : ℂ) •
            ((countSketchIso k M b)ᴴ *ᵥ (((probeZ M i ⊗ₖ probeY (4 * k) (b i)) * countSketchIso k M b) *ᵥ
              (hadamardAll M *ᵥ Pi.single S 1))) := by
          rw [hstep1, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Matrix.mulVec_mulVec (hadamardAll M *ᵥ Pi.single S 1)
              (probeZ M i ⊗ₖ probeY (4 * k) (b i)) (countSketchIso k M b)]
      _ = (psi k (otherOddCounterCount i (fun r => b r.1) S) : ℂ) •
            (((countSketchIso k M b)ᴴ * countSketchIso k M b) *ᵥ
              (probeY M i *ᵥ (pauliXSubset Sset *ᵥ (hadamardAll M *ᵥ Pi.single S 1)))) := by
          rw [countSketchIso_intertwine_ZY k M b i]
          simp only [Matrix.mulVec_mulVec, Sset, Matrix.mul_assoc]
      _ = (signedCorrection i (b i) (fun r => b r.1) S : ℂ) •
            (probeY M i *ᵥ (hadamardAll M *ᵥ Pi.single S 1)) := by
          rw [countSketchIso_isometry, Matrix.one_mulVec, hXsub_act, Matrix.mulVec_smul, smul_smul]
          unfold signedCorrection; push_cast; rw [mul_comm]
      _ = Rmat *ᵥ (hadamardAll M *ᵥ Pi.single S 1) := by
          dsimp [Rmat]
          have hdiag : Matrix.diagonal (fun t : QubitVec M =>
                (signedCorrection i (b i) (fun r => b r.1) t : ℂ)) *ᵥ Pi.single (M := fun _ => ℂ) S 1 =
              (signedCorrection i (b i) (fun r => b r.1) S : ℂ) • Pi.single (M := fun _ => ℂ) S 1 := by
            ext t
            by_cases ht : t = S
            · subst ht; simp [Matrix.mulVec_diagonal]
            · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne ht]
          calc (signedCorrection i (b i) (fun r => b r.1) S : ℂ) •
                (probeY M i *ᵥ (hadamardAll M *ᵥ Pi.single S 1))
              = probeY M i *ᵥ (hadamardAll M *ᵥ
                  ((signedCorrection i (b i) (fun r => b r.1) S : ℂ) • Pi.single (M := fun _ => ℂ) S 1)) := by
                rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
            _ = probeY M i *ᵥ (hadamardAll M *ᵥ
                  (Matrix.diagonal (fun t : QubitVec M => (signedCorrection i (b i) (fun r => b r.1) t : ℂ)) *ᵥ
                    ((hadamardAll M * hadamardAll M) *ᵥ Pi.single (M := fun _ => ℂ) S 1))) := by
                rw [hadamardAll_mul_self, Matrix.one_mulVec, hdiag]
            _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- Two matrices agreeing on the Hadamard basis `hadamardAll M *ᵥ e_S` are equal.
  have hmul_H : Lmat * hadamardAll M = Rmat * hadamardAll M := by
    ext x S
    have h1 := congrFun (hcol S) x
    have hcol_eq : ∀ (A : Matrix (QubitVec M) (QubitVec M) ℂ),
        (A *ᵥ (hadamardAll M *ᵥ Pi.single (M := fun _ => ℂ) S 1)) x = (A * hadamardAll M) x S := by
      intro A
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single S]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · simp
    rwa [hcol_eq Lmat, hcol_eq Rmat] at h1
  calc Lmat = (Lmat * hadamardAll M) * hadamardAll M := by
        rw [Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]
    _ = (Rmat * hadamardAll M) * hadamardAll M := by rw [hmul_H]
    _ = Rmat := by rw [Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]

/-- Kraus operator `K_{b, g, o} : Matrix d d ℂ` on data space `d` for a single physical
    CountSketch slot with hash `(b, g)` and `4k`-bin measurement outcome `o`. -/
def slotKraus {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)) : Matrix d d ℂ :=
  ∑ z_bin : QubitVec (4 * k),
    (star (binMeasKet k o z_bin) * (ketPlusAll (4 * k)).vec z_bin) •
      unitaryEvol (hashedBranchH F R lam b g z_bin) 1

lemma slotKraus_born_prob {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)) (ρ : MState d) :
    ((binMeasPOVM k d).measure
      (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) 1) (unitaryEvol_unitary _ 1)
        (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)) o : ℝ) =
      (slotKraus F R lam b g o * ρ.m * (slotKraus F R lam b g o)ᴴ).trace.re := by
  have hU : unitaryEvol (hashedSlotHam F R lam b g) 1 =
      blockDiag (fun z_bin => unitaryEvol (hashedBranchH F R lam b g z_bin) 1) :=
    unitaryEvol_blockDiag (hashedBranchH F R lam b g) 1
  change Complex.re ((((binMeasPOVM k d).mats o).mat) *
    (mstateConj (unitaryEvol (hashedSlotHam F R lam b g) 1) (unitaryEvol_unitary _ 1)
      (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ)).m).trace = _
  congr 1
  rw [Matrix.trace_mul_comm]
  unfold slotKraus
  simp only [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.trace_smul, smul_eq_mul]
  -- Expand LHS trace directly using block-diagonality of `U`
  have hprod_m : ∀ (a c : QubitVec (4 * k)) (b' e : d),
      (MState.pure (ketPlusAll (4 * k)) ⊗ᴹ ρ).m (a, b') (c, e) =
        (MState.pure (ketPlusAll (4 * k))).m a c * ρ.m b' e := fun _ _ _ _ => rfl
  have hpure_m : ∀ (a c : QubitVec (4 * k)),
      (MState.pure (ketPlusAll (4 * k))).m a c =
        (ketPlusAll (4 * k)).vec a * star ((ketPlusAll (4 * k)).vec c) := fun _ _ => rfl
  rw [mstateConj_m, hU, blockDiag_conjTranspose]
  simp only [binMeasPOVM, HermitianMat.kronecker_mat, mkHerm_mat, HermitianMat.mat_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, blockDiag, Matrix.of_apply, binMeasProj, hprod_m]
  rw [Finset.sum_comm]
  have hLHS :
      ∑ x : d, ∑ z₁ : QubitVec (4 * k),
        ∑ p₁ : QubitVec (4 * k), ∑ y₁ : d,
          (∑ p₂ : QubitVec (4 * k), ∑ y₂ : d,
            (∑ p₃ : QubitVec (4 * k), ∑ y₃ : d,
              (if z₁ = p₃ then unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ else 0) *
                ((MState.pure (ketPlusAll (4 * k))).m p₃ p₂ * ρ.m y₃ y₂)) *
            (if p₂ = p₁ then (unitaryEvol (hashedBranchH F R lam b g p₂) 1)ᴴ y₂ y₁ else 0)) *
          (binMeasKet k o p₁ * star (binMeasKet k o z₁) * if y₁ = x then 1 else 0) =
      ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        star (binMeasKet k o z₁) * (ketPlusAll (4 * k)).vec z₁ *
          (binMeasKet k o z₂ * star ((ketPlusAll (4 * k)).vec z₂) *
            ∑ x : d, ∑ y₂ : d, (∑ y₃ : d, unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ * ρ.m y₃ y₂) *
              (unitaryEvol (hashedBranchH F R lam b g z₂) 1)ᴴ y₂ x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    have hsimp_x : ∀ x : d,
        ∑ p₁ : QubitVec (4 * k), ∑ y₁ : d,
          (∑ p₂ : QubitVec (4 * k), ∑ y₂ : d,
            (∑ p₃ : QubitVec (4 * k), ∑ y₃ : d,
              (if z₁ = p₃ then unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ else 0) *
                ((MState.pure (ketPlusAll (4 * k))).m p₃ p₂ * ρ.m y₃ y₂)) *
            (if p₂ = p₁ then (unitaryEvol (hashedBranchH F R lam b g p₂) 1)ᴴ y₂ y₁ else 0)) *
          (binMeasKet k o p₁ * star (binMeasKet k o z₁) * if y₁ = x then 1 else 0) =
        ∑ z₂ : QubitVec (4 * k),
          star (binMeasKet k o z₁) * (ketPlusAll (4 * k)).vec z₁ *
            (binMeasKet k o z₂ * star ((ketPlusAll (4 * k)).vec z₂) *
              ∑ y₂ : d, (∑ y₃ : d, unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ * ρ.m y₃ y₂) *
                (unitaryEvol (hashedBranchH F R lam b g z₂) 1)ᴴ y₂ x) := by
      intro x
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single z₂]
        · simp only [↓reduceIte]
          have hinner_y₂ : ∀ y₂ : d,
              (∑ p₃ : QubitVec (4 * k), ∑ y₃ : d,
                (if z₁ = p₃ then unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ else 0) *
                  ((MState.pure (ketPlusAll (4 * k))).m p₃ z₂ * ρ.m y₃ y₂)) =
              (ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂) *
                ∑ y₃ : d, unitaryEvol (hashedBranchH F R lam b g z₁) 1 x y₃ * ρ.m y₃ y₂ := by
            intro y₂
            rw [Finset.sum_eq_single z₁]
            · simp only [↓reduceIte, hpure_m, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₃ _ => by ring
            · intro p₃ _ hp₃; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp₃]
            · simp
          simp_rw [hinner_y₂]
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by ring
        · intro p₂ _ hp₂; refine Finset.sum_eq_zero fun _ _ => by simp [hp₂]
        · simp
      · intro y₁ _ hy₁; simp [hy₁]
      · simp
    simp_rw [hsimp_x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hLHS]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  simp only [star_mul', star_star]
  ring

lemma slotKraus_complete {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    ∑ o : QubitVec (4 * k), (slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o = 1 := by
  unfold slotKraus
  have hterm : ∀ o : QubitVec (4 * k),
      (∑ z₁ : QubitVec (4 * k), (star (binMeasKet k o z₁) * (ketPlusAll (4 * k)).vec z₁) •
          unitaryEvol (hashedBranchH F R lam b g z₁) 1)ᴴ *
      (∑ z₂ : QubitVec (4 * k), (star (binMeasKet k o z₂) * (ketPlusAll (4 * k)).vec z₂) •
          unitaryEvol (hashedBranchH F R lam b g z₂) 1) =
      ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₁ z₂ * (star ((ketPlusAll (4 * k)).vec z₁) * (ketPlusAll (4 * k)).vec z₂)) •
          ((unitaryEvol (hashedBranchH F R lam b g z₁) 1)ᴴ * unitaryEvol (hashedBranchH F R lam b g z₂) 1) := by
    intro o
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [binMeasProj, Matrix.of_apply, star_mul', star_star]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ z₁ : QubitVec (4 * k),
      ∑ o : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₁ z₂ * (star ((ketPlusAll (4 * k)).vec z₁) * (ketPlusAll (4 * k)).vec z₂)) •
          ((unitaryEvol (hashedBranchH F R lam b g z₁) 1)ᴴ * unitaryEvol (hashedBranchH F R lam b g z₂) 1) =
      (star ((ketPlusAll (4 * k)).vec z₁) * (ketPlusAll (4 * k)).vec z₁) • (1 : Matrix d d ℂ) := by
    intro z₁
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z₁]
    · have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₁ z₁) = 1 := by
        have h := congrFun₂ (binMeasProj_sum k) z₁ z₁
        simpa [Matrix.sum_apply] using h
      have hu : (unitaryEvol (hashedBranchH F R lam b g z₁) 1)ᴴ *
          unitaryEvol (hashedBranchH F R lam b g z₁) 1 = 1 :=
        (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary _ 1)
      rw [hu, ← Finset.sum_smul, ← Finset.sum_mul, hsum_o, one_mul]
    · intro z₂ _ hz₂
      have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₁ z₂) = 0 := by
        have h := congrFun₂ (binMeasProj_sum k) z₁ z₂
        simpa [Matrix.sum_apply, Matrix.one_apply, Ne.symm hz₂] using h
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_o, zero_mul, zero_smul]
    · simp
  simp_rw [hswap, ← Finset.sum_smul]
  have hnorm : (∑ z₁ : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z₁) * (ketPlusAll (4 * k)).vec z₁) = 1 := by
    have h1 := (ketPlusAll (4 * k)).normalized'
    have h2 : ∀ z₁ : QubitVec (4 * k),
        star ((ketPlusAll (4 * k)).vec z₁) * (ketPlusAll (4 * k)).vec z₁ =
          ((‖(ketPlusAll (4 * k)).vec z₁‖ ^ 2 : ℝ) : ℂ) := fun z₁ => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [h2, ← Complex.ofReal_sum, h1, Complex.ofReal_one]
  rw [hnorm, one_smul]

lemma slotKraus_sum_o_channel {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (A : Matrix d d ℂ) :
    ∑ o : QubitVec (4 * k), slotKraus F R lam b g o * A * (slotKraus F R lam b g o)ᴴ =
      (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) •
        ∑ z_bin : QubitVec (4 * k),
          unitaryEvol (hashedBranchH F R lam b g z_bin) 1 * A *
            (unitaryEvol (hashedBranchH F R lam b g z_bin) 1)ᴴ := by
  unfold slotKraus
  have hterm : ∀ o : QubitVec (4 * k),
      (∑ z₁ : QubitVec (4 * k), (star (binMeasKet k o z₁) * (ketPlusAll (4 * k)).vec z₁) •
          unitaryEvol (hashedBranchH F R lam b g z₁) 1) * A *
      (∑ z₂ : QubitVec (4 * k), (star (binMeasKet k o z₂) * (ketPlusAll (4 * k)).vec z₂) •
          unitaryEvol (hashedBranchH F R lam b g z₂) 1)ᴴ =
      ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₂ z₁ * ((ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂))) •
          (unitaryEvol (hashedBranchH F R lam b g z₁) 1 * A *
            (unitaryEvol (hashedBranchH F R lam b g z₂) 1)ᴴ) := by
    intro o
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [binMeasProj, Matrix.of_apply, star_mul', star_star]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ z₁ : QubitVec (4 * k),
      ∑ o : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₂ z₁ * ((ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂))) •
          (unitaryEvol (hashedBranchH F R lam b g z₁) 1 * A *
            (unitaryEvol (hashedBranchH F R lam b g z₂) 1)ᴴ) =
      (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) •
        (unitaryEvol (hashedBranchH F R lam b g z₁) 1 * A *
          (unitaryEvol (hashedBranchH F R lam b g z₁) 1)ᴴ) := by
    intro z₁
    rw [Finset.sum_comm, Finset.sum_eq_single z₁]
    · have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₁ z₁) = 1 := by
        have h := congrFun₂ (binMeasProj_sum k) z₁ z₁
        simpa [Matrix.sum_apply] using h
      have hplus : (ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₁) =
          (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) := by
        change (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
            starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) = _
        rw [Complex.conj_ofReal]; norm_cast
        rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          inv_pow, one_div]
        push_cast; rfl
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_o, one_mul, hplus]
    · intro z₂ _ hz₂
      have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₂ z₁) = 0 := by
        have h := congrFun₂ (binMeasProj_sum k) z₂ z₁
        simpa [Matrix.sum_apply, Matrix.one_apply, hz₂] using h
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_o, zero_mul, zero_smul]
    · simp
  simp_rw [hswap, ← Finset.smul_sum]

lemma slotKraus_unread_channel {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (ρ : MState d) :
    (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
      ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
        slotKraus F R lam b g o * ρ.m * (slotKraus F R lam b g o)ᴴ =
      (reducedDataState F R lam ρ 1).m := by
  simp_rw [slotKraus_sum_o_channel, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hbij : ∀ z_bin : QubitVec (4 * k),
      ∑ g : QubitVec M,
        unitaryEvol (hashedBranchH F R lam b g z_bin) 1 * ρ.m *
          (unitaryEvol (hashedBranchH F R lam b g z_bin) 1)ᴴ =
      ∑ z : QubitVec M,
        unitaryEvol (branchH F R lam z) 1 * ρ.m * (unitaryEvol (branchH F R lam z) 1)ᴴ := by
    intro z_bin
    let e : QubitVec M ≃ QubitVec M :=
      { toFun := fun g => effectiveZ b g z_bin
        invFun := fun z => effectiveZ b z z_bin
        left_inv := fun g => funext fun i => qubit_add_cancel_right (g i) (z_bin (b i))
        right_inv := fun z => funext fun i => qubit_add_cancel_right (z i) (z_bin (b i)) }
    exact Equiv.sum_comp e (fun z =>
      unitaryEvol (branchH F R lam z) 1 * ρ.m * (unitaryEvol (branchH F R lam z) 1)ᴴ)
  simp_rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  have h2 : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
  have hprod : (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) * ((2 ^ (4 * k) : ℕ) : ℂ) = 1 := by
    have hc : ((2 ^ (4 * k) : ℕ) : ℂ) = ((2 ^ (4 * k) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc]; exact_mod_cast (one_div_mul_cancel h2)
  rw [mul_assoc, hprod, mul_one, reducedDataState_eq_avg]

/-- Full physical outcome record of one CountSketch slot:
    `(b, g, o, ξ)` = `(bin hash, hash signs, 4k bin measurements, M independent extra coins)`. -/
abbrev SlotOutcome (M k : ℕ) : Type :=
  (Fin M → Fin (4 * k)) × QubitVec M × QubitVec (4 * k) × QubitVec M

/-- Probability of a single extra coin `ξ_i ∈ Qubit` given bin `b_i` and odd counter count `J'`:
    - if `b_i < 3k` (`Y`-bin): `(1 ± (2/3) ψ(J')) / 2` (mean `2 ψ(J') / 3`),
    - if `b_i ≥ 3k` (counter): `1 / 2` (fair sign, mean `0`). -/
def extraCoinProb1 (k : ℕ) (bin : Fin (4 * k)) (J' : ℕ) (c : Qubit) : ℝ :=
  if bin.val < 3 * k then
    if c = 0 then (psiCoinProbRat k J' : ℝ) else 1 - (psiCoinProbRat k J' : ℝ)
  else
    1 / 2

lemma extraCoinProb1_nonneg (k : ℕ) (bin : Fin (4 * k)) (J' : ℕ) (c : Qubit) :
    0 ≤ extraCoinProb1 k bin J' c := by
  have hb := (psi_recurrence_bounds k).2.2.2.2.2 J'
  unfold extraCoinProb1
  split_ifs
  · exact_mod_cast hb.1
  · have h1 : (psiCoinProbRat k J' : ℝ) ≤ 1 := by exact_mod_cast hb.2.1
    linarith
  · norm_num

lemma extraCoinProb1_sum (k : ℕ) (bin : Fin (4 * k)) (J' : ℕ) :
    ∑ c : Qubit, extraCoinProb1 k bin J' c = 1 := by
  rw [Fin.sum_univ_two]
  unfold extraCoinProb1
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10]
  split_ifs <;> ring

lemma extraCoinProb1_mean (k : ℕ) (bin : Fin (4 * k)) (J' : ℕ) :
    ∑ c : Qubit, extraCoinProb1 k bin J' c * qubitSign c =
      if bin.val < 3 * k then (2 / 3 : ℝ) * psi k J' else 0 := by
  rw [Fin.sum_univ_two]
  unfold extraCoinProb1 qubitSign psiCoinProbRat psi
  have h10 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h10]
  split_ifs with h
  · push_cast; ring
  · norm_num

/-- Joint probability of the `M` independent extra coins `ξ : QubitVec M` given `(b, o)`. -/
def extraCoinProb (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (ξ : QubitVec M) : ℝ :=
  ∏ i : Fin M, extraCoinProb1 k (b i) (oddCountersOfOutcome k o) (ξ i)

lemma extraCoinProb_nonneg (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k))
    (ξ : QubitVec M) : 0 ≤ extraCoinProb k b o ξ :=
  Finset.prod_nonneg fun i _ => extraCoinProb1_nonneg k (b i) _ (ξ i)

lemma extraCoinProb_sum (k : ℕ) {M : ℕ} (b : Fin M → Fin (4 * k)) (o : QubitVec (4 * k)) :
    ∑ ξ : QubitVec M, extraCoinProb k b o ξ = 1 := by
  unfold extraCoinProb
  have hfp : (∑ ξ : QubitVec M, ∏ i : Fin M, extraCoinProb1 k (b i) (oddCountersOfOutcome k o) (ξ i)) =
      ∏ i : Fin M, ∑ c : Qubit, extraCoinProb1 k (b i) (oddCountersOfOutcome k o) c := by
    simpa [Fintype.piFinset_univ] using
      (Fintype.prod_sum (fun (i : Fin M) (c : Qubit) =>
        extraCoinProb1 k (b i) (oddCountersOfOutcome k o) c)).symm
  rw [hfp]
  exact Finset.prod_eq_one fun i _ => extraCoinProb1_sum k (b i) _

/-- Sign output `Y_{ti} ∈ {-1, +1}` of position `i` from a single slot outcome `(b, g, o, ξ)`:
    - if `b i < 3k` (`Y`-bin): `g_i * Y_{b(i)} * ξ_i`,
    - if `b i ≥ 3k` (counter): fresh fair sign `ξ_i`. -/
def slotSignOut {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) : ℝ :=
  if (s.1 i).val < 3 * k then
    qubitSign (s.2.1 i) * qubitSign (s.2.2.1 (s.1 i)) * qubitSign (s.2.2.2 i)
  else
    qubitSign (s.2.2.2 i)

lemma slotSignOut_abs_eq_one {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) :
    |slotSignOut s i| = 1 := by
  unfold slotSignOut
  have h1 : ∀ c : Qubit, |qubitSign c| = 1 := fun c => by fin_cases c <;> simp [qubitSign]
  split_ifs <;> simp [abs_mul, h1]

lemma slotSignOut_bounds {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) :
    -1 ≤ slotSignOut s i ∧ slotSignOut s i ≤ 1 :=
  abs_le.mp (le_of_eq (slotSignOut_abs_eq_one s i))

lemma sum_extraCoin_slotSignOut {M k : ℕ} (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (o : QubitVec (4 * k)) (i : Fin M) :
    ∑ ξ : QubitVec M, extraCoinProb k b o ξ * slotSignOut (b, g, o, ξ) i =
      if (b i).val < 3 * k then
        (2 / 3 : ℝ) * psi k (oddCountersOfOutcome k o) * qubitSign (g i) * qubitSign (o (b i))
      else 0 := by
  unfold extraCoinProb slotSignOut
  have hprod :
      (∑ ξ : QubitVec M,
        (∏ j : Fin M, extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j)) *
        qubitSign (ξ i)) =
      if (b i).val < 3 * k then (2 / 3 : ℝ) * psi k (oddCountersOfOutcome k o) else 0 := by
    have hrew : ∀ ξ : QubitVec M,
        (∏ j : Fin M, extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j)) * qubitSign (ξ i) =
        ∏ j : Fin M, extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j) *
          (if j = i then qubitSign (ξ j) else 1) := by
      intro ξ
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun j => qubitSign (ξ j))]
      simp
    simp_rw [hrew]
    have hfp :
        (∑ ξ : QubitVec M, ∏ j : Fin M,
          extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j) * (if j = i then qubitSign (ξ j) else 1)) =
        ∏ j : Fin M, ∑ c : Qubit,
          extraCoinProb1 k (b j) (oddCountersOfOutcome k o) c * (if j = i then qubitSign c else 1) := by
      simpa [Fintype.piFinset_univ] using
        (Fintype.prod_sum (fun (j : Fin M) (c : Qubit) =>
          extraCoinProb1 k (b j) (oddCountersOfOutcome k o) c * (if j = i then qubitSign c else 1))).symm
    rw [hfp, Finset.prod_eq_single i]
    · simp only [↓reduceIte]; exact extraCoinProb1_mean k (b i) _
    · intro j _ hji; simp only [hji, ↓reduceIte, mul_one]; exact extraCoinProb1_sum k (b j) _
    · simp
  by_cases hb : (b i).val < 3 * k
  · simp only [hb, ↓reduceIte]
    have hpull :
        (∑ ξ : QubitVec M, (∏ j : Fin M, extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j)) *
          (qubitSign (g i) * qubitSign (o (b i)) * qubitSign (ξ i))) =
        (qubitSign (g i) * qubitSign (o (b i))) *
          ∑ ξ : QubitVec M, (∏ j : Fin M, extraCoinProb1 k (b j) (oddCountersOfOutcome k o) (ξ j)) *
            qubitSign (ξ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    rw [hpull, hprod, ite_eq_left_iff.mpr (fun h => False.elim (h hb))]
    ring
  · simp only [hb, ↓reduceIte]
    rw [hprod, ite_eq_right_iff.mpr (fun h => False.elim (hb h))]

/-- Raw Born-rule probability of bin outcome `o` given hash `(b, g)` and input state `ρ`. -/
def slotRawProb {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)) (ρ : MState d) : ℝ :=
  (slotKraus F R lam b g o * ρ.m * (slotKraus F R lam b g o)ᴴ).trace.re

lemma slotRawProb_nonneg {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)) (ρ : MState d) :
    0 ≤ slotRawProb F R lam b g o ρ := by
  unfold slotRawProb
  have hpsd : (slotKraus F R lam b g o * ρ.m * (slotKraus F R lam b g o)ᴴ).PosSemidef :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same _
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

lemma slotRawProb_sum {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) (ρ : MState d) :
    ∑ o : QubitVec (4 * k), slotRawProb F R lam b g o ρ = 1 := by
  unfold slotRawProb
  rw [← Complex.re_sum, ← Matrix.trace_sum]
  have hcyc : ∀ o : QubitVec (4 * k),
      (slotKraus F R lam b g o * ρ.m * (slotKraus F R lam b g o)ᴴ).trace =
        ((slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o * ρ.m).trace := by
    intro o; rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [Matrix.trace_sum]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, slotKraus_complete, Matrix.one_mul]
  exact ρ.tr

/-- Genuine Born-rule probability distribution of one physical CountSketch slot on input `ρ`. -/
def singleSlotLaw {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ρ : MState d) : ProbDistribution (SlotOutcome M k) :=
  ProbDistribution.mk'
    (fun s =>
      ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
        extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
        slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ)
    (fun s => by
      have h4k : (0 : ℝ) ≤ (4 * k : ℝ) ^ M := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr h4k) (by positivity))
        (extraCoinProb_nonneg k s.1 s.2.2.1 s.2.2.2))
        (slotRawProb_nonneg F R lam s.1 s.2.1 s.2.2.1 ρ))
    (by
      have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
      have h4kM_ne : ((4 * k : ℝ) ^ M) ≠ 0 := (pow_pos h4k_pos M).ne'
      have h2M_ne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)),
          ∑ ξ : QubitVec M,
            ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ *
              slotRawProb F R lam b g o ρ =
          ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * slotRawProb F R lam b g o ρ := by
        intro b g o
        have hrew : ∀ ξ : QubitVec M,
            ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ *
              slotRawProb F R lam b g o ρ =
            extraCoinProb k b o ξ * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
              slotRawProb F R lam b g o ρ) := fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, extraCoinProb_sum, one_mul]
      have hsum_o : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
          ∑ o : QubitVec (4 * k), ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * slotRawProb F R lam b g o ρ =
            ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ := fun b g => by
        rw [← Finset.mul_sum, slotRawProb_sum, mul_one]
      simp_rw [hinner, hsum_o]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [h4kM_ne, h2M_ne])

lemma singleSlotLaw_apply {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ρ : MState d) (s : SlotOutcome M k) :
    (singleSlotLaw F R lam hk ρ s : ℝ) =
      ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
        extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
        slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ := rfl

/-- Post-measurement normalized data state after one physical CountSketch slot outcome `s`. -/
def postSlotState {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (s : SlotOutcome M k) (ρ : MState d) : MState d :=
  let K := slotKraus F R lam s.1 s.2.1 s.2.2.1
  let p := slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ
  if hp : p = 0 then ρ
  else
    { M := mkHerm (((p⁻¹ : ℝ) : ℂ) • (K * ρ.M.mat * Kᴴ)) (by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            ρ.M.H.eq, Matrix.mul_assoc])
      nonneg := by
        rw [HermitianMat.zero_le_iff, mkHerm_mat]
        have hp_pos : 0 < p := lt_of_le_of_ne (slotRawProb_nonneg F R lam s.1 s.2.1 s.2.2.1 ρ) (Ne.symm hp)
        have hsmul : (0 : ℂ) ≤ ((p⁻¹ : ℝ) : ℂ) := by exact_mod_cast (inv_nonneg.mpr hp_pos.le)
        exact ((HermitianMat.zero_le_iff.mp ρ.nonneg).mul_mul_conjTranspose_same K).smul hsmul
      tr := by
        change Complex.re (((p⁻¹ : ℝ) : ℂ) • (K * ρ.M.mat * Kᴴ)).trace = 1
        rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact inv_mul_cancel₀ hp }

/-- Post-measurement data state after a prefix of `t` physical CountSketch slot outcomes. -/
def postPrefixState {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (ω : MState d) : (t : ℕ) → (Fin t → SlotOutcome M k) → MState d
  | 0, _ => ω
  | t + 1, h => postSlotState F R lam (h (Fin.last t)) (postPrefixState F R lam ω t (Fin.init h))

/-- Sequential transition kernel for slot `t` of the `L`-slot CountSketch measurement. -/
def multiSlotKernel {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ω : MState d) (t : Fin L) (h : Fin t.val → SlotOutcome M k) :
    ProbDistribution (SlotOutcome M k) :=
  singleSlotLaw F R lam hk (postPrefixState F R lam ω t.val h)

/-- Genuine sequential Born-rule probability distribution of all `L` physical CountSketch slots
    on the same data system `ω`, constructed via `pathLaw` from `WUP.Foundations.ProbInfo`. -/
def multiSlotLaw {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (L : ℕ) (ω : MState d) : ProbDistribution (Fin L → SlotOutcome M k) :=
  pathLaw L (multiSlotKernel F R lam hk ω)

/-- Product of Kraus operators `K_{L-1} * ... * K_0` along an `L`-slot trajectory. -/
def trajKraus {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) :
    (L : ℕ) → (Fin L → SlotOutcome M k) → Matrix d d ℂ
  | 0, _ => 1
  | L + 1, traj =>
      let s := traj (Fin.last L)
      slotKraus F R lam s.1 s.2.1 s.2.2.1 * trajKraus F R lam L (Fin.init traj)

/-- Classical sampling weight `(4k)^{-ML} 2^{-ML} ∏_t extraCoinProb(s_t)` along a trajectory. -/
def trajWeight {M k L : ℕ} (traj : Fin L → SlotOutcome M k) : ℝ :=
  ∏ t : Fin L,
    ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
      extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2

private lemma psd_eq_zero_of_trace_re_eq_zero {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.PosSemidef) (htr : A.trace.re = 0) : A = 0 := by
  have hspec := hA.isHermitian.spectral_theorem
  set U := (hA.isHermitian.eigenvectorUnitary : Matrix d d ℂ)
  have hA_eq : A = U * Matrix.diagonal (fun i : d => (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    have h1 : A = U * Matrix.diagonal (fun i : d => (hA.isHermitian.eigenvalues i : ℂ)) * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
    exact h1
  have htr_sum : ∑ i : d, hA.isHermitian.eigenvalues i = 0 := by
    have h1 : A.trace = ∑ i : d, (hA.isHermitian.eigenvalues i : ℂ) := by
      have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.isHermitian.eigenvectorUnitary.2
      conv_lhs => rw [hA_eq]
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    linarith
  have heig0 : ∀ i : d, hA.isHermitian.eigenvalues i = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hA.eigenvalues_nonneg i).mp htr_sum
    exact fun i => h i (Finset.mem_univ i)
  rw [hA_eq]
  have hd0 : Matrix.diagonal (fun i : d => (hA.isHermitian.eigenvalues i : ℂ)) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij, heig0]
  rw [hd0, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact trajectory Born-rule formula for `multiSlotLaw`:
    `P(traj) = trajWeight(traj) * Re Tr(K_{L-1} ... K_0 ω K_0† ... K_{L-1}†)`. -/
theorem multiSlotLaw_apply {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ω : MState d) :
    ∀ (L : ℕ) (traj : Fin L → SlotOutcome M k),
      (multiSlotLaw F R lam hk L ω traj : ℝ) =
        trajWeight traj *
          (trajKraus F R lam L traj * ω.m * (trajKraus F R lam L traj)ᴴ).trace.re
  | 0, traj => by
      simp [multiSlotLaw, pathLaw, ProbDistribution.constant, trajWeight, trajKraus,
        Subsingleton.elim Fin.elim0 traj]
  | L + 1, traj => by
      have hstep_prob :
          (multiSlotLaw F R lam hk (L + 1) ω traj : ℝ) =
            (multiSlotLaw F R lam hk L ω (Fin.init traj) : ℝ) *
              (singleSlotLaw F R lam hk (postPrefixState F R lam ω L (Fin.init traj))
                (traj (Fin.last L)) : ℝ) := by
        show (pathLaw (L + 1) (multiSlotKernel F R lam hk ω) traj : ℝ) = _
        simp only [pathLaw, ProbDistribution.congr_apply, probBind_apply, Equiv.coe_fn_symm_mk]
        rfl
      have hstate_rel : ∀ (t : ℕ) (h : Fin t → SlotOutcome M k),
          ((trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ).trace.re : ℂ) •
            (postPrefixState F R lam ω t h).m =
          trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ := by
        intro t
        induction t with
        | zero =>
            intro h
            simp only [trajKraus, postPrefixState, Matrix.one_mul, Matrix.conjTranspose_one,
              Matrix.mul_one]
            have htr : ω.m.trace.re = 1 := ω.tr
            rw [htr]; simp
        | succ t ih =>
            intro h
            let s := h (Fin.last t)
            let K := slotKraus F R lam s.1 s.2.1 s.2.2.1
            let ρ_prev := postPrefixState F R lam ω t (Fin.init h)
            let M_prev := trajKraus F R lam t (Fin.init h) * ω.m * (trajKraus F R lam t (Fin.init h))ᴴ
            have hM_eq : (M_prev.trace.re : ℂ) • ρ_prev.m = M_prev := ih (Fin.init h)
            have htr_eq : (K * M_prev * Kᴴ).trace.re = M_prev.trace.re * slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev := by
              conv_lhs => rw [← hM_eq]
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
                Complex.re_ofReal_mul]
              rfl
            have hKM : trajKraus F R lam (t + 1) h * ω.m * (trajKraus F R lam (t + 1) h)ᴴ =
                K * M_prev * Kᴴ := by
              simp only [trajKraus, M_prev, K, s, Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [hKM, htr_eq]
            by_cases hp0 : slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev = 0
            · rw [hp0, mul_zero, Complex.ofReal_zero, zero_smul]
              have hpsd : (K * M_prev * Kᴴ).PosSemidef := by
                have hMp : M_prev.PosSemidef :=
                  (HermitianMat.zero_le_iff.mp ω.nonneg).mul_mul_conjTranspose_same _
                exact hMp.mul_mul_conjTranspose_same K
              exact (psd_eq_zero_of_trace_re_eq_zero hpsd (by rw [htr_eq, hp0, mul_zero])).symm
            · change ((M_prev.trace.re * slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev : ℝ) : ℂ) •
                (postSlotState F R lam s ρ_prev).m = K * M_prev * Kᴴ
              unfold postSlotState
              dsimp only []
              rw [dite_eq_right hp0]
              change ((M_prev.trace.re * slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev : ℝ) : ℂ) •
                ((((slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev)⁻¹ : ℝ) : ℂ) • (K * ρ_prev.M.mat * Kᴴ)) = _
              rw [smul_smul, ← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ hp0, mul_one,
                ← Matrix.smul_mul, ← Matrix.mul_smul]
              change K * ((M_prev.trace.re : ℂ) • ρ_prev.m) * Kᴴ = K * M_prev * Kᴴ
              rw [hM_eq]
      rw [hstep_prob, multiSlotLaw_apply F R lam hk ω L (Fin.init traj)]
      let s := traj (Fin.last L)
      let K := slotKraus F R lam s.1 s.2.1 s.2.2.1
      let ρ_prev := postPrefixState F R lam ω L (Fin.init traj)
      let M_prev := trajKraus F R lam L (Fin.init traj) * ω.m * (trajKraus F R lam L (Fin.init traj))ᴴ
      have hM_eq : (M_prev.trace.re : ℂ) • ρ_prev.m = M_prev := hstate_rel L (Fin.init traj)
      have htr_mul : M_prev.trace.re * slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev =
          (trajKraus F R lam (L + 1) traj * ω.m * (trajKraus F R lam (L + 1) traj)ᴴ).trace.re := by
        have hKM : trajKraus F R lam (L + 1) traj * ω.m * (trajKraus F R lam (L + 1) traj)ᴴ =
            K * M_prev * Kᴴ := by
          simp only [trajKraus, M_prev, K, s, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hKM]
        conv_rhs => rw [← hM_eq]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
        rfl
      have hwt : trajWeight traj =
          trajWeight (Fin.init traj) *
            (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2) := by
        unfold trajWeight
        rw [Fin.prod_univ_castSucc]
        rfl
      rw [hwt]
      change trajWeight (Fin.init traj) * M_prev.trace.re *
          (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
            slotRawProb F R lam s.1 s.2.1 s.2.2.1 ρ_prev) = _
      rw [← htr_mul]
      ring

/-- Normalized multi-slot output `Y^{out}_i = L^{-1/2} ∑_t Y_{ti}` (`sec_pauli_sharp.tex` L23). -/
def hashedYOut {M k : ℕ} (L : ℕ) (traj : Fin L → SlotOutcome M k) (i : Fin M) : ℝ :=
  (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, slotSignOut (traj t) i

/-- Average of the post-measurement unnormalized state over all `t`-slot trajectories equals
    `slotInputState F R lam ω t`. -/
lemma sum_trajKraus_state {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ω : MState d) :
    ∀ t : ℕ,
      ∑ h : Fin t → SlotOutcome M k,
        (trajWeight h : ℂ) • (trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ) =
        (slotInputState F R lam ω t).m
  | 0 => by
      simp [trajWeight, trajKraus, slotInputState]
  | t + 1 => by
      let e : (Fin t → SlotOutcome M k) × SlotOutcome M k ≃ (Fin (t + 1) → SlotOutcome M k) :=
        { toFun := fun py => Fin.snoc py.1 py.2
          invFun := fun x => (Fin.init x, x (Fin.last t))
          left_inv := fun ⟨p, y⟩ => by ext i <;> simp [Fin.init, Fin.snoc]
          right_inv := fun x => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hrew : ∀ (h : Fin t → SlotOutcome M k) (s : SlotOutcome M k),
          (trajWeight (e (h, s)) : ℂ) •
            (trajKraus F R lam (t + 1) (e (h, s)) * ω.m * (trajKraus F R lam (t + 1) (e (h, s)))ᴴ) =
          ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
            (slotKraus F R lam s.1 s.2.1 s.2.2.1 *
              ((trajWeight h : ℂ) • (trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ)) *
              (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ) := by
        intro h s
        have hwt : trajWeight (e (h, s)) =
            trajWeight h * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2) := by
          unfold trajWeight
          rw [Fin.prod_univ_castSucc]
          simp [e, Fin.snoc]
        have hK : trajKraus F R lam (t + 1) (e (h, s)) =
            slotKraus F R lam s.1 s.2.1 s.2.2.1 * trajKraus F R lam t h := by
          have he_eq : e (h, s) = Fin.snoc h s := rfl
          rw [he_eq]
          simp only [trajKraus, Fin.snoc_last, Fin.init_snoc]
        rw [hwt, hK, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Complex.ofReal_mul, mul_comm]
        simp only [Matrix.mul_assoc]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      have hpull_h : ∀ s : SlotOutcome M k,
          ∑ h : Fin t → SlotOutcome M k,
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
              (slotKraus F R lam s.1 s.2.1 s.2.2.1 *
                ((trajWeight h : ℂ) • (trajKraus F R lam t h * ω.m * (trajKraus F R lam t h)ᴴ)) *
                (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ) =
          ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
            (slotKraus F R lam s.1 s.2.1 s.2.2.1 * (slotInputState F R lam ω t).m *
              (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ) := by
        intro s
        rw [← Finset.smul_sum, ← Finset.sum_mul, ← Matrix.mul_sum,
          sum_trajKraus_state F R lam hk ω t]
      simp_rw [hpull_h]
      simp only [Fintype.sum_prod_type]
      have hsum_ξ : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)),
          ∑ ξ : QubitVec M,
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ : ℝ) : ℂ) •
              (slotKraus F R lam b g o * (slotInputState F R lam ω t).m * (slotKraus F R lam b g o)ᴴ) =
          ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) •
            (slotKraus F R lam b g o * (slotInputState F R lam ω t).m * (slotKraus F R lam b g o)ᴴ) := by
        intro b g o
        rw [← Finset.sum_smul]
        congr 1
        simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, extraCoinProb_sum]
        simp
      simp_rw [hsum_ξ]
      have hsum_go : ∀ b : Fin M → Fin (4 * k),
          ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) •
              (slotKraus F R lam b g o * (slotInputState F R lam ω t).m * (slotKraus F R lam b g o)ᴴ) =
          ((((4 * k : ℝ) ^ M)⁻¹ : ℝ) : ℂ) • (reducedDataState F R lam (slotInputState F R lam ω t) 1).m := by
        intro b
        have hrew2 : ∀ (g : QubitVec M) (o : QubitVec (4 * k)),
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) •
              (slotKraus F R lam b g o * (slotInputState F R lam ω t).m * (slotKraus F R lam b g o)ᴴ) =
            ((((4 * k : ℝ) ^ M)⁻¹ : ℝ) : ℂ) • ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) •
              (slotKraus F R lam b g o * (slotInputState F R lam ω t).m * (slotKraus F R lam b g o)ᴴ)) := by
          intro g o; rw [smul_smul]; congr 1; push_cast; rw [one_div]
        simp_rw [hrew2, ← Finset.smul_sum, slotKraus_unread_channel]
      simp_rw [hsum_go, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
      have hprod : (((4 * k) ^ M : ℕ) : ℂ) * ((((4 * k : ℝ) ^ M)⁻¹ : ℝ) : ℂ) = 1 := by
        have hc : (((4 * k) ^ M : ℕ) : ℂ) = (((4 * k : ℝ) ^ M : ℝ) : ℂ) := by push_cast; rfl
        rw [hc]
        exact_mod_cast (mul_inv_cancel₀ (pow_pos h4k_pos M).ne')
      rw [hprod, one_smul]
      rfl

/-- Marginal expectation of a function of slot `t` under `multiSlotLaw` equals its expectation
    under `singleSlotLaw` on `slotInputState t`. -/
lemma multiSlotLaw_marginal_expect {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) (ω : MState d) (t : Fin L) (f : SlotOutcome M k → ℝ) :
    probExpect (multiSlotLaw F R lam hk L ω) (fun traj => f (traj t)) =
      probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) f := by
  -- Induction on `L`: peel off slots after `t` (they sum to 1), and at `t = last`, average prefix state!
  induction L with
  | zero => exact Fin.elim0 t
  | succ L ih =>
      unfold multiSlotLaw
      rw [probExpect_pathLaw_succ]
      refine Fin.lastCases ?_ ?_ t
      · simp only [Fin.snoc_last]
        have hstep :
            probExpect (pathLaw L fun j => multiSlotKernel F R lam hk ω j.castSucc)
              (fun h => probExpect (multiSlotKernel F R lam hk ω (Fin.last L) h) f) =
            ∑ h : Fin L → SlotOutcome M k,
              (trajWeight h : ℝ) *
                ∑ s : SlotOutcome M k,
                  ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
                    (slotKraus F R lam s.1 s.2.1 s.2.2.1 *
                      (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ) *
                      (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ).trace.re * f s := by
          simp only [probExpect]
          refine Finset.sum_congr rfl fun h _ => ?_
          have hprev : (pathLaw L (fun j => multiSlotKernel F R lam hk ω j.castSucc) h : ℝ) =
              trajWeight h * (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ).trace.re :=
            multiSlotLaw_apply F R lam hk ω L h
          rw [hprev, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          -- Apply `multiSlotLaw_apply` step relation for `Fin.snoc h s`!
          have hsnoc := multiSlotLaw_apply F R lam hk ω (L + 1) (Fin.snoc h s)
          have hsnoc_lhs :
              (multiSlotLaw F R lam hk (L + 1) ω (Fin.snoc h s) : ℝ) =
                (multiSlotLaw F R lam hk L ω h : ℝ) *
                  (multiSlotKernel F R lam hk ω (Fin.last L) h s : ℝ) := by
            show (pathLaw (L + 1) (multiSlotKernel F R lam hk ω) (Fin.snoc h s) : ℝ) = _
            simp only [pathLaw, ProbDistribution.congr_apply, probBind_apply, Equiv.coe_fn_symm_mk,
              Fin.init_snoc, Fin.snoc_last]
            rfl
          rw [hsnoc_lhs, multiSlotLaw_apply F R lam hk ω L h] at hsnoc
          have hwt : trajWeight (Fin.snoc h s) =
              trajWeight h * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2) := by
            unfold trajWeight; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc]
          have hK : trajKraus F R lam (L + 1) (Fin.snoc h s) =
              slotKraus F R lam s.1 s.2.1 s.2.2.1 * trajKraus F R lam L h := by
            simp [trajKraus, Fin.snoc_last, Fin.init_snoc]
          rw [hwt, hK, Matrix.conjTranspose_mul] at hsnoc
          have hsnoc' : trajWeight h * (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ).trace.re *
              (multiSlotKernel F R lam hk ω (Fin.last L) h s : ℝ) =
              trajWeight h * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
                (slotKraus F R lam s.1 s.2.1 s.2.2.1 *
                  (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ) *
                  (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ).trace.re) := by
            simpa [Matrix.mul_assoc, mul_assoc] using hsnoc
          calc trajWeight h * (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ).trace.re *
                ((multiSlotKernel F R lam hk ω (Fin.last L) h s : ℝ) * f s)
              = (trajWeight h * (trajKraus F R lam L h * ω.m * (trajKraus F R lam L h)ᴴ).trace.re *
                  (multiSlotKernel F R lam hk ω (Fin.last L) h s : ℝ)) * f s := by ring
            _ = _ := by rw [hsnoc']; ring
        rw [hstep]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        unfold probExpect
        refine Finset.sum_congr rfl fun s _ => ?_
        change _ = (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 *
          (slotKraus F R lam s.1 s.2.1 s.2.2.1 * (slotInputState F R lam ω L).m *
            (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ).trace.re) * f s
        rw [← sum_trajKraus_state F R lam hk ω L, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum,
          Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        ring
      · intro j
        simp only [Fin.snoc_castSucc, probExpect_const]
        exact ih j

private lemma weakMeasState_trace_probeOp {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (τ : MState d) (P_op : Matrix (QubitVec M) (QubitVec M) ℂ) :
    ((weakMeasState F R lam τ 1).m * (P_op ⊗ₖ (1 : Matrix d d ℂ))).trace =
      (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
        P_op z₂ z₁ *
          (unitaryEvol (branchH F R lam z₁) 1 * τ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace := by
  have hU : unitaryEvol (weakMeasH F R lam) 1 =
      blockDiag (fun z => unitaryEvol (branchH F R lam z) 1) :=
    unitaryEvol_blockDiag (branchH F R lam) 1
  have hprod_m : ∀ (a c : QubitVec M) (b e : d),
      (MState.pure (ketPlusAll M) ⊗ᴹ τ).m (a, b) (c, e) =
        (MState.pure (ketPlusAll M)).m a c * τ.m b e := fun _ _ _ _ => rfl
  have hplus : ∀ z₁ z₂ : QubitVec M,
      (MState.pure (ketPlusAll M)).m z₁ z₂ = (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) := by
    intro z₁ z₂
    change (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) *
        starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ M : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal]; norm_cast
    rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      inv_pow, one_div]
    push_cast; rfl
  unfold weakMeasState
  rw [mstateConj_m, hU, blockDiag_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, blockDiag, Matrix.of_apply, hprod_m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  have hx_eq : ∀ x : d,
      ∑ p₁ : QubitVec M, ∑ y₁ : d,
        (∑ p₂ : QubitVec M, ∑ y₂ : d,
          (∑ p₃ : QubitVec M, ∑ y₃ : d,
            (if z₁ = p₃ then unitaryEvol (branchH F R lam z₁) 1 x y₃ else 0) *
              ((MState.pure (ketPlusAll M)).m p₃ p₂ * τ.m y₃ y₂)) *
          (if p₂ = p₁ then (unitaryEvol (branchH F R lam p₂) 1)ᴴ y₂ y₁ else 0)) *
        (P_op p₁ z₁ * if y₁ = x then 1 else 0) =
      ∑ z₂ : QubitVec M,
        (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * (P_op z₂ z₁ *
          ∑ y₂ : d, (∑ y₃ : d, unitaryEvol (branchH F R lam z₁) 1 x y₃ * τ.m y₃ y₂) *
            (unitaryEvol (branchH F R lam z₂) 1)ᴴ y₂ x) := by
    intro x
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single z₂]
      · simp only [↓reduceIte]
        have hinner : ∀ y₂ : d,
            (∑ p₃ : QubitVec M, ∑ y₃ : d,
              (if z₁ = p₃ then unitaryEvol (branchH F R lam z₁) 1 x y₃ else 0) *
                ((MState.pure (ketPlusAll M)).m p₃ z₂ * τ.m y₃ y₂)) =
            (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) *
              ∑ y₃ : d, unitaryEvol (branchH F R lam z₁) 1 x y₃ * τ.m y₃ y₂ := by
          intro y₂
          rw [Finset.sum_eq_single z₁]
          · simp only [↓reduceIte, hplus z₁ z₂, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₃ _ => by ring
          · intro p₃ _ hp₃; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hp₃]
          · simp
        simp_rw [hinner]
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => by ring
      · intro p₂ _ hp₂; refine Finset.sum_eq_zero fun _ _ => by simp [hp₂]
      · simp
    · intro y₁ _ hy₁; simp [hy₁]
    · simp
  refine (Finset.sum_congr rfl fun x _ => hx_eq x).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₂ _ => by rw [← Finset.mul_sum, ← Finset.mul_sum]

set_option maxHeartbeats 1600000 in
open scoped Matrix.Norms.L2Operator in
/-- **Single-slot CountSketch sign bias bound (`sec_pauli_sharp.tex` L87–95):**
    `|E[Y_{ti}] / λ - Tr(σ_t R_i)| ≤ (λ^2 / 2) q_{ti} + (5 / 2) * (u^2 / 4) * √q_{ti}`
    for every mixed input state `ρ`, whenever `D_ℓ(1) ≤ D_bound` uniformly over pure states. -/
lemma singleSlot_readout_bias_bound {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {lam D_bound : ℝ}
    (hlam : 0 < lam) (hD_nn : 0 ≤ D_bound) (hk : 1 ≤ k) (i : Fin M)
    (hR_norm : ‖(R i).mat‖ ≤ 1 / 2)
    (hD_bound : ∀ φ : Ket d, logicalFlipTailNorm F R lam φ (psiCutoff k) 1 ≤ D_bound)
    (ρ : MState d) :
    let σ := replayState F R lam ρ
    let q_i := σ.exp_val (R i ^ 2)
    |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam - σ.exp_val (R i)| ≤
      (lam ^ 2 / 2) * q_i + (5 / 2) * D_bound * Real.sqrt q_i := by
  intro σ q_i
  have h4k_pos : 0 < 4 * k := by omega
  have : Nonempty (Fin (4 * k)) := ⟨⟨0, h4k_pos⟩⟩
  let N_h : ℝ := (Fintype.card ({r : Fin M // r ≠ i} → Fin (4 * k)) : ℝ)
  have hNh_pos : 0 < N_h := by
    dsimp [N_h]
    exact_mod_cast Fintype.card_pos (α := {r : Fin M // r ≠ i} → Fin (4 * k))
  -- Define average collision multiplier `avgC S` over `b₀ < 3k` and `h : {r ≠ i} → Fin (4k)`.
  let avgC : QubitVec M → ℝ := fun S =>
    ((3 * k : ℝ)⁻¹) * ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
      N_h⁻¹ * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S
  have hYbins_card : (Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k)).card = 3 * k := by
    have hbij : (Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k)).card =
        (Finset.univ : Finset (Fin (3 * k))).card := by
      refine Finset.card_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ _ c₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp, Fin.ext rfl⟩
    simpa using hbij
  have havgC_props : ∀ S : QubitVec M,
      (otherFlipCount i S < psiCutoff k → avgC S = 1) ∧ |avgC S - 1| ≤ 5 / 2 := by
    intro S
    have h3k_pos : (0 : ℝ) < (3 * k : ℝ) := by exact_mod_cast (by omega : 0 < 3 * k)
    constructor
    · intro hlt
      dsimp [avgC]
      have h1 : ∀ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
          N_h⁻¹ * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k), signedCorrection i b₀ h S = 1 :=
        fun b₀ hb₀ => (signedCorrection_hash_avg hk i b₀ (Finset.mem_filter.mp hb₀).2 S).1 hlt
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hYbins_card, nsmul_eq_mul, mul_one]
      push_cast; exact inv_mul_cancel₀ h3k_pos.ne'
    · dsimp [avgC]
      have hdiff : (3 * k : ℝ)⁻¹ * (∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
            N_h⁻¹ * ∑ h, signedCorrection i b₀ h S) - 1 =
          (3 * k : ℝ)⁻¹ * ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
            (N_h⁻¹ * ∑ h, signedCorrection i b₀ h S - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hYbins_card, nsmul_eq_mul, mul_one, mul_sub]
        have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; rfl
        rw [hcast, inv_mul_cancel₀ h3k_pos.ne']
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h3k_pos)]
      calc (3 * k : ℝ)⁻¹ * |∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
              (N_h⁻¹ * ∑ h, signedCorrection i b₀ h S - 1)|
          ≤ (3 * k : ℝ)⁻¹ * ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
              |N_h⁻¹ * ∑ h, signedCorrection i b₀ h S - 1| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr h3k_pos.le)
        _ ≤ (3 * k : ℝ)⁻¹ * ∑ _b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k), (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun b₀ hb₀ =>
                (signedCorrection_hash_avg hk i b₀ (Finset.mem_filter.mp hb₀).2 S).2)
              (inv_nonneg.mpr h3k_pos.le)
        _ = 5 / 2 := by
            rw [Finset.sum_const, hYbins_card, nsmul_eq_mul, ← mul_assoc]
            have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; rfl
            rw [hcast, inv_mul_cancel₀ h3k_pos.ne', one_mul]
  have havgC_flip : ∀ S : QubitVec M, avgC (flipBit S i) = avgC S := by
    intro S
    dsimp [avgC]
    refine congrArg _ (Finset.sum_congr rfl fun b₀ _ => congrArg _ (Finset.sum_congr rfl fun h _ => ?_))
    have hpar : ∀ c : Fin (4 * k), otherBinParity i h (flipBit S i) c = otherBinParity i h S c := by
      intro c; unfold otherBinParity
      refine Finset.sum_congr rfl fun r _ => by simp [flipBit, r.2]
    unfold signedCorrection otherOddCounterCount
    simp_rw [hpar]
  -- Exact identity for fixed `b` with `(b i).val < 3k` and any mixed state `τ : MState d`:
  -- summing over `g, o` gives `Re Tr(ρ_log(1) * ((Y_i * D_{b, i}) ⊗ I_d))`.
  have hfixed_b_id : ∀ (τ : MState d) (b : Fin M → Fin (4 * k)), (b i).val < 3 * k →
      ((2 : ℝ) ^ M)⁻¹ * ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
        qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) *
          slotRawProb F R lam b g o τ =
      ((weakMeasState F R lam τ 1).m *
        ((probeY M i * (hadamardAll M *
          Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (b i) (fun r => b r.1) S : ℂ)) *
          hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re := by
    intro τ b hb
    rw [← countSketch_pullback_weightedYBin b i hb]
    set P_op : Matrix (QubitVec M) (QubitVec M) ℂ :=
      (countSketchIso k M b)ᴴ * (probeZ M i ⊗ₖ weightedYBinOp k (b i) (psi k)) * countSketchIso k M b
    -- Expand RHS trace in block-diagonal `z₁, z₂` form
    have hRHS :
        ((weakMeasState F R lam τ 1).m * (P_op ⊗ₖ (1 : Matrix d d ℂ))).trace =
        (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
          P_op z₂ z₁ *
            (unitaryEvol (branchH F R lam z₁) 1 * τ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace :=
      weakMeasState_trace_probeOp F R lam τ P_op
    -- Expand `P_op z₂ z₁` explicitly in `(g, zb₁, zb₂)`
    have hPop : ∀ z₁ z₂ : QubitVec M,
        P_op z₂ z₁ = (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) *
          ∑ g : QubitVec M, ∑ zb₁ : QubitVec (4 * k), ∑ zb₂ : QubitVec (4 * k),
            (if z₁ = effectiveZ b g zb₁ ∧ z₂ = effectiveZ b g zb₂ then
              (qubitSign (g i) : ℂ) * weightedYBinOp k (b i) (psi k) zb₂ zb₁ else 0) := by
      intro z₁ z₂
      dsimp [P_op]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        probeZ_apply, countSketchIso, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      have hcomm1 :
          ∑ x : QubitVec (4 * k),
            (∑ g' : QubitVec M, ∑ zb₂ : QubitVec (4 * k),
              star (if ∀ r, z₂ r = g' r + zb₂ (b r) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) *
                ((if g' = g then (qubitSign (g' i) : ℂ) else 0) * weightedYBinOp k (b i) (psi k) zb₂ x)) *
            (if ∀ r, z₁ r = g r + x (b r) then (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) else 0) =
          ∑ zb₁ : QubitVec (4 * k), (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) *
            ∑ zb₂ : QubitVec (4 * k),
              if z₁ = effectiveZ b g zb₁ ∧ z₂ = effectiveZ b g zb₂ then
                (qubitSign (g i) : ℂ) * weightedYBinOp k (b i) (psi k) zb₂ zb₁ else 0 := by
        refine Finset.sum_congr rfl fun zb₁ _ => ?_
        rw [Finset.sum_eq_single g]
        · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun zb₂ _ => ?_
          have hiff1 : (∀ r, z₁ r = g r + zb₁ (b r)) ↔ z₁ = effectiveZ b g zb₁ :=
            ⟨fun h => funext h, fun h r => congrFun h r⟩
          have hiff2 : (∀ r, z₂ r = g r + zb₂ (b r)) ↔ z₂ = effectiveZ b g zb₂ :=
            ⟨fun h => funext h, fun h r => congrFun h r⟩
          simp only [hiff1, hiff2]
          by_cases h1 : z₁ = effectiveZ b g zb₁ <;> by_cases h2 : z₂ = effectiveZ b g zb₂
          · simp only [h1, h2, ↓reduceIte, and_self, Complex.star_def, Complex.conj_ofReal]
            have hpow : (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) * (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) =
                (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) := by
              norm_cast; push_cast
              rw [one_div_mul_one_div, ← pow_add, show 2 * k + 2 * k = 4 * k by ring]
            calc (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) *
                  ((qubitSign (g i) : ℂ) * weightedYBinOp k (b i) (psi k) zb₂ zb₁) *
                  (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ))
                = ((((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ)) * (((1 / (2 : ℝ) ^ (2 * k) : ℝ) : ℂ))) *
                    ((qubitSign (g i) : ℂ) * weightedYBinOp k (b i) (psi k) zb₂ zb₁) := by ring
              _ = _ := by rw [hpow]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro g' _ hg'; refine Finset.sum_eq_zero fun _ _ => by simp [hg']
        · simp
      rw [hcomm1]
      refine Finset.sum_congr rfl fun zb₁ _ => by simp only [Complex.ofReal_one]
    -- Wait: substitute `hPop` into `hRHS` and collapse `(z₁, z₂)` sum onto `(eff(g, zb₁), eff(g, zb₂))`!
    have hRHS_g :
        ((weakMeasState F R lam τ 1).m * (P_op ⊗ₖ (1 : Matrix d d ℂ))).trace =
        (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
          ((qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) : ℝ) : ℂ) *
            (slotKraus F R lam b g o * τ.m * (slotKraus F R lam b g o)ᴴ).trace := by
      rw [hRHS]
      congr 1
      have hsub :
          ∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
            P_op z₂ z₁ *
              (unitaryEvol (branchH F R lam z₁) 1 * τ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace =
          ∑ g : QubitVec M, ∑ zb₁ : QubitVec (4 * k), ∑ zb₂ : QubitVec (4 * k),
            (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) *
              ((qubitSign (g i) : ℂ) * weightedYBinOp k (b i) (psi k) zb₂ zb₁) *
              (unitaryEvol (hashedBranchH F R lam b g zb₁) 1 * τ.m *
                (unitaryEvol (hashedBranchH F R lam b g zb₂) 1)ᴴ).trace := by
        -- Collapse the `(z₁, z₂)` sum using `hPop`
        simp_rw [hPop, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext z₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        conv_lhs => arg 2; ext z₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun zb₁ _ => ?_
        conv_lhs => arg 2; ext z₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun zb₂ _ => ?_
        rw [Finset.sum_eq_single (effectiveZ b g zb₂)]
        · rw [Finset.sum_eq_single (effectiveZ b g zb₁)]
          · simp only [↓reduceIte, and_self]; rfl
          · intro z₁ _ hz₁; simp [hz₁]
          · simp
        · intro z₂ _ hz₂; refine Finset.sum_eq_zero fun _ _ => by simp [hz₂]
        · simp
      rw [hsub]
      refine Finset.sum_congr rfl fun g _ => ?_
      -- Expand `weightedYBinOp` and `slotKraus`
      have hplus : ∀ zb₁ zb₂ : QubitVec (4 * k),
          (ketPlusAll (4 * k)).vec zb₁ * star ((ketPlusAll (4 * k)).vec zb₂) =
            (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) := by
        intro zb₁ zb₂
        change (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
            starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) = _
        rw [Complex.conj_ofReal]; norm_cast
        rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          inv_pow, one_div]
        push_cast; rfl
      have hexp_o : ∀ o : QubitVec (4 * k),
          ((qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) : ℝ) : ℂ) *
            (slotKraus F R lam b g o * τ.m * (slotKraus F R lam b g o)ᴴ).trace =
          ∑ zb₁ : QubitVec (4 * k), ∑ zb₂ : QubitVec (4 * k),
            (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) *
              ((qubitSign (g i) : ℂ) *
                (((qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) : ℝ) : ℂ) * binMeasProj k o zb₂ zb₁)) *
              (unitaryEvol (hashedBranchH F R lam b g zb₁) 1 * τ.m *
                (unitaryEvol (hashedBranchH F R lam b g zb₂) 1)ᴴ).trace := by
        intro o
        unfold slotKraus
        rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun zb₁ _ => ?_
        rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun zb₂ _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
        simp only [binMeasProj, Matrix.of_apply, star_mul', star_star, Complex.ofReal_mul]
        have hp := hplus zb₁ zb₂
        linear_combination
          ((qubitSign (g i) : ℂ) * (qubitSign (o (b i)) : ℂ) * (psi k (oddCountersOfOutcome k o) : ℂ) *
            (star (binMeasKet k o zb₁) * binMeasKet k o zb₂) *
            (unitaryEvol (hashedBranchH F R lam b g zb₁) 1 * τ.m *
              (unitaryEvol (hashedBranchH F R lam b g zb₂) 1)ᴴ).trace) * hp
      simp_rw [hexp_o]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zb₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun zb₂ _ => ?_
      simp only [weightedYBinOp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
    rw [hRHS_g]
    have hre_lhs :
        ((((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
          ((qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) : ℝ) : ℂ) *
            (slotKraus F R lam b g o * τ.m * (slotKraus F R lam b g o)ᴴ).trace).re =
        ((2 : ℝ) ^ M)⁻¹ * ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
          qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) *
            slotRawProb F R lam b g o τ := by
      have hc : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) = ((((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
      rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Complex.re_ofReal_mul]
      rfl
    exact hre_lhs.symm
  -- Averaging over `b : Fin M → Fin (4 * k)` gives `2 * E[Y_i] = Re Tr(ρ_log(1) * ((Y_i * D_avg) ⊗ I_d))`!
  let D_avg : Matrix (QubitVec M) (QubitVec M) ℂ :=
    hadamardAll M * Matrix.diagonal (fun S : QubitVec M => (avgC S : ℂ)) * hadamardAll M
  have hmean_eq : ∀ τ : MState d,
      2 * probExpect (singleSlotLaw F R lam hk τ) (fun s => slotSignOut s i) =
        ((weakMeasState F R lam τ 1).m * ((probeY M i * D_avg) ⊗ₖ (1 : Matrix d d ℂ))).trace.re := by
    intro τ
    unfold probExpect
    simp only [singleSlotLaw_apply, Fintype.sum_prod_type]
    have hsum_ξ : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)),
        ∑ ξ : QubitVec M,
          ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ *
            slotRawProb F R lam b g o τ * slotSignOut (b, g, o, ξ) i =
        if (b i).val < 3 * k then
          ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) * (((2 : ℝ) ^ M)⁻¹ *
            (qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) *
              slotRawProb F R lam b g o τ))
        else 0 := by
      intro b g o
      have hpull :
          (∑ ξ : QubitVec M,
            ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ *
              slotRawProb F R lam b g o τ * slotSignOut (b, g, o, ξ) i) =
          (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * slotRawProb F R lam b g o τ) *
            ∑ ξ : QubitVec M, extraCoinProb k b o ξ * slotSignOut (b, g, o, ξ) i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
      rw [hpull, sum_extraCoin_slotSignOut]
      split_ifs <;> ring
    simp_rw [hsum_ξ]
    have hsum_b : ∀ b : Fin M → Fin (4 * k),
        ∑ g : QubitVec M, ∑ o : QubitVec (4 * k),
          (if (b i).val < 3 * k then
            ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) * (((2 : ℝ) ^ M)⁻¹ *
              (qubitSign (g i) * qubitSign (o (b i)) * psi k (oddCountersOfOutcome k o) *
                slotRawProb F R lam b g o τ))
          else 0) =
        if (b i).val < 3 * k then
          ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) *
            ((weakMeasState F R lam τ 1).m *
              ((probeY M i * (hadamardAll M *
                Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (b i) (fun r => b r.1) S : ℂ)) *
                hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re
        else 0 := by
      intro b
      by_cases hb : (b i).val < 3 * k
      · simp only [hb, ↓reduceIte, ← Finset.mul_sum]
        rw [hfixed_b_id τ b hb]
      · simp [hb]
    simp_rw [hsum_b]
    -- Reindex `b : Fin M → Fin (4 * k)` into `(b₀ : Fin (4 * k), h : {r ≠ i} → Fin (4 * k))`
    let e_b : Fin (4 * k) × ({r : Fin M // r ≠ i} → Fin (4 * k)) ≃ (Fin M → Fin (4 * k)) :=
      { toFun := fun p r => if hr : r = i then p.1 else p.2 ⟨r, hr⟩
        invFun := fun b => (b i, fun r => b r.1)
        left_inv := fun ⟨b₀, h⟩ => Prod.ext (by simp) (funext fun r => by simp [r.2])
        right_inv := fun b => by funext r; by_cases hr : r = i <;> simp [hr] }
    rw [← Equiv.sum_comp e_b, Fintype.sum_prod_type]
    have hcard_split : ((4 * k : ℝ) ^ M) = (4 * k : ℝ) * N_h := by
      have hcard_eq : Fintype.card (Fin M → Fin (4 * k)) =
          Fintype.card (Fin (4 * k) × ({r : Fin M // r ≠ i} → Fin (4 * k))) :=
        Fintype.card_congr e_b.symm
      rw [Fintype.card_prod, Fintype.card_fin] at hcard_eq
      have hL_card : Fintype.card (Fin M → Fin (4 * k)) = (4 * k) ^ M := by
        simp [Fintype.card_pi, Finset.prod_const]
      rw [hL_card] at hcard_eq
      have hc := congrArg (fun n : ℕ => (n : ℝ)) hcard_eq
      push_cast at hc
      exact hc
    have h4k_rpos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast h4k_pos
    have hfactor : 2 * (((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ)) = (3 * k : ℝ)⁻¹ * N_h⁻¹ := by
      rw [hcard_split, mul_inv]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hk_ne, hNh_pos.ne']
      ring
    have he_apply : ∀ (b₀ : Fin (4 * k)) (h : {r : Fin M // r ≠ i} → Fin (4 * k)),
        e_b (b₀, h) i = b₀ ∧ (fun r : {r : Fin M // r ≠ i} => e_b (b₀, h) r.1) = h := by
      intro b₀ h; constructor
      · simp [e_b]
      · funext r; simp [e_b, r.2]
    rw [Finset.mul_sum]
    have hpull_b₀ :
        ∑ b₀ : Fin (4 * k), 2 * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
          (if (e_b (b₀, h) i).val < 3 * k then
            ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) *
              ((weakMeasState F R lam τ 1).m *
                ((probeY M i * (hadamardAll M *
                  Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (e_b (b₀, h) i) (fun r => e_b (b₀, h) r.1) S : ℂ)) *
                  hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re
          else 0) =
        ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
          (3 * k : ℝ)⁻¹ * N_h⁻¹ * ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
            ((weakMeasState F R lam τ 1).m *
              ((probeY M i * (hadamardAll M *
                Matrix.diagonal (fun S : QubitVec M => (signedCorrection i b₀ h S : ℂ)) *
                hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      by_cases hb₀ : b₀.val < 3 * k
      · simp only [hb₀, ↓reduceIte]
        have hrew : ∀ h : {r : Fin M // r ≠ i} → Fin (4 * k),
            (if (e_b (b₀, h) i).val < 3 * k then
              ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) *
                ((weakMeasState F R lam τ 1).m *
                  ((probeY M i * (hadamardAll M *
                    Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (e_b (b₀, h) i) (fun r => e_b (b₀, h) r.1) S : ℂ)) *
                    hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re
            else 0) =
            (((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ)) *
              ((weakMeasState F R lam τ 1).m *
                ((probeY M i * (hadamardAll M *
                  Matrix.diagonal (fun S : QubitVec M => (signedCorrection i b₀ h S : ℂ)) *
                  hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re := by
          intro h; rw [(he_apply b₀ h).1, (he_apply b₀ h).2, ite_eq_left_iff.mpr (fun hn => False.elim (hn hb₀))]
        simp_rw [hrew]
        rw [← Finset.mul_sum, ← mul_assoc, hfactor]
      · simp only [hb₀, ↓reduceIte]
        have h0 : ∀ h : {r : Fin M // r ≠ i} → Fin (4 * k),
            (if (e_b (b₀, h) i).val < 3 * k then
              ((4 * k : ℝ) ^ M)⁻¹ * (2 / 3 : ℝ) *
                ((weakMeasState F R lam τ 1).m *
                  ((probeY M i * (hadamardAll M *
                    Matrix.diagonal (fun S : QubitVec M => (signedCorrection i (e_b (b₀, h) i) (fun r => e_b (b₀, h) r.1) S : ℂ)) *
                    hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ))).trace.re
            else 0) = 0 := by
          intro h; rw [(he_apply b₀ h).1, ite_eq_right_iff.mpr (fun hp => False.elim (hb₀ hp))]
        simp_rw [h0, Finset.sum_const_zero, mul_zero]
    rw [hpull_b₀]
    -- Pull the finite sum inside trace to reconstruct `D_avg`
    have hD_avg_eq : D_avg =
        ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
          (((3 * k : ℝ)⁻¹ * N_h⁻¹ : ℝ) : ℂ) •
            ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
              (hadamardAll M *
                Matrix.diagonal (fun S : QubitVec M => (signedCorrection i b₀ h S : ℂ)) *
                hadamardAll M) := by
      dsimp [D_avg]
      conv_rhs =>
        arg 2; ext b₀
        rw [← Finset.sum_mul, ← Matrix.mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul]
      rw [← Finset.sum_mul, ← Matrix.mul_sum]
      congr 1; congr 1
      ext S₁ S₂
      by_cases hS : S₁ = S₂
      · subst hS
        simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
          avgC, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₀ _ => ?_
        refine Finset.sum_congr rfl fun h _ => by ring
      · simp [Matrix.diagonal_apply_ne _ hS, Matrix.sum_apply]
    rw [hD_avg_eq, Matrix.mul_sum]
    have hkron_sum :
        ((∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
            probeY M i * ((((3 * k : ℝ)⁻¹ * N_h⁻¹ : ℝ) : ℂ) •
              ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
                hadamardAll M * Matrix.diagonal (fun S => (signedCorrection i b₀ h S : ℂ)) * hadamardAll M)) ⊗ₖ
          (1 : Matrix d d ℂ)) =
        ∑ b₀ ∈ Finset.univ.filter (fun c : Fin (4 * k) => c.val < 3 * k),
          (((3 * k : ℝ)⁻¹ * N_h⁻¹ : ℝ) : ℂ) •
            ∑ h : {r : Fin M // r ≠ i} → Fin (4 * k),
              ((probeY M i * (hadamardAll M * Matrix.diagonal (fun S => (signedCorrection i b₀ h S : ℂ)) *
                hadamardAll M)) ⊗ₖ (1 : Matrix d d ℂ)) := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_smul,
        Matrix.mul_sum, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₀ _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hkron_sum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  -- Pure-state discrepancy bound `|2 E[Y_i] - probeYMean| ≤ 5 * lam * D_bound * √q_φ`
  have hpure_diff : ∀ φ : Ket d,
      |2 * probExpect (singleSlotLaw F R lam hk (MState.pure φ)) (fun s => slotSignOut s i) -
        probeYMean F R lam (MState.pure φ) i| ≤
        5 * lam * D_bound * Real.sqrt ((replayState F R lam (MState.pure φ)).exp_val (R i ^ 2)) := by
    intro φ
    rw [hmean_eq (MState.pure φ)]
    let Δ : QubitVec M → ℝ := fun S => avgC S - 1
    let D_diff : Matrix (QubitVec M) (QubitVec M) ℂ :=
      hadamardAll M * Matrix.diagonal (fun S : QubitVec M => (Δ S : ℂ)) * hadamardAll M
    have hD_sub : D_avg - 1 = D_diff := by
      dsimp [D_avg, D_diff, Δ]
      have h1 : (1 : Matrix (QubitVec M) (QubitVec M) ℂ) =
          hadamardAll M * Matrix.diagonal (fun _ : QubitVec M => (1 : ℂ)) * hadamardAll M := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hadamardAll_mul_self]
      nth_rw 1 [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext S₁ S₂
      by_cases hS : S₁ = S₂
      · subst hS; simp
      · simp [hS]
    -- Rewrite LHS difference as `Re ⟨ψ_X | ((-probeY M i) * diag(Δ) ⊗ 1) | ψ_X⟩`
    let ψ_X : EuclideanSpace ℂ (QubitVec M × d) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ) (unitaryEvol (weakMeasH_Xbasis F R lam) 1)
        (WithLp.toLp 2 (ketZeroAll M ⊗ᵠ φ).vec)
    have hH_conj_Y : hadamardAll M * probeY M i * hadamardAll M = -probeY M i := by
      have h1 : hadamardAll M * probeY M i * hadamardAll M =
          Complex.I • (probeZ M i * probeX M i) := by
        rw [probeY_eq_I_mul_probeX_probeZ, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc hadamardAll M * (probeX M i * probeZ M i) * hadamardAll M
            = (hadamardAll M * probeX M i * hadamardAll M) *
              (hadamardAll M * probeZ M i * hadamardAll M) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (hadamardAll M) (hadamardAll M), hadamardAll_mul_self,
                Matrix.one_mul]
          _ = probeZ M i * probeX M i := by rw [hadamardAll_conj_probeX, hadamardAll_conj_probeZ]
      have hanti : probeZ M i * probeX M i = -(probeX M i * probeZ M i) := by
        have h := pauliMat_anticomm_of_symplectic_one (P := probePauli M i .Z) (Q := probePauli M i .X) (by
          unfold pauliSymplectic
          rw [Finset.sum_eq_single i]
          · simp [probePauli, pauli1Symplectic, pauli1X, pauli1Z]
          · intro j _ hji; simp [probePauli, hji, pauli1Symplectic, pauli1X, pauli1Z]
          · simp)
        exact h
      rw [h1, hanti, smul_neg, ← probeY_eq_I_mul_probeX_probeZ]
    have hlhs_X :
        ((weakMeasState F R lam (MState.pure φ) 1).m * ((probeY M i * D_avg) ⊗ₖ (1 : Matrix d d ℂ))).trace.re -
          probeYMean F R lam (MState.pure φ) i =
        (vecExpVal ψ_X (((-probeY M i) * Matrix.diagonal (fun S : QubitVec M => (Δ S : ℂ))) ⊗ₖ
          (1 : Matrix d d ℂ))).re := by
      unfold probeYMean
      change ((weakMeasState F R lam (MState.pure φ) 1).m * ((probeY M i * D_avg) ⊗ₖ (1 : Matrix d d ℂ))).trace.re -
        ((weakMeasState F R lam (MState.pure φ) 1).m * (probeY M i ⊗ₖ (1 : Matrix d d ℂ))).trace.re = _
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
      have hsub_op : ((probeY M i * D_avg) ⊗ₖ (1 : Matrix d d ℂ)) - (probeY M i ⊗ₖ (1 : Matrix d d ℂ)) =
          (probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ) := by
        rw [← hD_sub, Matrix.mul_sub, Matrix.mul_one]
        ext ⟨a₁, x⟩ ⟨a₂, y⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hsub_op]
      congr 1
      -- Conjugate by `H_M ⊗ 1_d`
      let H_M1 : Matrix (QubitVec M × d) (QubitVec M × d) ℂ := hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)
      have hHM1_sq : H_M1 * H_M1 = 1 := by
        simp [H_M1, ← Matrix.mul_kronecker_mul, hadamardAll_mul_self]
      have hHM1_H : H_M1ᴴ = H_M1 := by
        simp [H_M1, Matrix.conjTranspose_kronecker, hadamardAll_hermitian]
      have hconj_op : H_M1 * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) * H_M1 =
          ((-probeY M i) * Matrix.diagonal (fun S : QubitVec M => (Δ S : ℂ))) ⊗ₖ (1 : Matrix d d ℂ) := by
        dsimp [H_M1, D_diff]
        simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        congr 1
        calc hadamardAll M * (probeY M i * (hadamardAll M * Matrix.diagonal (fun S => (Δ S : ℂ)) * hadamardAll M)) * hadamardAll M
            = (hadamardAll M * probeY M i * hadamardAll M) * Matrix.diagonal (fun S => (Δ S : ℂ)) *
              (hadamardAll M * hadamardAll M) := by simp only [Matrix.mul_assoc]
          _ = (-probeY M i) * Matrix.diagonal (fun S => (Δ S : ℂ)) := by
              rw [hH_conj_Y, hadamardAll_mul_self, Matrix.mul_one]
      have hψX_vec : ψ_X.ofLp = H_M1 *ᵥ (unitaryEvol (weakMeasH F R lam) 1 *ᵥ (ketPlusAll M ⊗ᵠ φ).vec) := by
        dsimp [ψ_X]
        rw [unitaryEvol_weakMeasH_Xbasis]
        have hinit : H_M1 *ᵥ (ketZeroAll M ⊗ᵠ φ).vec = (ketPlusAll M ⊗ᵠ φ).vec := by
          ext ⟨z, x⟩
          simp only [H_M1, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type]
          change ∑ z' : QubitVec M, ∑ x' : d,
            (hadamardAll M z z' * if x = x' then 1 else 0) * ((ketZeroAll M).vec z' * φ.vec x') =
            (ketPlusAll M).vec z * φ.vec x
          have hinner : ∀ z' : QubitVec M,
              ∑ x' : d, (hadamardAll M z z' * if x = x' then 1 else 0) * ((ketZeroAll M).vec z' * φ.vec x') =
              hadamardAll M z z' * (ketZeroAll M).vec z' * φ.vec x := by
            intro z'
            rw [Finset.sum_eq_single x]
            · simp [mul_assoc]
            · intro x' _ hx'; simp [Ne.symm hx']
            · simp
          simp_rw [hinner, ← Finset.sum_mul]
          congr 1
          exact congrFun (hadamardAll_mulVec_ketZeroAll M) z
        change (H_M1 * unitaryEvol (weakMeasH F R lam) 1 * H_M1) *ᵥ (ketZeroAll M ⊗ᵠ φ).vec = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinit]
      have hvec_conj : ∀ (U A : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) (v : QubitVec M × d → ℂ),
          vecExpVal (WithLp.toLp 2 (U *ᵥ v)) A = vecExpVal (WithLp.toLp 2 v) (Uᴴ * A * U) := by
        intro U A v
        rw [Matrix.mul_assoc, vecExpVal_mul (WithLp.toLp 2 v) Uᴴ (A * U), Matrix.conjTranspose_conjTranspose]
        unfold vecExpVal
        rw [Matrix.mulVec_mulVec]
      have htr_eq : ((weakMeasState F R lam (MState.pure φ) 1).m * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ))).trace =
          vecExpVal (WithLp.toLp 2 (unitaryEvol (weakMeasH F R lam) 1 *ᵥ (ketPlusAll M ⊗ᵠ φ).vec))
            ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) := by
        unfold weakMeasState
        rw [← MState.pure_prod_pure, mstateConj_m]
        have hcyc : (unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m *
              (unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ))).trace =
            ((MState.pure (ketPlusAll M ⊗ᵠ φ)).m *
              ((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) *
                unitaryEvol (weakMeasH F R lam) 1)).trace := by
          calc _ = ((unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m) *
                ((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ))) *
                (unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m)).trace :=
                Matrix.trace_mul_comm _ _
            _ = (((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) *
                unitaryEvol (weakMeasH F R lam) 1) * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m).trace := by
                simp only [Matrix.mul_assoc]
            _ = _ := Matrix.trace_mul_comm _ _
        rw [hcyc, trace_pure_mul, ← hvec_conj]
      rw [htr_eq, ← hconj_op]
      have hψX_eq : ψ_X = WithLp.toLp 2 (H_M1 *ᵥ (unitaryEvol (weakMeasH F R lam) 1 *ᵥ (ketPlusAll M ⊗ᵠ φ).vec)) := by
        ext p; exact congrFun hψX_vec p
      conv_rhs => rw [hψX_eq, hvec_conj, hHM1_H]
      have hcancel : H_M1 * (H_M1 * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) * H_M1) * H_M1 =
          ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) := by
        calc H_M1 * (H_M1 * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) * H_M1) * H_M1
            = (H_M1 * H_M1) * ((probeY M i * D_diff) ⊗ₖ (1 : Matrix d d ℂ)) * (H_M1 * H_M1) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hHM1_sq, Matrix.one_mul, Matrix.mul_one]
      rw [hcancel]
    -- Now evaluate `vecExpVal ψ_X (((-probeY M i) * diag(Δ)) ⊗ 1)` directly in `(S, x)`!
    have hY_apply : ∀ S₁ S₂ : QubitVec M,
        (-probeY M i) S₁ S₂ =
          if S₂ = flipBit S₁ i then (if S₁ i = 0 then Complex.I else -Complex.I) else 0 := by
      intro S₁ S₂
      rw [Matrix.neg_apply, probeY, pauliMat_apply]
      by_cases hS : S₂ = flipBit S₁ i
      · subst hS
        simp only [↓reduceIte]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest :
            (∏ r ∈ Finset.univ.erase i, pauli1Mat (probePauli M i .Y r) (S₁ r) (flipBit S₁ i r)) = 1 :=
          Finset.prod_eq_one fun r hr => by
            have hne : r ≠ i := Finset.ne_of_mem_erase hr
            have hfb : flipBit S₁ i r = S₁ r := by simp [flipBit, hne]
            rw [hfb]; simp [probePauli, hne, pauli1Mat]
        rw [hrest, mul_one]
        simp only [probePauli, ↓reduceIte, pauli1Mat, flipBit]
        generalize hb : S₁ i = b; fin_cases b <;> simp [Qubit.Y]
      · simp only [hS, ↓reduceIte]
        have hex : ∃ r : Fin M, S₂ r ≠ flipBit S₁ i r := by
          by_contra hall; push Not at hall; exact hS (funext hall)
        rcases hex with ⟨r, hr⟩
        have h0 : ∏ j : Fin M, pauli1Mat (probePauli M i .Y j) (S₁ j) (S₂ j) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          by_cases hri : r = i
          · subst hri
            simp only [probePauli, ↓reduceIte, pauli1Mat, flipBit] at hr ⊢
            generalize ha : S₁ r = a at hr ⊢; generalize hb : S₂ r = b at hr ⊢
            fin_cases a <;> fin_cases b <;> simp_all [Qubit.Y]
          · simp only [probePauli, hri, ↓reduceIte, pauli1Mat, flipBit] at hr ⊢
            have : S₁ r ≠ S₂ r := Ne.symm hr
            simp [this]
        rw [h0, neg_zero]
    have hvec_sum :
        (vecExpVal ψ_X (((-probeY M i) * Matrix.diagonal (fun S : QubitVec M => (Δ S : ℂ))) ⊗ₖ
          (1 : Matrix d d ℂ))).re =
        2 * (∑ S ∈ Finset.univ.filter (fun S : QubitVec M => S i = 0), ∑ x : d,
          (star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re) := by
      have hterm :
          vecExpVal ψ_X (((-probeY M i) * Matrix.diagonal (fun S : QubitVec M => (Δ S : ℂ))) ⊗ₖ
            (1 : Matrix d d ℂ)) =
          ∑ S : QubitVec M, ∑ x : d,
            star (ψ_X.ofLp (S, x)) *
              ((if S i = 0 then Complex.I else -Complex.I) * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x)) := by
        unfold vecExpVal
        simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.mul_diagonal, hY_apply, Fintype.sum_prod_type, Pi.star_apply]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
        congr 1
        rw [Finset.sum_eq_single (flipBit S i)]
        · rw [Finset.sum_eq_single x]
          · have hΔf : Δ (flipBit S i) = Δ S := by dsimp [Δ]; rw [havgC_flip]
            simp only [↓reduceIte, mul_one, hΔf]
          · intro y _ hy; simp [Ne.symm hy]
          · simp
        · intro S₂ _ hS₂; refine Finset.sum_eq_zero fun _ _ => by simp [hS₂]
        · simp
      rw [hterm, Complex.re_sum]
      simp_rw [Complex.re_sum]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun S : QubitVec M => S i = 0)
        (f := fun S => ∑ x : d, (star (ψ_X.ofLp (S, x)) *
          ((if S i = 0 then Complex.I else -Complex.I) * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re)).symm
      rw [hsplit]
      have hpart0 :
          ∑ S ∈ Finset.univ.filter (fun S : QubitVec M => S i = 0), ∑ x : d,
            (star (ψ_X.ofLp (S, x)) * ((if S i = 0 then Complex.I else -Complex.I) * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re =
          ∑ S ∈ Finset.univ.filter (fun S : QubitVec M => S i = 0), ∑ x : d,
            (star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re :=
        Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun x _ => by
          simp [(Finset.mem_filter.mp hS).2]
      have hpart1 :
          ∑ S ∈ Finset.univ.filter (fun S : QubitVec M => ¬ S i = 0), ∑ x : d,
            (star (ψ_X.ofLp (S, x)) * ((if S i = 0 then Complex.I else -Complex.I) * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re =
          ∑ S ∈ Finset.univ.filter (fun S : QubitVec M => S i = 0), ∑ x : d,
            (star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re := by
        refine Finset.sum_bij (fun S _ => flipBit S i) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          have h1 : S i = 1 := by generalize hb : S i = b at hS ⊢; fin_cases b <;> simp_all
          simp [flipBit, h1]
        · intro S₁ _ S₂ _ heq
          have := congrArg (fun t => flipBit t i) heq
          simpa [flipBit_invol] using this
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
          refine ⟨flipBit T i, ?_, flipBit_invol T i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit, ↓reduceIte, hT]
          decide
        · intro S hS
          have hnot0 : ¬ S i = 0 := (Finset.mem_filter.mp hS).2
          have hΔf : Δ (flipBit S i) = Δ S := by dsimp [Δ]; rw [havgC_flip]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [hnot0, ↓reduceIte, flipBit_invol, hΔf]
          -- `Re(star a * (-i * r * b)) = Re(star b * (i * r * a))` since they are complex conjugates!
          have hconj : star (star (ψ_X.ofLp (S, x)) * (-Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))) =
              star (ψ_X.ofLp (flipBit S i, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (S, x)) := by
            simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I,
              Complex.conj_ofReal, Complex.conj_conj, neg_neg]
            ring
          have hre := congrArg Complex.re hconj
          simp only [Complex.star_def, Complex.conj_re] at hre
          exact hre
      rw [hpart0, hpart1]; ring
    -- Bound the `S i = 0` sum via Cauchy-Schwarz against `logicalFlipTailNorm` and `flipProb`!
    rw [hlhs_X, hvec_sum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    set S0 := Finset.univ.filter (fun S : QubitVec M => S i = 0)
    have hcs_sum :
        |∑ S ∈ S0, ∑ x : d, (star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re| ≤
        Real.sqrt (∑ S ∈ S0, ∑ x : d, (|Δ S| * ‖ψ_X.ofLp (S, x)‖) ^ 2) *
          Real.sqrt (∑ S ∈ S0, ∑ x : d, ‖ψ_X.ofLp (flipBit S i, x)‖ ^ 2) := by
      have htri :
          |∑ S ∈ S0, ∑ x : d, (star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re| ≤
          ∑ p ∈ S0 ×ˢ (Finset.univ : Finset d),
            (|Δ p.1| * ‖ψ_X.ofLp (p.1, p.2)‖) * ‖ψ_X.ofLp (flipBit p.1 i, p.2)‖ := by
        rw [Finset.sum_product]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        calc |(star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))).re|
            ≤ ‖star (ψ_X.ofLp (S, x)) * (Complex.I * (Δ S : ℂ) * ψ_X.ofLp (flipBit S i, x))‖ :=
              Complex.abs_re_le_norm _
          _ = (|Δ S| * ‖ψ_X.ofLp (S, x)‖) * ‖ψ_X.ofLp (flipBit S i, x)‖ := by
              simp only [norm_mul, norm_star, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs]
              ring
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (S0 ×ˢ (Finset.univ : Finset d))
        (fun p => |Δ p.1| * ‖ψ_X.ofLp (p.1, p.2)‖)
        (fun p => ‖ψ_X.ofLp (flipBit p.1 i, p.2)‖)
      simpa [Finset.sum_product] using htri.trans hcs
    -- First square root `≤ (5 / 2) * D_ℓ(1) ≤ (5 / 2) * D_bound`
    have hfirst_sq :
        ∑ S ∈ S0, ∑ x : d, (|Δ S| * ‖ψ_X.ofLp (S, x)‖) ^ 2 ≤
          ((5 / 2) * logicalFlipTailNorm F R lam φ (psiCutoff k) 1) ^ 2 := by
      have htail_sq : (logicalFlipTailNorm F R lam φ (psiCutoff k) 1) ^ 2 =
          ∑ S : QubitVec M, ∑ x : d,
            if psiCutoff k ≤ hammingWeight S then ‖ψ_X.ofLp (S, x)‖ ^ 2 else 0 := by
        unfold logicalFlipTailNorm occNorm
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => ?_
        simp only [Matrix.ofLp_toEuclideanCLM, projGe, Matrix.mulVec_diagonal]
        split_ifs <;> simp [ψ_X]
      rw [mul_pow, htail_sq, Finset.mul_sum]
      calc ∑ S ∈ S0, ∑ x : d, (|Δ S| * ‖ψ_X.ofLp (S, x)‖) ^ 2
          ≤ ∑ S : QubitVec M,
              (if S i = 0 then ∑ x : d, (|Δ S| * ‖ψ_X.ofLp (S, x)‖) ^ 2 else 0) := by
            rw [← Finset.sum_filter]
        _ ≤ ∑ S : QubitVec M, (5 / 2 : ℝ) ^ 2 *
              ∑ x : d, (if psiCutoff k ≤ hammingWeight S then ‖ψ_X.ofLp (S, x)‖ ^ 2 else 0) := by
            refine Finset.sum_le_sum fun S _ => ?_
            by_cases hSi : S i = 0
            · simp only [hSi, ↓reduceIte]
              by_cases hwt : psiCutoff k ≤ hammingWeight S
              · simp only [hwt, ↓reduceIte, Finset.mul_sum]
                refine Finset.sum_le_sum fun x _ => ?_
                have hΔ_le : |Δ S| ≤ 5 / 2 := (havgC_props S).2
                rw [mul_pow]
                have hsq : |Δ S| ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hΔ_le 2
                exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              · have hlt : otherFlipCount i S < psiCutoff k := by
                  rw [otherFlipCount_eq_hammingWeight_of_zero i S hSi]; omega
                have hΔ0 : Δ S = 0 := by dsimp [Δ]; rw [(havgC_props S).1 hlt, sub_self]
                simp [hwt, hΔ0]
            · simp only [hSi, ↓reduceIte]
              exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by split_ifs <;> positivity)
    have hfirst : Real.sqrt (∑ S ∈ S0, ∑ x : d, (|Δ S| * ‖ψ_X.ofLp (S, x)‖) ^ 2) ≤
        (5 / 2) * D_bound := by
      have h1 := Real.sqrt_le_sqrt hfirst_sq
      have hD_nn_φ : 0 ≤ logicalFlipTailNorm F R lam φ (psiCutoff k) 1 := norm_nonneg _
      rw [Real.sqrt_sq (mul_nonneg (by norm_num) hD_nn_φ)] at h1
      linarith [hD_bound φ]
    -- Second square root `= √(flipProb F R lam (MState.pure φ) i 1) ≤ lam * √q_φ`
    have hsecond_eq :
        ∑ S ∈ S0, ∑ x : d, ‖ψ_X.ofLp (flipBit S i, x)‖ ^ 2 =
          flipProb F R lam (MState.pure φ) i 1 := by
      have hflip_X : flipProb F R lam (MState.pure φ) i 1 =
          (vecExpVal ψ_X ((Matrix.diagonal (fun T : QubitVec M => if T i = 1 then (1 : ℂ) else 0)) ⊗ₖ
            (1 : Matrix d d ℂ))).re := by
        unfold flipProb weakMeasState
        rw [← MState.pure_prod_pure]
        have hdiag_proj : hadamardAll M * (probeProjMinus M i).mat * hadamardAll M =
            Matrix.diagonal (fun T : QubitVec M => if T i = 1 then (1 : ℂ) else 0) := by
          have h1 : (probeProjMinus M i).mat =
              ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i) := by
            unfold probeProjMinus
            rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one]
            ext a b
            simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
            rfl
          rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, hadamardAll_mul_self, hadamardAll_conj_probeX]
          ext T₁ T₂
          by_cases hT : T₁ = T₂
          · subst hT
            simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, probeZ_apply,
              ↓reduceIte, Matrix.diagonal_apply_eq, smul_eq_mul]
            generalize hb : T₁ i = b
            fin_cases b
            · simp [qubitSign]
            · simp [qubitSign]; ring
          · simp [Matrix.one_apply_ne hT, probeZ_apply, hT]
        change ((mstateConj (unitaryEvol (weakMeasH F R lam) 1) (unitaryEvol_unitary _ 1)
          (MState.pure (ketPlusAll M ⊗ᵠ φ))).m * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ))).trace.re = _
        rw [mstateConj_m]
        congr 1
        let H_M1 : Matrix (QubitVec M × d) (QubitVec M × d) ℂ := hadamardAll M ⊗ₖ (1 : Matrix d d ℂ)
        have hHM1_sq : H_M1 * H_M1 = 1 := by
          simp [H_M1, ← Matrix.mul_kronecker_mul, hadamardAll_mul_self]
        have hHM1_H : H_M1ᴴ = H_M1 := by
          simp [H_M1, Matrix.conjTranspose_kronecker, hadamardAll_hermitian]
        have hconj_p : H_M1 * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) * H_M1 =
            (Matrix.diagonal (fun T : QubitVec M => if T i = 1 then (1 : ℂ) else 0)) ⊗ₖ (1 : Matrix d d ℂ) := by
          dsimp [H_M1]; simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, hdiag_proj]
        have hψX_vec : ψ_X.ofLp = H_M1 *ᵥ (unitaryEvol (weakMeasH F R lam) 1 *ᵥ (ketPlusAll M ⊗ᵠ φ).vec) := by
          dsimp [ψ_X]
          rw [unitaryEvol_weakMeasH_Xbasis]
          have hinit : H_M1 *ᵥ (ketZeroAll M ⊗ᵠ φ).vec = (ketPlusAll M ⊗ᵠ φ).vec := by
            ext ⟨z, x⟩
            simp only [H_M1, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
              Fintype.sum_prod_type]
            change ∑ z' : QubitVec M, ∑ x' : d,
              (hadamardAll M z z' * if x = x' then 1 else 0) * ((ketZeroAll M).vec z' * φ.vec x') =
              (ketPlusAll M).vec z * φ.vec x
            have hinner : ∀ z' : QubitVec M,
                ∑ x' : d, (hadamardAll M z z' * if x = x' then 1 else 0) * ((ketZeroAll M).vec z' * φ.vec x') =
                hadamardAll M z z' * (ketZeroAll M).vec z' * φ.vec x := by
              intro z'; rw [Finset.sum_eq_single x]
              · simp [mul_assoc]
              · intro x' _ hx'; simp [Ne.symm hx']
              · simp
            simp_rw [hinner, ← Finset.sum_mul]
            congr 1; exact congrFun (hadamardAll_mulVec_ketZeroAll M) z
          change (H_M1 * unitaryEvol (weakMeasH F R lam) 1 * H_M1) *ᵥ (ketZeroAll M ⊗ᵠ φ).vec = _
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinit]
        have hvec_conj : ∀ (U A : Matrix (QubitVec M × d) (QubitVec M × d) ℂ) (v : QubitVec M × d → ℂ),
            vecExpVal (WithLp.toLp 2 (U *ᵥ v)) A = vecExpVal (WithLp.toLp 2 v) (Uᴴ * A * U) := by
          intro U A v
          rw [Matrix.mul_assoc, vecExpVal_mul (WithLp.toLp 2 v) Uᴴ (A * U), Matrix.conjTranspose_conjTranspose]
          unfold vecExpVal
          rw [Matrix.mulVec_mulVec]
        have hcyc : (unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m *
              (unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ))).trace =
            ((MState.pure (ketPlusAll M ⊗ᵠ φ)).m *
              ((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) *
                unitaryEvol (weakMeasH F R lam) 1)).trace := by
          calc _ = ((unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m) *
                ((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ))) *
                (unitaryEvol (weakMeasH F R lam) 1 * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m)).trace :=
                Matrix.trace_mul_comm _ _
            _ = (((unitaryEvol (weakMeasH F R lam) 1)ᴴ * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) *
                unitaryEvol (weakMeasH F R lam) 1) * (MState.pure (ketPlusAll M ⊗ᵠ φ)).m).trace := by
                simp only [Matrix.mul_assoc]
            _ = _ := Matrix.trace_mul_comm _ _
        rw [hcyc, trace_pure_mul, ← hvec_conj, ← hconj_p]
        have hψX_eq : ψ_X = WithLp.toLp 2 (H_M1 *ᵥ (unitaryEvol (weakMeasH F R lam) 1 *ᵥ (ketPlusAll M ⊗ᵠ φ).vec)) := by
          ext p; exact congrFun hψX_vec p
        conv_rhs => rw [hψX_eq, hvec_conj, hHM1_H]
        have hcancel : H_M1 * (H_M1 * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) * H_M1) * H_M1 =
            ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) := by
          calc H_M1 * (H_M1 * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) * H_M1) * H_M1
              = (H_M1 * H_M1) * ((probeProjMinus M i).mat ⊗ₖ (1 : Matrix d d ℂ)) * (H_M1 * H_M1) := by
                simp only [Matrix.mul_assoc]
            _ = _ := by rw [hHM1_sq, Matrix.one_mul, Matrix.mul_one]
        rw [hcancel]
      rw [hflip_X]
      have hvec_diag :
          (vecExpVal ψ_X ((Matrix.diagonal (fun T : QubitVec M => if T i = 1 then (1 : ℂ) else 0)) ⊗ₖ
            (1 : Matrix d d ℂ))).re =
          ∑ T ∈ Finset.univ.filter (fun T : QubitVec M => T i = 1), ∑ x : d, ‖ψ_X.ofLp (T, x)‖ ^ 2 := by
        unfold vecExpVal
        simp only [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.diagonal_apply, Fintype.sum_prod_type, Pi.star_apply]
        have hinner : ∀ (T : QubitVec M) (x : d),
            star (ψ_X.ofLp (T, x)) *
              (∑ T' : QubitVec M, ∑ y : d,
                ((if T = T' then (if T i = 1 then (1 : ℂ) else 0) else 0) * if x = y then 1 else 0) *
                  ψ_X.ofLp (T', y)) =
            if T i = 1 then ((‖ψ_X.ofLp (T, x)‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro T x
          rw [Finset.sum_eq_single T]
          · rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, mul_one]
              split_ifs
              · rw [one_mul, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · simp
            · intro y _ hy; simp [Ne.symm hy]
            · simp
          · intro T' _ hT'; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hT']
          · simp
        simp_rw [hinner, Complex.re_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun x _ => Complex.ofReal_re _
        · simp
      rw [hvec_diag]
      refine Finset.sum_bij (fun S _ => flipBit S i) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        simp [flipBit, hS]
      · intro S₁ _ S₂ _ heq
        have := congrArg (fun t => flipBit t i) heq; simpa [flipBit_invol] using this
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨flipBit T i, ?_, flipBit_invol T i⟩
        simp [S0, flipBit, hT]
      · intro S _; rfl
    have hsecond : Real.sqrt (∑ S ∈ S0, ∑ x : d, ‖ψ_X.ofLp (flipBit S i, x)‖ ^ 2) ≤
        lam * Real.sqrt ((replayState F R lam (MState.pure φ)).exp_val (R i ^ 2)) := by
      rw [hsecond_eq]
      have hfb := frame_flip_bound F R hlam.le (MState.pure φ) i zero_le_one le_rfl
      rw [mul_one] at hfb
      calc Real.sqrt (flipProb F R lam (MState.pure φ) i 1)
          ≤ Real.sqrt (lam ^ 2 * (replayState F R lam (MState.pure φ)).exp_val (R i ^ 2)) :=
            Real.sqrt_le_sqrt hfb
        _ = lam * Real.sqrt ((replayState F R lam (MState.pure φ)).exp_val (R i ^ 2)) := by
            rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    have hcomb := hcs_sum.trans (mul_le_mul hfirst hsecond (Real.sqrt_nonneg _) (by positivity))
    linarith
  -- Extend from pure states to mixed `ρ` via spectral decomposition + Cauchy-Schwarz!
  obtain ⟨p, φ, hp_nn, hp_sum, hρ_decomp⟩ := mstate_spectral_decomp ρ
  have hsingle_lin : probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) =
      ∑ a : d, p a * probExpect (singleSlotLaw F R lam hk (MState.pure (φ a))) (fun s => slotSignOut s i) := by
    unfold probExpect
    simp only [singleSlotLaw_apply, slotRawProb]
    have hmat : ∀ s : SlotOutcome M k,
        (slotKraus F R lam s.1 s.2.1 s.2.2.1 * ρ.m * (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ).trace.re =
        ∑ a : d, p a * (slotKraus F R lam s.1 s.2.1 s.2.2.1 * (MState.pure (φ a)).m *
          (slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ).trace.re := by
      intro s
      rw [hρ_decomp, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [hmat, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hlog_lin : probeYMean F R lam ρ i = ∑ a : d, p a * probeYMean F R lam (MState.pure (φ a)) i := by
    unfold probeYMean weakMeasState
    rw [mstateConj_exp_val]
    simp only [mstateConj_exp_val]
    have hprod_decomp : ((MState.pure (ketPlusAll M)) ⊗ᴹ ρ).m =
        ∑ a : d, (p a : ℂ) • ((MState.pure (ketPlusAll M)) ⊗ᴹ MState.pure (φ a)).m := by
      ext ⟨z₁, x⟩ ⟨z₂, y⟩
      change (MState.pure (ketPlusAll M)).m z₁ z₂ * ρ.m x y =
        (∑ a : d, (p a : ℂ) • ((MState.pure (ketPlusAll M)).m ⊗ₖ (MState.pure (φ a)).m)) (z₁, x) (z₂, y)
      rw [hρ_decomp]
      simp [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum, mul_left_comm]
    rw [hprod_decomp, Finset.sum_mul, Matrix.trace_sum]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_sum,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  have hq_lin : q_i = ∑ a : d, p a * (replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2) :=
    replayState_exp_val_spectral F R lam ρ hρ_decomp (R i ^ 2)
  have hsqrt_jensen :
      ∑ a : d, p a * Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2)) ≤
        Real.sqrt q_i := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset d)
      (fun a => Real.sqrt (p a))
      (fun a => Real.sqrt (p a) * Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2)))
    have hlhs : ∑ a : d, Real.sqrt (p a) *
        (Real.sqrt (p a) * Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2))) =
        ∑ a : d, p a * Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp_nn a)]
    have h1 : ∑ a : d, Real.sqrt (p a) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _)]; exact hp_sum
    have h2 : ∑ a : d, (Real.sqrt (p a) *
        Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2))) ^ 2 = q_i := by
      rw [hq_lin]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hq_nn : 0 ≤ (replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2) :=
        (exp_val_R_sq_bounds (R i) hR_norm _).1
      rw [mul_pow, Real.sq_sqrt (hp_nn a), Real.sq_sqrt hq_nn]
    rw [hlhs, h1, Real.sqrt_one, one_mul, h2] at hcs
    exact hcs
  have hdiff_mixed :
      |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam -
        probeYMean F R lam ρ i / (2 * lam)| ≤
      (5 / 2) * D_bound * Real.sqrt q_i := by
    have hrew : probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam -
        probeYMean F R lam ρ i / (2 * lam) =
        (2 * lam)⁻¹ * (2 * probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) -
          probeYMean F R lam ρ i) := by
      field_simp [hlam.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * lam))]
    have h2diff :
        |2 * probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) - probeYMean F R lam ρ i| ≤
        5 * lam * D_bound * Real.sqrt q_i := by
      rw [hsingle_lin, hlog_lin, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ a : d, (2 * (p a * probExpect (singleSlotLaw F R lam hk (MState.pure (φ a))) (fun s => slotSignOut s i)) -
              p a * probeYMean F R lam (MState.pure (φ a)) i)|
          ≤ ∑ a : d, |p a * (2 * probExpect (singleSlotLaw F R lam hk (MState.pure (φ a))) (fun s => slotSignOut s i) -
              probeYMean F R lam (MState.pure (φ a)) i)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun a _ => by congr 1; ring
        _ = ∑ a : d, p a * |2 * probExpect (singleSlotLaw F R lam hk (MState.pure (φ a))) (fun s => slotSignOut s i) -
              probeYMean F R lam (MState.pure (φ a)) i| :=
            Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (hp_nn a)]
        _ ≤ ∑ a : d, p a * (5 * lam * D_bound *
              Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2))) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpure_diff (φ a)) (hp_nn a)
        _ = 5 * lam * D_bound * ∑ a : d, p a *
              Real.sqrt ((replayState F R lam (MState.pure (φ a))).exp_val (R i ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 5 * lam * D_bound * Real.sqrt q_i :=
            mul_le_mul_of_nonneg_left hsqrt_jensen (by positivity)
    calc (2 * lam)⁻¹ * |2 * probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) -
            probeYMean F R lam ρ i|
        ≤ (2 * lam)⁻¹ * (5 * lam * D_bound * Real.sqrt q_i) :=
          mul_le_mul_of_nonneg_left h2diff (by positivity)
      _ = (5 / 2) * D_bound * Real.sqrt q_i := by
          field_simp [hlam.ne']
  have hcons := lem_conservation_readout_bias F R hlam ρ i hR_norm
  have htri :
      |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam - σ.exp_val (R i)| ≤
      |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam -
        probeYMean F R lam ρ i / (2 * lam)| +
      |probeYMean F R lam ρ i / (2 * lam) - σ.exp_val (R i)| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) / lam -
        probeYMean F R lam ρ i / (2 * lam))
      (probeYMean F R lam ρ i / (2 * lam) - σ.exp_val (R i))
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Theorem F.4 (`hashed_readout_and_field`, `eq:two-circuits`):**
    Under the parameters of `sec_pauli_sharp.tex`, for the `L`-slot physical CountSketch
    measurement `multiSlotLaw` and overall replay state `σ = multiSlotReplay`:
    1. `|E[Y^{out}_i] / (2 u) - Tr(σ R_i)| ≤ 2 u^2 √q_i` for every `i : Fin M`,
    2. `|Tr((σ - ω) F)| ≤ u^2 W`. -/
theorem hashed_readout_and_field {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    {u W ζ A_star lam : ℝ}
    (hk : 1 ≤ k) (hL : 1 ≤ L) (hA : 1 ≤ A_star)
    (hu : 0 < u) (hlog : Real.logb 2 (1 / u) ≤ A_star * (k : ℝ))
    (hζ : 0 < ζ)
    (hζ_bound : (192 * Real.exp 1 * ζ) ^ ((1 : ℝ) / 12) ≤ (2 : ℝ) ^ (-2 * A_star - 2))
    (hW : 0 ≤ W) (hswitch : W * u ^ 2 / (L : ℝ) ≤ 32 * ζ * (k : ℝ))
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (hR_norm : ∀ i : Fin M, ‖(R i).mat‖ ≤ 1 / 2)
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (ω : MState d) :
    let σ := multiSlotReplay F R lam L hL ω
    (∀ i : Fin M,
      |probExpect (multiSlotLaw F R lam hk L ω) (fun traj => hashedYOut L traj i) / (2 * u) -
        σ.exp_val (R i)| ≤
        2 * u ^ 2 * Real.sqrt (σ.exp_val (R i ^ 2))) ∧
    |σ.exp_val F - ω.exp_val F| ≤ u ^ 2 * W := by
  intro σ
  refine ⟨?_, hashed_field_bound F R hW hL hlam hsum_le ω⟩
  intro i
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hD_bound : ∀ φ : Ket d, logicalFlipTailNorm F R lam φ (psiCutoff k) 1 ≤ u ^ 2 / 4 := by
    intro φ
    have ht := hash_tail_bound F R hA hu hlog hζ hζ_bound hW hL hswitch hlam hsum_le φ
    exact ht.1.trans (ht.2.1.trans ht.2.2)
  -- Express `E[Y^{out}_i] / (2 u)` as the slot average `L⁻¹ ∑_t E[Y_{ti}] / lam`
  have hYout_mean :
      probExpect (multiSlotLaw F R lam hk L ω) (fun traj => hashedYOut L traj i) / (2 * u) =
      (L : ℝ)⁻¹ * ∑ t : Fin L,
        probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) / lam := by
    have h1 : probExpect (multiSlotLaw F R lam hk L ω) (fun traj => hashedYOut L traj i) =
        (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L,
          probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) := by
      unfold hashedYOut probExpect
      simp_rw [← mul_assoc, mul_comm _ ((Real.sqrt (L : ℝ))⁻¹), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      exact multiSlotLaw_marginal_expect F R lam hk ω t (fun s => slotSignOut s i)
    rw [h1, hlam, ← Finset.sum_div]
    have hsqL : Real.sqrt (L : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
    have h2u : 2 * u ≠ 0 := by positivity
    have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
    field_simp [hsqL, h2u, hL_pos.ne']
    rw [Real.sq_sqrt hL_pos.le]; ring
  -- Bound each slot `t` by `2 * u^2 * √q_{ti}`
  have hslot_bias : ∀ t : Fin L,
      |probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) / lam -
        (slotReplayState F R lam ω t.val).exp_val (R i)| ≤
      2 * u ^ 2 * Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2)) := by
    intro t
    have hsb := singleSlot_readout_bias_bound F R hlam_pos (by positivity) hk i (hR_norm i) hD_bound
      (slotInputState F R lam ω t.val)
    dsimp only at hsb
    set qt := (replayState F R lam (slotInputState F R lam ω t.val)).exp_val (R i ^ 2)
    have hqt_bounds := exp_val_R_sq_bounds (R i) (hR_norm i) (replayState F R lam (slotInputState F R lam ω t.val))
    have hsqrt_le : Real.sqrt qt ≤ 1 / 2 := by
      calc Real.sqrt qt ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hqt_bounds.2
        _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hqt_le_half : qt ≤ (1 / 2) * Real.sqrt qt := by
      have hsq : qt = Real.sqrt qt * Real.sqrt qt := (Real.mul_self_sqrt hqt_bounds.1).symm
      nlinarith [Real.sqrt_nonneg qt]
    have hlam2 : lam ^ 2 = 4 * u ^ 2 / (L : ℝ) := by
      rw [hlam, div_pow, Real.sq_sqrt hL_pos.le]; ring
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hlam2_le : lam ^ 2 ≤ 4 * u ^ 2 := by
      rw [hlam2]; exact div_le_self (by positivity) hL_ge1
    have hterm1 : (lam ^ 2 / 2) * qt ≤ u ^ 2 * Real.sqrt qt := by
      have h1 : (lam ^ 2 / 2) * qt ≤ (4 * u ^ 2 / 2) * ((1 / 2) * Real.sqrt qt) :=
        mul_le_mul (by linarith) hqt_le_half hqt_bounds.1 (by positivity)
      linarith
    have hterm2 : (5 / 2) * (u ^ 2 / 4) * Real.sqrt qt ≤ u ^ 2 * Real.sqrt qt := by
      have hnn : 0 ≤ u ^ 2 * Real.sqrt qt := by positivity
      nlinarith
    change |probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) / lam -
        (replayState F R lam (slotInputState F R lam ω t.val)).exp_val (R i)| ≤ 2 * u ^ 2 * Real.sqrt qt
    linarith [hsb, hterm1, hterm2]
  -- Average over `t : Fin L` and apply Cauchy-Schwarz to `L⁻¹ ∑_t √q_{ti} ≤ √q_i`
  rw [hYout_mean, multiSlotReplay_exp_val, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
  have hcs_slots :
      (L : ℝ)⁻¹ * ∑ t : Fin L, Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2)) ≤
        Real.sqrt (σ.exp_val (R i ^ 2)) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin L))
      (fun _ => (1 : ℝ))
      (fun t => Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsum_sq : ∑ t : Fin L, (Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2))) ^ 2 =
        (L : ℝ) * σ.exp_val (R i ^ 2) := by
      have hrep := multiSlotReplay_exp_val F R lam L hL ω (R i ^ 2)
      have hsq : ∀ t : Fin L, (Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2))) ^ 2 =
          (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) := fun t =>
        Real.sq_sqrt (exp_val_R_sq_bounds (R i) (hR_norm i) _).1
      simp_rw [hsq]
      change _ = (L : ℝ) * (multiSlotReplay F R lam L hL ω).exp_val (R i ^ 2)
      rw [hrep, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    rw [hsum_sq, Real.sqrt_mul hL_pos.le, ← mul_assoc, Real.mul_self_sqrt hL_pos.le] at hcs
    calc (L : ℝ)⁻¹ * ∑ t : Fin L, Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2))
        ≤ (L : ℝ)⁻¹ * ((L : ℝ) * Real.sqrt (σ.exp_val (R i ^ 2))) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hL_pos.le)
      _ = Real.sqrt (σ.exp_val (R i ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
  calc (L : ℝ)⁻¹ * |∑ t : Fin L,
          (probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) / lam -
            (slotReplayState F R lam ω t.val).exp_val (R i))|
      ≤ (L : ℝ)⁻¹ * ∑ t : Fin L,
          |probExpect (singleSlotLaw F R lam hk (slotInputState F R lam ω t.val)) (fun s => slotSignOut s i) / lam -
            (slotReplayState F R lam ω t.val).exp_val (R i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL_pos.le)
    _ ≤ (L : ℝ)⁻¹ * ∑ t : Fin L,
          (2 * u ^ 2 * Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hslot_bias t) (inv_nonneg.mpr hL_pos.le)
    _ = 2 * u ^ 2 * ((L : ℝ)⁻¹ * ∑ t : Fin L,
          Real.sqrt ((slotReplayState F R lam ω t.val).exp_val (R i ^ 2))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * u ^ 2 * Real.sqrt (σ.exp_val (R i ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs_slots (by positivity)

/-! ## Section 5: Multi-Slot Conditional Prediction & Sub-Gaussian Noise (`eq:slot-prediction`) -/

/-! ### 5A. Conditional Expectation Squared & Qubit Bloch `X/Z` Inequality -/

/-- Conditional expectation `E[X | f = y]` on a finite probability space (zero on null fibers). -/
def condMean {α β : Type*} [Fintype α] [DecidableEq β]
    (p : ProbDistribution α) (X : α → ℝ) (f : α → β) (y : β) : ℝ :=
  if probEvent p (fun x => f x = y) = 0 then 0
  else (∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℝ) * X x) /
    probEvent p (fun x => f x = y)

/-- Expected squared conditional expectation `E[E(X | f)^2]` on a finite probability space. -/
def condExpectSq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ProbDistribution α) (X : α → ℝ) (f : α → β) : ℝ :=
  ∑ y : β, probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2

lemma condMean_mul_probEvent {α β : Type*} [Fintype α] [DecidableEq β]
    (p : ProbDistribution α) (X : α → ℝ) (f : α → β) (y : β) :
    probEvent p (fun x => f x = y) * condMean p X f y =
      ∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℝ) * X x := by
  unfold condMean
  by_cases h0 : probEvent p (fun x => f x = y) = 0
  · simp only [h0, ↓reduceIte, mul_zero]
    symm
    have hp0 : ∀ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => prob_nonneg p x).mp h0
    exact Finset.sum_eq_zero fun x hx => by rw [hp0 x hx, zero_mul]
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

/-- Tower / Jensen monotonicity of `E[E(X | ·)^2]`: coarser conditioning `h ∘ f` never
    increases expected squared conditional expectation. -/
lemma condExpectSq_comp_le {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ]
    (p : ProbDistribution α) (X : α → ℝ) (f : α → β) (h : β → γ) :
    condExpectSq p X (h ∘ f) ≤ condExpectSq p X f := by
  have hfiber_prob : ∀ z : γ,
      probEvent p (fun x => h (f x) = z) =
        ∑ y ∈ Finset.univ.filter (fun y : β => h y = z), probEvent p (fun x => f x = y) := by
    intro z
    unfold probEvent
    have hmap : ∀ x ∈ Finset.univ.filter (fun x : α => h (f x) = z),
        f x ∈ Finset.univ.filter (fun y : β => h y = z) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) hmap]
    refine Finset.sum_congr rfl fun y hy => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    constructor
    · intro hx; exact hx.2
    · intro hfx; exact ⟨by rw [hfx, hy], hfx⟩
  have hfiber_num : ∀ z : γ,
      ∑ x ∈ Finset.univ.filter (fun x => h (f x) = z), (p x : ℝ) * X x =
        ∑ y ∈ Finset.univ.filter (fun y : β => h y = z),
          probEvent p (fun x => f x = y) * condMean p X f y := by
    intro z
    have hmap : ∀ x ∈ Finset.univ.filter (fun x : α => h (f x) = z),
        f x ∈ Finset.univ.filter (fun y : β => h y = z) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) hmap]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [condMean_mul_probEvent]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    constructor
    · intro hx; exact hx.2
    · intro hfx; exact ⟨by rw [hfx, hy], hfx⟩
  have hper_z : ∀ z : γ,
      probEvent p (fun x => (h ∘ f) x = z) * (condMean p X (h ∘ f) z) ^ 2 ≤
        ∑ y ∈ Finset.univ.filter (fun y : β => h y = z),
          probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2 := by
    intro z
    set Fz := Finset.univ.filter (fun y : β => h y = z)
    set pz := probEvent p (fun x => h (f x) = z)
    change pz * (condMean p X (h ∘ f) z) ^ 2 ≤ _
    by_cases hpz : pz = 0
    · rw [hpz, zero_mul]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (probEvent_nonneg p _) (sq_nonneg _)
    · have hpz_pos : 0 < pz := lt_of_le_of_ne (probEvent_nonneg p _) (Ne.symm hpz)
      have hnum_le :
          |∑ y ∈ Fz, probEvent p (fun x => f x = y) * condMean p X f y| ≤
            Real.sqrt pz * Real.sqrt (∑ y ∈ Fz, probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2) := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt Fz
          (fun y => Real.sqrt (probEvent p (fun x => f x = y)))
          (fun y => Real.sqrt (probEvent p (fun x => f x = y)) * |condMean p X f y|)
        have htri :
            |∑ y ∈ Fz, probEvent p (fun x => f x = y) * condMean p X f y| ≤
              ∑ y ∈ Fz, Real.sqrt (probEvent p (fun x => f x = y)) *
                (Real.sqrt (probEvent p (fun x => f x = y)) * |condMean p X f y|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (probEvent_nonneg p _), ← mul_assoc,
            Real.mul_self_sqrt (probEvent_nonneg p _)]
        have h1 : ∑ y ∈ Fz, Real.sqrt (probEvent p (fun x => f x = y)) ^ 2 = pz := by
          simp_rw [Real.sq_sqrt (probEvent_nonneg p _)]
          exact (hfiber_prob z).symm
        have h2 : ∑ y ∈ Fz, (Real.sqrt (probEvent p (fun x => f x = y)) * |condMean p X f y|) ^ 2 =
            ∑ y ∈ Fz, probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_pow, Real.sq_sqrt (probEvent_nonneg p _), sq_abs]
        rw [h1, h2] at hcs
        exact htri.trans hcs
      have hsq_le :
          (∑ y ∈ Fz, probEvent p (fun x => f x = y) * condMean p X f y) ^ 2 ≤
            pz * ∑ y ∈ Fz, probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hnum_le 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hpz_pos.le,
          Real.sq_sqrt (Finset.sum_nonneg fun y _ => mul_nonneg (probEvent_nonneg p _) (sq_nonneg _))] at hsq
        exact hsq
      have hcm : condMean p X (h ∘ f) z =
          (∑ y ∈ Fz, probEvent p (fun x => f x = y) * condMean p X f y) / pz := by
        conv_lhs => unfold condMean
        change (if pz = 0 then 0 else (∑ x ∈ Finset.univ.filter (fun x => h (f x) = z), (p x : ℝ) * X x) / pz) = _
        rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hpz h0)), hfiber_num z]
      rw [hcm, div_pow, ← mul_div_assoc, mul_comm pz, sq pz, mul_div_mul_right _ _ hpz,
        div_le_iff₀ hpz_pos]
      simpa [sq, mul_comm] using hsq_le
  unfold condExpectSq
  calc ∑ z : γ, probEvent p (fun x => (h ∘ f) x = z) * (condMean p X (h ∘ f) z) ^ 2
      ≤ ∑ z : γ, ∑ y ∈ Finset.univ.filter (fun y : β => h y = z),
          probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2 :=
        Finset.sum_le_sum fun z _ => hper_z z
    _ = ∑ y : β, probEvent p (fun x => f x = y) * (condMean p X f y) ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (g := h) (fun _ _ => Finset.mem_univ _) _

lemma probExpect_sq_le_condExpectSq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ProbDistribution α) (X : α → ℝ) (f : α → β) :
    (probExpect p X) ^ 2 ≤ condExpectSq p X f := by
  have hle := condExpectSq_comp_le p X f (fun _ : β => ())
  have heq : condExpectSq p X ((fun _ : β => ()) ∘ f) = (probExpect p X) ^ 2 := by
    unfold condExpectSq condMean probEvent probExpect
    simp only [Fintype.sum_unique, Function.comp_apply, Finset.filter_true, p.normalized,
      one_ne_zero, ↓reduceIte, div_one, one_mul]
  linarith

lemma condExpectSq_smul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : ProbDistribution α) (c : ℝ) (X : α → ℝ) (f : α → β) :
    condExpectSq p (fun a => c * X a) f = c ^ 2 * condExpectSq p X f := by
  unfold condExpectSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hcm : condMean p (fun a => c * X a) f y = c * condMean p X f y := by
    unfold condMean
    split_ifs
    · ring
    · have hnum : ∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℝ) * (c * X x) =
          c * ∑ x ∈ Finset.univ.filter (fun x => f x = y), (p x : ℝ) * X x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hnum, mul_div_assoc]
  rw [hcm]; ring

lemma condExpectSq_sum_le {ι α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (s : Finset ι) (p : ProbDistribution α) (X : ι → α → ℝ) (f : α → β) :
    condExpectSq p (fun a => ∑ t ∈ s, X t a) f ≤
      (s.card : ℝ) * ∑ t ∈ s, condExpectSq p (X t) f := by
  unfold condExpectSq
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hcm : condMean p (fun a => ∑ t ∈ s, X t a) f y = ∑ t ∈ s, condMean p (X t) f y := by
    unfold condMean
    split_ifs
    · simp
    · rw [← Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
  rw [hcm, ← Finset.mul_sum, ← mul_assoc, mul_comm (s.card : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (probEvent_nonneg p _)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) (fun t => |condMean p (X t) f y|)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have htri : |∑ t ∈ s, condMean p (X t) f y| ≤
      Real.sqrt (s.card : ℝ) * Real.sqrt (∑ t ∈ s, (condMean p (X t) f y) ^ 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun t _ => sq_nonneg _)] at hsq
  exact hsq

/-- **Qubit Bloch `X/Z` inequality (`sec_pauli_sharp.tex` L101–102):**
    For any `2 × 2` positive semidefinite matrix `B` with trace `t = B₀₀ + B₁₁`,
    `Z`-bias `bz = B₀₀ - B₁₁`, and `X`-component `bx = 2 Re B₀₁`, we have
    `t * (bz / t)^2 ≤ 2 * (t - bx) = 2 * Re (B₀₀ + B₁₁ - B₀₁ - B₁₀)`. -/
lemma qubit_psd_bloch_xz {B : Matrix Qubit Qubit ℂ} (hB : B.PosSemidef) :
    let t := (B 0 0).re + (B 1 1).re
    let bz := (B 0 0).re - (B 1 1).re
    0 ≤ t ∧
    t - 2 * (B 0 1).re = (B 0 0 + B 1 1 - B 0 1 - B 1 0).re ∧
    0 ≤ (B 0 0 + B 1 1 - B 0 1 - B 1 0).re ∧
    t * (if t = 0 then 0 else bz / t) ^ 2 ≤ 2 * (B 0 0 + B 1 1 - B 0 1 - B 1 0).re := by
  intro t bz
  have hH : B 1 0 = star (B 0 1) := by
    have h := congrFun₂ hB.isHermitian.eq 1 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hre10 : (B 1 0).re = (B 0 1).re := by rw [hH, Complex.star_def, Complex.conj_re]
  have hquad : ∀ v : Qubit → ℂ, 0 ≤ (star v ⬝ᵥ (B *ᵥ v)).re := fun v =>
    (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg v)).1
  have ha : 0 ≤ (B 0 0).re := by
    have h := hquad ![1, 0]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hb : 0 ≤ (B 1 1).re := by
    have h := hquad ![0, 1]
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hminus : 0 ≤ (B 0 0 + B 1 1 - B 0 1 - B 1 0).re := by
    have h := hquad ![1, -1]
    have heq : star (![1, -1] : Qubit → ℂ) ⬝ᵥ (B *ᵥ ![1, -1]) = B 0 0 + B 1 1 - B 0 1 - B 1 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rwa [heq] at h
  have htx : t - 2 * (B 0 1).re = (B 0 0 + B 1 1 - B 0 1 - B 1 0).re := by
    simp only [Complex.sub_re, Complex.add_re, hre10, t]; ring
  have hpoly : ∀ r : ℝ, 0 ≤ r ^ 2 * (B 0 0).re - 2 * r * (B 0 1).re + (B 1 1).re := by
    intro r
    have h := hquad ![(r : ℂ), -1]
    have heq : star (![(r : ℂ), -1] : Qubit → ℂ) ⬝ᵥ (B *ᵥ ![(r : ℂ), -1]) =
        (r : ℂ) * ((r : ℂ) * B 0 0) - (r : ℂ) * B 0 1 - (r : ℂ) * B 1 0 + B 1 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.conj_ofReal]; ring
    rw [heq] at h
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, hre10] at h
    linarith
  have hdet : ((B 0 1).re) ^ 2 ≤ (B 0 0).re * (B 1 1).re := by
    by_cases ha0 : (B 0 0).re = 0
    · have hx0 : (B 0 1).re = 0 := by
        by_contra hne
        have h1 := hpoly (((B 1 1).re + 1) / (2 * (B 0 1).re))
        rw [ha0, mul_zero, zero_sub] at h1
        have hcalc : -(2 * (((B 1 1).re + 1) / (2 * (B 0 1).re)) * (B 0 1).re) + (B 1 1).re = -1 := by
          field_simp [hne]; ring
        linarith
      rw [hx0, ha0]; norm_num
    · have ha_pos : 0 < (B 0 0).re := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := hpoly ((B 0 1).re / (B 0 0).re)
      have hmul := mul_nonneg ha_pos.le h1
      have hcalc : (B 0 0).re * (((B 0 1).re / (B 0 0).re) ^ 2 * (B 0 0).re -
          2 * ((B 0 1).re / (B 0 0).re) * (B 0 1).re + (B 1 1).re) =
          (B 0 0).re * (B 1 1).re - ((B 0 1).re) ^ 2 := by
        field_simp [ha_pos.ne']; ring
      linarith
  refine ⟨by linarith, htx, hminus, ?_⟩
  rw [← htx]
  have htx_nn : 0 ≤ t - 2 * (B 0 1).re := by linarith
  by_cases ht0 : t = 0
  · simp [ht0]; linarith
  · have ht_pos : 0 < t := lt_of_le_of_ne (by linarith) (Ne.symm ht0)
    simp only [ht0, ↓reduceIte]
    have hbz_sq : bz ^ 2 + (2 * (B 0 1).re) ^ 2 ≤ t ^ 2 := by
      dsimp [t, bz]; nlinarith
    have hbx_le : 2 * (B 0 1).re ≤ t := by nlinarith [sq_nonneg bz]
    have hnum : bz ^ 2 ≤ 2 * t * (t - 2 * (B 0 1).re) := by
      have h1 : bz ^ 2 ≤ (t - 2 * (B 0 1).re) * (t + 2 * (B 0 1).re) := by nlinarith
      have h2 : (t - 2 * (B 0 1).re) * (t + 2 * (B 0 1).re) ≤ (t - 2 * (B 0 1).re) * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) htx_nn
      linarith
    rw [div_pow, ← mul_div_assoc, mul_comm t, sq t, mul_div_mul_right _ _ ht_pos.ne',
      div_le_iff₀ ht_pos]
    linarith

/-! ### 5B. Deferred-Measurement Kraus Bloch Proof of `eq:slot-prediction` -/

/-- Sign bit in `Qubit` whose `qubitSign` equals `slotSignOut s i`. -/
def slotSignBit {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) : Qubit :=
  if (s.1 i).val < 3 * k then s.2.1 i + s.2.2.1 (s.1 i) + s.2.2.2 i else s.2.2.2 i

lemma qubitSign_slotSignBit {M k : ℕ} (s : SlotOutcome M k) (i : Fin M) :
    qubitSign (slotSignBit s i) = slotSignOut s i := by
  unfold slotSignBit slotSignOut
  split_ifs
  · rw [qubitSign_add, qubitSign_add]
  · rfl

/-- All slot sign outputs `Y_{-(t, i)}` other than `(t, i)`, encoded as `Qubit` signs. -/
def otherSlotSigns {M k L : ℕ} (t : Fin L) (i : Fin M) (traj : Fin L → SlotOutcome M k) :
    {p : Fin L × Fin M // p ≠ (t, i)} → Qubit :=
  fun p => slotSignBit (traj p.1.1) p.1.2

/-- Number of `+1` signs for position `j` across all `L` slots; bijects with `hashedYOut L traj j`. -/
def yOutPlusCount {M k L : ℕ} (traj : Fin L → SlotOutcome M k) (j : Fin M) : Fin (L + 1) :=
  ⟨(Finset.univ.filter fun t : Fin L => slotSignBit (traj t) j = 0).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin L))⟩

lemma hashedYOut_eq_of_yOutPlusCount {M k L : ℕ} (traj : Fin L → SlotOutcome M k) (j : Fin M) :
    hashedYOut L traj j =
      (Real.sqrt (L : ℝ))⁻¹ * (2 * ((yOutPlusCount traj j).val : ℝ) - (L : ℝ)) := by
  unfold hashedYOut yOutPlusCount
  congr 1
  have hsum : ∑ t : Fin L, slotSignOut (traj t) j =
      ∑ t : Fin L, (if slotSignBit (traj t) j = 0 then (1 : ℝ) else -1) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← qubitSign_slotSignBit]
    generalize hb : slotSignBit (traj t) j = b
    fin_cases b <;> simp [qubitSign]
  rw [hsum]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L)))
    (p := fun t => slotSignBit (traj t) j = 0)
    (f := fun t => if slotSignBit (traj t) j = 0 then (1 : ℝ) else -1)).symm
  rw [hsplit]
  have hp0 : ∑ t ∈ Finset.univ.filter (fun t : Fin L => slotSignBit (traj t) j = 0),
      (if slotSignBit (traj t) j = 0 then (1 : ℝ) else -1) =
      ((Finset.univ.filter (fun t : Fin L => slotSignBit (traj t) j = 0)).card : ℝ) := by
    rw [Finset.sum_congr (g := fun _ => (1 : ℝ)) rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hp1 : ∑ t ∈ Finset.univ.filter (fun t : Fin L => ¬ slotSignBit (traj t) j = 0),
      (if slotSignBit (traj t) j = 0 then (1 : ℝ) else -1) =
      -((Finset.univ.filter (fun t : Fin L => ¬ slotSignBit (traj t) j = 0)).card : ℝ) := by
    rw [Finset.sum_congr (g := fun _ => (-1 : ℝ)) rfl fun t ht => by simp [(Finset.mem_filter.mp ht).2],
      Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hcard : (Finset.univ.filter (fun t : Fin L => slotSignBit (traj t) j = 0)).card +
      (Finset.univ.filter (fun t : Fin L => ¬ slotSignBit (traj t) j = 0)).card = L := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun t => slotSignBit (traj t) j = 0) (f := fun _ => (1 : ℕ))
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
  have hcard_r : ((Finset.univ.filter (fun t : Fin L => slotSignBit (traj t) j = 0)).card : ℝ) +
      ((Finset.univ.filter (fun t : Fin L => ¬ slotSignBit (traj t) j = 0)).card : ℝ) = (L : ℝ) := by
    exact_mod_cast hcard
  rw [hp0, hp1]
  linarith

lemma yOutPlusCount_eq_iff_hashedYOut_eq {M k L : ℕ} (hL : 1 ≤ L)
    (traj₁ traj₂ : Fin L → SlotOutcome M k) (j : Fin M) :
    yOutPlusCount traj₁ j = yOutPlusCount traj₂ j ↔ hashedYOut L traj₁ j = hashedYOut L traj₂ j := by
  constructor
  · intro h; rw [hashedYOut_eq_of_yOutPlusCount, hashedYOut_eq_of_yOutPlusCount, h]
  · intro h
    rw [hashedYOut_eq_of_yOutPlusCount, hashedYOut_eq_of_yOutPlusCount] at h
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    have hinv_ne : (Real.sqrt (L : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hL_pos).ne'
    have h1 := mul_left_cancel₀ hinv_ne h
    have h2 : ((yOutPlusCount traj₁ j).val : ℝ) = ((yOutPlusCount traj₂ j).val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h2)

/-- All final outputs `Y^{out}_{-i}` other than coordinate `i` (in bijection with the real vector
    `(hashedYOut L traj j)_{j ≠ i}` by `yOutPlusCount_eq_iff_hashedYOut_eq`). -/
def otherYOut {M k L : ℕ} (i : Fin M) (traj : Fin L → SlotOutcome M k) :
    {j : Fin M // j ≠ i} → Fin (L + 1) :=
  fun j => yOutPlusCount traj j.1

/-- Completeness of `m`-slot Kraus operators: `∑_h w(h) • K(h)† K(h) = I_d`. -/
lemma sum_trajKraus_complete {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (hk : 1 ≤ k) :
    ∀ m : ℕ,
      ∑ h : Fin m → SlotOutcome M k,
        (trajWeight h : ℂ) • ((trajKraus F R lam m h)ᴴ * trajKraus F R lam m h) = 1
  | 0 => by
      simp [trajWeight, trajKraus]
  | m + 1 => by
      let e : (Fin m → SlotOutcome M k) × SlotOutcome M k ≃ (Fin (m + 1) → SlotOutcome M k) :=
        { toFun := fun py => Fin.snoc py.1 py.2
          invFun := fun x => (Fin.init x, x (Fin.last m))
          left_inv := fun ⟨p, y⟩ => by ext i <;> simp [Fin.init, Fin.snoc]
          right_inv := fun x => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hrew : ∀ (h : Fin m → SlotOutcome M k) (s : SlotOutcome M k),
          (trajWeight (e (h, s)) : ℂ) • ((trajKraus F R lam (m + 1) (e (h, s)))ᴴ *
            trajKraus F R lam (m + 1) (e (h, s))) =
          (trajWeight h : ℂ) • ((trajKraus F R lam m h)ᴴ *
            (((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
              ((slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ * slotKraus F R lam s.1 s.2.1 s.2.2.1)) *
            trajKraus F R lam m h) := by
        intro h s
        have hwt : trajWeight (e (h, s)) =
            trajWeight h * (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2) := by
          unfold trajWeight; rw [Fin.prod_univ_castSucc]; simp [e, Fin.snoc]
        have hK : trajKraus F R lam (m + 1) (e (h, s)) =
            slotKraus F R lam s.1 s.2.1 s.2.2.1 * trajKraus F R lam m h := by
          have he_eq : e (h, s) = Fin.snoc h s := rfl
          rw [he_eq]
          simp only [trajKraus, Fin.snoc_last, Fin.init_snoc]
        rw [hwt, hK, Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
          Complex.ofReal_mul]
        simp only [Matrix.mul_assoc]
      simp_rw [hrew]
      have hsum_s :
          ∑ s : SlotOutcome M k,
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
              ((slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ * slotKraus F R lam s.1 s.2.1 s.2.2.1) = 1 := by
        simp only [Fintype.sum_prod_type]
        have hξ : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M) (o : QubitVec (4 * k)),
            ∑ ξ : QubitVec M,
              ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k b o ξ : ℝ) : ℂ) •
                ((slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o) =
            ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) •
              ((slotKraus F R lam b g o)ᴴ * slotKraus F R lam b g o) := by
          intro b g o
          rw [← Finset.sum_smul]
          congr 1
          simp_rw [Complex.ofReal_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, extraCoinProb_sum]
          simp
        simp_rw [hξ, ← Finset.smul_sum, slotKraus_complete]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
        have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
        have h4k_ne : (4 * k : ℝ) ^ M ≠ 0 := (pow_pos h4k_pos M).ne'
        have h2_ne : (2 : ℝ) ^ M ≠ 0 := by positivity
        have hprod : ((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ : ℝ) : ℂ) *
            (((4 * k) ^ M : ℕ) : ℂ) * ((2 ^ M : ℕ) : ℂ) = 1 := by
          have hc1 : (((4 * k) ^ M : ℕ) : ℂ) = (((4 * k : ℝ) ^ M : ℝ) : ℂ) := by push_cast; rfl
          have hc2 : ((2 ^ M : ℕ) : ℂ) = (((2 : ℝ) ^ M : ℝ) : ℂ) := by push_cast; rfl
          rw [hc1, hc2, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          exact_mod_cast (by field_simp [h4k_ne, h2_ne] :
            (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) * (4 * k : ℝ) ^ M * (2 : ℝ) ^ M = 1)
        rw [hprod, one_smul]
      have hinner : ∀ h : Fin m → SlotOutcome M k,
          ∑ s : SlotOutcome M k,
            (trajWeight h : ℂ) • ((trajKraus F R lam m h)ᴴ *
              (((((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * extraCoinProb k s.1 s.2.2.1 s.2.2.2 : ℝ) : ℂ) •
                ((slotKraus F R lam s.1 s.2.1 s.2.2.1)ᴴ * slotKraus F R lam s.1 s.2.1 s.2.2.1)) *
              trajKraus F R lam m h) =
          (trajWeight h : ℂ) • ((trajKraus F R lam m h)ᴴ * trajKraus F R lam m h) := by
        intro h
        rw [← Finset.smul_sum, ← Finset.sum_mul, ← Matrix.mul_sum, hsum_s, Matrix.mul_one]
      simp_rw [hinner]
      exact sum_trajKraus_complete F R lam hk m

/-- Factorization of `trajKraus` into `(post-slot) * (slot p) * (pre-slot)`. -/
lemma trajKraus_split_aux {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ) (p : ℕ) :
    ∀ (r : ℕ) (traj : Fin (p + 1 + r) → SlotOutcome M k),
      trajKraus F R lam (p + 1 + r) traj =
        trajKraus F R lam r (fun j => traj ⟨p + 1 + j.val, by omega⟩) *
        slotKraus F R lam (traj ⟨p, by omega⟩).1 (traj ⟨p, by omega⟩).2.1 (traj ⟨p, by omega⟩).2.2.1 *
        trajKraus F R lam p (fun j => traj ⟨j.val, by omega⟩)
  | 0, traj => by
      simp only [trajKraus, Matrix.one_mul]
      congr 1
  | r + 1, traj => by
      change slotKraus F R lam (traj (Fin.last (p + 1 + r))).1
          (traj (Fin.last (p + 1 + r))).2.1 (traj (Fin.last (p + 1 + r))).2.2.1 *
          trajKraus F R lam (p + 1 + r) (Fin.init traj) = _
      rw [trajKraus_split_aux F R lam p r (Fin.init traj)]
      simp only [← Matrix.mul_assoc]
      congr 2

/-- Factorization of `trajWeight` into `(post-slot) * (slot p) * (pre-slot)`. -/
lemma trajWeight_split_aux {M k : ℕ} (p : ℕ) (r : ℕ) :
    ∀ (traj : Fin (p + 1 + r) → SlotOutcome M k),
      trajWeight traj =
        trajWeight (fun j : Fin r => traj ⟨p + 1 + j.val, by omega⟩) *
        (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
          extraCoinProb k (traj ⟨p, by omega⟩).1 (traj ⟨p, by omega⟩).2.2.1 (traj ⟨p, by omega⟩).2.2.2) *
        trajWeight (fun j : Fin p => traj ⟨j.val, by omega⟩) := by
  induction r with
  | zero =>
      intro traj
      unfold trajWeight
      rw [Fin.prod_univ_castSucc]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      rw [mul_comm]; rfl
  | succ r ih =>
      intro traj
      let traj' : Fin ((p + 1 + r) + 1) → SlotOutcome M k := traj
      have hl : trajWeight traj =
          trajWeight (Fin.init traj') *
            (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
              extraCoinProb k (traj' (Fin.last (p + 1 + r))).1
                (traj' (Fin.last (p + 1 + r))).2.2.1 (traj' (Fin.last (p + 1 + r))).2.2.2) := by
        change trajWeight traj' = _
        unfold trajWeight; rw [Fin.prod_univ_castSucc]; rfl
      have hr : trajWeight (fun j : Fin (r + 1) => traj ⟨p + 1 + j.val, by omega⟩) =
          trajWeight (fun j : Fin r => Fin.init traj' ⟨p + 1 + j.val, by omega⟩) *
            (((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
              extraCoinProb k (traj' (Fin.last (p + 1 + r))).1
                (traj' (Fin.last (p + 1 + r))).2.2.1 (traj' (Fin.last (p + 1 + r))).2.2.2) := by
        unfold trajWeight; rw [Fin.prod_univ_castSucc]; rfl
      rw [hl, ih (Fin.init traj'), hr]
      have hmid : Fin.init traj' ⟨p, by omega⟩ = traj ⟨p, by omega⟩ := rfl
      have hpre : (fun j : Fin p => Fin.init traj' ⟨j.val, by omega⟩) =
          (fun j : Fin p => traj ⟨j.val, by omega⟩) := rfl
      rw [hmid, hpre]; ring

/-- Exact branch-difference representation of `4 * flipProb F R lam ρ i 1`. -/
lemma four_mul_flipProb_eq_branch_diff {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (ρ : MState d) (i : Fin M) :
    4 * flipProb F R lam ρ i 1 =
      2 * ((2 : ℝ) ^ M)⁻¹ * ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
        ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ.m *
          (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace.re := by
  let P_m : Matrix (QubitVec M) (QubitVec M) ℂ := (probeProjMinus M i).mat
  have hPm_apply : ∀ z₂ z₁ : QubitVec M,
      P_m z₂ z₁ = ((1 / 2 : ℝ) : ℂ) * ((if z₂ = z₁ then 1 else 0) - (if z₂ = flipBit z₁ i then 1 else 0)) := by
    intro z₂ z₁
    have h1 : P_m = ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (QubitVec M) (QubitVec M) ℂ) - probeX M i) := by
      dsimp only [P_m]
      unfold probeProjMinus
      rw [HermitianMat.mat_smul, HermitianMat.mat_sub, HermitianMat.mat_one]
      ext a b
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rfl
    have hflip_iff : (z₁ = flipBit z₂ i) ↔ (z₂ = flipBit z₁ i) :=
      ⟨fun h => by rw [h, flipBit_invol], fun h => by rw [h, flipBit_invol]⟩
    rw [h1, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, probeX_apply, smul_eq_mul]
    simp only [hflip_iff]
  have htr : ((weakMeasState F R lam ρ 1).m * (P_m ⊗ₖ (1 : Matrix d d ℂ))).trace =
      (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
        P_m z₂ z₁ *
          (unitaryEvol (branchH F R lam z₁) 1 * ρ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace :=
    weakMeasState_trace_probeOp F R lam ρ P_m
  have hsum_z :
      ∑ z₁ : QubitVec M, ∑ z₂ : QubitVec M,
        P_m z₂ z₁ *
          (unitaryEvol (branchH F R lam z₁) 1 * ρ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace =
      ((1 / 2 : ℝ) : ℂ) * ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
        ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ.m *
          (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace := by
    have hinner : ∀ z₁ : QubitVec M,
        ∑ z₂ : QubitVec M, P_m z₂ z₁ *
            (unitaryEvol (branchH F R lam z₁) 1 * ρ.m * (unitaryEvol (branchH F R lam z₂) 1)ᴴ).trace =
        ((1 / 2 : ℝ) : ℂ) *
          ((unitaryEvol (branchH F R lam z₁) 1 * ρ.m * (unitaryEvol (branchH F R lam z₁) 1)ᴴ).trace -
            (unitaryEvol (branchH F R lam z₁) 1 * ρ.m * (unitaryEvol (branchH F R lam (flipBit z₁ i)) 1)ᴴ).trace) := by
      intro z₁
      simp_rw [hPm_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single z₁]
        · simp
        · intro z₂ _ hz₂; simp [hz₂]
        · simp
      · rw [Finset.sum_eq_single (flipBit z₁ i)]
        · simp
        · intro z₂ _ hz₂; simp [hz₂]
        · simp
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    let e_z : ({j : Fin M // j ≠ i} → Qubit) × Qubit ≃ QubitVec M :=
      { toFun := fun p => insertBit i p.2 p.1
        invFun := fun z => (fun j => z j.1, z i)
        left_inv := fun ⟨z_rest, a⟩ => Prod.ext (funext fun j => by simp [insertBit, j.2]) (by simp [insertBit])
        right_inv := fun z => by funext j; by_cases hj : j = i <;> simp [insertBit, hj] }
    rw [← Equiv.sum_comp e_z, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z_rest _ => ?_
    rw [Fin.sum_univ_two]
    have hf0 : flipBit (insertBit i 0 z_rest) i = insertBit i 1 z_rest := by
      funext j; by_cases hj : j = i <;> simp [flipBit, insertBit, hj]
    have hf1 : flipBit (insertBit i 1 z_rest) i = insertBit i 0 z_rest := by
      funext j; by_cases hj : j = i <;> simp [flipBit, insertBit, hj]
    simp only [e_z, Equiv.coe_fn_mk, hf0, hf1]
    set U0 := unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1
    set U1 := unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1
    have hexp : ((U0 - U1) * ρ.m * (U0 - U1)ᴴ).trace =
        (U0 * ρ.m * U0ᴴ).trace - (U0 * ρ.m * U1ᴴ).trace +
          ((U1 * ρ.m * U1ᴴ).trace - (U1 * ρ.m * U0ᴴ).trace) := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    exact hexp.symm
  have hflip : flipProb F R lam ρ i 1 =
      (((1 : ℝ) / (2 ^ M : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
        ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ.m *
          (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace)).re := by
    unfold flipProb
    change ((weakMeasState F R lam ρ 1).m * (P_m ⊗ₖ (1 : Matrix d d ℂ))).trace.re = _
    rw [htr, hsum_z]
  rw [hflip]
  have hc : (((1 : ℝ) / (2 ^ M : ℝ) : ℂ)) * ((1 / 2 : ℝ) : ℂ) =
      ((((2 : ℝ) ^ M)⁻¹ * (1 / 2 : ℝ) : ℝ) : ℂ) := by
    push_cast; rw [one_div]
  rw [← mul_assoc, hc, Complex.re_ofReal_mul, Complex.re_sum]
  ring

/-- Bin-measurement sum of the Kraus difference `(K_0 - K_1) A (K_0 - K_1)†`. -/
lemma slotKraus_diff_sum_o {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (i : Fin M) (g_rest : {j : Fin M // j ≠ i} → Qubit)
    (A : Matrix d d ℂ) :
    ∑ o : QubitVec (4 * k),
      (slotKraus F R lam b (insertBit i 0 g_rest) o - slotKraus F R lam b (insertBit i 1 g_rest) o) * A *
        (slotKraus F R lam b (insertBit i 0 g_rest) o - slotKraus F R lam b (insertBit i 1 g_rest) o)ᴴ =
      (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) •
        ∑ z_bin : QubitVec (4 * k),
          (unitaryEvol (hashedBranchH F R lam b (insertBit i 0 g_rest) z_bin) 1 -
            unitaryEvol (hashedBranchH F R lam b (insertBit i 1 g_rest) z_bin) 1) * A *
          (unitaryEvol (hashedBranchH F R lam b (insertBit i 0 g_rest) z_bin) 1 -
            unitaryEvol (hashedBranchH F R lam b (insertBit i 1 g_rest) z_bin) 1)ᴴ := by
  let D : QubitVec (4 * k) → Matrix d d ℂ := fun z_bin =>
    unitaryEvol (hashedBranchH F R lam b (insertBit i 0 g_rest) z_bin) 1 -
      unitaryEvol (hashedBranchH F R lam b (insertBit i 1 g_rest) z_bin) 1
  have hKdiff : ∀ o : QubitVec (4 * k),
      slotKraus F R lam b (insertBit i 0 g_rest) o - slotKraus F R lam b (insertBit i 1 g_rest) o =
      ∑ z_bin : QubitVec (4 * k),
        (star (binMeasKet k o z_bin) * (ketPlusAll (4 * k)).vec z_bin) • D z_bin := by
    intro o
    unfold slotKraus
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z_bin _ => by rw [← smul_sub]
  simp_rw [hKdiff]
  have hterm : ∀ o : QubitVec (4 * k),
      (∑ z₁ : QubitVec (4 * k), (star (binMeasKet k o z₁) * (ketPlusAll (4 * k)).vec z₁) • D z₁) * A *
      (∑ z₂ : QubitVec (4 * k), (star (binMeasKet k o z₂) * (ketPlusAll (4 * k)).vec z₂) • D z₂)ᴴ =
      ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₂ z₁ * ((ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂))) •
          (D z₁ * A * (D z₂)ᴴ) := by
    intro o
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    simp only [binMeasProj, Matrix.of_apply, star_mul', star_star]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ z₁ : QubitVec (4 * k),
      ∑ o : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        (binMeasProj k o z₂ z₁ * ((ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₂))) •
          (D z₁ * A * (D z₂)ᴴ) =
      (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) • (D z₁ * A * (D z₁)ᴴ) := by
    intro z₁
    rw [Finset.sum_comm, Finset.sum_eq_single z₁]
    · have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₁ z₁) = 1 := by
        have h := congrFun₂ (binMeasProj_sum k) z₁ z₁
        simpa [Matrix.sum_apply] using h
      have hplus : (ketPlusAll (4 * k)).vec z₁ * star ((ketPlusAll (4 * k)).vec z₁) =
          (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) := by
        change (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) *
            starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) ^ (4 * k) : ℝ) : ℂ) = _
        rw [Complex.conj_ofReal]; norm_cast
        rw [← mul_pow, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          inv_pow, one_div]
        push_cast; rfl
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_o, one_mul, hplus]
    · intro z₂ _ hz₂
      have hsum_o : (∑ o : QubitVec (4 * k), binMeasProj k o z₂ z₁) = 0 := by
        have h := congrFun₂ (binMeasProj_sum k) z₂ z₁
        simpa [Matrix.sum_apply, Matrix.one_apply, hz₂] using h
      rw [← Finset.sum_smul, ← Finset.sum_mul, hsum_o, zero_mul, zero_smul]
    · simp
  simp_rw [hswap, ← Finset.smul_sum]
  rfl

set_option maxHeartbeats 1200000 in
/-- **Slot conditional prediction bound (`eq:slot-prediction`):**
    Conditioning on all other slot outputs `Y_{-(t, i)}`, the squared conditional expectation of
    `Y_{ti}` satisfies `E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 λ^2 q_{ti}`. -/
theorem slot_prediction_bound {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hk : 1 ≤ k) (ω : MState d) (t : Fin L) (i : Fin M) :
    condExpectSq (multiSlotLaw F R lam hk L ω)
      (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
      4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) := by
  classical
  -- Reparameterize `L = p + 1 + r` with `p = t.val` and `r = L - 1 - t.val` to avoid `Nat.sub` casts.
  generalize hp : t.val = p
  generalize hr : L - 1 - p = r
  have hL_eq : L = p + 1 + r := by omega
  subst hL_eq
  have ht_eq : t = ⟨p, by omega⟩ := Fin.ext hp
  rw [ht_eq]
  set P := multiSlotLaw F R lam hk (p + 1 + r) ω
  -- Define the revealed context `w = (h_pre, h_post, b_t, g_rest, o_t, ξ_rest)`
  let Ctx :=
    (Fin p → SlotOutcome M k) ×
    (Fin r → SlotOutcome M k) ×
    (Fin M → Fin (4 * k)) ×
    ({j : Fin M // j ≠ i} → Qubit) ×
    QubitVec (4 * k) ×
    ({j : Fin M // j ≠ i} → Qubit)
  let reveal : (Fin (p + 1 + r) → SlotOutcome M k) → Ctx := fun traj =>
    (fun j => traj ⟨j.val, by omega⟩,
     fun j => traj ⟨p + 1 + j.val, by omega⟩,
     (traj ⟨p, by omega⟩).1,
     fun j => (traj ⟨p, by omega⟩).2.1 j.1,
     (traj ⟨p, by omega⟩).2.2.1,
     fun j => (traj ⟨p, by omega⟩).2.2.2 j.1)
  let rebuild : Ctx × Qubit × Qubit → (Fin (p + 1 + r) → SlotOutcome M k) :=
    fun ⟨⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩, a, c⟩ s =>
      if hlt : s.val < p then h_pre ⟨s.val, hlt⟩
      else if heq : s.val = p then (b_t, insertBit i a g_rest, o_t, insertBit i c ξ_rest)
      else h_post ⟨s.val - (p + 1), by omega⟩
  have hrev_reb : ∀ x : Ctx × Qubit × Qubit,
      reveal (rebuild x) = x.1 ∧
      (rebuild x ⟨p, by omega⟩).2.1 i = x.2.1 ∧
      (rebuild x ⟨p, by omega⟩).2.2.2 i = x.2.2 := by
    rintro ⟨⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩, a, c⟩
    refine ⟨?_, ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
      · funext j; simp [reveal, rebuild, j.isLt]
      · funext j
        have h1 : ¬ (p + 1 + j.val < p) := by omega
        have h2 : p + 1 + j.val ≠ p := by omega
        have h3 : p + 1 + j.val - (p + 1) = j.val := by omega
        simp [reveal, rebuild, h1, h2, h3]
      · simp [reveal, rebuild]
      · funext j; simp [reveal, rebuild, insertBit, j.2]
      · simp [reveal, rebuild]
      · funext j; simp [reveal, rebuild, insertBit, j.2]
    · simp [rebuild, insertBit]
    · simp [rebuild, insertBit]
  let e_split : Ctx × Qubit × Qubit ≃ (Fin (p + 1 + r) → SlotOutcome M k) :=
    { toFun := rebuild
      invFun := fun traj =>
        (reveal traj, (traj ⟨p, by omega⟩).2.1 i, (traj ⟨p, by omega⟩).2.2.2 i)
      left_inv := fun ⟨w, a, c⟩ => by
        have h := hrev_reb (w, a, c)
        exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      right_inv := fun traj => by
        funext s
        dsimp [rebuild, reveal]
        split_ifs with hlt heq
        · rfl
        · have hs : s = ⟨p, by omega⟩ := Fin.ext heq
          rw [hs]
          refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
          · funext j; by_cases hj : j = i <;> simp [insertBit, hj]
          · funext j; by_cases hj : j = i <;> simp [insertBit, hj]
        · congr 1; apply Fin.ext; dsimp; omega }
  -- Step 1: `otherSlotSigns` factors through `reveal`!
  let signsOfCtx : Ctx → {q : Fin (p + 1 + r) × Fin M // q ≠ (⟨p, by omega⟩, i)} → Qubit :=
    fun ⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩ q =>
      if hlt : q.1.1.val < p then slotSignBit (h_pre ⟨q.1.1.val, hlt⟩) q.1.2
      else if heq : q.1.1.val = p then
        have hj : q.1.2 ≠ i := fun hji =>
          q.2 (Prod.ext (Fin.ext heq) hji)
        if (b_t q.1.2).val < 3 * k then g_rest ⟨q.1.2, hj⟩ + o_t (b_t q.1.2) + ξ_rest ⟨q.1.2, hj⟩
        else ξ_rest ⟨q.1.2, hj⟩
      else slotSignBit (h_post ⟨q.1.1.val - (p + 1), by omega⟩) q.1.2
  have hfactor_signs : otherSlotSigns ⟨p, by omega⟩ i = signsOfCtx ∘ reveal := by
    funext traj q
    simp only [otherSlotSigns, Function.comp_apply, signsOfCtx, reveal]
    by_cases hlt : q.1.1.val < p
    · simp only [hlt, ↓reduceDIte]
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : q.1.1.val = p
      · simp only [heq, ↓reduceDIte]
        have hs : q.1.1 = ⟨p, by omega⟩ := Fin.ext heq
        rw [hs]; unfold slotSignBit; split_ifs <;> rfl
      · simp only [heq, ↓reduceDIte]
        have hs_eq : (⟨p + 1 + (q.1.1.val - (p + 1)), by omega⟩ : Fin (p + 1 + r)) = q.1.1 :=
          Fin.ext (by dsimp; omega)
        rw [hs_eq]
  have hmono_ctx :
      condExpectSq P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) (otherSlotSigns ⟨p, by omega⟩ i) ≤
        condExpectSq P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) reveal := by
    rw [hfactor_signs]
    exact condExpectSq_comp_le P _ reveal signsOfCtx
  -- Step 2: Per-context `2 × 2` PSD Bloch bound!
  let wScalar : Ctx → ℝ := fun ⟨h_pre, h_post, b_t, _, o_t, ξ_rest⟩ =>
    trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
      ∏ j : {j : Fin M // j ≠ i}, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) (ξ_rest j)
  have hwScalar_nn : ∀ w : Ctx, 0 ≤ wScalar w := by
    rintro ⟨h_pre, h_post, b_t, _, o_t, ξ_rest⟩
    have hw_nn : ∀ {m : ℕ} (h : Fin m → SlotOutcome M k), 0 ≤ trajWeight h := fun h =>
      Finset.prod_nonneg fun s _ =>
        mul_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (by positivity))
          (extraCoinProb_nonneg k _ _ _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw_nn h_post) (hw_nn h_pre))
      (inv_nonneg.mpr (by positivity))) (by positivity))
      (Finset.prod_nonneg fun j _ => extraCoinProb1_nonneg k _ _ _)
  let K_ctx : Ctx → Qubit → Matrix d d ℂ := fun ⟨_, _, b_t, g_rest, o_t, _⟩ a =>
    slotKraus F R lam b_t (insertBit i a g_rest) o_t
  let B_ctx : Ctx → Matrix Qubit Qubit ℂ := fun w =>
    let ⟨h_pre, h_post, _, _, _, _⟩ := w
    Matrix.of fun a₁ a₂ =>
      (trajKraus F R lam r h_post * K_ctx w a₁ * trajKraus F R lam p h_pre * ω.m *
        (trajKraus F R lam r h_post * K_ctx w a₂ * trajKraus F R lam p h_pre)ᴴ).trace
  have hB_psd : ∀ w : Ctx, (B_ctx w).PosSemidef := by
    intro w
    rcases w with ⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩
    let A_op : Qubit → Matrix d d ℂ := fun a =>
      trajKraus F R lam r h_post * K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) a *
        trajKraus F R lam p h_pre
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext a₁ a₂
      simp only [Matrix.conjTranspose_apply, B_ctx, Matrix.of_apply]
      change star (A_op a₂ * ω.m * (A_op a₁)ᴴ).trace = (A_op a₁ * ω.m * (A_op a₂)ᴴ).trace
      have hct : (A_op a₂ * ω.m * (A_op a₁)ᴴ)ᴴ = A_op a₁ * ω.mᴴ * (A_op a₂)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
          ← Matrix.mul_assoc]
      have hωH : ω.mᴴ = ω.m := ω.M.H.eq
      rw [← Matrix.trace_conjTranspose, hct, hωH]
    · intro v
      obtain ⟨q, φ, hq_nn, _, hω_dec⟩ := mstate_spectral_decomp ω
      set u : Qubit → d → d → ℂ := fun a m x => (A_op a *ᵥ (φ m).vec) x
      have hquad : star v ⬝ᵥ (B_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) *ᵥ v) =
          ∑ m : d, (q m : ℂ) * ∑ x : d,
            star (∑ a : Qubit, v a * star (u a m x)) *
              (∑ a : Qubit, v a * star (u a m x)) := by
        have hB_exp : ∀ a₁ a₂ : Qubit,
            B_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) a₁ a₂ =
              ∑ m : d, (q m : ℂ) * ∑ x : d, u a₁ m x * star (u a₂ m x) := by
          intro a₁ a₂
          change (A_op a₁ * ω.m * (A_op a₂)ᴴ).trace = _
          rw [hω_dec, Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          congr 1
          have hpm : ∀ y₁ y₂ : d, (MState.pure (φ m)).m y₁ y₂ = (φ m).vec y₁ * star ((φ m).vec y₂) :=
            fun _ _ => rfl
          simp only [u, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            hpm, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => by ring
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hB_exp, Finset.mul_sum, Finset.sum_mul,
          star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => arg 2; ext a₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      rw [hquad]
      refine Finset.sum_nonneg fun m _ => mul_nonneg (by exact_mod_cast hq_nn m) ?_
      refine Finset.sum_nonneg fun x _ => ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      exact_mod_cast Complex.normSq_nonneg _
  have hP_split : ∀ (w : Ctx) (a c : Qubit),
      (P (e_split (w, a, c)) : ℝ) =
        wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c *
          (B_ctx w a a).re := by
    rintro ⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩ a c
    dsimp [P]
    rw [multiSlotLaw_apply, trajWeight_split_aux, trajKraus_split_aux]
    have hpre_eq : (fun j : Fin p => e_split ((h_pre, h_post, b_t, g_rest, o_t, ξ_rest), a, c) ⟨j.val, by omega⟩) = h_pre := by
      funext j; simp [e_split, rebuild, j.isLt]
    have hpost_eq : (fun j : Fin r => e_split ((h_pre, h_post, b_t, g_rest, o_t, ξ_rest), a, c) ⟨p + 1 + j.val, by omega⟩) = h_post := by
      funext j
      have h1 : ¬ (p + 1 + j.val < p) := by omega
      have h2 : p + 1 + j.val ≠ p := by omega
      have h3 : p + 1 + j.val - (p + 1) = j.val := by omega
      simp [e_split, rebuild, h1, h2, h3]
    have hmid_eq : e_split ((h_pre, h_post, b_t, g_rest, o_t, ξ_rest), a, c) ⟨p, by omega⟩ =
        (b_t, insertBit i a g_rest, o_t, insertBit i c ξ_rest) := by
      simp [e_split, rebuild]
    rw [hpre_eq, hpost_eq, hmid_eq]
    have hcoin : extraCoinProb k b_t o_t (insertBit i c ξ_rest) =
        extraCoinProb1 k (b_t i) (oddCountersOfOutcome k o_t) c *
          ∏ j : {j : Fin M // j ≠ i}, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) (ξ_rest j) := by
      unfold extraCoinProb
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [insertBit]
      · symm
        refine Finset.prod_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
        · intro j _; simp [insertBit, j.2]
    rw [hcoin]
    dsimp [wScalar, B_ctx, K_ctx]
    ring
  have hper_ctx : ∀ w : Ctx,
      probEvent P (fun traj => reveal traj = w) *
          (condMean P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) reveal w) ^ 2 ≤
        2 * wScalar w *
          ((trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1) * ω.m *
            (trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1)ᴴ).trace.re := by
    intro w
    -- Compute the fiber sum over `reveal traj = w` as a sum over `(a, c) : Qubit × Qubit`!
    have hfiber_sum : ∀ f : (Fin (p + 1 + r) → SlotOutcome M k) → ℝ,
        ∑ traj ∈ Finset.univ.filter (fun traj => reveal traj = w), f traj =
          ∑ a : Qubit, ∑ c : Qubit, f (e_split (w, a, c)) := by
      intro f
      rw [← Fintype.sum_prod_type (f := fun ac : Qubit × Qubit => f (e_split (w, ac.1, ac.2)))]
      symm
      refine Finset.sum_bij (fun ac _ => e_split (w, ac.1, ac.2)) ?_ ?_ ?_ ?_
      · intro ⟨a, c⟩ _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hrev_reb (w, a, c)).1
      · intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ heq
        have hinj := e_split.injective heq
        have h2 := congrArg Prod.snd hinj
        exact Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
      · intro traj htraj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htraj
        refine ⟨((traj ⟨p, by omega⟩).2.1 i, (traj ⟨p, by omega⟩).2.2.2 i), Finset.mem_univ _, ?_⟩
        rw [← htraj]
        exact e_split.apply_symm_apply traj
      · intro _ _; rfl
    have hPw : probEvent P (fun traj => reveal traj = w) =
        wScalar w * ((B_ctx w 0 0).re + (B_ctx w 1 1).re) := by
      unfold probEvent
      rw [hfiber_sum]
      simp_rw [hP_split]
      rw [Fin.sum_univ_two]
      have hsum_c : ∀ a : Qubit,
          ∑ c : Qubit, wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c *
            (B_ctx w a a).re = wScalar w * (B_ctx w a a).re := by
        intro a
        have hpull : ∀ c : Qubit,
            wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c * (B_ctx w a a).re =
            extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c * (wScalar w * (B_ctx w a a).re) :=
          fun _ => by ring
        simp_rw [hpull, ← Finset.sum_mul, extraCoinProb1_sum, one_mul]
      rw [hsum_c 0, hsum_c 1]; ring
    have hdiff_eq :
        ((B_ctx w 0 0 + B_ctx w 1 1 - B_ctx w 0 1 - B_ctx w 1 0)).re =
          ((trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1) * ω.m *
            (trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1)ᴴ).trace.re := by
      congr 1
      rcases w with ⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩
      dsimp [B_ctx, K_ctx]
      set A0 := trajKraus F R lam r h_post * slotKraus F R lam b_t (insertBit i 0 g_rest) o_t * trajKraus F R lam p h_pre
      set A1 := trajKraus F R lam r h_post * slotKraus F R lam b_t (insertBit i 1 g_rest) o_t * trajKraus F R lam p h_pre
      have hAdiff : trajKraus F R lam r h_post *
            (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
            trajKraus F R lam p h_pre = A0 - A1 := by
        dsimp [A0, A1]; rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hAdiff, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      ring
    have hbloch := qubit_psd_bloch_xz (hB_psd w)
    rw [hdiff_eq] at hbloch
    -- Compute the conditional mean numerator
    have hnum_eq :
        ∑ traj ∈ Finset.univ.filter (fun traj => reveal traj = w),
          (P traj : ℝ) * slotSignOut (traj ⟨p, by omega⟩) i =
        if (w.2.2.1 i).val < 3 * k then
          wScalar w *
            ((2 / 3 : ℝ) * psi k (oddCountersOfOutcome k w.2.2.2.2.1) *
              qubitSign (w.2.2.2.2.1 (w.2.2.1 i))) *
            ((B_ctx w 0 0).re - (B_ctx w 1 1).re)
        else 0 := by
      rw [hfiber_sum]
      simp_rw [hP_split]
      have hsign : ∀ a c : Qubit,
          slotSignOut (e_split (w, a, c) ⟨p, by omega⟩) i =
            if (w.2.2.1 i).val < 3 * k then
              qubitSign a * qubitSign (w.2.2.2.2.1 (w.2.2.1 i)) * qubitSign c
            else qubitSign c := by
        intro a c
        rcases w with ⟨h_pre, h_post, b_t, g_rest, o_t, ξ_rest⟩
        simp [e_split, rebuild, slotSignOut, insertBit]
      simp_rw [hsign]
      by_cases hb : (w.2.2.1 i).val < 3 * k
      · simp only [hb, ↓reduceIte]
        have hsum_c : ∀ a : Qubit,
            ∑ c : Qubit, wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c *
              (B_ctx w a a).re * (qubitSign a * qubitSign (w.2.2.2.2.1 (w.2.2.1 i)) * qubitSign c) =
            wScalar w * ((2 / 3 : ℝ) * psi k (oddCountersOfOutcome k w.2.2.2.2.1) *
              qubitSign (w.2.2.2.2.1 (w.2.2.1 i))) * (qubitSign a * (B_ctx w a a).re) := by
          intro a
          have hpull : ∀ c : Qubit,
              wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c *
                (B_ctx w a a).re * (qubitSign a * qubitSign (w.2.2.2.2.1 (w.2.2.1 i)) * qubitSign c) =
              (extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c * qubitSign c) *
                (wScalar w * qubitSign (w.2.2.2.2.1 (w.2.2.1 i)) * (qubitSign a * (B_ctx w a a).re)) :=
            fun _ => by ring
          simp_rw [hpull, ← Finset.sum_mul, extraCoinProb1_mean, ite_eq_left_iff.mpr (fun hn => False.elim (hn hb))]
          ring
        simp_rw [hsum_c]
        rw [Fin.sum_univ_two]
        simp only [qubitSign, ↓reduceIte, show (1 : Qubit) ≠ 0 by decide]
        ring
      · simp only [hb, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hpull : ∀ c : Qubit,
            wScalar w * extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c *
              (B_ctx w a a).re * qubitSign c =
            (extraCoinProb1 k (w.2.2.1 i) (oddCountersOfOutcome k w.2.2.2.2.1) c * qubitSign c) *
              (wScalar w * (B_ctx w a a).re) := fun _ => by ring
        simp_rw [hpull, ← Finset.sum_mul, extraCoinProb1_mean, ite_eq_right_iff.mpr (fun hp => False.elim (hb hp)),
          zero_mul]
    by_cases hb : (w.2.2.1 i).val < 3 * k
    · set α := (2 / 3 : ℝ) * psi k (oddCountersOfOutcome k w.2.2.2.2.1) *
        qubitSign (w.2.2.2.2.1 (w.2.2.1 i))
      have hα_sq : α ^ 2 ≤ 1 := by
        have hpsi := (psi_recurrence_bounds k).2.2.2.1 (oddCountersOfOutcome k w.2.2.2.2.1)
        have hqs : |qubitSign (w.2.2.2.2.1 (w.2.2.1 i))| = 1 := by
          generalize hc : w.2.2.2.2.1 (w.2.2.1 i) = c; fin_cases c <;> simp [qubitSign]
        have habs : |α| ≤ 1 := by
          dsimp [α]; rw [abs_mul, abs_mul, hqs, mul_one,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg hpsi.1]
          linarith [hpsi.2]
        have hsq := pow_le_pow_left₀ (abs_nonneg α) habs 2
        simpa [sq_abs] using hsq
      set t_w := (B_ctx w 0 0).re + (B_ctx w 1 1).re
      set bz_w := (B_ctx w 0 0).re - (B_ctx w 1 1).re
      by_cases hPw0 : probEvent P (fun traj => reveal traj = w) = 0
      · rw [hPw0, zero_mul]
        exact mul_nonneg (mul_nonneg (by norm_num) (hwScalar_nn w)) hbloch.2.2.1
      · have hw_ne : wScalar w ≠ 0 := by intro h0; apply hPw0; rw [hPw, h0, zero_mul]
        have ht_ne : t_w ≠ 0 := by intro h0; apply hPw0; rw [hPw, h0, mul_zero]
        have hcm : condMean P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) reveal w =
            α * (bz_w / t_w) := by
          unfold condMean
          rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hPw0 h0)), hnum_eq,
            ite_eq_left_iff.mpr (fun hn => False.elim (hn hb)), hPw]
          field_simp [hw_ne, ht_ne]
        rw [hcm, hPw]
        have h1 : wScalar w * t_w * (α * (bz_w / t_w)) ^ 2 =
            wScalar w * α ^ 2 * (t_w * (if t_w = 0 then 0 else bz_w / t_w) ^ 2) := by
          rw [ite_eq_right_iff.mpr (fun h0 => False.elim (ht_ne h0))]; ring
        rw [h1]
        have h2 : wScalar w * α ^ 2 * (t_w * (if t_w = 0 then 0 else bz_w / t_w) ^ 2) ≤
            wScalar w * 1 * (t_w * (if t_w = 0 then 0 else bz_w / t_w) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_sq (hwScalar_nn w))
            (mul_nonneg hbloch.1 (sq_nonneg _))
        have h3 : wScalar w * (t_w * (if t_w = 0 then 0 else bz_w / t_w) ^ 2) ≤
            wScalar w * (2 * ((trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1) * ω.m *
              (trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1)ᴴ).trace.re) :=
          mul_le_mul_of_nonneg_left hbloch.2.2.2 (hwScalar_nn w)
        linarith
    · have hcm0 : condMean P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) reveal w = 0 := by
        unfold condMean
        rw [hnum_eq, ite_eq_right_iff.mpr (fun hlt => False.elim (hb hlt))]
        split_ifs <;> simp
      rw [hcm0, zero_pow (by norm_num), mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (hwScalar_nn w)) hbloch.2.2.1
  -- Step 3: Sum `hper_ctx` over `w : Ctx` and collapse `ξ_rest`, `h_post`, `h_pre`, `o_t`, `g_rest`, `b_t`!
  have hsum_ctx :
      ∑ w : Ctx,
        2 * wScalar w *
          ((trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1) * ω.m *
            (trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1)ᴴ).trace.re =
      4 * flipProb F R lam (slotInputState F R lam ω p) i 1 := by
    rw [four_mul_flipProb_eq_branch_diff]
    simp only [Ctx, Fintype.sum_prod_type]
    -- Collapse `ξ_rest`
    have hsum_ξ : ∀ (h_pre : Fin p → SlotOutcome M k) (h_post : Fin r → SlotOutcome M k)
        (b_t : Fin M → Fin (4 * k)) (g_rest : {j : Fin M // j ≠ i} → Qubit) (o_t : QubitVec (4 * k)),
        ∑ ξ_rest : {j : Fin M // j ≠ i} → Qubit,
          2 * wScalar (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) *
            ((trajKraus F R lam r h_post * (K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 0 -
                K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 1) * trajKraus F R lam p h_pre) * ω.m *
              (trajKraus F R lam r h_post * (K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 0 -
                K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 1) * trajKraus F R lam p h_pre)ᴴ).trace.re =
        2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
          ((trajKraus F R lam r h_post *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              trajKraus F R lam p h_pre) * ω.m *
            (trajKraus F R lam r h_post *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              trajKraus F R lam p h_pre)ᴴ).trace.re := by
      intro h_pre h_post b_t g_rest o_t
      have hpull : ∀ ξ_rest : {j : Fin M // j ≠ i} → Qubit,
          2 * wScalar (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) *
            ((trajKraus F R lam r h_post * (K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 0 -
                K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 1) * trajKraus F R lam p h_pre) * ω.m *
              (trajKraus F R lam r h_post * (K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 0 -
                K_ctx (h_pre, h_post, b_t, g_rest, o_t, ξ_rest) 1) * trajKraus F R lam p h_pre)ᴴ).trace.re =
          (∏ j : {j : Fin M // j ≠ i}, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) (ξ_rest j)) *
            (2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
              ((trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre) * ω.m *
              (trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre)ᴴ).trace.re) := fun _ => by dsimp [wScalar, K_ctx]; ring
      simp_rw [hpull, ← Finset.sum_mul]
      have hfp : ∑ ξ_rest : {j : Fin M // j ≠ i} → Qubit,
          ∏ j : {j : Fin M // j ≠ i}, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) (ξ_rest j) = 1 := by
        have h : (∑ ξ_rest : {j : Fin M // j ≠ i} → Qubit,
            ∏ j : {j : Fin M // j ≠ i}, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) (ξ_rest j)) =
            ∏ j : {j : Fin M // j ≠ i}, ∑ c : Qubit, extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) c := by
          simpa [Fintype.piFinset_univ] using
            (Fintype.prod_sum (fun (j : {j : Fin M // j ≠ i}) (c : Qubit) =>
              extraCoinProb1 k (b_t j.1) (oddCountersOfOutcome k o_t) c)).symm
        rw [h]
        exact Finset.prod_eq_one fun j _ => extraCoinProb1_sum k (b_t j.1) _
      rw [hfp, one_mul]
    simp_rw [hsum_ξ]
    -- Reorder sums to collapse `h_post` and `h_pre` inside trace!
    let ρ_p := slotInputState F R lam ω p
    have hcollapse_pre_post :
        ∀ (b_t : Fin M → Fin (4 * k)) (g_rest : {j : Fin M // j ≠ i} → Qubit) (o_t : QubitVec (4 * k)),
        ∑ h_pre : Fin p → SlotOutcome M k, ∑ h_post : Fin r → SlotOutcome M k,
          2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
            ((trajKraus F R lam r h_post *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              trajKraus F R lam p h_pre) * ω.m *
            (trajKraus F R lam r h_post *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              trajKraus F R lam p h_pre)ᴴ).trace.re =
        2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
          ((slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
            ρ_p.m *
            (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t)ᴴ).trace.re := by
      intro b_t g_rest o_t
      set D := slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t
      have hpost_collapse : ∀ h_pre : Fin p → SlotOutcome M k,
          ∑ h_post : Fin r → SlotOutcome M k,
            2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
              ((trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre) * ω.m *
                (trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre)ᴴ).trace.re =
          2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
            (trajWeight h_pre * (D * (trajKraus F R lam p h_pre * ω.m * (trajKraus F R lam p h_pre)ᴴ) * Dᴴ).trace.re) := by
        intro h_pre
        set M_pre := trajKraus F R lam p h_pre * ω.m * (trajKraus F R lam p h_pre)ᴴ
        have hterm : ∀ h_post : Fin r → SlotOutcome M k,
            2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
              ((trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre) * ω.m *
                (trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre)ᴴ).trace.re =
            (2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ * trajWeight h_pre) *
              (((trajWeight h_post : ℂ) • ((trajKraus F R lam r h_post)ᴴ * trajKraus F R lam r h_post)) *
                (D * M_pre * Dᴴ)).trace.re := by
          intro h_post
          have hcyc : ((trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre) * ω.m *
                (trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre)ᴴ).trace =
              ((trajKraus F R lam r h_post)ᴴ * trajKraus F R lam r h_post * (D * M_pre * Dᴴ)).trace := by
            have h1 : (trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre) * ω.m *
                  (trajKraus F R lam r h_post * D * trajKraus F R lam p h_pre)ᴴ =
                trajKraus F R lam r h_post * (D * M_pre * Dᴴ) * (trajKraus F R lam r h_post)ᴴ := by
              dsimp [M_pre]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [h1, Matrix.trace_mul_cycle, Matrix.mul_assoc]
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hcyc]
          ring
        simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
          sum_trajKraus_complete F R lam hk r, Matrix.one_mul]
        ring
      simp_rw [hpost_collapse, ← Finset.mul_sum]
      congr 1
      have hpre_tr :
          ∑ h_pre : Fin p → SlotOutcome M k,
            trajWeight h_pre * (D * (trajKraus F R lam p h_pre * ω.m * (trajKraus F R lam p h_pre)ᴴ) * Dᴴ).trace.re =
          (D * (∑ h_pre : Fin p → SlotOutcome M k,
            (trajWeight h_pre : ℂ) • (trajKraus F R lam p h_pre * ω.m * (trajKraus F R lam p h_pre)ᴴ)) * Dᴴ).trace.re := by
        rw [Matrix.mul_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun h_pre _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hpre_tr, sum_trajKraus_state F R lam hk ω p]
    -- Bring `h_pre, h_post` innermost so `hcollapse_pre_post` fires directly
    have hcomm :
        ∑ h_pre : Fin p → SlotOutcome M k, ∑ h_post : Fin r → SlotOutcome M k,
          ∑ b_t : Fin M → Fin (4 * k), ∑ g_rest : {j : Fin M // j ≠ i} → Qubit, ∑ o_t : QubitVec (4 * k),
            2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
              ((trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre) * ω.m *
              (trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre)ᴴ).trace.re =
        ∑ b_t : Fin M → Fin (4 * k), ∑ g_rest : {j : Fin M // j ≠ i} → Qubit, ∑ o_t : QubitVec (4 * k),
          ∑ h_pre : Fin p → SlotOutcome M k, ∑ h_post : Fin r → SlotOutcome M k,
            2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
              ((trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre) * ω.m *
              (trajKraus F R lam r h_post *
                (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
                trajKraus F R lam p h_pre)ᴴ).trace.re := by
      let F5 := fun (h_pre : Fin p → SlotOutcome M k) (h_post : Fin r → SlotOutcome M k)
          (b_t : Fin M → Fin (4 * k)) (g_rest : {j : Fin M // j ≠ i} → Qubit) (o_t : QubitVec (4 * k)) =>
        2 * (trajWeight h_post * trajWeight h_pre * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
          ((trajKraus F R lam r h_post *
            (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
            trajKraus F R lam p h_pre) * ω.m *
          (trajKraus F R lam r h_post *
            (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
            trajKraus F R lam p h_pre)ᴴ).trace.re
      change ∑ h_pre, ∑ h_post, ∑ b_t, ∑ g_rest, ∑ o_t, F5 h_pre h_post b_t g_rest o_t =
        ∑ b_t, ∑ g_rest, ∑ o_t, ∑ h_pre, ∑ h_post, F5 h_pre h_post b_t g_rest o_t
      calc ∑ h_pre, ∑ h_post, ∑ b_t, ∑ g_rest, ∑ o_t, F5 h_pre h_post b_t g_rest o_t
          = ∑ q : (Fin p → SlotOutcome M k) × (Fin r → SlotOutcome M k),
              ∑ u : (Fin M → Fin (4 * k)) × ({j : Fin M // j ≠ i} → Qubit) × QubitVec (4 * k),
                F5 q.1 q.2 u.1 u.2.1 u.2.2 := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ u : (Fin M → Fin (4 * k)) × ({j : Fin M // j ≠ i} → Qubit) × QubitVec (4 * k),
              ∑ q : (Fin p → SlotOutcome M k) × (Fin r → SlotOutcome M k),
                F5 q.1 q.2 u.1 u.2.1 u.2.2 := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    rw [hcomm]
    simp_rw [hcollapse_pre_post]
    -- Collapse `o_t`, `z_bin`, `g_rest`, `b_t`!
    have hsum_b : ∀ b_t : Fin M → Fin (4 * k),
        ∑ g_rest : {j : Fin M // j ≠ i} → Qubit, ∑ o_t : QubitVec (4 * k),
          2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
            ((slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              ρ_p.m *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t)ᴴ).trace.re =
        ((4 * k : ℝ) ^ M)⁻¹ * (2 * ((2 : ℝ) ^ M)⁻¹ * ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
          ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
              unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ_p.m *
            (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
              unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace.re) := by
      intro b_t
      have hsum_o : ∀ g_rest : {j : Fin M // j ≠ i} → Qubit,
          ∑ o_t : QubitVec (4 * k),
            ((slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t) *
              ρ_p.m *
              (slotKraus F R lam b_t (insertBit i 0 g_rest) o_t - slotKraus F R lam b_t (insertBit i 1 g_rest) o_t)ᴴ).trace.re =
          (1 / (2 ^ (4 * k) : ℝ)) * ∑ z_bin : QubitVec (4 * k),
            ((unitaryEvol (hashedBranchH F R lam b_t (insertBit i 0 g_rest) z_bin) 1 -
              unitaryEvol (hashedBranchH F R lam b_t (insertBit i 1 g_rest) z_bin) 1) * ρ_p.m *
              (unitaryEvol (hashedBranchH F R lam b_t (insertBit i 0 g_rest) z_bin) 1 -
                unitaryEvol (hashedBranchH F R lam b_t (insertBit i 1 g_rest) z_bin) 1)ᴴ).trace.re := by
        intro g_rest
        rw [← Complex.re_sum, ← Matrix.trace_sum, slotKraus_diff_sum_o, Matrix.trace_smul,
          smul_eq_mul, Matrix.trace_sum]
        have hc : (((1 : ℝ) / (2 ^ (4 * k) : ℝ) : ℂ)) = (((1 / (2 ^ (4 * k) : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
      simp_rw [← Finset.mul_sum, hsum_o]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hbij_z : ∀ z_bin : QubitVec (4 * k),
          ∑ g_rest : {j : Fin M // j ≠ i} → Qubit,
            ((unitaryEvol (hashedBranchH F R lam b_t (insertBit i 0 g_rest) z_bin) 1 -
              unitaryEvol (hashedBranchH F R lam b_t (insertBit i 1 g_rest) z_bin) 1) * ρ_p.m *
              (unitaryEvol (hashedBranchH F R lam b_t (insertBit i 0 g_rest) z_bin) 1 -
                unitaryEvol (hashedBranchH F R lam b_t (insertBit i 1 g_rest) z_bin) 1)ᴴ).trace.re =
          ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
            ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
              unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ_p.m *
              (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
                unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace.re := by
        intro z_bin
        let e_g : ({j : Fin M // j ≠ i} → Qubit) ≃ ({j : Fin M // j ≠ i} → Qubit) :=
          { toFun := fun g_rest j => g_rest j + z_bin (b_t j.1)
            invFun := fun z_rest j => z_rest j + z_bin (b_t j.1)
            left_inv := fun g_rest => funext fun j => qubit_add_cancel_right (g_rest j) (z_bin (b_t j.1))
            right_inv := fun z_rest => funext fun j => qubit_add_cancel_right (z_rest j) (z_bin (b_t j.1)) }
        rw [← Equiv.sum_comp e_g]
        refine Finset.sum_congr rfl fun g_rest _ => ?_
        have heff : ∀ a : Qubit,
            effectiveZ b_t (insertBit i a (e_g g_rest)) z_bin =
              insertBit i (a + z_bin (b_t i)) g_rest := by
          intro a; funext j
          by_cases hj : j = i
          · subst hj; simp [effectiveZ, insertBit]
          · simp [effectiveZ, insertBit, hj, e_g, qubit_add_cancel_right]
        unfold hashedBranchH
        rw [heff 0, heff 1]
        have hbit : z_bin (b_t i) = 0 ∨ z_bin (b_t i) = 1 := by
          generalize z_bin (b_t i) = bit; fin_cases bit <;> simp
        rcases hbit with h0 | h1
        · rw [h0]; simp
        · rw [h1, zero_add]
          have h11 : (1 : Qubit) + 1 = 0 := by decide
          rw [h11]
          set U0 := unitaryEvol (branchH F R lam (insertBit i 0 g_rest)) 1
          set U1 := unitaryEvol (branchH F R lam (insertBit i 1 g_rest)) 1
          have hneg : (U1 - U0) * ρ_p.m * (U1 - U0)ᴴ = (U0 - U1) * ρ_p.m * (U0 - U1)ᴴ := by
            have h1' : U1 - U0 = -(U0 - U1) := by abel
            rw [h1', Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
          rw [hneg]
      simp_rw [hbij_z, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      set S_z := ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
          ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
              unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ_p.m *
            (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
              unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace.re
      have h24k : (2 : ℝ) ^ (4 * k) ≠ 0 := by positivity
      have hcancel : (1 / (2 ^ (4 * k) : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ) = 1 := by
        push_cast; exact one_div_mul_cancel h24k
      calc 2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
            ((1 / (2 ^ (4 * k) : ℝ)) * (((2 ^ (4 * k) : ℕ) : ℝ) * S_z))
          = 2 * ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹ *
            (((1 / (2 ^ (4 * k) : ℝ)) * ((2 ^ (4 * k) : ℕ) : ℝ)) * S_z) := by ring
        _ = ((4 * k : ℝ) ^ M)⁻¹ * (2 * ((2 : ℝ) ^ M)⁻¹ * S_z) := by rw [hcancel, one_mul]; ring
    simp_rw [hsum_b, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set S_tot := 2 * ((2 : ℝ) ^ M)⁻¹ * ∑ z_rest : {j : Fin M // j ≠ i} → Qubit,
        ((unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1) * ρ_p.m *
          (unitaryEvol (branchH F R lam (insertBit i 0 z_rest)) 1 -
            unitaryEvol (branchH F R lam (insertBit i 1 z_rest)) 1)ᴴ).trace.re
    have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (by omega : 0 < 4 * k)
    have hcancel : (((4 * k) ^ M : ℕ) : ℝ) * ((4 * k : ℝ) ^ M)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (pow_pos h4k_pos M).ne'
    calc (((4 * k) ^ M : ℕ) : ℝ) * (((4 * k : ℝ) ^ M)⁻¹ * S_tot)
        = ((((4 * k) ^ M : ℕ) : ℝ) * ((4 * k : ℝ) ^ M)⁻¹) * S_tot := by ring
      _ = S_tot := by rw [hcancel, one_mul]
  -- Step 4: Combine with `frame_flip_bound` from `WUP.WeakMeasurement.Core`!
  have hfb := frame_flip_bound F R hlam (slotInputState F R lam ω p) i zero_le_one le_rfl
  rw [mul_one] at hfb
  calc condExpectSq P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) (otherSlotSigns ⟨p, by omega⟩ i)
      ≤ condExpectSq P (fun traj => slotSignOut (traj ⟨p, by omega⟩) i) reveal := hmono_ctx
    _ ≤ ∑ w : Ctx, 2 * wScalar w *
          ((trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1) * ω.m *
            (trajKraus F R lam r w.2.1 * (K_ctx w 0 - K_ctx w 1) * trajKraus F R lam p w.1)ᴴ).trace.re :=
        Finset.sum_le_sum fun w _ => hper_ctx w
    _ = 4 * flipProb F R lam (slotInputState F R lam ω p) i 1 := hsum_ctx
    _ ≤ 4 * (lam ^ 2 * (slotReplayState F R lam ω p).exp_val (R i ^ 2)) :=
        mul_le_mul_of_nonneg_left hfb (by norm_num)
    _ = 4 * lam ^ 2 * (slotReplayState F R lam ω p).exp_val (R i ^ 2) := by ring

/-! ### 5C. Sub-Gaussian Variance Proxy `4` (Single Input & Mixtures with Common `L`) -/

open scoped Matrix.Norms.L2Operator in
/-- On ANY input state `ρ`, a single CountSketch slot sign has mean bounded in magnitude by `λ`
    (`sec_pauli_sharp.tex` L113–114). -/
lemma singleSlot_sign_mean_abs_le {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) {lam : ℝ}
    (hlam : 0 ≤ lam) (hk : 1 ≤ k) (i : Fin M) (hR_norm : ‖(R i).mat‖ ≤ 1 / 2)
    (ρ : MState d) :
    |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i)| ≤ lam := by
  let t0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  have hmarg : probExpect (multiSlotLaw F R lam hk 1 ρ) (fun traj => slotSignOut (traj t0) i) =
      probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i) :=
    multiSlotLaw_marginal_expect F R lam hk ρ t0 (fun s => slotSignOut s i)
  have hpred := slot_prediction_bound F R hlam hk ρ t0 i
  have hsq_le : (probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i)) ^ 2 ≤ lam ^ 2 := by
    have hq_le := (exp_val_R_sq_bounds (R i) hR_norm (slotReplayState F R lam ρ 0)).2
    have h1 := (probExpect_sq_le_condExpectSq (multiSlotLaw F R lam hk 1 ρ)
      (fun traj => slotSignOut (traj t0) i) (otherSlotSigns t0 i)).trans hpred
    rw [hmarg] at h1
    have h4 : 4 * lam ^ 2 * (slotReplayState F R lam ρ 0).exp_val (R i ^ 2) ≤ 4 * lam ^ 2 * (1 / 4) :=
      mul_le_mul_of_nonneg_left hq_le (by positivity)
    linarith
  have habs_sq : |probExpect (singleSlotLaw F R lam hk ρ) (fun s => slotSignOut s i)| ^ 2 ≤ lam ^ 2 := by
    rwa [sq_abs]
  have hsqrt := Real.sqrt_le_sqrt habs_sq
  rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq hlam] at hsqrt

lemma probExpect_cauchy_schwarz {α : Type*} [Fintype α] (p : ProbDistribution α)
    {f g : α → ℝ} :
    probExpect p (fun x => f x * g x) ≤
      Real.sqrt (probExpect p (fun x => f x ^ 2)) * Real.sqrt (probExpect p (fun x => g x ^ 2)) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset α)
    (fun x => Real.sqrt (p x : ℝ) * f x) (fun x => Real.sqrt (p x : ℝ) * g x)
  have hlhs : ∑ x : α, (Real.sqrt (p x : ℝ) * f x) * (Real.sqrt (p x : ℝ) * g x) =
      probExpect p (fun x => f x * g x) := by
    unfold probExpect
    refine Finset.sum_congr rfl fun x _ => ?_
    calc (Real.sqrt (p x : ℝ) * f x) * (Real.sqrt (p x : ℝ) * g x)
        = (Real.sqrt (p x : ℝ) * Real.sqrt (p x : ℝ)) * (f x * g x) := by ring
      _ = (p x : ℝ) * (f x * g x) := by rw [Real.mul_self_sqrt (prob_nonneg p x)]
  have hr1 : ∑ x : α, (Real.sqrt (p x : ℝ) * f x) ^ 2 = probExpect p (fun x => f x ^ 2) := by
    unfold probExpect
    refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg p x)]
  have hr2 : ∑ x : α, (Real.sqrt (p x : ℝ) * g x) ^ 2 = probExpect p (fun x => g x ^ 2) := by
    unfold probExpect
    refine Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (prob_nonneg p x)]
  rwa [hlhs, hr1, hr2] at hcs

/-- Martingale difference sum has zero expectation under `pathLaw`. -/
private lemma probExpect_pathLaw_martingale_zero {α : Type*} [Fintype α] :
    ∀ (m : ℕ)
      (K : (t : Fin m) → (Fin t.val → α) → ProbDistribution α)
      (D : (t : Fin m) → (Fin (t.val + 1) → α) → ℝ)
      (_hmean : ∀ t h, probExpect (K t h) (fun y => D t (Fin.snoc h y)) = 0),
      probExpect (pathLaw m K) (fun x => ∑ t : Fin m, D t (pathPrefix (t.val + 1) t.isLt x)) = 0
  | 0, _, _, _ => by simp [pathLaw, probExpect]
  | m + 1, K, D, hmean => by
      rw [probExpect_pathLaw_succ]
      have hprefix_cast : ∀ (h : Fin m → α) (y : α) (t : Fin m),
          pathPrefix (t.val + 1) t.castSucc.isLt (Fin.snoc h y) =
            pathPrefix (t.val + 1) t.isLt h := by
        intro h y t
        funext j
        have hj : j.val < m := lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt t.isLt)
        simp only [pathPrefix]
        have hcast : (⟨j.val, lt_of_lt_of_le j.isLt t.castSucc.isLt⟩ : Fin (m + 1)) =
            (⟨j.val, hj⟩ : Fin m).castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      have hprefix_last : ∀ (h : Fin m → α) (y : α),
          pathPrefix ((Fin.last m).val + 1) (Fin.last m).isLt (Fin.snoc h y) = Fin.snoc h y := by
        intro h y; funext j; simp [pathPrefix]
      have hstep : ∀ h : Fin m → α,
          probExpect (K (Fin.last m) h)
            (fun y => ∑ t : Fin (m + 1), D t (pathPrefix (t.val + 1) t.isLt (Fin.snoc h y))) =
          ∑ t : Fin m, D t.castSucc (pathPrefix (t.val + 1) t.isLt h) := by
        intro h
        have hrew : (fun y => ∑ t : Fin (m + 1), D t (pathPrefix (t.val + 1) t.isLt (Fin.snoc h y))) =
            (fun y => (∑ t : Fin m, D t.castSucc (pathPrefix (t.val + 1) t.isLt h)) +
              D (Fin.last m) (Fin.snoc h y)) := by
          funext y
          rw [Fin.sum_univ_castSucc, hprefix_last]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by simp only [Fin.val_castSucc]; rw [hprefix_cast]
        rw [hrew, probExpect_add, probExpect_const, hmean (Fin.last m) h, add_zero]
      simp_rw [hstep]
      exact probExpect_pathLaw_martingale_zero m (fun t => K t.castSucc) (fun t => D t.castSucc)
        (fun t h => hmean t.castSucc h)

open scoped Matrix.Norms.L2Operator in
/-- **Sub-Gaussian variance proxy `4` for `Y^{out}_i` on mixtures with common `L`
    (`sec_pauli_sharp.tex` L113–118):**
    For any mixture `P_mix = probBind p_mix (fun α => multiSlotLaw (F α) (R α) lam hk L (ω α))`
    with common slot count `L ≥ 1`, `0 < u ≤ 1 / 2`, `lam = 2 u / √L`, and `‖R_α i‖ ≤ 1 / 2`,
    `E[exp(s * (Y^{out}_i - E[Y^{out}_i]))] ≤ exp(4 * s^2 / 2)` for every `s : ℝ`. -/
theorem hashedYOut_subgaussian_mixture {α : Type*} [Fintype α] {M k L : ℕ}
    {d : Type} [Fintype d] [DecidableEq d]
    (p_mix : ProbDistribution α)
    (F : α → HermitianMat d ℂ) (R : α → Fin M → HermitianMat d ℂ) (ω : α → MState d)
    {u lam : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hu_pos : 0 < u) (hu_le : u ≤ 1 / 2)
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (i : Fin M) (hR_norm : ∀ a : α, ‖(R a i).mat‖ ≤ 1 / 2) (s : ℝ) :
    let P_mix := probBind p_mix (fun a => multiSlotLaw (F a) (R a) lam hk L (ω a))
    let μ := probExpect P_mix (fun p => hashedYOut L p.2 i)
    probExpect P_mix (fun p => Real.exp (s * (hashedYOut L p.2 i - μ))) ≤
      Real.exp (4 * s ^ 2 / 2) := by
  intro P_mix μ
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hsqL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hlam_nn : 0 ≤ lam := by rw [hlam]; positivity
  -- Predictable slot means `μ_slot a t h` and martingale differences `D_slot a t p`
  let μ_slot : (a : α) → (t : Fin L) → (Fin t.val → SlotOutcome M k) → ℝ :=
    fun a t h => probExpect (multiSlotKernel (F a) (R a) lam hk (ω a) t h) (fun out => slotSignOut out i)
  let D_slot : (a : α) → (t : Fin L) → (Fin (t.val + 1) → SlotOutcome M k) → ℝ :=
    fun a t pref => (Real.sqrt (L : ℝ))⁻¹ * (slotSignOut (pref (Fin.last t.val)) i - μ_slot a t (Fin.init pref))
  let A_rv : α × (Fin L → SlotOutcome M k) → ℝ :=
    fun p => (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, μ_slot p.1 t (pathPrefix t.val t.isLt.le p.2)
  let B_rv : α × (Fin L → SlotOutcome M k) → ℝ :=
    fun p => ∑ t : Fin L, D_slot p.1 t (pathPrefix (t.val + 1) t.isLt p.2)
  have hμ_bound : ∀ (a : α) (t : Fin L) (h : Fin t.val → SlotOutcome M k),
      |μ_slot a t h| ≤ lam := fun a t h =>
    singleSlot_sign_mean_abs_le (F a) (R a) hlam_nn hk i (hR_norm a) _
  have hdecomp : ∀ p : α × (Fin L → SlotOutcome M k), hashedYOut L p.2 i = A_rv p + B_rv p := by
    rintro ⟨a, traj⟩
    dsimp [hashedYOut, A_rv, B_rv, D_slot]
    rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlast : pathPrefix (t.val + 1) t.isLt traj (Fin.last t.val) = traj t := by
      simp [pathPrefix]
    have hinit : Fin.init (pathPrefix (t.val + 1) t.isLt traj) = pathPrefix t.val t.isLt.le traj := by
      funext j; simp [Fin.init, pathPrefix]
    rw [hlast, hinit]; ring
  have hD_mean : ∀ (a : α) (t : Fin L) (h : Fin t.val → SlotOutcome M k),
      probExpect (multiSlotKernel (F a) (R a) lam hk (ω a) t h) (fun y => D_slot a t (Fin.snoc h y)) = 0 := by
    intro a t h
    have hrew : (fun y => D_slot a t (Fin.snoc h y)) =
        fun y => (Real.sqrt (L : ℝ))⁻¹ * (slotSignOut y i - μ_slot a t h) := by
      funext y; simp [D_slot, Fin.snoc_last, Fin.init_snoc]
    rw [hrew, probExpect_smul, probExpect_sub, probExpect_const]
    change (Real.sqrt (L : ℝ))⁻¹ * (μ_slot a t h - μ_slot a t h) = 0
    ring
  have hB_zero : probExpect P_mix B_rv = 0 := by
    dsimp [P_mix]
    rw [probExpect_bind]
    have hper : ∀ a : α,
        probExpect (multiSlotLaw (F a) (R a) lam hk L (ω a)) (fun traj => B_rv (a, traj)) = 0 :=
      fun a => probExpect_pathLaw_martingale_zero L (multiSlotKernel (F a) (R a) lam hk (ω a))
        (D_slot a) (hD_mean a)
    simp_rw [hper, probExpect_const]
  have hμ_eq : μ = probExpect P_mix A_rv := by
    dsimp [μ]
    have h1 : (fun p => hashedYOut L p.2 i) = fun p => A_rv p + B_rv p := funext hdecomp
    rw [h1, probExpect_add, hB_zero, add_zero]
  -- Hoeffding MGF bound on `2 * s * (A_rv - E[A_rv])` (`A_rv ∈ [-2u, 2u] ⊆ [-1, 1]`)
  have hA_bound : ∀ p : α × (Fin L → SlotOutcome M k), -(2 * u) ≤ A_rv p ∧ A_rv p ≤ 2 * u := by
    rintro ⟨a, traj⟩
    rw [← abs_le]
    dsimp [A_rv]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqL_pos)]
    calc (Real.sqrt (L : ℝ))⁻¹ * |∑ t : Fin L, μ_slot a t (pathPrefix t.val t.isLt.le traj)|
        ≤ (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, |μ_slot a t (pathPrefix t.val t.isLt.le traj)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hsqL_pos.le)
      _ ≤ (Real.sqrt (L : ℝ))⁻¹ * ∑ _t : Fin L, lam :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hμ_bound a t _) (inv_nonneg.mpr hsqL_pos.le)
      _ = 2 * u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlam]
          have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
          field_simp [hsqL_pos.ne']
          exact (Real.sq_sqrt hL_pos.le).symm
  have hA_mgf : probExpect P_mix (fun p => Real.exp ((2 * s) * (A_rv p - μ))) ≤ Real.exp (2 * s ^ 2) := by
    rw [hμ_eq]
    have h1 := hoeffding_mgf_bound P_mix A_rv hA_bound (2 * s)
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hu2 : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
    nlinarith [sq_nonneg s]
  -- Azuma MGF bound on `2 * s * B_rv` (conditioned on each component `a : α`, then averaged)
  have hB_mgf : probExpect P_mix (fun p => Real.exp ((2 * s) * B_rv p)) ≤ Real.exp (2 * s ^ 2) := by
    dsimp [P_mix]
    rw [probExpect_bind]
    have hper : ∀ a : α,
        probExpect (multiSlotLaw (F a) (R a) lam hk L (ω a)) (fun traj => Real.exp ((2 * s) * B_rv (a, traj))) ≤
          Real.exp (2 * s ^ 2) := by
      intro a
      let a_lo : (t : Fin L) → (Fin t.val → SlotOutcome M k) → ℝ :=
        fun t h => (Real.sqrt (L : ℝ))⁻¹ * (-1 - μ_slot a t h)
      let c_w : Fin L → ℝ := fun _ => 2 * (Real.sqrt (L : ℝ))⁻¹
      have hc_nn : ∀ t : Fin L, 0 ≤ c_w t := fun _ => by positivity
      have hD_bnd : ∀ (t : Fin L) (h : Fin t.val → SlotOutcome M k) (y : SlotOutcome M k),
          a_lo t h ≤ D_slot a t (Fin.snoc h y) ∧ D_slot a t (Fin.snoc h y) ≤ a_lo t h + c_w t := by
        intro t h y
        have hy := slotSignOut_bounds y i
        have hD_eq : D_slot a t (Fin.snoc h y) = (Real.sqrt (L : ℝ))⁻¹ * (slotSignOut y i - μ_slot a t h) := by
          simp [D_slot, Fin.snoc_last, Fin.init_snoc]
        rw [hD_eq]
        have hinv_nn : 0 ≤ (Real.sqrt (L : ℝ))⁻¹ := inv_nonneg.mpr hsqL_pos.le
        constructor
        · dsimp [a_lo]; exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) hinv_nn
        · have hrhs : a_lo t h + c_w t = (Real.sqrt (L : ℝ))⁻¹ * (1 - μ_slot a t h) := by
            dsimp [a_lo, c_w]; ring
          rw [hrhs]; exact mul_le_mul_of_nonneg_left (by linarith [hy.2]) hinv_nn
      have haz := azuma_mgf_bound L (multiSlotKernel (F a) (R a) lam hk (ω a))
        (D_slot a) a_lo c_w hc_nn (hD_mean a) hD_bnd (2 * s)
      have hsum_c : ∑ t : Fin L, (c_w t) ^ 2 = 4 := by
        simp only [c_w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, inv_pow, Real.sq_sqrt hL_pos.le]
        field_simp [hL_pos.ne']
        norm_num
      rw [hsum_c] at haz
      refine haz.trans (Real.exp_le_exp.mpr ?_)
      linarith
    calc probExpect p_mix (fun a => probExpect (multiSlotLaw (F a) (R a) lam hk L (ω a))
            (fun traj => Real.exp ((2 * s) * B_rv (a, traj))))
        ≤ probExpect p_mix (fun _ => Real.exp (2 * s ^ 2)) := probExpect_mono p_mix hper
      _ = Real.exp (2 * s ^ 2) := probExpect_const p_mix _
  -- Combine via Cauchy-Schwarz on exponential moments!
  have hsplit_exp : (fun p => Real.exp (s * (hashedYOut L p.2 i - μ))) =
      fun p => Real.exp (s * (A_rv p - μ)) * Real.exp (s * B_rv p) := by
    funext p; rw [hdecomp p, ← Real.exp_add]; congr 1; ring
  rw [hsplit_exp]
  have hcs := probExpect_cauchy_schwarz P_mix
    (f := fun p => Real.exp (s * (A_rv p - μ))) (g := fun p => Real.exp (s * B_rv p))
  have hsq1 : (fun p => Real.exp (s * (A_rv p - μ)) ^ 2) = fun p => Real.exp ((2 * s) * (A_rv p - μ)) := by
    funext p; rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : (fun p => Real.exp (s * B_rv p) ^ 2) = fun p => Real.exp ((2 * s) * B_rv p) := by
    funext p; rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hsq1, hsq2] at hcs
  calc probExpect P_mix (fun p => Real.exp (s * (A_rv p - μ)) * Real.exp (s * B_rv p))
      ≤ Real.sqrt (probExpect P_mix (fun p => Real.exp ((2 * s) * (A_rv p - μ)))) *
          Real.sqrt (probExpect P_mix (fun p => Real.exp ((2 * s) * B_rv p))) := hcs
    _ ≤ Real.sqrt (Real.exp (2 * s ^ 2)) * Real.sqrt (Real.exp (2 * s ^ 2)) :=
        mul_le_mul (Real.sqrt_le_sqrt hA_mgf) (Real.sqrt_le_sqrt hB_mgf)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.exp (2 * s ^ 2) := Real.mul_self_sqrt (Real.exp_pos _).le
    _ = Real.exp (4 * s ^ 2 / 2) := by congr 1; ring

open scoped Matrix.Norms.L2Operator in
/-- Sub-Gaussian variance proxy `4` for `Y^{out}_i` on a single input state `ω`. -/
theorem hashedYOut_subgaussian {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (ω : MState d)
    {u lam : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hu_pos : 0 < u) (hu_le : u ≤ 1 / 2)
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (i : Fin M) (hR_norm : ‖(R i).mat‖ ≤ 1 / 2) (s : ℝ) :
    let P := multiSlotLaw F R lam hk L ω
    let μ := probExpect P (fun traj => hashedYOut L traj i)
    probExpect P (fun traj => Real.exp (s * (hashedYOut L traj i - μ))) ≤
      Real.exp (4 * s ^ 2 / 2) := by
  have hmix := hashedYOut_subgaussian_mixture (α := Unit) (ProbDistribution.constant ())
    (fun _ => F) (fun _ => R) (fun _ => ω) hk hL hu_pos hu_le hlam i (fun _ => hR_norm) s
  have hbind_eq : ∀ f : (Fin L → SlotOutcome M k) → ℝ,
      probExpect (probBind (ProbDistribution.constant ()) (fun _ => multiSlotLaw F R lam hk L ω))
        (fun p => f p.2) = probExpect (multiSlotLaw F R lam hk L ω) f := by
    intro f
    rw [probExpect_bind]
    simp [probExpect, ProbDistribution.constant]
  dsimp only at hmix
  have h1 := hbind_eq (fun traj => hashedYOut L traj i)
  have h2 := hbind_eq (fun traj => Real.exp (s * (hashedYOut L traj i -
    probExpect (multiSlotLaw F R lam hk L ω) (fun traj' => hashedYOut L traj' i))))
  rw [h1, h2] at hmix
  exact hmix

open scoped Matrix.Norms.L2Operator in
/-- **Theorem F.5 (`hashed_slot_prediction_and_subgaussian`, `eq:slot-prediction`):**
    Under `λ = 2 u / √L`, `0 < u ≤ 1 / 2`, `‖R_i‖ ≤ 1 / 2`, `∑_i R_i^2 ≤ (W / 4) I`:
    1. `E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 λ^2 q_{ti}` for all `(t, i)` (`eq:slot-prediction`),
    2. `E[E(Y^{out}_i | Y^{out}_{-i})^2] ≤ 16 u^2 q_i` for all `i`,
    3. `∑_{t, i} E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 u^2 W` (`eq:noise-condition` with `d' = 0`),
    4. `∑_t E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 u^2` for all `i`,
    5. `Y^{out}_i` has sub-Gaussian variance proxy `4` (also for mixtures via `hashedYOut_subgaussian_mixture`). -/
theorem hashed_slot_prediction_and_subgaussian {M k L : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    {u W lam : ℝ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hu_pos : 0 < u) (hu_le : u ≤ 1 / 2)
    (hlam : lam = 2 * u / Real.sqrt (L : ℝ))
    (hR_norm : ∀ i : Fin M, ‖(R i).mat‖ ≤ 1 / 2)
    (hsum_le : ∑ i : Fin M, (R i) ^ 2 ≤ (W / 4) • (1 : HermitianMat d ℂ))
    (ω : MState d) :
    let P := multiSlotLaw F R lam hk L ω
    let σ := multiSlotReplay F R lam L hL ω
    (∀ (t : Fin L) (i : Fin M),
      condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
        4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2)) ∧
    (∀ i : Fin M,
      condExpectSq P (fun traj => hashedYOut L traj i) (otherYOut i) ≤
        16 * u ^ 2 * σ.exp_val (R i ^ 2)) ∧
    (∑ t : Fin L, ∑ i : Fin M,
      condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
        4 * u ^ 2 * W) ∧
    (∀ i : Fin M,
      ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
        4 * u ^ 2) ∧
    (∀ (i : Fin M) (s : ℝ),
      probExpect P (fun traj => Real.exp (s * (hashedYOut L traj i - probExpect P (fun traj' => hashedYOut L traj' i)))) ≤
        Real.exp (4 * s ^ 2 / 2)) := by
  intro P σ
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlam_nn : 0 ≤ lam := by rw [hlam]; positivity
  have hlam2 : lam ^ 2 = 4 * u ^ 2 / (L : ℝ) := by
    rw [hlam, div_pow, Real.sq_sqrt hL_pos.le]; ring
  have hpred : ∀ (t : Fin L) (i : Fin M),
      condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) ≤
        4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) :=
    fun t i => slot_prediction_bound F R hlam_nn hk ω t i
  refine ⟨hpred, ?_, ?_, ?_, fun i s => hashedYOut_subgaussian F R ω hk hL hu_pos hu_le hlam i (hR_norm i) s⟩
  · -- Clause 2: `E[E(Y^{out}_i | Y^{out}_{-i})^2] ≤ 16 u^2 q_i`
    intro i
    have hfactor : ∀ t : Fin L,
        condExpectSq P (fun traj => slotSignOut (traj t) i) (otherYOut i) ≤
          condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) := by
      intro t
      let h_proj : ({p : Fin L × Fin M // p ≠ (t, i)} → Qubit) → ({j : Fin M // j ≠ i} → Fin (L + 1)) :=
        fun bits j =>
          ⟨(Finset.univ.filter fun s : Fin L =>
              bits ⟨(s, j.1), fun heq => j.2 (congrArg Prod.snd heq)⟩ = 0).card,
            Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin L))⟩
      have hcomp : otherYOut (k := k) i = h_proj ∘ otherSlotSigns (k := k) t i := by
        funext traj j; rfl
      rw [hcomp]
      exact condExpectSq_comp_le P _ (otherSlotSigns (k := k) t i) h_proj
    have hYout_eq : (fun traj : Fin L → SlotOutcome M k => hashedYOut L traj i) =
        fun traj => (Real.sqrt (L : ℝ))⁻¹ * ∑ t : Fin L, slotSignOut (traj t) i := rfl
    rw [hYout_eq, condExpectSq_smul]
    calc ((Real.sqrt (L : ℝ))⁻¹) ^ 2 *
            condExpectSq P (fun traj => ∑ t : Fin L, slotSignOut (traj t) i) (otherYOut i)
        ≤ ((Real.sqrt (L : ℝ))⁻¹) ^ 2 *
            (((Finset.univ : Finset (Fin L)).card : ℝ) *
              ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i) (otherYOut i)) :=
          mul_le_mul_of_nonneg_left (condExpectSq_sum_le Finset.univ P _ (otherYOut i)) (sq_nonneg _)
      _ = ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i) (otherYOut i) := by
          rw [Finset.card_univ, Fintype.card_fin, inv_pow, Real.sq_sqrt hL_pos.le,
            ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
      _ ≤ ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i) :=
          Finset.sum_le_sum fun t _ => hfactor t
      _ ≤ ∑ t : Fin L, 4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) :=
          Finset.sum_le_sum fun t _ => hpred t i
      _ = 16 * u ^ 2 * σ.exp_val (R i ^ 2) := by
          rw [← Finset.mul_sum, multiSlotReplay_exp_val F R lam L hL ω (R i ^ 2), hlam2]
          field_simp [hL_pos.ne']
          ring
  · -- Clause 3: `∑_{t, i} E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 u^2 W`
    calc ∑ t : Fin L, ∑ i : Fin M,
            condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i)
        ≤ ∑ t : Fin L, ∑ i : Fin M, 4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) :=
          Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ => hpred t i
      _ = 4 * lam ^ 2 * ∑ t : Fin L, ∑ i : Fin M, (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 4 * lam ^ 2 * ∑ _t : Fin L, (W / 4) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t _ => exp_val_sum_sq_le R hsum_le (slotReplayState F R lam ω t.val))
            (by positivity)
      _ = 4 * u ^ 2 * W := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlam2]
          field_simp [hL_pos.ne']
  · -- Clause 4: `∑_t E[E(Y_{ti} | Y_{-(t, i)})^2] ≤ 4 u^2`
    intro i
    calc ∑ t : Fin L, condExpectSq P (fun traj => slotSignOut (traj t) i) (otherSlotSigns t i)
        ≤ ∑ t : Fin L, 4 * lam ^ 2 * (slotReplayState F R lam ω t.val).exp_val (R i ^ 2) :=
          Finset.sum_le_sum fun t _ => hpred t i
      _ ≤ ∑ _t : Fin L, (4 * lam ^ 2 * (1 / 4)) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (exp_val_R_sq_bounds (R i) (hR_norm i) _).2 (by positivity)
      _ = 4 * u ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlam2]
          field_simp [hL_pos.ne']

/-! ## Section 6: Dimension & Holevo Information Bound (`sec:sharp-progress`) -/

/-- Classical-quantum bipartite state `∑ x, p(x) |x⟩⟨x| ⊗ ρ_x` on `X × d` as a genuine `MState (X × d)`. -/
def cqState {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) : MState (X × d) where
  M := mkHerm (blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).M.mat)) (by
      rw [blockDiagGen_conjTranspose]
      congr 1; funext x
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (ρ x).M.H.eq])
  nonneg := by
    rw [HermitianMat.zero_le_iff, mkHerm_mat, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · show (blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).M.mat))ᴴ = _
      rw [blockDiagGen_conjTranspose]
      congr 1; funext x
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (ρ x).M.H.eq]
    · intro v
      have hquad : star v ⬝ᵥ (blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).M.mat) *ᵥ v) =
          ∑ x : X, ((p x : ℝ) : ℂ) *
            (star (fun i => v (x, i)) ⬝ᵥ ((ρ x).M.mat *ᵥ fun i => v (x, i))) := by
        simp only [dotProduct, Matrix.mulVec, blockDiagGen, Matrix.of_apply, Pi.star_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · intro y _ hy; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hy]
        · simp
      rw [hquad]
      refine Finset.sum_nonneg fun x _ => ?_
      have hpx : (0 : ℂ) ≤ ((p x : ℝ) : ℂ) := by exact_mod_cast prob_nonneg p x
      have hρx : 0 ≤ star (fun i => v (x, i)) ⬝ᵥ ((ρ x).M.mat *ᵥ fun i => v (x, i)) :=
        (HermitianMat.zero_le_iff.mp (ρ x).nonneg).dotProduct_mulVec_nonneg (fun i => v (x, i))
      exact mul_nonneg hpx hρx
  tr := by
    change RCLike.re (blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).m)).trace = 1
    have htr : (blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).m)).trace =
        ((∑ x : X, (p x : ℝ) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, blockDiagGen, Matrix.of_apply, ↓reduceIte,
        Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]
      have hρ : (∑ i : d, (ρ x).m i i) = 1 := by
        have heq : ((ρ x).M.trace : ℂ) = (ρ x).m.trace := by simp
        change (ρ x).m.trace = 1
        rw [← heq, (ρ x).tr]; simp
      rw [hρ, mul_one]
    rw [htr, p.normalized]
    simp

/-- Holevo information `χ(p, ρ) = S(∑ x p(x) ρ_x) - ∑ x p(x) S(ρ_x)` in nats using
    `QuantumInfo.Entropy.VonNeumann`'s `Sᵥₙ`. -/
def holevoInfo {X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) : ℝ :=
  Sᵥₙ (mixMState p ρ) - ∑ x : X, (p x : ℝ) * Sᵥₙ (ρ x)

private lemma negMulLog_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  by_cases ha0 : a = 0
  · subst ha0; simp [Real.negMulLog]
  · by_cases hb0 : b = 0
    · subst hb0; simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_mul ha0 hb0]
      ring

lemma cqState_traceLeft {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) :
    (cqState p ρ).traceLeft = mixMState p ρ := by
  apply MState.ext_m
  ext i j
  change ∑ x : X, blockDiagGen (fun x => ((p x : ℝ) : ℂ) • (ρ x).m) (x, i) (x, j) =
    (∑ x : X, ((p x : ℝ) : ℂ) • (ρ x).m) i j
  simp [blockDiagGen, Matrix.sum_apply]

lemma cqState_traceRight_Sᵥₙ {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) :
    Sᵥₙ (cqState p ρ).traceRight = ∑ x : X, Real.negMulLog (p x : ℝ) := by
  have hdiag : (cqState p ρ).traceRight.M = HermitianMat.diagonal ℂ (fun x : X => (p x : ℝ)) := by
    apply Subtype.ext
    ext x y
    change ∑ i : d, blockDiagGen (fun z => ((p z : ℝ) : ℂ) • (ρ z).m) (x, i) (y, i) =
      Matrix.diagonal (fun z : X => ((p z : ℝ) : ℂ)) x y
    by_cases hxy : x = y
    · subst hxy
      simp only [blockDiagGen, Matrix.of_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, Matrix.diagonal_apply_eq]
      have hρ : (∑ i : d, (ρ x).m i i) = 1 := by
        have heq : ((ρ x).M.trace : ℂ) = (ρ x).m.trace := by simp
        change (ρ x).m.trace = 1
        rw [← heq, (ρ x).tr]; simp
      rw [hρ, mul_one]
    · simp [blockDiagGen, hxy]
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal]
  change RCLike.re (Matrix.diagonal (fun x : X => (Real.negMulLog (p x : ℝ) : ℂ))).trace = _
  simp [Matrix.trace, Matrix.diag_apply]

lemma cqState_Sᵥₙ {X d : Type} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) :
    Sᵥₙ (cqState p ρ) =
      (∑ x : X, Real.negMulLog (p x : ℝ)) + ∑ x : X, (p x : ℝ) * Sᵥₙ (ρ x) := by
  let Umat : Matrix (X × d) (X × d) ℂ :=
    blockDiagGen (fun x : X => ((ρ x).M.H.eigenvectorUnitary : Matrix d d ℂ))
  have hU_mem : Umat ∈ Matrix.unitaryGroup (X × d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change Umatᴴ * Umat = 1
    simp only [Umat, blockDiagGen_conjTranspose, blockDiagGen_mul]
    have h1 : (fun x : X => (((ρ x).M.H.eigenvectorUnitary : Matrix d d ℂ))ᴴ *
        ((ρ x).M.H.eigenvectorUnitary : Matrix d d ℂ)) = fun _ => 1 := by
      funext x
      exact (Matrix.mem_unitaryGroup_iff').mp (ρ x).M.H.eigenvectorUnitary.2
    rw [h1, blockDiagGen_one]
  let U : Matrix.unitaryGroup (X × d) ℂ := ⟨Umat, hU_mem⟩
  let lam : X × d → ℝ := fun q => (p q.1 : ℝ) * (ρ q.1).M.H.eigenvalues q.2
  have hconj : (cqState p ρ).M = (HermitianMat.diagonal ℂ lam).conj U.val := by
    apply Subtype.ext
    change blockDiagGen (fun x : X => ((p x : ℝ) : ℂ) • (ρ x).m) =
      Umat * Matrix.diagonal (fun q : X × d => (lam q : ℂ)) * Umatᴴ
    have hdiag_blk : Matrix.diagonal (fun q : X × d => (lam q : ℂ)) =
        blockDiagGen (fun x : X =>
          Matrix.diagonal (fun j : d => (((p x : ℝ) * (ρ x).M.H.eigenvalues j : ℝ) : ℂ))) := by
      ext ⟨x₁, i⟩ ⟨x₂, j⟩
      by_cases hx : x₁ = x₂
      · subst hx; by_cases hij : i = j <;> simp [blockDiagGen, lam, hij]
      · simp [blockDiagGen, hx]
    rw [hdiag_blk, show Umat = blockDiagGen (fun x => ((ρ x).M.H.eigenvectorUnitary : Matrix d d ℂ)) from rfl,
      blockDiagGen_conjTranspose, blockDiagGen_mul, blockDiagGen_mul]
    congr 1; funext x
    have hspec := (ρ x).M.H.spectral_theorem
    set Ux := ((ρ x).M.H.eigenvectorUnitary : Matrix d d ℂ)
    have hρx : (ρ x).m = Ux * Matrix.diagonal (fun j : d => ((ρ x).M.H.eigenvalues j : ℂ)) * Uxᴴ := by
      have h1 : (ρ x).M.mat = Ux * Matrix.diagonal (fun j : d => ((ρ x).M.H.eigenvalues j : ℂ)) * star Ux := by
        simpa [Ux, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
      exact h1
    rw [hρx, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.ofReal_mul]
    · simp [hij]
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hconj, HermitianMat.cfc_conj_unitary,
    HermitianMat.cfc_diagonal]
  have htr_conj : ((HermitianMat.diagonal ℂ (Real.negMulLog ∘ lam)).conj U.val).trace =
      (HermitianMat.diagonal ℂ (Real.negMulLog ∘ lam)).trace := by
    change RCLike.re (U.val * Matrix.diagonal (fun q : X × d => (Real.negMulLog (lam q) : ℂ)) * U.valᴴ).trace =
      RCLike.re (Matrix.diagonal (fun q : X × d => (Real.negMulLog (lam q) : ℂ))).trace
    congr 1
    have hUU : U.valᴴ * U.val = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr_conj]
  have htr_diag : (HermitianMat.diagonal ℂ (Real.negMulLog ∘ lam)).trace =
      ∑ x : X, ∑ j : d, Real.negMulLog ((p x : ℝ) * (ρ x).M.H.eigenvalues j) := by
    change RCLike.re (Matrix.diagonal (fun q : X × d => (Real.negMulLog (lam q) : ℂ))).trace = _
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, lam]
  rw [htr_diag]
  have hper_x : ∀ x : X,
      ∑ j : d, Real.negMulLog ((p x : ℝ) * (ρ x).M.H.eigenvalues j) =
        Real.negMulLog (p x : ℝ) + (p x : ℝ) * Sᵥₙ (ρ x) := by
    intro x
    have hsplit : ∀ j : d,
        Real.negMulLog ((p x : ℝ) * (ρ x).M.H.eigenvalues j) =
          (p x : ℝ) * Real.negMulLog ((ρ x).M.H.eigenvalues j) +
            (ρ x).M.H.eigenvalues j * Real.negMulLog (p x : ℝ) := fun j =>
      negMulLog_mul (prob_nonneg p x)
        ((HermitianMat.zero_le_iff.mp (ρ x).nonneg).eigenvalues_nonneg j)
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsum_eig : ∑ j : d, (ρ x).M.H.eigenvalues j = 1 := by
      have h1 := HermitianMat.sum_eigenvalues_eq_trace (ρ x).M
      rw [h1, (ρ x).tr]
    have hsum_S : ∑ j : d, Real.negMulLog ((ρ x).M.H.eigenvalues j) = Sᵥₙ (ρ x) := by
      rw [Sᵥₙ_eq_trace_cfc_negMulLog]
      have hspec := (ρ x).M.H.spectral_theorem
      set Ux : Matrix.unitaryGroup d ℂ := (ρ x).M.H.eigenvectorUnitary
      have hρx : (ρ x).M = (HermitianMat.diagonal ℂ (ρ x).M.H.eigenvalues).conj Ux.val := by
        apply Subtype.ext
        have h1 : (ρ x).M.mat = Ux.val * Matrix.diagonal (fun j : d => ((ρ x).M.H.eigenvalues j : ℂ)) * star Ux.val := by
          simpa [Ux, Unitary.conjStarAlgAut_apply, Function.comp_def] using hspec
        exact h1
      conv_rhs => rw [hρx, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
      have htr_u : ((HermitianMat.diagonal ℂ (Real.negMulLog ∘ (ρ x).M.H.eigenvalues)).conj Ux.val).trace =
          (HermitianMat.diagonal ℂ (Real.negMulLog ∘ (ρ x).M.H.eigenvalues)).trace := by
        change RCLike.re (Ux.val * Matrix.diagonal _ * Ux.valᴴ).trace =
          RCLike.re (Matrix.diagonal _).trace
        congr 1
        have hUU : Ux.valᴴ * Ux.val = 1 := (Matrix.mem_unitaryGroup_iff').mp Ux.2
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      rw [htr_u]
      change _ = RCLike.re (Matrix.diagonal (fun j : d => (Real.negMulLog ((ρ x).M.H.eigenvalues j) : ℂ))).trace
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hsum_eig, one_mul, hsum_S, add_comm]
  simp_rw [hper_x, Finset.sum_add_distrib]

/-- Quantum mutual information of `cqState p ρ` equals the Holevo information `holevoInfo p ρ`. -/
theorem qMutualInfo_cqState_eq_holevoInfo {X d : Type} [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d]
    (p : ProbDistribution X) (ρ : X → MState d) :
    qMutualInfo (cqState p ρ) = holevoInfo p ρ := by
  unfold qMutualInfo holevoInfo
  rw [cqState_traceLeft, cqState_traceRight_Sᵥₙ, cqState_Sᵥₙ]
  ring

/-- Specification that `L` is the least power of four `≥ 1` satisfying `eq:readout-switch`
    (`W * u^2 / L ≤ 32 * ζ * k`). -/
def IsLeastPowFourSlotCount (W u ζ : ℝ) (k L : ℕ) : Prop :=
  ∃ m : ℕ, L = 4 ^ m ∧
    W * u ^ 2 / (L : ℝ) ≤ 32 * ζ * (k : ℝ) ∧
    ∀ m' : ℕ, m' < m → 32 * ζ * (k : ℝ) < W * u ^ 2 / ((4 ^ m' : ℕ) : ℝ)

/-- **Theorem F.6 (`hashed_dimension_holevo_bound`, `sec:sharp-progress` & `eq:pauli-rank-moment`):**
    When `L > 1` is the least power of four satisfying `W u^2 / L ≤ 32 ζ k` (`eq:readout-switch`)
    and the observer's data register `d_data` fits in at most `8k` qubits (`Fintype.card d_data ≤ 2^(8k)`),
    the Holevo information `I(χ : B) = qMutualInfo (cqState p ρ)` satisfies:
    1. `qMutualInfo (cqState p ρ) = holevoInfo p ρ`,
    2. `holevoInfo p ρ ≤ 8 * k * ln 2`,
    3. `8 * k * ln 2 < (ln 2 / (4 * ζ)) * W * u^2`. -/
theorem hashed_dimension_holevo_bound {X d_data : Type} [Fintype X] [DecidableEq X]
    [Fintype d_data] [DecidableEq d_data] [Nonempty d_data]
    {W u ζ : ℝ} {k L : ℕ}
    (hζ : 0 < ζ)
    (hL_least : IsLeastPowFourSlotCount W u ζ k L)
    (hL_gt : 1 < L)
    (hdim : Fintype.card d_data ≤ 2 ^ (8 * k))
    (p : ProbDistribution X) (ρ : X → MState d_data) :
    qMutualInfo (cqState p ρ) = holevoInfo p ρ ∧
    holevoInfo p ρ ≤ 8 * (k : ℝ) * Real.log 2 ∧
    8 * (k : ℝ) * Real.log 2 < (Real.log 2 / (4 * ζ)) * W * u ^ 2 := by
  refine ⟨qMutualInfo_cqState_eq_holevoInfo p ρ, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ x : X, (p x : ℝ) * Sᵥₙ (ρ x) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (prob_nonneg p x) (Sᵥₙ_nonneg (ρ x))
    have hS_le : Sᵥₙ (mixMState p ρ) ≤ Real.log (Fintype.card d_data : ℝ) := by
      simpa [Finset.card_univ] using Sᵥₙ_le_log_d (mixMState p ρ)
    have hcard_pos : (0 : ℝ) < (Fintype.card d_data : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := d_data)
    have hcard_le : (Fintype.card d_data : ℝ) ≤ (2 : ℝ) ^ (8 * k) := by
      exact_mod_cast hdim
    have hlog_le : Real.log (Fintype.card d_data : ℝ) ≤ 8 * (k : ℝ) * Real.log 2 := by
      calc Real.log (Fintype.card d_data : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (8 * k)) := Real.log_le_log hcard_pos hcard_le
        _ = ((8 * k : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (8 * k)
        _ = 8 * (k : ℝ) * Real.log 2 := by push_cast; ring
    unfold holevoInfo
    linarith
  · obtain ⟨m, hmL, _, hmin⟩ := hL_least
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0; simp at hmL; omega
    have hfail0 := hmin 0 hm_pos
    simp only [pow_zero, Nat.cast_one, div_one] at hfail0
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hfac : 0 < Real.log 2 / (4 * ζ) := div_pos hlog2 (by positivity)
    have hmul := mul_lt_mul_of_pos_left hfail0 hfac
    have hlhs : Real.log 2 / (4 * ζ) * (32 * ζ * (k : ℝ)) = 8 * (k : ℝ) * Real.log 2 := by
      field_simp [hζ.ne']; ring
    have hrhs : Real.log 2 / (4 * ζ) * (W * u ^ 2) = Real.log 2 / (4 * ζ) * W * u ^ 2 := by ring
    linarith

/-- Drift-test second-moment bound (`sec_pauli_sharp.tex` L127–128):
    for `T_i = R_i - b_i I`, `∑_i Tr(σ T_i^2) ≤ 2 ∑_i Tr(σ R_i^2) + 2 ∑_i b_i^2`. -/
theorem drift_test_second_moment_bound {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (R : Fin M → HermitianMat d ℂ) (b : Fin M → ℝ) (σ : MState d) :
    ∑ i : Fin M, σ.exp_val ((R i - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
      2 * (∑ i : Fin M, σ.exp_val (R i ^ 2)) + 2 * ∑ i : Fin M, (b i) ^ 2 := by
  have hterm : ∀ i : Fin M,
      σ.exp_val ((R i - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
        2 * σ.exp_val (R i ^ 2) + 2 * (b i) ^ 2 := by
    intro i
    have hle : (R i - b i • (1 : HermitianMat d ℂ)) ^ 2 ≤
        (2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ) := by
      rw [HermitianMat.le_iff]
      have hdiff : (((2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)) -
          (R i - b i • (1 : HermitianMat d ℂ)) ^ 2).mat =
          ((R i + b i • (1 : HermitianMat d ℂ)).mat)ᴴ * (R i + b i • (1 : HermitianMat d ℂ)).mat := by
        rw [(R i + b i • (1 : HermitianMat d ℂ)).H]
        ext x y
        simp only [HermitianMat.mat_sub, HermitianMat.mat_add, HermitianMat.mat_smul,
          HermitianMat.mat_pow, sq, HermitianMat.mat_one, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [hdiff]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnn := MState.exp_val_nonneg σ (sub_nonneg.mpr hle)
    have hexp : σ.exp_val ((R i - b i • (1 : HermitianMat d ℂ)) ^ 2) ≤
        σ.exp_val ((2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)) := by
      change 0 ≤ ⟪σ.M, ((2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)) -
        (R i - b i • (1 : HermitianMat d ℂ)) ^ 2⟫ at hnn
      rw [inner_sub_right] at hnn
      change ⟪σ.M, (R i - b i • (1 : HermitianMat d ℂ)) ^ 2⟫ ≤
        ⟪σ.M, (2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)⟫
      linarith
    have hrhs : σ.exp_val ((2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)) =
        2 * σ.exp_val (R i ^ 2) + 2 * (b i) ^ 2 := by
      change ⟪σ.M, (2 : ℝ) • (R i ^ 2) + (2 * (b i) ^ 2) • (1 : HermitianMat d ℂ)⟫ = _
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp [MState.exp_val]
    linarith
  calc ∑ i : Fin M, σ.exp_val ((R i - b i • (1 : HermitianMat d ℂ)) ^ 2)
      ≤ ∑ i : Fin M, (2 * σ.exp_val (R i ^ 2) + 2 * (b i) ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 2 * (∑ i : Fin M, σ.exp_val (R i ^ 2)) + 2 * ∑ i : Fin M, (b i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end WUP.WeakMeasurement
