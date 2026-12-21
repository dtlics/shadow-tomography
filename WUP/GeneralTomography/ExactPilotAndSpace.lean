/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.ExactPilotAndSpace:
Complete Repair of Item 06 & R1 (Theorem H.8 / `thm:probe-space`, `app_space.tex:7–17, 71–80`):
- Section 1 (100% computable):
  * Exact finite-qubit selector register indexing (`pilotQubitVecToNat`, `pilotNatToQubitVec`, `selQubits`).
  * Actual-dimension linear-time Word-RAM pilot order-statistic controller (`ramPilotOrderStat`)
    built from `ramRadixOrderStat` (`WUP.Foundations.RAMBitModel`), proved identically equal to
    `kthOrderStat` at EVERY runtime `(k_q, X)` (`H = 4096*(1+k_q)`, `w_X = max 1 (Nat.clog 2 X)`),
    strictly fitting inside `pilotOrderStatCosted`'s existing `postBitOps` at every stage/level,
    with cumulative sum across ALL levels and ALL stages (`allLevelsPilotRAMOps`).
  * Explicit operational register-recycling trace machine (`LiveRegState`, `MemOp`, `execMemTrace`,
    `peakLiveOfTrace`, `pilotCopyMemOps`, `slotShotMemOps`, `multiStageMemOps`) proving that
    old workspaces drop to `0` BEFORE reuse while retaining data, peak live qubits over ALL
    slots and stages equal the single-shot width, and early stops preserve the peak bound.
- Section 2 (Finite-qubit selector for arbitrary `M`, padded LCU, approximate filtered effect on
  both sides, and approximate pilot first-failure law):
  * Explicit Householder finite-qubit state-preparation unitary `finiteQubitStatePrep` on
    `QubitVec r` for ANY real unit vector (exact padded uniform OR finite-precision perturbed).
  * Padded finite-qubit LCU block encoding `finiteQubitLCU_C` for arbitrary `M ≥ 1` (including
    non-power-of-two `M = 3`) with exact error bound `≤ 2 * ε_sel + ε_E`.
  * Approximate filtered effects `finiteQubitFilteredQ`, `finiteQubitFilteredQEQ` using the SAME
    `U_C_approx` on BOTH sides of `U_E i` (`‖zeroBlock U_QEQ - Q E_i Q‖ ≤ 2 * t * δ_C + ε_E`).
  * Exact pilot first-failure law `seqZeroCheckPOVM_firstFailure_law`, cumulative failure law
    `seqZeroCheckPOVM_cumFailure_law`, and TV perturbation bounds `seqZeroCheckPOVM_tvDist_le`
    (`≤ X * (X - 1) * δ_C`) and `pilotOrderStat_approx_tvDist_le` (`≤ H * X * (X - 1) * δ_C`).
- Section 3 (Sequential measure-discard-reset while retaining data + joint record law with
  workspace leakage):
  * Explicit measure-`P`-and-discard-`W` Kraus map `slotDiscardResetMap` summing over ALL `w : W`
    (honestly tracing out workspace leakage `w ≠ 0`) and sequential state `seqDiscardResetState`.
  * Exact identity `seqDiscardResetState_eq_deferred_partialTrace` and joint record law equality
    `seqDiscardReset_recordProb_eq_deferred` / `seqResetMultiSlotDist_eq_compMultiSlotPOVM`.
  * Complete end-to-end TV bound `seqResetMultiSlotDist_approx_tvDist_le` carrying selector error,
    padding error, both-sides filtered-effect error, workspace leakage `ξ_slot`, and extra-coin
    rounding `2 * M * L * 2^(-p_coin)`.
- Section 4 (Concrete Regressions):
  * `regression_R1_exact_pilot_schedule` (`n=S=1, a=0, M=q=2, ε=1/2, δ=1/4, J=3, X=2^15, ξ=1/3600`).
  * `regression_item06_M3_two_slots_nonzero_err` (`M=3`, `r=2` qubits, perturbed `(4/7,4/7,4/7,1/7)`
    selector with nonzero padding leakage `1/49`, `t=2` nontrivial filtering, `L=2` recycled slots,
    workspace drop before reuse, and early-stop preservation).
-/

import WUP.Foundations.RAMBitModel
import WUP.Foundations.VerifiedClassicalControllers
import WUP.GeneralTomography.CompiledMain

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

/-! ## Section 1 (100% Computable): Finite-Qubit Indexing, Word-RAM Pilot Controller & Space-Recycling Trace -/

section ComputablePilotAndTrace

/-! ### 1A. Finite-Qubit Register Indexing (`QubitVec r ↔ Fin (2 ^ r)`) -/

/-- Little-endian natural index of an `r`-qubit computational basis state `q : QubitVec r`. -/
def pilotQubitVecToNat {r : ℕ} (q : QubitVec r) : ℕ :=
  ∑ i : Fin r, (q i).val * 2 ^ i.val

/-- Little-endian `r`-qubit basis state encoding a natural number `n`. -/
def pilotNatToQubitVec (r n : ℕ) : QubitVec r :=
  fun i => ⟨(n / 2 ^ i.val) % 2, Nat.mod_lt _ (by norm_num)⟩

lemma qubitVecToNat_zero (r : ℕ) : pilotQubitVecToNat (0 : QubitVec r) = 0 := by
  unfold pilotQubitVecToNat
  exact Finset.sum_eq_zero fun i _ => by simp

lemma pilotQubitVecToNat_lt : ∀ {r : ℕ} (q : QubitVec r), pilotQubitVecToNat q < 2 ^ r
  | 0, _ => by simp [pilotQubitVecToNat]
  | r + 1, q => by
      unfold pilotQubitVecToNat
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have ih : ∑ i : Fin r, (q i.castSucc).val * 2 ^ i.val < 2 ^ r :=
        pilotQubitVecToNat_lt (fun i : Fin r => q i.castSucc)
      have hlast : (q (Fin.last r)).val ≤ 1 := by have := (q (Fin.last r)).isLt; omega
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; omega
      have hmul : (q (Fin.last r)).val * 2 ^ r ≤ 2 ^ r := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hlast with h0 | h1
        · rw [h0, zero_mul]; exact Nat.zero_le _
        · rw [h1, one_mul]
      rw [hpow]
      omega

lemma pilotQubitVecToNat_natToQubitVec : ∀ (r n : ℕ), n < 2 ^ r →
    pilotQubitVecToNat (pilotNatToQubitVec r n) = n
  | 0, n, hn => by simp [pilotQubitVecToNat]; omega
  | r + 1, n, hn => by
      unfold pilotQubitVecToNat pilotNatToQubitVec
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      have hhalf : n / 2 < 2 ^ r := by
        have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
        omega
      have ih := pilotQubitVecToNat_natToQubitVec r (n / 2) hhalf
      unfold pilotQubitVecToNat pilotNatToQubitVec at ih
      have hshift : ∑ i : Fin r, (n / 2 ^ (i.val + 1)) % 2 * 2 ^ (i.val + 1) =
          2 * ∑ i : Fin r, ((n / 2) / 2 ^ i.val) % 2 * 2 ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ i.val)]
        ring
      rw [hshift, ih]
      have hdm := Nat.div_add_mod n 2
      omega

lemma pilotNatToQubitVec_qubitVecToNat : ∀ {r : ℕ} (q : QubitVec r),
    pilotNatToQubitVec r (pilotQubitVecToNat q) = q
  | 0, q => funext fun i => i.elim0
  | r + 1, q => by
      have hsplit : pilotQubitVecToNat q = (q 0).val + 2 * pilotQubitVecToNat (fun i : Fin r => q i.succ) := by
        unfold pilotQubitVecToNat
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']; ring
      have hq0 : (q 0).val < 2 := (q 0).isLt
      have ih := pilotNatToQubitVec_qubitVecToNat (fun i : Fin r => q i.succ)
      funext i
      refine Fin.cases ?_ ?_ i
      · apply Fin.ext
        simp only [pilotNatToQubitVec, Fin.val_zero, pow_zero, Nat.div_one, hsplit]
        omega
      · intro j
        have hj := congrFun ih j
        apply Fin.ext
        have hval := congrArg Fin.val hj
        simp only [pilotNatToQubitVec] at hval ⊢
        simp only [Fin.val_succ]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hsplit]
        have hdiv : ((q 0).val + 2 * pilotQubitVecToNat (fun i : Fin r => q i.succ)) / 2 =
            pilotQubitVecToNat (fun i : Fin r => q i.succ) := by omega
        rw [hdiv]
        exact hval

lemma qubitVecToNat_injective {r : ℕ} : Function.Injective (pilotQubitVecToNat (r := r)) := by
  intro q₁ q₂ h
  have := congrArg (pilotNatToQubitVec r) h
  rwa [pilotNatToQubitVec_qubitVecToNat, pilotNatToQubitVec_qubitVecToNat] at this

/-- Number of selector qubits `r = max 1 (Nat.clog 2 M)` needed to index `Fin M` on `QubitVec r`
    (e.g. `selQubits 3 = 2`, giving `2^2 = 4 ≥ 3` basis states with 1 padded state). -/
def selQubits (M : ℕ) : ℕ := max 1 (Nat.clog 2 M)

lemma le_two_pow_selQubits (M : ℕ) : M ≤ 2 ^ selQubits M :=
  (Nat.le_pow_clog (by norm_num : 1 < 2) M).trans
    (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))

lemma selQubits_pos (M : ℕ) : 1 ≤ selQubits M := le_max_left 1 _

/-! ### 1B. Actual-Dimension Linear-Time Word-RAM Pilot Controller (`ramPilotOrderStat`, R1) -/

/-- **100% Computable Word-RAM Pilot Order-Statistic Controller (`ramPilotOrderStat`, closing R1)**:
    takes the ACTUAL pilot sample count `H = 4096 * (1 + k_q)` and ACTUAL grid width
    `w_X = max 1 (Nat.clog 2 X)` (NO artificial `H_cap = 8` / `W_cap = 8` caps!), reads every
    sample `samples r : Fin X` into RAM, and runs linear-time MSB-first binary radix selection
    `ramRadixOrderStat` to find the `(1 + H / 1024)`-th smallest survival time. -/
def ramPilotOrderStat (k_q X : ℕ) (hX : 1 ≤ X)
    (samples : Fin (4096 * (1 + k_q)) → Fin X) : RAMComp (Fin X) :=
  let H : ℕ := 4096 * (1 + k_q)
  let k_ord : ℕ := 1 + H / 1024
  let w_X : ℕ := max 1 (Nat.clog 2 X)
  let addrH : ℕ := Nat.clog 2 (max 2 H)
  (RAMComp.buildArray H addrH w_X fun r =>
    RAMComp.ramReadFin addrH w_X (fun j => natToWord w_X (samples j).val) r).bind fun words =>
    (ramRadixOrderStat H w_X k_ord words).bind fun ansWord =>
      RAMComp.pure (if h : wordToNat ansWord < X then ⟨wordToNat ansWord, h⟩ else ⟨X - 1, by omega⟩)

/-- Closed-form linear-in-`H` Word-RAM total-operations upper bound for `ramPilotOrderStat`. -/
def ramPilotOrderStatBound (k_q X : ℕ) : ℕ :=
  let H : ℕ := 4096 * (1 + k_q)
  let w_X : ℕ := max 1 (Nat.clog 2 X)
  let aH : ℕ := Nat.clog 2 (max 2 H)
  2 * H * max 1 (aH + w_X) +
  w_X * (H * (12 + 4 * max 1 (aH + w_X) + 4 * max 1 (aH + 1)) +
         18 * (Nat.clog 2 (H + 1) + 1) + 1)

/-- **Exact Functional Equivalence (`ramPilotOrderStat = kthOrderStat`)**:
    for EVERY `k_q`, EVERY grid size `X ≥ 1`, and EVERY sample vector `samples : Fin H → Fin X`,
    `ramPilotOrderStat` computes the LITERAL IDENTICAL `Fin X` output as `kthOrderStat`. -/
theorem ramPilotOrderStat_eq_kthOrderStat (k_q X : ℕ) (hX : 1 ≤ X)
    (samples : Fin (4096 * (1 + k_q)) → Fin X) :
    (ramPilotOrderStat k_q X hX samples).val =
      kthOrderStat hX (1 + 4096 * (1 + k_q) / 1024) samples := by
  let H : ℕ := 4096 * (1 + k_q)
  let k_ord : ℕ := 1 + H / 1024
  let w_X : ℕ := max 1 (Nat.clog 2 X)
  have hX_le : X ≤ 2 ^ w_X :=
    (Nat.le_pow_clog (by norm_num : 1 < 2) X).trans
      (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
  have hk1 : 1 ≤ k_ord := by dsimp only [k_ord]; omega
  have hkH : k_ord ≤ H := by dsimp only [k_ord, H]; omega
  let words : Fin H → BitWord w_X := fun r => natToWord w_X (samples r).val
  have hwords_val : ∀ r : Fin H, wordToNat (words r) = (samples r).val := fun r =>
    wordToNat_natToWord_of_lt (lt_of_lt_of_le (samples r).isLt hX_le)
  have hiff : ∀ t : ℕ, t ≤ X →
      (t ≤ wordToNat (ramRadixOrderStat H w_X k_ord words).val ↔
       t ≤ (kthOrderStat hX k_ord samples).val) := fun t ht => by
    rw [ramRadixOrderStat_ge_iff words hk1 hkH t,
        kthOrderStat_ge_iff hX hk1 hkH ht samples]
    have hfeq : Finset.univ.filter (fun r : Fin H => wordToNat (words r) < t) =
        Finset.univ.filter (fun r : Fin H => (samples r).val < t) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hwords_val r]
    rw [hfeq]
  have hans_lt : wordToNat (ramRadixOrderStat H w_X k_ord words).val < X := by
    by_contra hge
    have hXle : X ≤ wordToNat (ramRadixOrderStat H w_X k_ord words).val := by omega
    have hbad : X ≤ (kthOrderStat hX k_ord samples).val := (hiff X le_rfl).mp hXle
    have hlt := (kthOrderStat hX k_ord samples).isLt
    omega
  have hval_eq : wordToNat (ramRadixOrderStat H w_X k_ord words).val =
      (kthOrderStat hX k_ord samples).val := by
    apply le_antisymm
    · exact (hiff _ (le_of_lt hans_lt)).mp le_rfl
    · exact (hiff _ (le_of_lt (kthOrderStat hX k_ord samples).isLt)).mpr le_rfl
  apply Fin.ext
  have hwords_eq : (RAMComp.buildArray H (Nat.clog 2 (max 2 H)) w_X fun r =>
      RAMComp.ramReadFin (Nat.clog 2 (max 2 H)) w_X
        (fun j => natToWord w_X (samples j).val) r).val = words := by
    funext r
    simp only [RAMComp.buildArray_val, RAMComp.ramReadFin, words]
  have hraw : (ramPilotOrderStat k_q X hX samples).val =
      if h : wordToNat (ramRadixOrderStat H w_X k_ord words).val < X then
        ⟨wordToNat (ramRadixOrderStat H w_X k_ord words).val, h⟩
      else ⟨X - 1, by omega⟩ := by
    unfold ramPilotOrderStat
    simp only [RAMComp.bind_val, RAMComp.pure_val]
    rw [hwords_eq]
  rw [hraw, dite_eq_left hans_lt]
  exact hval_eq

/-- Exact Word-RAM total-operations upper bound for `ramPilotOrderStat` (linear in `H`). -/
theorem ramPilotOrderStat_totalOps_le (k_q X : ℕ) (hX : 1 ≤ X)
    (samples : Fin (4096 * (1 + k_q)) → Fin X) :
    (ramPilotOrderStat k_q X hX samples).cost.totalOps ≤ ramPilotOrderStatBound k_q X := by
  unfold ramPilotOrderStat ramPilotOrderStatBound
  simp only [RAMComp.bind_cost, RAMComp.pure_cost, RAMCost.add_totalOps, RAMCost.zero_totalOps,
    add_zero]
  let H : ℕ := 4096 * (1 + k_q)
  let w_X : ℕ := max 1 (Nat.clog 2 X)
  let aH : ℕ := Nat.clog 2 (max 2 H)
  have hbuild := RAMComp.buildArray_totalOps_le H aH w_X
    (fun r => RAMComp.ramReadFin aH w_X (fun j => natToWord w_X (samples j).val) r)
    (max 1 (aH + w_X)) (fun r => by simp [RAMComp.ramReadFin, RAMCost.oneRead_totalOps])
  have hradix := ramRadixOrderStat_totalOps_le H w_X (1 + H / 1024)
    (RAMComp.buildArray H aH w_X fun r =>
      RAMComp.ramReadFin aH w_X (fun j => natToWord w_X (samples j).val) r).val
  have h2H : H * (max 1 (aH + w_X) + max 1 (aH + w_X)) = 2 * H * max 1 (aH + w_X) := by ring
  calc _ ≤ H * (max 1 (aH + w_X) + max 1 (aH + w_X)) +
            w_X * (H * (12 + 4 * max 1 (aH + w_X) + 4 * max 1 (aH + 1)) +
              18 * (Nat.clog 2 (H + 1) + 1) + 1) := Nat.add_le_add hbuild hradix
    _ = 2 * H * max 1 (aH + w_X) +
          w_X * (H * (12 + 4 * max 1 (aH + w_X) + 4 * max 1 (aH + 1)) +
            18 * (Nat.clog 2 (H + 1) + 1) + 1) := by rw [h2H]

/-- Auxiliary early-stop first-failure scan starting at step `t` with `rem` steps remaining
    (`t + rem = X - 1`): reads 1-bit ancilla-zero flag `flags ⟨t, _⟩` via `RAMComp.ramReadFin aX 1`,
    checks via `ramBNot`, and **STOPS IMMEDIATELY** on the first `false` flag. -/
def ramFirstFailureIdxAux (X aX : ℕ) (hX : 1 ≤ X)
    (flags : Fin (X - 1) → Bool) : (rem t : ℕ) → (h : t + rem = X - 1) → RAMComp (Fin X)
  | 0, t, h => RAMComp.pure ⟨t, by omega⟩
  | rem + 1, t, h =>
      (RAMComp.ramReadFin aX 1 (fun i : Fin (X - 1) => fun _ : Fin 1 => flags i) ⟨t, by omega⟩).bind
        fun w =>
          (RAMComp.ramBNot (w ⟨0, by decide⟩)).bind fun failed =>
            if failed then
              RAMComp.pure ⟨t, by omega⟩
            else
              ramFirstFailureIdxAux X aX hX flags rem (t + 1) (by omega)

/-- **100% Computable Early-Stop Word-RAM First-Failure Scanner (`ramFirstFailureIdx`)**:
    scans up to `X - 1` binary ancilla-zero measurement flags from RAM (charging full
    `log₂(max 2 X)`-bit addressing + 1-bit read + 1-bit test per checked step), stopping
    immediately on the first nonzero (`false`) flag and returning the exact survival index `Fin X`. -/
def ramFirstFailureIdx (X : ℕ) (hX : 1 ≤ X) (flags : Fin (X - 1) → Bool) : RAMComp (Fin X) :=
  ramFirstFailureIdxAux X (Nat.clog 2 (max 2 X)) hX flags (X - 1) 0 (by omega)

/-- Worst-case Word-RAM total-operations upper bound for `ramFirstFailureIdx X`. -/
def ramFirstFailureIdxBound (X : ℕ) : ℕ :=
  (X - 1) * (Nat.clog 2 (max 2 X) + 2)

private lemma ramFirstFailureIdxAux_spec (X aX : ℕ) (hX : 1 ≤ X)
    (flags : Fin (X - 1) → Bool) :
    ∀ (rem t : ℕ) (h : t + rem = X - 1),
      t ≤ (ramFirstFailureIdxAux X aX hX flags rem t h).val.val ∧
      (∀ r : Fin (X - 1), t ≤ r.val →
        r.val < (ramFirstFailureIdxAux X aX hX flags rem t h).val.val → flags r = true) ∧
      (∀ hlt : (ramFirstFailureIdxAux X aX hX flags rem t h).val.val < X - 1,
        flags ⟨(ramFirstFailureIdxAux X aX hX flags rem t h).val.val, hlt⟩ = false) ∧
      (ramFirstFailureIdxAux X aX hX flags rem t h).cost.totalOps ≤
        rem * (max 1 (aX + 1) + 1)
  | 0, t, h => by
      simp only [ramFirstFailureIdxAux, RAMComp.pure_val, RAMComp.pure_cost, RAMCost.zero_totalOps,
        Nat.zero_mul]
      refine ⟨le_rfl, fun r h1 h2 => by omega, fun hlt => by omega, le_rfl⟩
  | rem + 1, t, h => by
      have ih := ramFirstFailureIdxAux_spec X aX hX flags rem (t + 1) (by omega)
      unfold ramFirstFailureIdxAux
      have hnot_val : ∀ b : Bool, (RAMComp.ramBNot b).val = !b := fun _ => rfl
      have hnot_ops : ∀ b : Bool, (RAMComp.ramBNot b).cost.totalOps = 1 := fun _ => rfl
      simp only [RAMComp.bind_val, RAMComp.bind_cost, RAMComp.ramReadFin, hnot_val, hnot_ops,
        RAMCost.add_totalOps, RAMCost.oneRead_totalOps]
      by_cases hft : flags ⟨t, by omega⟩ = true
      · simp only [hft, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by omega, fun r htr hrlt => ?_, ih.2.2.1, ?_⟩
        · by_cases hrt : r.val = t
          · have hr_eq : r = ⟨t, by omega⟩ := Fin.ext hrt
            rw [hr_eq]; exact hft
          · exact ih.2.1 r (by omega) hrlt
        · calc max 1 (aX + 1) + (1 + (ramFirstFailureIdxAux X aX hX flags rem (t + 1) (by omega)).cost.totalOps)
              ≤ max 1 (aX + 1) + (1 + rem * (max 1 (aX + 1) + 1)) := by omega
            _ = (rem + 1) * (max 1 (aX + 1) + 1) := by ring
      · have hff : flags ⟨t, by omega⟩ = false := Bool.eq_false_iff.mpr hft
        simp only [hff, Bool.not_false, ↓reduceIte, RAMComp.pure_val, RAMComp.pure_cost,
          RAMCost.zero_totalOps, add_zero]
        refine ⟨le_rfl, fun r h1 h2 => by omega, fun _ => trivial, ?_⟩
        have h1 : 1 ≤ rem + 1 := Nat.succ_pos rem
        calc max 1 (aX + 1) + 1 = 1 * (max 1 (aX + 1) + 1) := (Nat.one_mul _).symm
          _ ≤ (rem + 1) * (max 1 (aX + 1) + 1) := Nat.mul_le_mul_right _ h1

/-- **Exact Early-Stop Specification & Word-RAM Cost Bound for `ramFirstFailureIdx`**:
    returns the exact index of the first `false` flag (or `X - 1` if all `X - 1` checks succeed)
    in at most `(X - 1) * (Nat.clog 2 (max 2 X) + 2)` Word-RAM operations. -/
theorem ramFirstFailureIdx_spec (X : ℕ) (hX : 1 ≤ X) (flags : Fin (X - 1) → Bool) :
    (∀ r : Fin (X - 1), r.val < (ramFirstFailureIdx X hX flags).val.val → flags r = true) ∧
    (∀ hlt : (ramFirstFailureIdx X hX flags).val.val < X - 1,
      flags ⟨(ramFirstFailureIdx X hX flags).val.val, hlt⟩ = false) ∧
    (ramFirstFailureIdx X hX flags).cost.totalOps ≤ ramFirstFailureIdxBound X := by
  have h := ramFirstFailureIdxAux_spec X (Nat.clog 2 (max 2 X)) hX flags (X - 1) 0 (by omega)
  have hmax : max 1 (Nat.clog 2 (max 2 X) + 1) = Nat.clog 2 (max 2 X) + 1 := by omega
  refine ⟨fun r hr => h.2.1 r (Nat.zero_le _) hr, h.2.2.1, ?_⟩
  have hcost := h.2.2.2
  rw [hmax] at hcost
  simpa only [ramFirstFailureIdx, ramFirstFailureIdxBound, Nat.add_assoc] using hcost

/-- Helper: `(16 * a + 40) * a ≤ 2 ^ a` for every `a ≥ 12` (so `ramPilotOrderStat`'s per-sample
    Word-RAM work fits inside `X = 2 ^ a`, leaving the entire `X * (a + 2)` budget for
    `ramFirstFailureIdx`!). -/
private lemma quad_le_two_pow_of_ge_twelve : ∀ a : ℕ, 12 ≤ a → (16 * a + 40) * a ≤ 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      rw [pow_succ']
      nlinarith

/-- Helper: `16 * a + 40 ≤ 2 ^ a` for every `a ≥ 12`. -/
private lemma linear_le_two_pow_of_ge_twelve (a : ℕ) (ha : 12 ≤ a) : 16 * a + 40 ≤ 2 ^ a := by
  have hq := quad_le_two_pow_of_ge_twelve a ha
  have h1 : 16 * a + 40 ≤ (16 * a + 40) * a := Nat.le_mul_of_pos_right _ (by omega)
  exact h1.trans hq

/-- Sharper uniform bound: `ramPilotOrderStatBound k_q (peelingX M l) ≤ H * peelingX M l`
    for every valid Theorem H.8 parameter regime (`1 ≤ M, 1 ≤ k_q, 2^k_q ≤ max 2 M`). -/
theorem ramPilotOrderStatBound_le_H_mul_X (M k_q l : ℕ)
    (_hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    ramPilotOrderStatBound k_q (peelingX M l) ≤ 4096 * (1 + k_q) * peelingX M l := by
  set a : ℕ := peelingAExp M l
  have ha12 : 12 ≤ a := by dsimp only [a, peelingAExp]; omega
  have hXeq : peelingX M l = 2 ^ a := rfl
  have hclogX : Nat.clog 2 (peelingX M l) = a := by
    rw [hXeq, Nat.clog_pow 2 a (by norm_num)]
  have hwX : max 1 (Nat.clog 2 (peelingX M l)) = a := by rw [hclogX]; omega
  set H : ℕ := 4096 * (1 + k_q)
  have hH_ge : 8192 ≤ H := by dsimp only [H]; omega
  have hmaxH : max 2 H = H := by omega
  have hkq_le_clogM : k_q ≤ max 1 (Nat.clog 2 M) := by
    have hM_le : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num : 1 < 2) M
    have hpow : 2 ^ k_q ≤ 2 ^ max 1 (Nat.clog 2 M) := by
      have h2 : 2 ≤ 2 ^ max 1 (Nat.clog 2 M) :=
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ max 1 (Nat.clog 2 M) := Nat.pow_le_pow_right (by norm_num) (le_max_left 1 _)
      have hM' : M ≤ 2 ^ max 1 (Nat.clog 2 M) :=
        hM_le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _))
      exact hkq_le.trans (max_le h2 hM')
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have h1kq_le_pow : 1 + k_q ≤ 2 ^ (max 1 (Nat.clog 2 M) + 1) := by
    have h1 : k_q < 2 ^ k_q := Nat.lt_two_pow_self
    have h2 : 2 ^ k_q ≤ 2 ^ max 1 (Nat.clog 2 M) := Nat.pow_le_pow_right (by norm_num) hkq_le_clogM
    have h3 : 2 ^ (max 1 (Nat.clog 2 M) + 1) = 2 * 2 ^ max 1 (Nat.clog 2 M) := by rw [pow_succ']
    omega
  have hH_le_pow : H ≤ 2 ^ (12 + max 1 (Nat.clog 2 M) + 1) := by
    dsimp only [H]
    calc 4096 * (1 + k_q)
        ≤ 4096 * 2 ^ (max 1 (Nat.clog 2 M) + 1) := Nat.mul_le_mul_left 4096 h1kq_le_pow
      _ = 2 ^ 12 * 2 ^ (max 1 (Nat.clog 2 M) + 1) := by norm_num
      _ = 2 ^ (12 + (max 1 (Nat.clog 2 M) + 1)) := (Nat.pow_add 2 12 _).symm
      _ = 2 ^ (12 + max 1 (Nat.clog 2 M) + 1) := by ring_nf
  have haH_le : Nat.clog 2 H ≤ a + 2 := by
    have h1 : Nat.clog 2 H ≤ 12 + max 1 (Nat.clog 2 M) + 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hH_le_pow
    have h2 : 12 + max 1 (Nat.clog 2 M) + 1 ≤ a + 2 := by dsimp only [a, peelingAExp]; omega
    omega
  have haH1_le : Nat.clog 2 (H + 1) ≤ a + 3 := by
    have hH1 : H + 1 ≤ 2 ^ (a + 3) := by
      have hp1 : 2 ^ (12 + max 1 (Nat.clog 2 M) + 1) ≤ 2 ^ (a + 2) :=
        Nat.pow_le_pow_right (by norm_num) (by dsimp only [a, peelingAExp]; omega)
      have hp2 : 2 ^ (a + 3) = 2 * 2 ^ (a + 2) := by rw [pow_succ']
      omega
    exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hH1
  unfold ramPilotOrderStatBound
  dsimp only
  rw [hwX, hmaxH]
  set aH : ℕ := Nat.clog 2 H
  have hmax1 : max 1 (aH + a) = aH + a := by omega
  have hmax2 : max 1 (aH + 1) = aH + 1 := by omega
  rw [hmax1, hmax2]
  have hperSample : 12 + 4 * (aH + a) + 4 * (aH + 1) ≤ 12 * a + 32 := by omega
  have htail : 18 * (Nat.clog 2 (H + 1) + 1) + 1 ≤ H * (2 * a + 4) := by
    have h1 : 18 * (Nat.clog 2 (H + 1) + 1) + 1 ≤ 18 * a + 73 := by omega
    have h2 : 18 * a + 73 ≤ 8192 * (2 * a + 4) := by omega
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ hH_ge))
  have hbuild_le : 2 * H * (aH + a) ≤ H * (a * (2 * a + 4)) := by
    have h1 : 2 * (aH + a) ≤ 4 * a + 4 := by omega
    have h2 : 4 * a + 4 ≤ a * (2 * a + 4) := by
      have : 4 * a + 4 ≤ 12 * (2 * a + 4) := by omega
      exact this.trans (Nat.mul_le_mul_right _ ha12)
    calc 2 * H * (aH + a) = H * (2 * (aH + a)) := by ring
      _ ≤ H * (a * (2 * a + 4)) := Nat.mul_le_mul_left H (h1.trans h2)
  have hquad := quad_le_two_pow_of_ge_twelve a ha12
  calc 2 * H * (aH + a) + a * (H * (12 + 4 * (aH + a) + 4 * (aH + 1)) +
          (18 * (Nat.clog 2 (H + 1) + 1) + 1))
      ≤ H * (a * (2 * a + 4)) + a * (H * (12 * a + 32) + H * (2 * a + 4)) := by
        refine Nat.add_le_add hbuild_le (Nat.mul_le_mul_left a (Nat.add_le_add
          (Nat.mul_le_mul_left H hperSample) htail))
    _ = H * ((16 * a + 40) * a) := by ring
    _ ≤ H * 2 ^ a := Nat.mul_le_mul_left H hquad
    _ = H * peelingX M l := by rw [← hXeq]

/-- **Uniform Budget Fit Theorem**: for EVERY valid Theorem H.8 parameter regime
    (`1 ≤ M`, `1 ≤ k_q`, `2 ^ k_q ≤ max 2 M`, ANY level remainder `l : ℕ`), the ACTUAL
    `ramPilotOrderStat` total Word-RAM cost at runtime dimensions `(H = 4096*(1+k_q), X = peelingX M l)`
    fits strictly inside `pilotOrderStatCosted`'s existing `postBitOps = H * X * (Nat.clog 2 X + 1)`
    with ZERO enlarged budget! -/
theorem ramPilotOrderStatBound_le_pilotPostBitOps (M k_q l : ℕ)
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    ramPilotOrderStatBound k_q (peelingX M l) ≤
      4096 * (1 + k_q) * peelingX M l * (Nat.clog 2 (peelingX M l) + 1) := by
  exact (ramPilotOrderStatBound_le_H_mul_X M k_q l hM hkq hkq_le).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- Total 100% `RAMComp`-backed classical Word-RAM operations for one pilot stage:
    `H` early-stop first-failure scans (`ramFirstFailureIdx`) PLUS linear-time order-statistic
    selection (`ramPilotOrderStat`), with ZERO uncharged scalar placeholders! -/
def stagePilotTotalRAMOps (k_q X : ℕ) : ℕ :=
  4096 * (1 + k_q) * ramFirstFailureIdxBound X + ramPilotOrderStatBound k_q X

/-- Every executed pilot stage's FULL `RAMComp`-backed Word-RAM cost (`H` first-failure scans +
    `ramPilotOrderStat`) fits strictly inside `pilotOrderStatCosted`'s existing classical bitOps
    (`H * X * (clog M + 1) + H * X * (clog X + 1)`) for EVERY `2 ≤ M`! -/
theorem stagePilotTotalRAMOps_le_pilotBitOps (M k_q l : ℕ)
    (hM : 2 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    stagePilotTotalRAMOps k_q (peelingX M l) ≤
      4096 * (1 + k_q) * peelingX M l * (Nat.clog 2 M + 1) +
      4096 * (1 + k_q) * peelingX M l * (Nat.clog 2 (peelingX M l) + 1) := by
  set H : ℕ := 4096 * (1 + k_q)
  set X : ℕ := peelingX M l
  have hXge2 : 2 ≤ X := by
    have ha12 : 12 ≤ peelingAExp M l := by unfold peelingAExp; omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ peelingAExp M l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmaxX : max 2 X = X := Nat.max_eq_right hXge2
  have hclogM : 1 ≤ Nat.clog 2 M :=
    (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega)
  have hscan : H * ramFirstFailureIdxBound X ≤ H * X * (Nat.clog 2 X + 2) := by
    unfold ramFirstFailureIdxBound
    rw [hmaxX]
    have hsub : X - 1 ≤ X := Nat.sub_le X 1
    calc H * ((X - 1) * (Nat.clog 2 X + 2))
        = H * (X - 1) * (Nat.clog 2 X + 2) := by ring
      _ ≤ H * X * (Nat.clog 2 X + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H hsub)
  have hord := ramPilotOrderStatBound_le_H_mul_X M k_q l (by omega) hkq hkq_le
  unfold stagePilotTotalRAMOps
  calc H * ramFirstFailureIdxBound X + ramPilotOrderStatBound k_q X
      ≤ H * X * (Nat.clog 2 X + 2) + H * X := Nat.add_le_add hscan hord
    _ = H * X * 2 + H * X * (Nat.clog 2 X + 1) := by ring
    _ ≤ H * X * (Nat.clog 2 M + 1) + H * X * (Nat.clog 2 X + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (H * X) (by omega)) _

/-- Cumulative classical Word-RAM pilot controller cost summed across ALL `J` peeling levels
    and ALL `peelingStages M k_q (J - 1 - j)` stages per level (one single-pass run), at their
    ACTUAL runtime grid sizes `X_j = peelingX M (J - 1 - j)`. -/
def allLevelsPilotRAMOps (M k_q J : ℕ) : ℕ :=
  ∑ j : Fin J, peelingStages M k_q (J - 1 - j.val) *
    stagePilotTotalRAMOps k_q (peelingX M (J - 1 - j.val))

/-- Cumulative classical Word-RAM pilot controller cost summed across ALL `numRuns` median-amplified
    runs (`numRuns ≤ b_cap`), ALL `J` levels, and ALL stages per level. -/
def allRunsPilotRAMOps (M k_q J numRuns : ℕ) : ℕ :=
  numRuns * allLevelsPilotRAMOps M k_q J

/-- Single-pass cumulative Word-RAM pilot cost fits strictly inside the cumulative `pilotOrderStatCosted`
    classical bitOps sum across ALL `J` levels and ALL stages! -/
theorem allLevelsPilotRAMOps_le_pilotBitOpsSum (M k_q J : ℕ)
    (hM : 2 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    allLevelsPilotRAMOps M k_q J ≤
      ∑ j : Fin J, peelingStages M k_q (J - 1 - j.val) *
        (4096 * (1 + k_q) * peelingX M (J - 1 - j.val) * (Nat.clog 2 M + 1) +
         4096 * (1 + k_q) * peelingX M (J - 1 - j.val) * (Nat.clog 2 (peelingX M (J - 1 - j.val)) + 1)) := by
  unfold allLevelsPilotRAMOps
  refine Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_left _ (stagePilotTotalRAMOps_le_pilotBitOps M k_q (J - 1 - j.val) hM hkq hkq_le)

/-- Median-amplified `numRuns`-run cumulative Word-RAM pilot cost (`numRuns ≤ b_cap`) fits strictly
    inside `numRuns` times the cumulative `pilotOrderStatCosted` classical bitOps sum! -/
theorem allRunsPilotRAMOps_le_pilotBitOpsSum (M k_q J numRuns : ℕ)
    (hM : 2 ≤ M) (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M) :
    allRunsPilotRAMOps M k_q J numRuns ≤
      numRuns * ∑ j : Fin J, peelingStages M k_q (J - 1 - j.val) *
        (4096 * (1 + k_q) * peelingX M (J - 1 - j.val) * (Nat.clog 2 M + 1) +
         4096 * (1 + k_q) * peelingX M (J - 1 - j.val) * (Nat.clog 2 (peelingX M (J - 1 - j.val)) + 1)) :=
  Nat.mul_le_mul_left numRuns (allLevelsPilotRAMOps_le_pilotBitOpsSum M k_q J hM hkq hkq_le)

/-! ### 1C. Explicit Operational Register-Recycling Live-Qubit Trace & Early-Stop Preservation -/

/-- Simultaneously live qubit registers at any point during quantum execution. -/
structure LiveRegState where
  dataLive  : ℕ
  workLive  : ℕ
  probeLive : ℕ
  deriving DecidableEq, Repr

/-- Total simultaneously live qubits (`data + workspace + bin-probe`). -/
def LiveRegState.total (s : LiveRegState) : ℕ :=
  s.dataLive + s.workLive + s.probeLive

/-- Explicit operational memory-lifecycle primitives for sequential measurement, discard, and
    reset while retaining the data register. -/
inductive MemOp where
  | allocData (d : ℕ)
  | allocWorkProbe (w p : ℕ)
  | measureDiscardResetWorkProbe
  | discardAll
  deriving DecidableEq, Repr

/-- Single-step register state transition:
    - `allocData d`: allocates `d` fresh data qubits (`workLive = probeLive = 0`);
    - `allocWorkProbe w p`: allocates `w` workspace + `p` probe qubits alongside retained `dataLive`;
    - `measureDiscardResetWorkProbe`: measures probe, discards workspace, resets BOTH to `0` while
      **retaining** `dataLive`;
    - `discardAll`: discards data + workspace + probe to `0` (end of batch or early stop). -/
def execMemStep (s : LiveRegState) : MemOp → LiveRegState
  | .allocData d => ⟨d, 0, 0⟩
  | .allocWorkProbe w p => ⟨s.dataLive, w, p⟩
  | .measureDiscardResetWorkProbe => ⟨s.dataLive, 0, 0⟩
  | .discardAll => ⟨0, 0, 0⟩

/-- Full sequence of intermediate register states visited during execution of `ops` from `s₀`. -/
def execMemTrace (s₀ : LiveRegState) : List MemOp → List LiveRegState
  | [] => [s₀]
  | op :: rest => s₀ :: execMemTrace (execMemStep s₀ op) rest

/-- Final register state after executing `ops` from `s₀`. -/
def execMemFinal (s₀ : LiveRegState) : List MemOp → LiveRegState
  | [] => s₀
  | op :: rest => execMemFinal (execMemStep s₀ op) rest

/-- Maximum simultaneously live qubits over ALL states in a trace `tr`. -/
def peakLiveOfTrace (tr : List LiveRegState) : ℕ :=
  tr.foldl (fun acc s => max acc s.total) 0

private lemma foldl_max_eq_max_zero (tr : List LiveRegState) :
    ∀ a : ℕ, tr.foldl (fun acc s => max acc s.total) a =
      max a (tr.foldl (fun acc s => max acc s.total) 0) := by
  induction tr with
  | nil => intro a; simp
  | cons s rest ih =>
      intro a
      simp only [List.foldl_cons]
      rw [ih (max a s.total), ih (max 0 s.total), Nat.zero_max, max_assoc]

lemma peakLiveOfTrace_cons (s : LiveRegState) (rest : List LiveRegState) :
    peakLiveOfTrace (s :: rest) = max s.total (peakLiveOfTrace rest) := by
  unfold peakLiveOfTrace
  simp only [List.foldl_cons, Nat.zero_max]
  exact foldl_max_eq_max_zero rest s.total

lemma peakLiveOfTrace_append (tr₁ tr₂ : List LiveRegState) :
    peakLiveOfTrace (tr₁ ++ tr₂) = max (peakLiveOfTrace tr₁) (peakLiveOfTrace tr₂) := by
  induction tr₁ with
  | nil => simp [peakLiveOfTrace]
  | cons s rest ih =>
      simp only [List.cons_append, peakLiveOfTrace_cons, ih, max_assoc]

lemma execMemTrace_append (s₀ : LiveRegState) (ops₁ ops₂ : List MemOp) :
    execMemTrace s₀ (ops₁ ++ ops₂) =
      execMemTrace s₀ ops₁ ++ (execMemTrace (execMemFinal s₀ ops₁) ops₂).tail := by
  induction ops₁ generalizing s₀ with
  | nil =>
      cases ops₂ <;> simp [execMemTrace, execMemFinal]
  | cons op rest ih =>
      simp only [List.cons_append, execMemTrace, execMemFinal, ih]

lemma peakLiveOfTrace_execMemTrace_append (s₀ : LiveRegState) (ops₁ ops₂ : List MemOp) :
    peakLiveOfTrace (execMemTrace s₀ (ops₁ ++ ops₂)) =
      max (peakLiveOfTrace (execMemTrace s₀ ops₁))
          (peakLiveOfTrace (execMemTrace (execMemFinal s₀ ops₁) ops₂)) := by
  induction ops₁ generalizing s₀ with
  | nil =>
      simp only [List.nil_append, execMemTrace, execMemFinal]
      have hs0 : peakLiveOfTrace [s₀] = s₀.total := by
        simp [peakLiveOfTrace]
      rw [hs0]
      cases ops₂ with
      | nil => simp [execMemTrace, peakLiveOfTrace]
      | cons op rest =>
          simp only [execMemTrace, peakLiveOfTrace_cons]
          omega
  | cons op rest ih =>
      simp only [List.cons_append, execMemTrace, execMemFinal, peakLiveOfTrace_cons, ih, max_assoc]

/-- **General Early-Stop Preservation Theorem**:
    stopping execution after ANY prefix `m` of operations `ops` and discarding all registers
    (`ops.take m ++ [.discardAll]`) NEVER exceeds the peak simultaneously live qubits of the
    full execution `ops`! -/
theorem earlyStop_prefix_peakLive_le (s₀ : LiveRegState) (ops : List MemOp) (m : ℕ) :
    peakLiveOfTrace (execMemTrace s₀ (ops.take m ++ [.discardAll])) ≤
      peakLiveOfTrace (execMemTrace s₀ ops) := by
  rw [peakLiveOfTrace_execMemTrace_append]
  have hdisc : peakLiveOfTrace (execMemTrace (execMemFinal s₀ (ops.take m)) [.discardAll]) =
      (execMemFinal s₀ (ops.take m)).total := by
    simp [execMemTrace, execMemStep, peakLiveOfTrace, LiveRegState.total]
  rw [hdisc]
  have hsplit : ops = ops.take m ++ ops.drop m := (List.take_append_drop m ops).symm
  have hfull : peakLiveOfTrace (execMemTrace s₀ ops) =
      max (peakLiveOfTrace (execMemTrace s₀ (ops.take m)))
          (peakLiveOfTrace (execMemTrace (execMemFinal s₀ (ops.take m)) (ops.drop m))) := by
    conv_lhs => rw [hsplit]
    exact peakLiveOfTrace_execMemTrace_append s₀ (ops.take m) (ops.drop m)
  rw [hfull]
  have hfinal_le : (execMemFinal s₀ (ops.take m)).total ≤
      peakLiveOfTrace (execMemTrace (execMemFinal s₀ (ops.take m)) (ops.drop m)) := by
    cases ops.drop m with
    | nil => simp [execMemTrace, peakLiveOfTrace]
    | cons op rest => simp [execMemTrace, peakLiveOfTrace_cons]
  exact max_le (le_max_left _ _) (hfinal_le.trans (le_max_right _ _))

/-- Repeat a list of operations `k` times sequentially. -/
def repeatMemOps (k : ℕ) (block : List MemOp) : List MemOp :=
  match k with
  | 0 => []
  | k + 1 => block ++ repeatMemOps k block

/-- Operational register-recycling sequence for ONE pilot copy running `stepsExecuted` checks
    (`stepsExecuted ≤ X`, supporting early stop on first failure `j < X - 1`):
    allocates data once, then repeats `[allocWorkProbe wPilot 0, measureDiscardResetWorkProbe]`
    `stepsExecuted` times, then `discardAll`. -/
def pilotCopyMemOps (nData wPilot stepsExecuted : ℕ) : List MemOp :=
  .allocData nData ::
    (repeatMemOps stepsExecuted [.allocWorkProbe wPilot 0, .measureDiscardResetWorkProbe] ++
      [.discardAll])

/-- Operational register-recycling sequence for ONE `L`-slot hashed-feedback shot executing
    `slotsExecuted` slots (`slotsExecuted ≤ L`, supporting early stop):
    allocates data once, then repeats `[allocWorkProbe wSlot pSlot, measureDiscardResetWorkProbe]`
    `slotsExecuted` times (dropping old workspace & probe to `0` while retaining `nData` BEFORE
    every reuse!), then `discardAll`. -/
def slotShotMemOps (nData wSlot pSlot slotsExecuted : ℕ) : List MemOp :=
  .allocData nData ::
    (repeatMemOps slotsExecuted [.allocWorkProbe wSlot pSlot, .measureDiscardResetWorkProbe] ++
      [.discardAll])

lemma execMemFinal_repeatSlot (nData w p : ℕ) : ∀ k : ℕ,
    execMemFinal ⟨nData, 0, 0⟩
      (repeatMemOps k [.allocWorkProbe w p, .measureDiscardResetWorkProbe]) = ⟨nData, 0, 0⟩
  | 0 => rfl
  | k + 1 => by
      simp only [repeatMemOps, List.cons_append, List.nil_append, execMemFinal, execMemStep]
      exact execMemFinal_repeatSlot nData w p k

/-- **Old Workspace Dropped Before Reuse Theorem**:
    after executing ANY `t` recycled slots on retained data `nData`, IMMEDIATELY BEFORE slot `t`
    allocates its workspace/probe register, BOTH `workLive = 0` AND `probeLive = 0` while
    `dataLive = nData` is retained! -/
theorem slotShotMemOps_drops_work_before_reuse (nData wSlot pSlot t : ℕ) :
    execMemFinal ⟨0, 0, 0⟩
      (.allocData nData :: repeatMemOps t [.allocWorkProbe wSlot pSlot, .measureDiscardResetWorkProbe]) =
    ⟨nData, 0, 0⟩ := by
  simp only [execMemFinal, execMemStep]
  exact execMemFinal_repeatSlot nData wSlot pSlot t

lemma peakLive_repeatSlot (nData w p : ℕ) : ∀ k : ℕ,
    peakLiveOfTrace (execMemTrace ⟨nData, 0, 0⟩
      (repeatMemOps k [.allocWorkProbe w p, .measureDiscardResetWorkProbe])) ≤
    nData + w + p
  | 0 => by
      simp only [repeatMemOps, execMemTrace, peakLiveOfTrace, List.foldl_cons, List.foldl_nil,
        Nat.zero_max, LiveRegState.total]
      omega
  | k + 1 => by
      simp only [repeatMemOps, List.cons_append, List.nil_append, execMemTrace, execMemStep,
        peakLiveOfTrace_cons]
      have ih := peakLive_repeatSlot nData w p k
      simp only [LiveRegState.total]
      omega

lemma peakLive_repeatSlot_ge (nData w p k : ℕ) (hk : 1 ≤ k) :
    nData + w + p ≤ peakLiveOfTrace (execMemTrace ⟨nData, 0, 0⟩
      (repeatMemOps k [.allocWorkProbe w p, .measureDiscardResetWorkProbe])) := by
  cases k with
  | zero => omega
  | succ k' =>
      simp only [repeatMemOps, List.cons_append, List.nil_append, execMemTrace, execMemStep,
        peakLiveOfTrace_cons, LiveRegState.total]
      omega

/-- **Recycled Multi-Slot Shot Peak Live-Qubit Theorem (Independent of `L`)**:
    for ANY number of slots `L` (including `L ≥ 2`), sequentially measuring, discarding workspace,
    resetting, and reusing workspace wires attains peak simultaneously live qubits `≤ nData + wSlot + pSlot`
    (and `= nData + wSlot + pSlot` for `L ≥ 1`), with final state `⟨0, 0, 0⟩`! -/
theorem slotShotMemOps_peakLive_le (nData wSlot pSlot L : ℕ) :
    peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ (slotShotMemOps nData wSlot pSlot L)) ≤
      nData + wSlot + pSlot ∧
    execMemFinal ⟨0, 0, 0⟩ (slotShotMemOps nData wSlot pSlot L) = ⟨0, 0, 0⟩ := by
  unfold slotShotMemOps
  constructor
  · simp only [execMemTrace, execMemStep, peakLiveOfTrace_cons]
    rw [peakLiveOfTrace_execMemTrace_append, execMemFinal_repeatSlot]
    have hrep := peakLive_repeatSlot nData wSlot pSlot L
    have hdisc : peakLiveOfTrace (execMemTrace ⟨nData, 0, 0⟩ [.discardAll]) = nData := by
      simp [execMemTrace, execMemStep, peakLiveOfTrace, LiveRegState.total]
    rw [hdisc]
    simp only [LiveRegState.total]
    omega
  · simp only [execMemFinal, execMemStep]
    have hfin : ∀ (s : LiveRegState) (a b : List MemOp),
        execMemFinal s (a ++ b) = execMemFinal (execMemFinal s a) b := by
      intro s a b
      induction a generalizing s with
      | nil => rfl
      | cons op rest ih => simp only [List.cons_append, execMemFinal]; exact ih _
    rw [hfin, execMemFinal_repeatSlot]
    rfl

theorem slotShotMemOps_peakLive_eq (nData wSlot pSlot L : ℕ) (hL : 1 ≤ L) :
    peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ (slotShotMemOps nData wSlot pSlot L)) =
      nData + wSlot + pSlot := by
  apply le_antisymm (slotShotMemOps_peakLive_le nData wSlot pSlot L).1
  unfold slotShotMemOps
  simp only [execMemTrace, execMemStep, peakLiveOfTrace_cons]
  rw [peakLiveOfTrace_execMemTrace_append]
  have hge := peakLive_repeatSlot_ge nData wSlot pSlot L hL
  omega

/-- **Recycled Pilot Copy Peak Live-Qubit Theorem (Independent of `stepsExecuted ≤ X`)**: -/
theorem pilotCopyMemOps_peakLive_le (nData wPilot stepsExecuted : ℕ) :
    peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ (pilotCopyMemOps nData wPilot stepsExecuted)) ≤
      nData + wPilot ∧
    execMemFinal ⟨0, 0, 0⟩ (pilotCopyMemOps nData wPilot stepsExecuted) = ⟨0, 0, 0⟩ := by
  simpa only [pilotCopyMemOps, slotShotMemOps, add_zero] using
    slotShotMemOps_peakLive_le nData wPilot 0 stepsExecuted

/-- **Multi-Stage / Multi-Batch Peak Live-Qubit Composition Theorem**:
    sequentially executing ANY list of self-cleaning batches/stages `batches` (each ending at
    `⟨0, 0, 0⟩` with peak `≤ B`) attains overall peak simultaneously live qubits `≤ B` across
    ALL batches, ALL slots, and ALL stages — AND any early stop preserves `≤ B`! -/
theorem multiStageMemOps_peakLive_le (B : ℕ) :
    ∀ (batches : List (List MemOp)),
      (∀ b ∈ batches, peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ b) ≤ B ∧
                      execMemFinal ⟨0, 0, 0⟩ b = ⟨0, 0, 0⟩) →
      peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ batches.flatten) ≤ B ∧
      execMemFinal ⟨0, 0, 0⟩ batches.flatten = ⟨0, 0, 0⟩
  | [], _ => ⟨by simp [execMemTrace, peakLiveOfTrace, LiveRegState.total], rfl⟩
  | b :: rest, h => by
      have hb := h b (by simp)
      have hrest := multiStageMemOps_peakLive_le B rest (fun b' hb' => h b' (by simp [hb']))
      simp only [List.flatten_cons]
      have hfin : ∀ (s : LiveRegState) (x y : List MemOp),
          execMemFinal s (x ++ y) = execMemFinal (execMemFinal s x) y := by
        intro s x y
        induction x generalizing s with
        | nil => rfl
        | cons op xs ih => simp only [List.cons_append, execMemFinal]; exact ih _
      constructor
      · rw [peakLiveOfTrace_execMemTrace_append, hb.2]
        exact max_le hb.1 hrest.1
      · rw [hfin, hb.2]; exact hrest.2

/-- Explicit Theorem H.8 single-stage operational memory trace at ACTUAL register widths:
    - `H = 4096 * (1 + k_q)` recycled pilot copies on `n * K_batch` data qubits +
      `selQubits M + auxQubits` pilot workspace (each running `≤ X` steps and returning to `⟨0,0,0⟩`);
    - `B_shots` measurement shots on `n * K_batch` retained data qubits + ONE recycled
      `(selQubits M + auxQubits + counterBits (2*(X-1)+1) + w_sim)` workspace + `4 * k` probe
      register across `L` slots! -/
def h8StageMemOps (n K_batch M k_q auxQubits w_sim k X B_shots L : ℕ) : List MemOp :=
  let pilotBatches : List (List MemOp) :=
    List.replicate (4096 * (1 + k_q)) (pilotCopyMemOps (n * K_batch) (selQubits M + auxQubits) X)
  let slotBatches : List (List MemOp) :=
    List.replicate B_shots
      (slotShotMemOps (n * K_batch)
        (selQubits M + auxQubits + counterBits (2 * (X - 1) + 1) + w_sim) (4 * k) L)
  (pilotBatches ++ slotBatches).flatten

/-- Full multi-level, multi-stage Theorem H.8 operational memory trace across ALL `J` levels
    (`j = 0 .. J - 1`) and ALL `peelingStages M k_q (J - 1 - j)` stages per level at their
    ACTUAL runtime grid sizes `peelingX M (J - 1 - j)`. -/
def h8MultiLevelMemOps (n K_batch M k_q J auxQubits w_sim k B_shots L : ℕ) : List MemOp :=
  (List.ofFn fun j : Fin J =>
    (List.replicate (peelingStages M k_q (J - 1 - j.val))
      (h8StageMemOps n K_batch M k_q auxQubits w_sim k (peelingX M (J - 1 - j.val)) B_shots L)).flatten).flatten

/-- **Theorem H.8 Actual Multi-Level / Multi-Stage Peak Live-Qubit Theorem (`thm_H8_multiStage_peakLive_le`)**:
    instantiates `multiStageMemOps_peakLive_le` at the ACTUAL Theorem H.8 register dimensions
    (`n * K_batch`, `selQubits M`, `auxQubits`, `counterBits (2 * (X_top - 1) + 1)`, `w_sim`, `4 * k`)
    across ALL `J` levels, ALL `peelingStages M k_q (J - 1 - j)` stages per level, ALL pilot copies,
    and ALL `L` slots — proving peak simultaneously live qubits depend ONLY on ONE recycled workspace
    (independent of `L`, `B_shots`, `peelingStages`, and `J`!) and are preserved by ANY early stop! -/
theorem thm_H8_multiStage_peakLive_le (n K_batch M k_q J auxQubits w_sim k B_shots L : ℕ) :
    let X_top := peelingX M (J - 1)
    let peakBound := n * K_batch +
      (selQubits M + auxQubits + counterBits (2 * (X_top - 1) + 1) + w_sim) + 4 * k
    let ops := h8MultiLevelMemOps n K_batch M k_q J auxQubits w_sim k B_shots L
    peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ ops) ≤ peakBound ∧
    execMemFinal ⟨0, 0, 0⟩ ops = ⟨0, 0, 0⟩ ∧
    (∀ r : ℕ, peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ (ops.take r ++ [.discardAll])) ≤ peakBound) := by
  intro X_top peakBound ops
  have hstage : ∀ (X : ℕ), X ≤ X_top →
      peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩
        (h8StageMemOps n K_batch M k_q auxQubits w_sim k X B_shots L)) ≤ peakBound ∧
      execMemFinal ⟨0, 0, 0⟩
        (h8StageMemOps n K_batch M k_q auxQubits w_sim k X B_shots L) = ⟨0, 0, 0⟩ := by
    intro X hXle
    unfold h8StageMemOps
    refine multiStageMemOps_peakLive_le peakBound _ fun b hb => ?_
    rw [List.mem_append] at hb
    rcases hb with hpil | hslot
    · rw [List.mem_replicate] at hpil
      rcases hpil with ⟨_, rfl⟩
      have hp := pilotCopyMemOps_peakLive_le (n * K_batch) (selQubits M + auxQubits) X
      exact ⟨hp.1.trans (by dsimp only [peakBound]; omega), hp.2⟩
    · rw [List.mem_replicate] at hslot
      rcases hslot with ⟨_, rfl⟩
      have hs := slotShotMemOps_peakLive_le (n * K_batch)
        (selQubits M + auxQubits + counterBits (2 * (X - 1) + 1) + w_sim) (4 * k) L
      have hcb_le : counterBits (2 * (X - 1) + 1) ≤ counterBits (2 * (X_top - 1) + 1) := by
        unfold counterBits
        exact Nat.clog_mono_right 2 (by omega)
      exact ⟨hs.1.trans (by dsimp only [peakBound]; omega), hs.2⟩
  have hmain : peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ ops) ≤ peakBound ∧
      execMemFinal ⟨0, 0, 0⟩ ops = ⟨0, 0, 0⟩ := by
    dsimp only [ops]
    unfold h8MultiLevelMemOps
    refine multiStageMemOps_peakLive_le peakBound _ fun lv hlv => ?_
    rw [List.mem_ofFn] at hlv
    rcases hlv with ⟨j, rfl⟩
    refine multiStageMemOps_peakLive_le peakBound _ fun st hst => ?_
    rw [List.mem_replicate] at hst
    rcases hst with ⟨_, rfl⟩
    have hXle : peelingX M (J - 1 - j.val) ≤ X_top := by
      dsimp only [X_top]; unfold peelingX peelingAExp
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hstage _ hXle
  exact ⟨hmain.1, hmain.2,
    fun r => (earlyStop_prefix_peakLive_le ⟨0, 0, 0⟩ ops r).trans hmain.1⟩

end ComputablePilotAndTrace

/-! ## Section 2: Finite-Qubit Selector for Arbitrary `M`, Padded LCU, Approximate Filtered Effect (`Q E_i Q`) & Pilot First-Failure Law -/

noncomputable section QuantumExactPilotAndSpace

section OperatorHelpers

open scoped Matrix.Norms.L2Operator

/-- Every eigenvalue of `H : HermitianMat d ℂ` has `|λ_e| ≤ ‖H.mat‖`. -/
lemma herm_eigenvalues_abs_le_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (e : d) : |H.H.eigenvalues e| ≤ ‖H.mat‖ := by
  let v := H.H.eigenvectorBasis e
  have hv_norm : ‖v‖ = 1 := H.H.eigenvectorBasis.orthonormal.1 e
  have hv_eig : Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat v = (H.H.eigenvalues e : ℂ) • v := by
    ext i
    simpa [v, Matrix.ofLp_toEuclideanCLM] using congrFun (H.H.mulVec_eigenvectorBasis e) i
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat v‖ ≤ ‖H.mat‖ * ‖v‖ := by
    have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) H.mat) v
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
  rwa [hv_eig, norm_smul, hv_norm, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hle

/-- For any `H : HermitianMat d ℂ` and state `ω : MState d`, `|ω.exp_val H| ≤ ‖H.mat‖`. -/
lemma abs_exp_val_le_opNorm {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ω : MState d) : |ω.exp_val H| ≤ ‖H.mat‖ := by
  have hne : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ω.M.trace = 0 := by simp [HermitianMat.trace, Matrix.trace]
    have h1 : ω.M.trace = 1 := ω.tr
    rw [h0] at h1; exact zero_ne_one h1
  have hlo : -‖H.mat‖ ≤ ω.exp_val H := by
    have h1 : -‖H.mat‖ ≤ lambdaMin H := by
      unfold lambdaMin
      refine Finset.le_inf' Finset.univ_nonempty _ fun e _ => ?_
      exact (abs_le.mp (herm_eigenvalues_abs_le_opNorm H e)).1
    exact h1.trans (lambdaMin_le_exp_val H ω)
  have hhi : ω.exp_val H ≤ ‖H.mat‖ := by
    have h1 : -‖(-H).mat‖ ≤ lambdaMin (-H) := by
      unfold lambdaMin
      refine Finset.le_inf' Finset.univ_nonempty _ fun e _ => ?_
      exact (abs_le.mp (herm_eigenvalues_abs_le_opNorm (-H) e)).1
    have hnorm : ‖(-H).mat‖ = ‖H.mat‖ := by
      rw [HermitianMat.mat_neg, norm_neg]
    have hexp : ω.exp_val (-H) = -ω.exp_val H := by
      change ⟪ω.M, -H⟫ = -⟪ω.M, H⟫
      exact inner_neg_right _ _
    have h2 := h1.trans (lambdaMin_le_exp_val (-H) ω)
    rw [hnorm, hexp] at h2
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Same bound written directly in terms of `(H.mat * ω.m).trace.re`. -/
lemma abs_re_trace_herm_mul_mstate_le {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (ω : MState d) :
    |(H.mat * ω.m).trace.re| ≤ ‖H.mat‖ := by
  have heq : (H.mat * ω.m).trace.re = ω.exp_val H := by
    rw [Matrix.trace_mul_comm]
    change (ω.m * H.mat).trace.re = ⟪ω.M, H⟫
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  rw [heq]
  exact abs_exp_val_le_opNorm H ω

/-- Any Hermitian effect `0 ≤ E ≤ 1` has L2 operator norm `‖E.mat‖ ≤ 1`. -/
lemma herm_opNorm_le_one_of_bounds {d : Type} [Fintype d] [DecidableEq d]
    (E : HermitianMat d ℂ) (h0 : 0 ≤ E) (h1 : E ≤ 1) : ‖E.mat‖ ≤ 1 := by
  have heig : ∀ e : d, 0 ≤ E.H.eigenvalues e ∧ E.H.eigenvalues e ≤ 1 := fun e => by
    let v := E.H.eigenvectorBasis e
    have hv_norm : ‖v‖ = 1 := E.H.eigenvectorBasis.orthonormal.1 e
    have hv_eig : E.mat *ᵥ v.ofLp = (E.H.eigenvalues e : ℂ) • v.ofLp := E.H.mulVec_eigenvectorBasis e
    have hdot_v : star v.ofLp ⬝ᵥ v.ofLp = (1 : ℂ) := by
      have hinner : inner ℂ v v = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
      have hEq : inner ℂ v v = star v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hEq.symm.trans hinner
    have hquad : star v.ofLp ⬝ᵥ (E.mat *ᵥ v.ofLp) = (E.H.eigenvalues e : ℂ) := by
      rw [hv_eig, dotProduct_smul, hdot_v, smul_eq_mul, mul_one]
    have hnn : 0 ≤ E.H.eigenvalues e := by
      have hp := (HermitianMat.zero_le_iff.mp h0).dotProduct_mulVec_nonneg v.ofLp
      rw [hquad] at hp
      have hre := (RCLike.nonneg_iff.mp hp).1
      simpa using hre
    have hle1 : E.H.eigenvalues e ≤ 1 := by
      have hp := (HermitianMat.le_iff.mp h1).dotProduct_mulVec_nonneg v.ofLp
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, Matrix.one_mulVec,
        dotProduct_sub, hdot_v, hquad] at hp
      have hre : (0 : ℝ) ≤ (1 - (E.H.eigenvalues e : ℂ)).re := (RCLike.nonneg_iff.mp hp).1
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    exact ⟨hnn, hle1⟩
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  let b := E.H.eigenvectorBasis
  have hx_sq : ‖x‖ ^ 2 = ∑ e : d, ‖inner ℂ (b e) x‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right x
    simpa [sq] using h.symm
  have hEx_inner : ∀ e : d, inner ℂ (b e) (Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat x) =
      (E.H.eigenvalues e : ℂ) * inner ℂ (b e) x := fun e => by
    have h1 : inner ℂ (b e) (Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat x) =
        inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat (b e)) x := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
        dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hij : star (E.mat i j) = E.mat j i := congrFun₂ E.H.eq j i
      rw [hij]; ring
    rw [h1]
    have hev : Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat (b e) = (E.H.eigenvalues e : ℂ) • b e := by
      ext i; simpa [b, Matrix.ofLp_toEuclideanCLM] using congrFun (E.H.mulVec_eigenvectorBasis e) i
    rw [hev, inner_smul_left, Complex.conj_ofReal]
  have hEx_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hsum := b.sum_sq_norm_inner_right (Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat x)
    rw [← hsum, hx_sq]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [hEx_inner e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hsq1 : |E.H.eigenvalues e| ^ 2 ≤ 1 := by
      have ⟨h0e, h1e⟩ := heig e
      rw [abs_of_nonneg h0e]
      nlinarith
    nlinarith [sq_nonneg ‖inner ℂ (b e) x‖]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) E.mat x), norm_nonneg x]

/-- Telescoping matrix power perturbation bound for contractions:
    if `‖A‖ ≤ 1`, `‖B‖ ≤ 1`, and `‖A - B‖ ≤ δ`, then `‖A ^ t - B ^ t‖ ≤ t * δ`. -/
lemma mat_pow_sub_norm_le {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) {δ : ℝ} (hδ : ‖A - B‖ ≤ δ) :
    ∀ t : ℕ, ‖A ^ t - B ^ t‖ ≤ (t : ℝ) * δ
  | 0 => by simp
  | t + 1 => by
      have ih := mat_pow_sub_norm_le A B hA hB hδ t
      have hsplit : A ^ (t + 1) - B ^ (t + 1) = (A - B) * A ^ t + B * (A ^ t - B ^ t) := by
        rw [pow_succ', pow_succ']; noncomm_ring
      have hA_pow : ∀ m : ℕ, ‖A ^ m‖ ≤ 1 := by
        intro m
        induction m with
        | zero =>
            by_cases hne : Nonempty d
            · have : Nonempty d := hne
              have h1 : ‖(1 : Matrix d d ℂ)‖ = 1 := by
                rw [show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
                  Matrix.diagonal_one.symm]
                exact (Matrix.l2_opNorm_diagonal _).trans (by simp)
              simp [h1]
            · rw [not_nonempty_iff] at hne
              have : (1 : Matrix d d ℂ) = 0 := Matrix.ext fun i => isEmptyElim i
              simp [this]
        | succ m ihm =>
            rw [pow_succ']
            exact (norm_mul_le A (A ^ m)).trans
              ((mul_le_mul hA ihm (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
      have hAt : ‖A ^ t‖ ≤ 1 := hA_pow t
      have h1 : ‖(A - B) * A ^ t‖ ≤ δ :=
        (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (A - B), norm_nonneg (A ^ t)])
      have h2 : ‖B * (A ^ t - B ^ t)‖ ≤ (t : ℝ) * δ :=
        (norm_mul_le _ _).trans (by nlinarith [norm_nonneg B, norm_nonneg (A ^ t - B ^ t)])
      rw [hsplit]
      calc ‖(A - B) * A ^ t + B * (A ^ t - B ^ t)‖
          ≤ ‖(A - B) * A ^ t‖ + ‖B * (A ^ t - B ^ t)‖ := norm_add_le _ _
        _ ≤ δ + (t : ℝ) * δ := add_le_add h1 h2
        _ = ((t + 1 : ℕ) : ℝ) * δ := by push_cast; ring

end OperatorHelpers

section FiniteQubitSelectorAndPilot

open scoped Matrix.Norms.L2Operator

/-- Target real padded uniform selector vector on `r` qubits (`QubitVec r`):
    amplitude `1 / √M` on basis indices `< M`, and `0` on the `2^r - M` padded basis states. -/
def paddedUniformVec (M r : ℕ) (q : QubitVec r) : ℝ :=
  if pilotQubitVecToNat q < M then (Real.sqrt (M : ℝ))⁻¹ else 0

/-- Complex version of `paddedUniformVec M r`. -/
def paddedUniformKet (M r : ℕ) (q : QubitVec r) : ℂ :=
  (paddedUniformVec M r q : ℂ)

lemma paddedUniformVec_norm_sq {M r : ℕ} (hM : 1 ≤ M) (hMr : M ≤ 2 ^ r) :
    ∑ q : QubitVec r, (paddedUniformVec M r q) ^ 2 = 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hcard : (Finset.univ.filter (fun q : QubitVec r => pilotQubitVecToNat q < M)).card = M := by
    have hbij : (Finset.univ.filter (fun q : QubitVec r => pilotQubitVecToNat q < M)).card =
        (Finset.univ : Finset (Fin M)).card := by
      refine Finset.card_bij (fun q hq => ⟨pilotQubitVecToNat q, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a _ b _ hab
        exact qubitVecToNat_injective (congrArg Fin.val hab)
      · intro i _
        refine ⟨pilotNatToQubitVec r i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [pilotQubitVecToNat_natToQubitVec r i.val (lt_of_lt_of_le i.isLt hMr)]; exact i.isLt
        · apply Fin.ext
          exact pilotQubitVecToNat_natToQubitVec r i.val (lt_of_lt_of_le i.isLt hMr)
    exact hbij.trans (by simp)
  have hsum : ∑ q : QubitVec r, (paddedUniformVec M r q) ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : QubitVec r => pilotQubitVecToNat q < M),
        ((Real.sqrt (M : ℝ))⁻¹) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : QubitVec r => pilotQubitVecToNat q < M)]
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : QubitVec r => ¬ pilotQubitVecToNat q < M),
        (paddedUniformVec M r q) ^ 2 = 0 :=
      Finset.sum_eq_zero fun q hq => by
        simp [paddedUniformVec, (Finset.mem_filter.mp hq).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun q hq => by
      simp [paddedUniformVec, (Finset.mem_filter.mp hq).2]
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, inv_pow, Real.sq_sqrt hMpos.le]
  field_simp [hMpos.ne']

lemma paddedUniformKet_norm_sq {M r : ℕ} (hM : 1 ≤ M) (hMr : M ≤ 2 ^ r) :
    ∑ q : QubitVec r, ‖paddedUniformKet M r q‖ ^ 2 = 1 := by
  have h1 := paddedUniformVec_norm_sq hM hMr
  refine (Finset.sum_congr rfl fun q _ => ?_).trans h1
  simp [paddedUniformKet, Complex.norm_real, sq_abs]

/-- **Explicit Finite-Qubit Householder State-Preparation Unitary (`finiteQubitStatePrep`)**:
    for ANY real unit vector `v : QubitVec r → ℝ` (`∑ q, (v q)^2 = 1`), builds an explicit
    unitary matrix on `QubitVec r` (literally `r` qubits!) whose `0`-column equals `v`.
    Works identically for exact arbitrary-`M` `paddedUniformVec M r` AND for any finite-precision
    perturbed selector vector `v_pert`! -/
def finiteQubitStatePrep {r : ℕ} (v : QubitVec r → ℝ) :
    Matrix (QubitVec r) (QubitVec r) ℂ :=
  let s : ℝ := if 0 ≤ v 0 then -1 else 1
  let w : QubitVec r → ℝ := fun q => (if q = 0 then (1 : ℝ) else 0) - s * v q
  let normSq : ℝ := ∑ q : QubitVec r, (w q) ^ 2
  Matrix.of fun p q =>
    ((s * ((if p = q then (1 : ℝ) else 0) - (2 / normSq) * w p * w q) : ℝ) : ℂ)

lemma finiteQubitStatePrep_spec {r : ℕ} (v : QubitVec r → ℝ)
    (hv : ∑ q : QubitVec r, (v q) ^ 2 = 1) :
    finiteQubitStatePrep v ∈ Matrix.unitaryGroup (QubitVec r) ℂ ∧
    ∀ p : QubitVec r, finiteQubitStatePrep v p 0 = (v p : ℂ) := by
  let s : ℝ := if 0 ≤ v 0 then -1 else 1
  have hs2 : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsv0 : s * v 0 ≤ 0 := by dsimp only [s]; split_ifs with h <;> nlinarith
  let w : QubitVec r → ℝ := fun q => (if q = 0 then (1 : ℝ) else 0) - s * v q
  let normSq : ℝ := ∑ q : QubitVec r, (w q) ^ 2
  have hnormSq : normSq = 2 * (1 - s * v 0) := by
    dsimp only [normSq, w]
    have hexp : ∀ q : QubitVec r,
        ((if q = 0 then (1 : ℝ) else 0) - s * v q) ^ 2 =
        (if q = 0 then (1 : ℝ) else 0) - 2 * s * (if q = 0 then v 0 else 0) + s ^ 2 * (v q) ^ 2 := fun q => by
      split_ifs with hq
      · subst hq; ring
      · ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs2, hv]
    have h1 : ∑ q : QubitVec r, (if q = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (0 : QubitVec r)]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    have h2 : ∑ q : QubitVec r, (if q = 0 then v 0 else 0) = v 0 := by
      rw [Finset.sum_eq_single (0 : QubitVec r)]
      · simp
      · intro q _ hq; simp [hq]
      · simp
    rw [h1, h2]; ring
  have hnormSq_pos : 0 < normSq := by linarith
  have hnormSq_ne : normSq ≠ 0 := hnormSq_pos.ne'
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      finiteQubitStatePrep, Matrix.of_apply, Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
    have hreal :
        ∑ k : QubitVec r,
          (s * ((if k = a then (1 : ℝ) else 0) - (2 / normSq) * w k * w a)) *
          (s * ((if k = b then (1 : ℝ) else 0) - (2 / normSq) * w k * w b)) =
        if a = b then (1 : ℝ) else 0 := by
      have hterm : ∀ k : QubitVec r,
          (s * ((if k = a then (1 : ℝ) else 0) - (2 / normSq) * w k * w a)) *
          (s * ((if k = b then (1 : ℝ) else 0) - (2 / normSq) * w k * w b)) =
          s ^ 2 * ((if k = a then (1 : ℝ) else 0) * (if k = b then (1 : ℝ) else 0) -
            (2 / normSq) * ((if k = a then w a else 0) * w b) -
            (2 / normSq) * (w a * (if k = b then w b else 0)) +
            (4 / normSq ^ 2) * (w k) ^ 2 * w a * w b) := fun k => by
        by_cases ha : k = a <;> by_cases hb : k = b
        · subst ha; subst hb; simp; ring
        · subst ha; simp [hb]; ring
        · subst hb; simp [ha]; ring
        · simp [ha, hb]; ring
      simp_rw [hterm, hs2, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ k : QubitVec r, (if k = a then (1 : ℝ) else 0) * (if k = b then (1 : ℝ) else 0) =
          if a = b then 1 else 0 := by
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro k _ hka; simp [hka]
        · simp
      have hs2' : ∑ k : QubitVec r, (2 / normSq) * ((if k = a then w a else 0) * w b) =
          (2 / normSq) * (w a * w b) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro k _ hka; simp [hka]
        · simp
      have hs3 : ∑ k : QubitVec r, (2 / normSq) * (w a * (if k = b then w b else 0)) =
          (2 / normSq) * (w a * w b) := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hkb; simp [hkb]
        · simp
      have hs4 : ∑ k : QubitVec r, (4 / normSq ^ 2) * (w k) ^ 2 * w a * w b =
          (4 / normSq) * (w a * w b) := by
        have hfac : ∀ k : QubitVec r,
            (4 / normSq ^ 2) * (w k) ^ 2 * w a * w b = ((4 / normSq ^ 2) * (w a * w b)) * (w k) ^ 2 :=
          fun k => by ring
        simp_rw [hfac, ← Finset.mul_sum]
        change (4 / normSq ^ 2) * (w a * w b) * normSq = (4 / normSq) * (w a * w b)
        field_simp [hnormSq_ne]
      rw [hs1, hs2', hs3, hs4]
      ring
    have hcast : ∀ k : QubitVec r,
        ((s * ((if k = a then (1 : ℝ) else 0) - (2 / normSq) * w k * w a) : ℝ) : ℂ) *
        ((s * ((if k = b then (1 : ℝ) else 0) - (2 / normSq) * w k * w b) : ℝ) : ℂ) =
        (((s * ((if k = a then (1 : ℝ) else 0) - (2 / normSq) * w k * w a)) *
          (s * ((if k = b then (1 : ℝ) else 0) - (2 / normSq) * w k * w b)) : ℝ) : ℂ) :=
      fun _ => (Complex.ofReal_mul _ _).symm
    change ∑ k : QubitVec r,
        ((s * ((if k = a then (1 : ℝ) else 0) - (2 / normSq) * w k * w a) : ℝ) : ℂ) *
        ((s * ((if k = b then (1 : ℝ) else 0) - (2 / normSq) * w k * w b) : ℝ) : ℂ) =
      if a = b then 1 else 0
    simp_rw [hcast, ← Complex.ofReal_sum, hreal]
    split_ifs <;> simp
  · intro p
    simp only [finiteQubitStatePrep, Matrix.of_apply]
    congr 1
    have hw0 : w 0 = 1 - s * v 0 := by simp [w]
    have heq : s * ((if p = 0 then (1 : ℝ) else 0) - (2 / normSq) * w p * w 0) = v p := by
      rw [hw0, hnormSq]
      have h1 : (2 / (2 * (1 - s * v 0))) * w p * (1 - s * v 0) = w p := by
        have hne : 1 - s * v 0 ≠ 0 := by linarith
        field_simp [hne]
      rw [h1]
      dsimp only [w]
      calc s * ((if p = 0 then (1 : ℝ) else 0) - ((if p = 0 then (1 : ℝ) else 0) - s * v p))
          = s ^ 2 * v p := by ring
        _ = v p := by rw [hs2, one_mul]
    simpa [s, w, normSq] using heq

/-- **Padded Finite-Qubit Select Unitary (`paddedSelectUnitary`)**:
    on selector qubit state `s : QubitVec r`, applies `U_Ec ⟨pilotQubitVecToNat s, _⟩` when
    `pilotQubitVecToNat s < M`, and identity `I_{A × d}` on the `2^r - M` padded basis states. -/
def paddedSelectUnitary {M r : ℕ} {A d : Type}
    [DecidableEq A] [DecidableEq d]
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ) :
    Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 then
      if h : pilotQubitVecToNat p.1.1 < M then
        U_Ec ⟨pilotQubitVecToNat p.1.1, h⟩ (p.1.2, p.2) (q.1.2, q.2)
      else if p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0
    else 0

/-- Lift a selector unitary `U_prep ∈ U(QubitVec r)` to `(QubitVec r × A) × d`. -/
def liftSelPrep {r : ℕ} {A d : Type} [DecidableEq A] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ) :
    Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.1.2 ∧ p.2 = q.2 then U_prep p.1.1 q.1.1 else 0

/-- **Finite-Qubit LCU Block Encoding of `C = 1 - P` (`finiteQubitLCU_C`)** on `(QubitVec r × A) × d`
    for ARBITRARY `M ≥ 1` (including non-power-of-two `M = 3`) with ANY selector unitary `U_prep`
    and per-observable approximate block encodings `U_Ec`. -/
def finiteQubitLCU_C {M r : ℕ} {A d : Type} [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ) :
    Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ :=
  (liftSelPrep U_prep)ᴴ * paddedSelectUnitary U_Ec * liftSelPrep U_prep

lemma paddedSelectUnitary_unitary {M r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (A × d) ℂ) :
    paddedSelectUnitary (r := r) U_Ec ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨s₁, a₁⟩, x₁⟩ ⟨⟨s₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    paddedSelectUnitary, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [Finset.sum_eq_single s₁]
    · simp only [↓reduceIte, true_and]
      by_cases hlt : pilotQubitVecToNat s₁ < M
      · simp only [hlt, ↓reduceDIte]
        have hUU := (Matrix.mem_unitaryGroup_iff').mp (hUEc ⟨pilotQubitVecToNat s₁, hlt⟩)
        have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
        simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using hxy
      · simp only [hlt, ↓reduceDIte]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single x₁]
          · by_cases hax : a₁ = a₂ ∧ x₁ = x₂ <;> simp [hax]
          · intro x _ hne; simp [hne]
          · simp
        · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · simp
    · intro s _ hne
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  · have hne : ¬ ((s₁ = s₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hs h.1.1
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : s = s₁
    · have h2 : s ≠ s₂ := fun h => hs (h1.symm.trans h)
      simp [h2]
    · simp [h1]

lemma liftSelPrep_unitary {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (hU : U_prep ∈ Matrix.unitaryGroup (QubitVec r) ℂ) :
    liftSelPrep (A := A) (d := d) U_prep ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ := by
  have hUU := (Matrix.mem_unitaryGroup_iff').mp hU
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨s₁, a₁⟩, x₁⟩ ⟨⟨s₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    liftSelPrep, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hax : a₁ = a₂ ∧ x₁ = x₂
  · rcases hax with ⟨rfl, rfl⟩
    have hsum :
        ∑ s : QubitVec r, ∑ a : A, ∑ x : d,
          star (if a = a₁ ∧ x = x₁ then U_prep s s₁ else 0) *
            (if a = a₁ ∧ x = x₁ then U_prep s s₂ else 0) =
        ∑ s : QubitVec r, star (U_prep s s₁) * U_prep s s₂ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hne; simp [hne]
        · simp
      · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    rw [hsum]
    have hxy := congrFun₂ hUU s₁ s₂
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply] using hxy
  · have hne : ¬ ((s₁ = s₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hax ⟨h.1.2, h.2⟩
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : a = a₁ ∧ x = x₁
    · have h2 : ¬ (a = a₂ ∧ x = x₂) := fun h2 => hax ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
      simp [h2]
    · simp [h1]

theorem finiteQubitLCU_C_unitary {M r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (hU_prep : U_prep ∈ Matrix.unitaryGroup (QubitVec r) ℂ)
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (A × d) ℂ) :
    finiteQubitLCU_C U_prep U_Ec ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ := by
  unfold finiteQubitLCU_C
  have h1 := liftSelPrep_unitary (A := A) (d := d) U_prep hU_prep
  have h2 := paddedSelectUnitary_unitary (r := r) U_Ec hUEc
  have h1h : (liftSelPrep (A := A) (d := d) U_prep)ᴴ ∈
      Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff).mp h1)
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1h h2) h1

/-- Exact zero-block formula for `finiteQubitLCU_C`:
    weighted average over `s < M` of `zeroBlock (U_Ec s)` PLUS padded weight on `s ≥ M` times `I`. -/
theorem finiteQubitLCU_C_zeroBlock {M r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ) :
    zeroBlock (finiteQubitLCU_C U_prep U_Ec) =
      ∑ s : QubitVec r, ((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) •
        (if h : pilotQubitVecToNat s < M then zeroBlock (U_Ec ⟨pilotQubitVecToNat s, h⟩) else 1) := by
  ext x y
  simp only [zeroBlock_apply, finiteQubitLCU_C, Matrix.mul_apply, Matrix.conjTranspose_apply,
    liftSelPrep, paddedSelectUnitary, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  have hinner : ∀ (s₁ : QubitVec r) (a₁ : A) (z₁ : d),
      (∑ s : QubitVec r, ∑ a : A, ∑ z : d,
        star (if a = 0 ∧ z = x then U_prep s 0 else 0) *
        (if s = s₁ then
          if h : pilotQubitVecToNat s < M then U_Ec ⟨pilotQubitVecToNat s, h⟩ (a, z) (a₁, z₁)
          else if a = a₁ ∧ z = z₁ then 1 else 0
         else 0)) *
      (if a₁ = 0 ∧ z₁ = y then U_prep s₁ 0 else 0) =
      if a₁ = 0 ∧ z₁ = y then
        star (U_prep s₁ 0) * U_prep s₁ 0 *
          (if h : pilotQubitVecToNat s₁ < M then U_Ec ⟨pilotQubitVecToNat s₁, h⟩ (0, x) (0, y)
           else if x = y then 1 else 0)
      else 0 := fun s₁ a₁ z₁ => by
    by_cases h1 : a₁ = 0 ∧ z₁ = y
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single s₁]
      · rw [Finset.sum_eq_single (0 : A)]
        · rw [Finset.sum_eq_single x]
          · simp only [and_self, ↓reduceIte, true_and]; ring
          · intro z _ hne; simp [hne]
          · simp
        · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · simp
      · intro s _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    · simp [h1]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  calc ∑ a₁ : A, ∑ z₁ : d,
          (∑ s : QubitVec r, ∑ a : A, ∑ z : d,
            star (if a = 0 ∧ z = x then U_prep s 0 else 0) *
            (if s = s₁ then
              if h : pilotQubitVecToNat s < M then U_Ec ⟨pilotQubitVecToNat s, h⟩ (a, z) (a₁, z₁)
              else if a = a₁ ∧ z = z₁ then 1 else 0
             else 0)) *
          (if a₁ = 0 ∧ z₁ = y then U_prep s₁ 0 else 0)
      = ∑ a₁ : A, ∑ z₁ : d,
          if a₁ = 0 ∧ z₁ = y then
            star (U_prep s₁ 0) * U_prep s₁ 0 *
              (if h : pilotQubitVecToNat s₁ < M then U_Ec ⟨pilotQubitVecToNat s₁, h⟩ (0, x) (0, y)
               else if x = y then 1 else 0)
          else 0 := Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun z₁ _ => hinner s₁ a₁ z₁
    _ = _ := by
        rw [Finset.sum_eq_single (0 : A)]
        · rw [Finset.sum_eq_single y]
          · simp only [and_self, ↓reduceIte]
            have hsq : star (U_prep s₁ 0) * U_prep s₁ 0 = ((‖U_prep s₁ 0‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [hsq]
            by_cases hlt : pilotQubitVecToNat s₁ < M
            · simp [hlt]
            · simp [hlt, Matrix.one_apply]
          · intro z _ hne; simp [hne]
          · simp
        · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · simp

lemma finiteQubitLCU_C_zeroBlock_isHermitian {M r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hHerm : ∀ i, (zeroBlock (U_Ec i)).IsHermitian) :
    (zeroBlock (finiteQubitLCU_C U_prep U_Ec)).IsHermitian := by
  rw [finiteQubitLCU_C_zeroBlock]
  show (∑ s : QubitVec r, _ )ᴴ = _
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  split_ifs with hlt
  · exact (hHerm ⟨pilotQubitVecToNat s, hlt⟩).eq
  · exact Matrix.conjTranspose_one

/-- **Exact Padded Finite-Qubit LCU Error Bound (`finiteQubitLCU_C_err_le`)**:
    for ANY `M ≥ 1`, ANY `r` with `M ≤ 2^r` (including non-power-of-two `M = 3, r = 2`),
    ANY selector unitary `U_prep ∈ U(QubitVec r)` with `ℓ₂` state-preparation error `≤ ε_sel`
    to `paddedUniformKet M r`, and ANY per-observable approximate block encodings `U_Ec i` with
    `‖zeroBlock (U_Ec i) - (1 - E i).mat‖ ≤ ε_E`, the zero block of `finiteQubitLCU_C U_prep U_Ec`
    approximates `C = 1 - (1/M) ∑ E_i` within **`2 * ε_sel + ε_E`**! -/
theorem finiteQubitLCU_C_err_le {M r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hMr : M ≤ 2 ^ r)
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (hU_prep : U_prep ∈ Matrix.unitaryGroup (QubitVec r) ℂ)
    (U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    {ε_sel ε_E : ℝ} (hεE_nn : 0 ≤ ε_E)
    (hsel : Real.sqrt (∑ s : QubitVec r, ‖U_prep s 0 - paddedUniformKet M r s‖ ^ 2) ≤ ε_sel)
    (hEc_err : ∀ i, ‖zeroBlock (U_Ec i) - (1 - E i).mat‖ ≤ ε_E) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    ‖zeroBlock (finiteQubitLCU_C U_prep U_Ec) - (1 - P).mat‖ ≤ 2 * ε_sel + ε_E := by
  intro P
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  -- Norm-squared of column 0 of `U_prep` equals 1
  have hprep_norm_sq : ∑ s : QubitVec r, ‖U_prep s 0‖ ^ 2 = 1 := by
    have hUU := congrFun₂ ((Matrix.mem_unitaryGroup_iff').mp hU_prep) 0 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, ↓reduceIte] at hUU
    have hre := congrArg Complex.re hUU
    simp only [Complex.re_sum, Complex.one_re] at hre
    refine (Finset.sum_congr rfl fun s _ => ?_).trans hre
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hunif_norm_sq : ∑ s : QubitVec r, ‖paddedUniformKet M r s‖ ^ 2 = 1 :=
    paddedUniformKet_norm_sq hM hMr
  -- Express `(1 - P).mat` as sum over `s : QubitVec r` weighted by `‖paddedUniformKet M r s‖ ^ 2`
  let tgt : QubitVec r → Matrix d d ℂ := fun s =>
    if h : pilotQubitVecToNat s < M then (1 - E ⟨pilotQubitVecToNat s, h⟩).mat else 1
  let act : QubitVec r → Matrix d d ℂ := fun s =>
    if h : pilotQubitVecToNat s < M then zeroBlock (U_Ec ⟨pilotQubitVecToNat s, h⟩) else 1
  have hC_eq : (1 - P).mat =
      ∑ s : QubitVec r, ((‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ) • tgt s := by
    have h1P : (1 - P).mat = (((M : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin M, (1 - E i).mat := by
      dsimp only [P]
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
        HermitianMat.mat_finset_sum]
      have hsub : ∑ i : Fin M, (1 - E i).mat = ∑ i : Fin M, ((1 : Matrix d d ℂ) - (E i).mat) :=
        Finset.sum_congr rfl fun i _ => by rw [HermitianMat.mat_sub, HermitianMat.mat_one]
      have hMneC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ M, smul_sub, smul_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast, inv_mul_cancel₀ hMneC, one_smul]
      ext a b; simp [Complex.real_smul]
    rw [h1P]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : QubitVec r => pilotQubitVecToNat s < M)]
    have hzero : ∑ s ∈ Finset.univ.filter (fun s : QubitVec r => ¬ pilotQubitVecToNat s < M),
        ((‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ) • tgt s = 0 :=
      Finset.sum_eq_zero fun s hs => by
        simp [paddedUniformKet, paddedUniformVec, (Finset.mem_filter.mp hs).2]
    rw [hzero, add_zero, Finset.smul_sum]
    symm
    refine Finset.sum_bij (fun s hs => ⟨pilotQubitVecToNat s, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab; exact qubitVecToNat_injective (congrArg Fin.val hab)
    · intro i _
      refine ⟨pilotNatToQubitVec r i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [pilotQubitVecToNat_natToQubitVec r i.val (lt_of_lt_of_le i.isLt hMr)]; exact i.isLt
      · apply Fin.ext; exact pilotQubitVecToNat_natToQubitVec r i.val (lt_of_lt_of_le i.isLt hMr)
    · intro s hs
      have hlt : pilotQubitVecToNat s < M := (Finset.mem_filter.mp hs).2
      dsimp only [tgt]
      rw [dite_eq_left hlt]
      congr 1
      simp only [paddedUniformKet, paddedUniformVec, hlt, ↓reduceIte, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hMpos.le]
  rw [finiteQubitLCU_C_zeroBlock, hC_eq]
  -- Split `∑ p_s • act s - ∑ q_s • tgt s = ∑ p_s • (act s - tgt s) + ∑ (p_s - q_s) • tgt s`
  have hsplit :
      (∑ s : QubitVec r, ((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) • act s) -
      (∑ s : QubitVec r, ((‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ) • tgt s) =
      (∑ s : QubitVec r, ((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) • (act s - tgt s)) +
      (∑ s : QubitVec r, ((((‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ)) • tgt s)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  rw [hsplit]
  have hnorm_tgt : ∀ s : QubitVec r, ‖tgt s‖ ≤ 1 := fun s => by
    dsimp only [tgt]
    split_ifs with hlt
    · exact herm_opNorm_le_one_of_bounds (1 - E ⟨pilotQubitVecToNat s, hlt⟩)
        (sub_nonneg.mpr (hE1 _)) (sub_le_self 1 (hE0 _))
    · by_cases hne : Nonempty d
      · have : Nonempty d := hne
        rw [show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from Matrix.diagonal_one.symm,
          Matrix.l2_opNorm_diagonal]
        simp
      · rw [not_nonempty_iff] at hne
        have : (1 : Matrix d d ℂ) = 0 := Matrix.ext fun i => isEmptyElim i
        simp [this]
  have hpart1 : ‖∑ s : QubitVec r, ((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) • (act s - tgt s)‖ ≤ ε_E := by
    calc ‖∑ s : QubitVec r, ((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) • (act s - tgt s)‖
        ≤ ∑ s : QubitVec r, ‖((‖U_prep s 0‖ ^ 2 : ℝ) : ℂ) • (act s - tgt s)‖ := norm_sum_le _ _
      _ ≤ ∑ s : QubitVec r, ‖U_prep s 0‖ ^ 2 * ε_E := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          dsimp only [act, tgt]
          split_ifs with hlt
          · exact hEc_err ⟨pilotQubitVecToNat s, hlt⟩
          · simp [hεE_nn]
      _ = (∑ s : QubitVec r, ‖U_prep s 0‖ ^ 2) * ε_E := (Finset.sum_mul _ _ _).symm
      _ = ε_E := by rw [hprep_norm_sq, one_mul]
  -- Bound `∑ |‖a_s‖^2 - ‖b_s‖^2| ≤ 2 * ‖a - b‖₂` via Cauchy-Schwarz
  have hpart2 : ‖∑ s : QubitVec r,
      (((‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ)) • tgt s‖ ≤ 2 * ε_sel := by
    have hl1 : ∑ s : QubitVec r, |‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2| ≤ 2 * ε_sel := by
      let δs : QubitVec r → ℝ := fun s => ‖U_prep s 0 - paddedUniformKet M r s‖
      let ss : QubitVec r → ℝ := fun s => ‖U_prep s 0‖ + ‖paddedUniformKet M r s‖
      have hpt : ∀ s : QubitVec r,
          |‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2| ≤ δs s * ss s := fun s => by
        have hfac : ‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2 =
            (‖U_prep s 0‖ - ‖paddedUniformKet M r s‖) * ss s := by dsimp only [ss]; ring
        rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ δs ss
      have hss_sq : ∑ s : QubitVec r, (ss s) ^ 2 ≤ 4 := by
        have hpt2 : ∀ s : QubitVec r,
            (ss s) ^ 2 ≤ 2 * (‖U_prep s 0‖ ^ 2 + ‖paddedUniformKet M r s‖ ^ 2) := fun s => by
          dsimp only [ss]; nlinarith [sq_nonneg (‖U_prep s 0‖ - ‖paddedUniformKet M r s‖)]
        calc ∑ s : QubitVec r, (ss s) ^ 2
            ≤ ∑ s : QubitVec r, 2 * (‖U_prep s 0‖ ^ 2 + ‖paddedUniformKet M r s‖ ^ 2) :=
              Finset.sum_le_sum fun s _ => hpt2 s
          _ = 2 * ((∑ s : QubitVec r, ‖U_prep s 0‖ ^ 2) + (∑ s : QubitVec r, ‖paddedUniformKet M r s‖ ^ 2)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = 4 := by rw [hprep_norm_sq, hunif_norm_sq]; norm_num
      have hsum_nn : 0 ≤ ∑ s : QubitVec r, δs s * ss s :=
        Finset.sum_nonneg fun s _ => mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have hδ_sq_nn : 0 ≤ ∑ s : QubitVec r, (δs s) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_le : (∑ s : QubitVec r, δs s * ss s) ^ 2 ≤ (2 * Real.sqrt (∑ s : QubitVec r, (δs s) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hδ_sq_nn]
        calc (∑ s : QubitVec r, δs s * ss s) ^ 2
            ≤ (∑ s : QubitVec r, (δs s) ^ 2) * (∑ s : QubitVec r, (ss s) ^ 2) := hcs
          _ ≤ (∑ s : QubitVec r, (δs s) ^ 2) * 4 := mul_le_mul_of_nonneg_left hss_sq hδ_sq_nn
          _ = 2 ^ 2 * ∑ s : QubitVec r, (δs s) ^ 2 := by ring
      have h1 : ∑ s : QubitVec r, δs s * ss s ≤ 2 * Real.sqrt (∑ s : QubitVec r, (δs s) ^ 2) := by
        nlinarith [Real.sqrt_nonneg (∑ s : QubitVec r, (δs s) ^ 2)]
      exact (Finset.sum_le_sum fun s _ => hpt s).trans (h1.trans (by linarith))
    calc ‖∑ s : QubitVec r, (((‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ)) • tgt s‖
        ≤ ∑ s : QubitVec r, ‖(((‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2 : ℝ) : ℂ)) • tgt s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s : QubitVec r, |‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2| := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [abs_nonneg (‖U_prep s 0‖ ^ 2 - ‖paddedUniformKet M r s‖ ^ 2), hnorm_tgt s]
      _ ≤ 2 * ε_sel := hl1
  exact (norm_add_le _ _).trans (by linarith)

/-- Lift a per-observable unitary `U_E i ∈ U(A × d)` to `(QubitVec r × A) × d` acting as
    identity on the `r`-qubit selector register. -/
def padUE_sel {r : ℕ} {A d : Type} [DecidableEq (QubitVec r)]
    (U_E : Matrix (A × d) (A × d) ℂ) :
    Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then U_E (p.1.2, p.2) (q.1.2, q.2) else 0

lemma padUE_sel_unitary {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Fintype d] [DecidableEq d]
    (U_E : Matrix (A × d) (A × d) ℂ) (hUE : U_E ∈ Matrix.unitaryGroup (A × d) ℂ) :
    padUE_sel (r := r) U_E ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ := by
  have hUU := (Matrix.mem_unitaryGroup_iff').mp hUE
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨⟨s₁, a₁⟩, x₁⟩ ⟨⟨s₂, a₂⟩, x₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    padUE_sel, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [Finset.sum_eq_single s₁]
    · simp only [↓reduceIte, true_and]
      have hxy := congrFun₂ hUU (a₁, x₁) (a₂, x₂)
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq] using hxy
    · intro s _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  · have hne : ¬ ((s₁ = s₂ ∧ a₁ = a₂) ∧ x₁ = x₂) := fun h => hs h.1.1
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases h1 : s = s₁
    · have h2 : s ≠ s₂ := fun h => hs (h1.symm.trans h); simp [h2]
    · simp [h1]

lemma padUE_sel_zeroBlock {r : ℕ} {A d : Type} [Zero A]
    (U_E : Matrix (A × d) (A × d) ℂ) :
    zeroBlock (padUE_sel (r := r) U_E) = zeroBlock U_E := by
  ext x y
  simp [zeroBlock_apply, padUE_sel]

/-- Finite-qubit reusable-product block encoding of `Q_approx = (zeroBlock U_C) ^ t`. -/
def finiteQubitFilteredQ {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ) :
    Matrix ((ZMod (2 ^ counterBits t) × (QubitVec r × A)) × d)
           ((ZMod (2 ^ counterBits t) × (QubitVec r × A)) × d) ℂ :=
  reusableProdUnitary (m := t) (fun _ : Fin t => U_C)

/-- **Finite-Qubit Filtered Effect Block Encoding (`finiteQubitFilteredQEQ`)**:
    uses the **EXACT SAME** approximate finite-qubit unitary `U_C` on **BOTH** sides of
    `padUE_sel (U_E i)` (`2 * t + 1` reusable-product factors, ZERO extra copies of `QubitVec r × A`). -/
def finiteQubitFilteredQEQ {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ)
    (U_E : Matrix (A × d) (A × d) ℂ) :
    Matrix ((ZMod (2 ^ counterBits (2 * t + 1)) × (QubitVec r × A)) × d)
           ((ZMod (2 ^ counterBits (2 * t + 1)) × (QubitVec r × A)) × d) ℂ :=
  reusableProdUnitary (m := 2 * t + 1)
    (fun idx => if idx.val = t then padUE_sel (r := r) U_E else U_C)

lemma finiteQubitFilteredQ_spec {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ)
    (hUC : U_C ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ) :
    finiteQubitFilteredQ t U_C ∈
      Matrix.unitaryGroup ((ZMod (2 ^ counterBits t) × (QubitVec r × A)) × d) ℂ ∧
    zeroBlock (finiteQubitFilteredQ t U_C) = (zeroBlock U_C) ^ t := by
  refine ⟨reusableProdUnitary_unitary (fun _ => hUC), ?_⟩
  unfold finiteQubitFilteredQ
  rw [reusableProdUnitary_zeroBlock, matFinProd_const]

private lemma matFinProd_middle_factor {d : Type} [Fintype d] [DecidableEq d] :
    ∀ (m : ℕ) (F : Fin m → Matrix d d ℂ) (A B : Matrix d d ℂ) (k : ℕ) (hk : k < m),
      (∀ j : Fin m, j.val ≠ k → F j = A) →
      F ⟨k, hk⟩ = B →
      matFinProd m F = A ^ (m - 1 - k) * B * A ^ k
  | 0, _, _, _, _, hk, _, _ => by omega
  | n + 1, F, A, B, k, hk, hA, hB => by
      dsimp only [matFinProd]
      by_cases hkn : k = n
      · subst hkn
        have hsub0 : k + 1 - 1 - k = 0 := by omega
        rw [hsub0, pow_zero, Matrix.one_mul]
        have hinit : matFinProd k (fun j => F j.castSucc) = A ^ k := by
          have hcongr : (fun j : Fin k => F j.castSucc) = fun _ => A :=
            funext fun j => hA j.castSucc (Nat.ne_of_lt j.isLt)
          rw [hcongr, matFinProd_const]
        have hlast : F (Fin.last k) = B := hB
        rw [hlast, hinit]
      · have hlt : k < n := by omega
        have hlast : F (Fin.last n) = A := hA (Fin.last n) (by simp; omega)
        have ih := matFinProd_middle_factor n (fun j => F j.castSucc) A B k hlt
          (fun j hj => hA j.castSucc hj) hB
        rw [hlast, ih]
        have hsub : n + 1 - 1 - k = (n - 1 - k) + 1 := by omega
        rw [hsub, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

lemma finiteQubitFilteredQEQ_spec {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ)
    (hUC : U_C ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ)
    (U_E : Matrix (A × d) (A × d) ℂ)
    (hUE : U_E ∈ Matrix.unitaryGroup (A × d) ℂ) :
    finiteQubitFilteredQEQ t U_C U_E ∈
      Matrix.unitaryGroup ((ZMod (2 ^ counterBits (2 * t + 1)) × (QubitVec r × A)) × d) ℂ ∧
    zeroBlock (finiteQubitFilteredQEQ t U_C U_E) =
      (zeroBlock U_C) ^ t * zeroBlock U_E * (zeroBlock U_C) ^ t := by
  refine ⟨reusableProdUnitary_unitary (fun idx => by
    split_ifs
    · exact padUE_sel_unitary U_E hUE
    · exact hUC), ?_⟩
  unfold finiteQubitFilteredQEQ
  rw [reusableProdUnitary_zeroBlock]
  have hmid := matFinProd_middle_factor (2 * t + 1)
    (fun idx : Fin (2 * t + 1) =>
      zeroBlock (if idx.val = t then padUE_sel (r := r) U_E else U_C))
    (zeroBlock U_C) (zeroBlock U_E) t (by omega)
    (fun j hj => by simp [hj])
    (by simp [padUE_sel_zeroBlock])
  rw [show 2 * t + 1 - 1 - t = t by omega] at hmid
  exact hmid

lemma finiteQubitFilteredQEQ_isHermitian {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ)
    (hUC : U_C ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ)
    (U_E : Matrix (A × d) (A × d) ℂ)
    (hUE : U_E ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hCH : (zeroBlock U_C).IsHermitian) (hEH : (zeroBlock U_E).IsHermitian) :
    (zeroBlock (finiteQubitFilteredQEQ t U_C U_E)).IsHermitian := by
  rw [(finiteQubitFilteredQEQ_spec t U_C hUC U_E hUE).2]
  have hpowH : ((zeroBlock U_C) ^ t)ᴴ = (zeroBlock U_C) ^ t := by
    induction t with
    | zero => simp
    | succ m ih =>
        rw [pow_succ', Matrix.conjTranspose_mul, ih, hCH.eq, ← pow_succ, ← pow_succ']
  show ((zeroBlock U_C) ^ t * zeroBlock U_E * (zeroBlock U_C) ^ t)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hpowH, hEH.eq, Matrix.mul_assoc]

/-- **Filtered-Effect Perturbation Bound on BOTH Sides (`finiteQubitFilteredQEQ_err_le`)**:
    if `‖zeroBlock U_C - C.mat‖ ≤ δ_C` and `‖zeroBlock U_E - E.mat‖ ≤ ε_E` (with `0 ≤ C, E ≤ 1`),
    then the approximate filtered effect `(zeroBlock U_C)^t * zeroBlock U_E * (zeroBlock U_C)^t`
    satisfies **`‖zeroBlock (finiteQubitFilteredQEQ t U_C U_E) - C^t E C^t‖ ≤ 2 * t * δ_C + ε_E`**! -/
theorem finiteQubitFilteredQEQ_err_le {r : ℕ} {A d : Type}
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (t : ℕ) (C E : HermitianMat d ℂ)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ 1)
    (U_C : Matrix ((QubitVec r × A) × d) ((QubitVec r × A) × d) ℂ)
    (hUC : U_C ∈ Matrix.unitaryGroup ((QubitVec r × A) × d) ℂ)
    (U_E : Matrix (A × d) (A × d) ℂ)
    (hUE : U_E ∈ Matrix.unitaryGroup (A × d) ℂ)
    {δ_C ε_E : ℝ}
    (hδC : ‖zeroBlock U_C - C.mat‖ ≤ δ_C) (hεE : ‖zeroBlock U_E - E.mat‖ ≤ ε_E) :
    ‖zeroBlock (finiteQubitFilteredQEQ t U_C U_E) - (C.mat ^ t * E.mat * C.mat ^ t)‖ ≤
      2 * (t : ℝ) * δ_C + ε_E := by
  rw [(finiteQubitFilteredQEQ_spec t U_C hUC U_E hUE).2]
  set Ac := zeroBlock U_C
  set Ae := zeroBlock U_E
  have hAc1 : ‖Ac‖ ≤ 1 := zeroBlock_norm_le_one hUC
  have hAe1 : ‖Ae‖ ≤ 1 := zeroBlock_norm_le_one hUE
  have hCnorm : ‖C.mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds C hC0 hC1
  have hEnorm : ‖E.mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds E hE0 hE1
  have hδC_nn : 0 ≤ δ_C := le_trans (norm_nonneg _) hδC
  have hεE_nn : 0 ≤ ε_E := le_trans (norm_nonneg _) hεE
  have hpow_le_one : ∀ (X : Matrix d d ℂ), ‖X‖ ≤ 1 → ∀ m : ℕ, ‖X ^ m‖ ≤ 1 := by
    intro X hX m
    induction m with
    | zero =>
        by_cases hne : Nonempty d
        · have : Nonempty d := hne
          rw [pow_zero, show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
            Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
          simp
        · rw [not_nonempty_iff] at hne
          have : (1 : Matrix d d ℂ) = 0 := Matrix.ext fun i => isEmptyElim i
          simp [this]
    | succ k ih =>
        rw [pow_succ']
        exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg X, norm_nonneg (X ^ k), ih])
  have hAct1 : ‖Ac ^ t‖ ≤ 1 := hpow_le_one Ac hAc1 t
  have hCt1 : ‖C.mat ^ t‖ ≤ 1 := hpow_le_one C.mat hCnorm t
  have hpow_err : ‖Ac ^ t - C.mat ^ t‖ ≤ (t : ℝ) * δ_C :=
    mat_pow_sub_norm_le Ac C.mat hAc1 hCnorm hδC t
  have hsplit : Ac ^ t * Ae * Ac ^ t - C.mat ^ t * E.mat * C.mat ^ t =
      (Ac ^ t - C.mat ^ t) * Ae * Ac ^ t +
      C.mat ^ t * (Ae - E.mat) * Ac ^ t +
      C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t) := by
    noncomm_ring
  rw [hsplit]
  have ht1 : ‖(Ac ^ t - C.mat ^ t) * Ae * Ac ^ t‖ ≤ (t : ℝ) * δ_C := by
    calc ‖(Ac ^ t - C.mat ^ t) * Ae * Ac ^ t‖
        ≤ ‖(Ac ^ t - C.mat ^ t) * Ae‖ * ‖Ac ^ t‖ := norm_mul_le _ _
      _ ≤ (‖Ac ^ t - C.mat ^ t‖ * ‖Ae‖) * ‖Ac ^ t‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((t : ℝ) * δ_C * 1) * 1 := by
          have htδ : 0 ≤ (t : ℝ) * δ_C := mul_nonneg (Nat.cast_nonneg t) hδC_nn
          exact mul_le_mul (mul_le_mul hpow_err hAe1 (norm_nonneg _) htδ) hAct1 (norm_nonneg _) (by positivity)
      _ = (t : ℝ) * δ_C := by ring
  have ht2 : ‖C.mat ^ t * (Ae - E.mat) * Ac ^ t‖ ≤ ε_E := by
    calc ‖C.mat ^ t * (Ae - E.mat) * Ac ^ t‖
        ≤ ‖C.mat ^ t * (Ae - E.mat)‖ * ‖Ac ^ t‖ := norm_mul_le _ _
      _ ≤ (‖C.mat ^ t‖ * ‖Ae - E.mat‖) * ‖Ac ^ t‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ε_E) * 1 :=
          mul_le_mul (mul_le_mul hCt1 hεE (norm_nonneg _) zero_le_one) hAct1 (norm_nonneg _) (by positivity)
      _ = ε_E := by ring
  have ht3 : ‖C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t)‖ ≤ (t : ℝ) * δ_C := by
    calc ‖C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t)‖
        ≤ ‖C.mat ^ t * E.mat‖ * ‖Ac ^ t - C.mat ^ t‖ := norm_mul_le _ _
      _ ≤ (‖C.mat ^ t‖ * ‖E.mat‖) * ‖Ac ^ t - C.mat ^ t‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * ((t : ℝ) * δ_C) :=
          mul_le_mul (mul_le_mul hCt1 hEnorm (norm_nonneg _) zero_le_one) hpow_err (norm_nonneg _) (by positivity)
      _ = (t : ℝ) * δ_C := by ring
  calc ‖(Ac ^ t - C.mat ^ t) * Ae * Ac ^ t + C.mat ^ t * (Ae - E.mat) * Ac ^ t +
        C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t)‖
      ≤ ‖(Ac ^ t - C.mat ^ t) * Ae * Ac ^ t + C.mat ^ t * (Ae - E.mat) * Ac ^ t‖ +
        ‖C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t)‖ := norm_add_le _ _
    _ ≤ (‖(Ac ^ t - C.mat ^ t) * Ae * Ac ^ t‖ + ‖C.mat ^ t * (Ae - E.mat) * Ac ^ t‖) +
        ‖C.mat ^ t * E.mat * (Ac ^ t - C.mat ^ t)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((t : ℝ) * δ_C + ε_E) + (t : ℝ) * δ_C := by linarith
    _ = 2 * (t : ℝ) * δ_C + ε_E := by ring

/-! ### 2B. Approximate Pilot First-Failure Law & TV Perturbation Bound -/

/-- Exact matrix expression for the `j`-th POVM element of `seqZeroCheckPOVM U hU hX` in terms of
    `A = zeroBlock U` (valid for ANY unitary `U`, including approximate / padded `finiteQubitLCU_C`!). -/
lemma seqZeroCheckPOVM_mats_eq {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {X : ℕ} (hX : 1 ≤ X) (j : Fin X) :
    ((seqZeroCheckPOVM U hU hX).mats j).mat =
      if j.val + 1 < X then
        ((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val -
        ((zeroBlock U) ^ (j.val + 1))ᴴ * (zeroBlock U) ^ (j.val + 1)
      else
        ((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val := by
  split_ifs with hj
  · have hL : ((seqZeroCheckPOVM U hU hX).mats j).mat =
        ∑ a ∈ Finset.univ.filter (fun a : A_anc => a ≠ 0),
          (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ *
            (blockEncKraus U a * (zeroBlock U) ^ j.val) := by
      simp [seqZeroCheckPOVM, hj]
    rw [hL]
    have hpull :
        ∑ a ∈ Finset.univ.filter (fun a : A_anc => a ≠ 0),
          (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ *
            (blockEncKraus U a * (zeroBlock U) ^ j.val) =
        ((zeroBlock U) ^ j.val)ᴴ *
          (∑ a ∈ Finset.univ.filter (fun a : A_anc => a ≠ 0),
            (blockEncKraus U a)ᴴ * blockEncKraus U a) *
          (zeroBlock U) ^ j.val := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hpull, blockEncKraus_nonzero_sum U hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    congr 1
    rw [pow_succ', Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · simp [seqZeroCheckPOVM, hj]

/-- **First-Failure Law of `seqZeroCheckPOVM`** for ANY approximate finite-qubit block encoding `U`:
    for every `j < X - 1`, `Pr(first failure = j) = Re Tr((A^j)† A^j ω) - Re Tr((A^{j+1})† A^{j+1} ω)`,
    and for `j = X - 1`, `Pr(survive to X - 1) = Re Tr((A^{X-1})† A^{X-1} ω)`. -/
theorem seqZeroCheckPOVM_firstFailure_law {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc]
    [Zero A_anc] [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {X : ℕ} (hX : 1 ≤ X) (ω : MState d) (j : Fin X) :
    ((seqZeroCheckPOVM U hU hX).measure ω j : ℝ) =
      if j.val + 1 < X then
        ((((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val) * ω.m).trace.re -
        ((((zeroBlock U) ^ (j.val + 1))ᴴ * (zeroBlock U) ^ (j.val + 1)) * ω.m).trace.re
      else
        ((((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val) * ω.m).trace.re := by
  change ((((seqZeroCheckPOVM U hU hX).mats j).mat) * ω.m).trace.re = _
  rw [seqZeroCheckPOVM_mats_eq U hU hX j]
  split_ifs
  · rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  · rfl

/-- Single-step keep-going (outcome `0`) Kraus map on retained data `d` with ONE recycled ancilla
    `A_anc`: applies `U` to `|0⟩⟨0| ⊗ ρ` and observes `A_anc = 0` (leaving `A_anc` already in `|0⟩`
    ready for immediate reuse!). -/
def pilotZeroStepMap {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  zeroBlock U * ρ * (zeroBlock U)ᴴ

/-- Single-step early-stop (outcome `a ≠ 0`) Kraus map on retained data `d`:
    applies `U` to `|0⟩⟨0| ⊗ ρ`, observes any nonzero `a ≠ 0` on `A_anc`, immediately discards/resets
    `A_anc` (tracing over all `a ≠ 0`), and stops. -/
def pilotFailStopMap {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : A_anc => a ≠ 0),
    blockEncKraus U a * ρ * (blockEncKraus U a)ᴴ

/-- **Operational Sequential Measure-and-Reset Early-Stop Pilot State (`seqPilotResetState`)**:
    executes ONE recycled ancilla register `A_anc` sequentially on retained data `ρ`:
    - Iterates `pilotZeroStepMap U` exactly `j.val` times (measuring `0` and reusing `A_anc`),
    - If `j.val + 1 < X`, applies `pilotFailStopMap U` (first nonzero outcome `a ≠ 0` → immediate
      early stop & ancilla discard),
    - If `j.val + 1 = X`, stops immediately after `X - 1` zero outcomes. -/
def seqPilotResetState {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) {X : ℕ} (j : Fin X) (ρ : Matrix d d ℂ) :
    Matrix d d ℂ :=
  let afterZeros : Matrix d d ℂ := (pilotZeroStepMap U)^[j.val] ρ
  if j.val + 1 < X then pilotFailStopMap U afterZeros else afterZeros

private lemma pilotZeroStepMap_iterate {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (ρ : Matrix d d ℂ) :
    ∀ k : ℕ, (pilotZeroStepMap U)^[k] ρ = (zeroBlock U) ^ k * ρ * ((zeroBlock U) ^ k)ᴴ
  | 0 => by simp only [Function.iterate_zero_apply, pow_zero, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  | k + 1 => by
      rw [Function.iterate_succ_apply', pilotZeroStepMap_iterate U ρ k]
      unfold pilotZeroStepMap
      rw [pow_succ', Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

/-- **Operational Pilot Equivalence Theorem (`seqPilotResetState_prob_eq_seqZeroCheckPOVM`)**:
    sequentially applying `U` with ONE recycled ancilla `A_anc`, measuring `A_anc`, reusing on `0`,
    and stopping immediately on first `a ≠ 0` reproduces `(seqZeroCheckPOVM U hU hX).measure ω`
    IDENTICALLY! -/
theorem seqPilotResetState_prob_eq_seqZeroCheckPOVM {A_anc d : Type}
    [Fintype A_anc] [DecidableEq A_anc] [Zero A_anc] [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {X : ℕ} (hX : 1 ≤ X) (ω : MState d) (j : Fin X) :
    (seqPilotResetState U j ω.m).trace.re = ((seqZeroCheckPOVM U hU hX).measure ω j : ℝ) := by
  rw [seqZeroCheckPOVM_firstFailure_law U hU hX ω j]
  unfold seqPilotResetState
  dsimp only
  rw [pilotZeroStepMap_iterate]
  split_ifs with hj
  · unfold pilotFailStopMap
    rw [Matrix.trace_sum]
    have htr : ∀ a : A_anc,
        (blockEncKraus U a * ((zeroBlock U) ^ j.val * ω.m * ((zeroBlock U) ^ j.val)ᴴ) *
          (blockEncKraus U a)ᴴ).trace =
        ((((zeroBlock U) ^ j.val)ᴴ * ((blockEncKraus U a)ᴴ * blockEncKraus U a) *
          (zeroBlock U) ^ j.val) * ω.m).trace := fun a => by
      calc (blockEncKraus U a * ((zeroBlock U) ^ j.val * ω.m * ((zeroBlock U) ^ j.val)ᴴ) *
              (blockEncKraus U a)ᴴ).trace
          = ((blockEncKraus U a)ᴴ * (blockEncKraus U a *
              ((zeroBlock U) ^ j.val * ω.m * ((zeroBlock U) ^ j.val)ᴴ))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((((blockEncKraus U a)ᴴ * blockEncKraus U a) * (zeroBlock U) ^ j.val * ω.m) *
              ((zeroBlock U) ^ j.val)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (((zeroBlock U) ^ j.val)ᴴ *
              (((blockEncKraus U a)ᴴ * blockEncKraus U a) * (zeroBlock U) ^ j.val * ω.m)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((((zeroBlock U) ^ j.val)ᴴ * ((blockEncKraus U a)ᴴ * blockEncKraus U a) *
              (zeroBlock U) ^ j.val) * ω.m).trace := by simp only [Matrix.mul_assoc]
    simp_rw [htr]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
      blockEncKraus_nonzero_sum U hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    have hpow : ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U)ᴴ * zeroBlock U) * (zeroBlock U) ^ j.val =
        ((zeroBlock U) ^ (j.val + 1))ᴴ * (zeroBlock U) ^ (j.val + 1) := by
      rw [pow_succ', Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hpow, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  · have htr : ((zeroBlock U) ^ j.val * ω.m * ((zeroBlock U) ^ j.val)ᴴ).trace =
        (((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val * ω.m).trace := by
      calc ((zeroBlock U) ^ j.val * ω.m * ((zeroBlock U) ^ j.val)ᴴ).trace
          = (((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val * ω.m)).trace :=
            Matrix.trace_mul_comm _ _
        _ = (((zeroBlock U) ^ j.val)ᴴ * (zeroBlock U) ^ j.val * ω.m).trace := by
            simp only [Matrix.mul_assoc]
    rw [htr]

/-- **Cumulative First-Failure Probability Law (`p_m = 1 - Tr((A^m)† A^m ω)`)**:
    for every `m < X`, the probability that the pilot fails strictly before step `m` equals
    `1 - Re Tr(((zeroBlock U)^m)† (zeroBlock U)^m ω)`. -/
theorem seqZeroCheckPOVM_cumFailure_law {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc]
    [Zero A_anc] [Fintype d] [DecidableEq d]
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {X : ℕ} (hX : 1 ≤ X) (ω : MState d) (m : ℕ) (hm : m < X) :
    probEvent ((seqZeroCheckPOVM U hU hX).measure ω) (fun j : Fin X => j.val < m) =
      1 - ((((zeroBlock U) ^ m)ᴴ * (zeroBlock U) ^ m) * ω.m).trace.re := by
  let p : ℕ → ℝ := fun r => ((((zeroBlock U) ^ r)ᴴ * (zeroBlock U) ^ r) * ω.m).trace.re
  have hp0 : p 0 = 1 := by
    dsimp only [p]
    rw [pow_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul]
    exact ω.tr
  unfold probEvent
  have hsum_eq :
      ∑ j ∈ Finset.univ.filter (fun j : Fin X => j.val < m),
        ((seqZeroCheckPOVM U hU hX).measure ω j : ℝ) =
      ∑ r ∈ Finset.range m, (p r - p (r + 1)) := by
    refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro a _ b _ hab; exact Fin.ext hab
    · intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      exact ⟨⟨r, lt_trans hrm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩, rfl⟩
    · intro j hj
      have hjm : j.val < m := (Finset.mem_filter.mp hj).2
      rw [seqZeroCheckPOVM_firstFailure_law U hU hX ω j]
      have hjlt : j.val + 1 < X := by omega
      simp only [hjlt, ↓reduceIte]; rfl
  rw [hsum_eq, Finset.sum_range_sub', hp0]

/-- **Approximate Finite-Qubit Pilot TV Perturbation Bound (`seqZeroCheckPOVM_tvDist_le`)**:
    if `‖zeroBlock U - (1 - P).mat‖ ≤ δ_C`, then for EVERY state `ω : MState d`,
    `tvDist ((seqZeroCheckPOVM U hU hX).measure ω) ((pilotStepPOVM P hP0 hP1 hX).measure ω) ≤ X * (X - 1) * δ_C`! -/
theorem seqZeroCheckPOVM_tvDist_le {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc]
    [Zero A_anc] [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {δ_C : ℝ} (hδC : ‖zeroBlock U - (1 - P).mat‖ ≤ δ_C)
    {X : ℕ} (hX : 1 ≤ X) (ω : MState d) :
    tvDist ((seqZeroCheckPOVM U hU hX).measure ω) ((pilotStepPOVM P hP0 hP1 hX).measure ω) ≤
      (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C := by
  set A := zeroBlock U
  set C := (1 - P).mat
  have hA1 : ‖A‖ ≤ 1 := zeroBlock_norm_le_one hU
  have hC1 : ‖C‖ ≤ 1 := herm_opNorm_le_one_of_bounds (1 - P) (sub_nonneg.mpr hP1) (sub_le_self 1 hP0)
  have hδC_nn : 0 ≤ δ_C := le_trans (norm_nonneg _) hδC
  let pA : ℕ → ℝ := fun r => (((A ^ r)ᴴ * A ^ r) * ω.m).trace.re
  let pC : ℕ → ℝ := fun r => (((C ^ r)ᴴ * C ^ r) * ω.m).trace.re
  have hp_diff : ∀ r : ℕ, |pA r - pC r| ≤ 2 * (r : ℝ) * δ_C := fun r => by
    let Hdiff : HermitianMat d ℂ :=
      ⟨(A ^ r)ᴴ * A ^ r - (C ^ r)ᴴ * C ^ r, by
        show ((A ^ r)ᴴ * A ^ r - (C ^ r)ᴴ * C ^ r)ᴴ = _
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]⟩
    have hEq : pA r - pC r = (Hdiff.mat * ω.m).trace.re := by
      change (((A ^ r)ᴴ * A ^ r) * ω.m).trace.re - (((C ^ r)ᴴ * C ^ r) * ω.m).trace.re =
        (((A ^ r)ᴴ * A ^ r - (C ^ r)ᴴ * C ^ r) * ω.m).trace.re
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hEq]
    refine (abs_re_trace_herm_mul_mstate_le Hdiff ω).trans ?_
    change ‖(A ^ r)ᴴ * A ^ r - (C ^ r)ᴴ * C ^ r‖ ≤ 2 * (r : ℝ) * δ_C
    have hsplit : (A ^ r)ᴴ * A ^ r - (C ^ r)ᴴ * C ^ r =
        (A ^ r)ᴴ * (A ^ r - C ^ r) + (A ^ r - C ^ r)ᴴ * C ^ r := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    rw [hsplit]
    have hpow_le_one : ∀ (Y : Matrix d d ℂ), ‖Y‖ ≤ 1 → ∀ m : ℕ, ‖Y ^ m‖ ≤ 1 := by
      intro Y hY m
      induction m with
      | zero =>
          by_cases hne : Nonempty d
          · have : Nonempty d := hne
            rw [pow_zero, show (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
              Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
            simp
          · rw [not_nonempty_iff] at hne
            have : (1 : Matrix d d ℂ) = 0 := Matrix.ext fun i => isEmptyElim i
            simp [this]
      | succ k ih =>
          rw [pow_succ']
          exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Y, norm_nonneg (Y ^ k), ih])
    have hAr1 : ‖(A ^ r)ᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hpow_le_one A hA1 r
    have hCr1 : ‖C ^ r‖ ≤ 1 := hpow_le_one C hC1 r
    have hperr : ‖A ^ r - C ^ r‖ ≤ (r : ℝ) * δ_C := mat_pow_sub_norm_le A C hA1 hC1 hδC r
    have hperrH : ‖(A ^ r - C ^ r)ᴴ‖ ≤ (r : ℝ) * δ_C := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact hperr
    have ht1 : ‖(A ^ r)ᴴ * (A ^ r - C ^ r)‖ ≤ (r : ℝ) * δ_C :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (A ^ r)ᴴ, norm_nonneg (A ^ r - C ^ r)])
    have ht2 : ‖(A ^ r - C ^ r)ᴴ * C ^ r‖ ≤ (r : ℝ) * δ_C :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (A ^ r - C ^ r)ᴴ, norm_nonneg (C ^ r)])
    exact (norm_add_le _ _).trans (by linarith)
  have hideal_meas : ∀ j : Fin X,
      ((pilotStepPOVM P hP0 hP1 hX).measure ω j : ℝ) =
      if j.val + 1 < X then pC j.val - pC (j.val + 1) else pC j.val := fun j => by
    have hpowH : ∀ r : ℕ, (C ^ r)ᴴ = C ^ r := fun r => (hermPow (1 - P) r).H.eq
    have hsq : ∀ r : ℕ, (C ^ r)ᴴ * C ^ r = C ^ (2 * r) := fun r => by
      rw [hpowH r, ← pow_add, two_mul]
    change (((pilotStepPOVM P hP0 hP1 hX).mats j).mat * ω.m).trace.re = _
    dsimp only [pilotStepPOVM]
    split_ifs with hj
    · rw [HermitianMat.mat_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
      dsimp only [pC]; rw [hsq j.val, hsq (j.val + 1)]; rfl
    · dsimp only [pC]; rw [hsq j.val]; rfl
  unfold tvDist
  have hsum_le :
      ∑ j : Fin X, |((seqZeroCheckPOVM U hU hX).measure ω j : ℝ) -
                    ((pilotStepPOVM P hP0 hP1 hX).measure ω j : ℝ)| ≤
      ∑ j : Fin X, (if j.val + 1 < X then |pA j.val - pC j.val| + |pA (j.val + 1) - pC (j.val + 1)|
                    else |pA j.val - pC j.val|) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [seqZeroCheckPOVM_firstFailure_law U hU hX ω j, hideal_meas j]
    split_ifs
    · have hrew : (pA j.val - pA (j.val + 1)) - (pC j.val - pC (j.val + 1)) =
          (pA j.val - pC j.val) + (-(pA (j.val + 1) - pC (j.val + 1))) := by ring
      change |(pA j.val - pA (j.val + 1)) - (pC j.val - pC (j.val + 1))| ≤ _
      rw [hrew]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    · exact le_rfl
  have hbound_each :
      ∑ j : Fin X, (if j.val + 1 < X then |pA j.val - pC j.val| + |pA (j.val + 1) - pC (j.val + 1)|
                    else |pA j.val - pC j.val|) ≤
      ∑ j : Fin X, (if j.val + 1 < X then 2 * (j.val : ℝ) * δ_C + 2 * ((j.val + 1 : ℕ) : ℝ) * δ_C
                    else 2 * (j.val : ℝ) * δ_C) :=
    Finset.sum_le_sum fun j _ => by
      split_ifs
      · exact add_le_add (hp_diff j.val) (hp_diff (j.val + 1))
      · exact hp_diff j.val
  have hrange_sum : ∀ m : ℕ, 2 * (∑ r ∈ Finset.range m, (r : ℝ)) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases k with
        | zero => simp
        | succ k' =>
            simp only [Nat.add_sub_cancel]
            push_cast
            ring
  have hsum_all :
      ∑ j : Fin X, (if j.val + 1 < X then 2 * (j.val : ℝ) * δ_C + 2 * ((j.val + 1 : ℕ) : ℝ) * δ_C
                    else 2 * (j.val : ℝ) * δ_C) =
      2 * ((X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C) := by
    have hsplit_sum :
        ∑ j : Fin X, (if j.val + 1 < X then 2 * (j.val : ℝ) * δ_C + 2 * ((j.val + 1 : ℕ) : ℝ) * δ_C
                      else 2 * (j.val : ℝ) * δ_C) =
        (∑ j : Fin X, 2 * (j.val : ℝ) * δ_C) +
        (∑ j : Fin X, if j.val + 1 < X then 2 * ((j.val + 1 : ℕ) : ℝ) * δ_C else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have hs1 : ∑ j : Fin X, 2 * (j.val : ℝ) * δ_C = (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C := by
      rw [Fin.sum_univ_eq_sum_range (fun r => 2 * (r : ℝ) * δ_C)]
      have hfac : ∑ r ∈ Finset.range X, 2 * (r : ℝ) * δ_C = (2 * ∑ r ∈ Finset.range X, (r : ℝ)) * δ_C := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hrange_sum X]
    have hs2 : (∑ j : Fin X, if j.val + 1 < X then 2 * ((j.val + 1 : ℕ) : ℝ) * δ_C else 0) =
        (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C := by
      rw [Fin.sum_univ_eq_sum_range (fun r => if r + 1 < X then 2 * ((r + 1 : ℕ) : ℝ) * δ_C else 0)]
      have hX_split : X = (X - 1) + 1 := by omega
      have hsum_eq :
          (∑ r ∈ Finset.range X, if r + 1 < X then 2 * ((r + 1 : ℕ) : ℝ) * δ_C else 0) =
          ∑ r ∈ Finset.range (X - 1), 2 * ((r + 1 : ℕ) : ℝ) * δ_C := by
        conv_lhs => rw [hX_split, Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hlt : r + 1 < X - 1 + 1 := by have := Finset.mem_range.mp hr; omega
        simp [hlt]
      rw [hsum_eq]
      have hshift : ∑ r ∈ Finset.range (X - 1), 2 * ((r + 1 : ℕ) : ℝ) * δ_C =
          ∑ r ∈ Finset.range X, 2 * (r : ℝ) * δ_C := by
        conv_rhs => rw [hX_split, Finset.sum_range_succ']
        simp
      rw [hshift]
      have hfac : ∑ r ∈ Finset.range X, 2 * (r : ℝ) * δ_C = (2 * ∑ r ∈ Finset.range X, (r : ℝ)) * δ_C := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hrange_sum X]
    rw [hsplit_sum, hs1, hs2]; ring
  calc (1 / 2 : ℝ) * ∑ j : Fin X,
          |((seqZeroCheckPOVM U hU hX).measure ω j : ℝ) -
           ((pilotStepPOVM P hP0 hP1 hX).measure ω j : ℝ)|
      ≤ (1 / 2 : ℝ) * (2 * ((X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C)) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans (hbound_each.trans hsum_all.le)) (by norm_num)
    _ = (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C := by ring

/-- **Approximate Finite-Qubit Order-Statistic Pilot TV Bound (`pilotOrderStat_approx_tvDist_le`)**:
    running `H = 4096 * (1 + k_q)` independent approximate finite-qubit pilot steps and selecting
    the `(1 + H / 1024)`-th order statistic via the ACTUAL computable Word-RAM controller
    `ramPilotOrderStat` matches `pilotOrderStatProto` within **`H * X * (X - 1) * δ_C`**! -/
theorem pilotOrderStat_approx_tvDist_le {A_anc d : Type} [Fintype A_anc] [DecidableEq A_anc]
    [Zero A_anc] [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (U : Matrix (A_anc × d) (A_anc × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A_anc × d) ℂ)
    {δ_C : ℝ} (hδC : ‖zeroBlock U - (1 - P).mat‖ ≤ δ_C)
    {X : ℕ} (hX : 1 ≤ X) (k_q : ℕ) (ω : MState d) :
    let H : ℕ := 4096 * (1 + k_q)
    let μ_approx : ProbDistribution (Fin X) :=
      probMap (fun samples => (ramPilotOrderStat k_q X hX samples).val)
        (probProdPi (fun _ : Fin H => (seqZeroCheckPOVM U hU hX).measure ω))
    let μ_ideal : ProbDistribution (Fin X) :=
      probMap (kthOrderStat hX (1 + H / 1024))
        (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP0 hP1 hX).measure ω))
    tvDist μ_approx μ_ideal ≤ (H : ℝ) * (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C := by
  intro H μ_approx μ_ideal
  have hfun : (fun samples : Fin H → Fin X => (ramPilotOrderStat k_q X hX samples).val) =
      kthOrderStat hX (1 + H / 1024) :=
    funext (ramPilotOrderStat_eq_kthOrderStat k_q X hX)
  dsimp only [μ_approx, μ_ideal]
  rw [hfun]
  refine (tvDist_probMap_le _ _ _).trans ?_
  refine (tvDist_probProdPi_fin_le _ _).trans ?_
  refine (Finset.sum_le_sum fun _ _ => seqZeroCheckPOVM_tvDist_le P hP0 hP1 U hU hδC hX ω).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FiniteQubitSelectorAndPilot

/-! ## Section 3: Sequential Measure-Discard-Reset Machine While Retaining Data & Exact Joint Record Law -/

section SequentialMeasureDiscardReset

open scoped Matrix.Norms.L2Operator

/-- Single-slot Kraus operator `⟨w, o| S` on the retained data register `d` for workspace outcome
    `w : W` and measured bin outcome `o : P` of a slot isometry `S : d → (W × P) × d`. -/
def slotKrausOfIso {W P d : Type} (S : Matrix ((W × P) × d) d ℂ) (w : W) (o : P) :
    Matrix d d ℂ :=
  Matrix.of fun x y => S ((w, o), x) y

/-- **Single-Slot Measure-`P`-and-Discard-`W` Quantum Operation (`slotDiscardResetMap`)**:
    given the retained data state `ρ` on `d`, applies slot isometry `S` (using fresh `|0_W⟩|0_P⟩`),
    measures `P` obtaining outcome `o`, **discards (partial-traces over) ALL workspace states `w : W`**
    (honestly keeping ALL leakage `w ≠ 0`!), resets `W` and `P`, and returns the unnormalized
    retained post-measurement state on `d`! -/
def slotDiscardResetMap {W P d : Type} [Fintype W] [Fintype d]
    (S : Matrix ((W × P) × d) d ℂ) (o : P) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ w : W, slotKrausOfIso S w o * ρ * (slotKrausOfIso S w o)ᴴ

/-- **Sequential `L`-Slot Measure-Discard-Reset Execution (`seqDiscardResetState`)**:
    runs slots `0, 1, ..., L - 1` sequentially on ONE retained data register `d` while discarding
    and resetting the recycled `(W, P)` workspace after EVERY slot, recording classical outcomes `o`. -/
def seqDiscardResetState {W P d : Type} [Fintype W] [Fintype d] :
    (L : ℕ) → (Fin L → Matrix ((W × P) × d) d ℂ) → (Fin L → P) → Matrix d d ℂ → Matrix d d ℂ
  | 0, _, _, ρ => ρ
  | L + 1, S, o, ρ =>
      slotDiscardResetMap (S (Fin.last L)) (o (Fin.last L))
        (seqDiscardResetState L (fun t => S t.castSucc) (Fin.init o) ρ)

/-- **Fundamental Sequential-Reset vs Deferred-Stinespring Partial-Trace Identity**:
    for EVERY `L`, EVERY slot sequence `S` (including arbitrary workspace leakage into `w ≠ 0`!),
    EVERY classical record `o : Fin L → P`, and EVERY input density matrix `ρ`, sequential
    measure-discard-reset on ONE recycled workspace produces the **EXACT SAME** post-measurement
    data state as partial-tracing `Fin L → W` in the deferred-measurement `seqIso` model! -/
theorem seqDiscardResetState_eq_deferred_partialTrace {W P d : Type}
    [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype d] [DecidableEq d] :
    ∀ (L : ℕ) (S : Fin L → Matrix ((W × P) × d) d ℂ) (o : Fin L → P) (ρ : Matrix d d ℂ),
      seqDiscardResetState L S o ρ =
        ∑ w_hist : Fin L → W,
          (Matrix.of fun x y => seqIso L S (fun t => (w_hist t, o t), x) y) * ρ *
          (Matrix.of fun x y => seqIso L S (fun t => (w_hist t, o t), x) y)ᴴ
  | 0, S, o, ρ => by
      simp only [seqDiscardResetState]
      rw [Fintype.sum_unique]
      have hK1 : (Matrix.of fun x y : d =>
          seqIso 0 S (fun t => ((default : Fin 0 → W) t, o t), x) y) = 1 := by
        ext x y; simp [seqIso, Matrix.one_apply]
      rw [hK1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | L + 1, S, o, ρ => by
      simp only [seqDiscardResetState]
      rw [seqDiscardResetState_eq_deferred_partialTrace L (fun t => S t.castSucc) (Fin.init o) ρ]
      unfold slotDiscardResetMap
      let eW : (Fin L → W) × W ≃ (Fin (L + 1) → W) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun h => (Fin.init h, h (Fin.last L))
          left_inv := fun ⟨p, w⟩ => by ext <;> simp [Fin.init, Fin.snoc]
          right_inv := fun h => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
      have hmul_comp : ∀ (w_prev : Fin L → W) (w_last : W),
          slotKrausOfIso (S (Fin.last L)) w_last (o (Fin.last L)) *
            (Matrix.of fun x y => seqIso L (fun t => S t.castSucc)
              (fun t => (w_prev t, Fin.init o t), x) y) =
          Matrix.of fun x y => seqIso (L + 1) S (fun t => (Fin.snoc (α := fun _ => W) w_prev w_last t, o t), x) y := by
        intro w_prev w_last
        ext x y
        simp only [Matrix.mul_apply, slotKrausOfIso, seqIso, Matrix.of_apply, Fin.snoc_last]
        refine Finset.sum_congr rfl fun z _ => ?_
        congr 2
        refine Prod.ext (funext fun t => Prod.ext ?_ ?_) rfl
        · simp [Fin.init, Fin.snoc_castSucc]
        · simp [Fin.init]
      have hstep :
          ∑ w_last : W,
            slotKrausOfIso (S (Fin.last L)) w_last (o (Fin.last L)) *
              (∑ w_prev : Fin L → W,
                (Matrix.of fun x y => seqIso L (fun t => S t.castSucc)
                  (fun t => (w_prev t, Fin.init o t), x) y) * ρ *
                (Matrix.of fun x y => seqIso L (fun t => S t.castSucc)
                  (fun t => (w_prev t, Fin.init o t), x) y)ᴴ) *
            (slotKrausOfIso (S (Fin.last L)) w_last (o (Fin.last L)))ᴴ =
          ∑ w_prev : Fin L → W, ∑ w_last : W,
            (Matrix.of fun x y => seqIso (L + 1) S (fun t => (Fin.snoc (α := fun _ => W) w_prev w_last t, o t), x) y) * ρ *
            (Matrix.of fun x y => seqIso (L + 1) S (fun t => (Fin.snoc (α := fun _ => W) w_prev w_last t, o t), x) y)ᴴ := by
        have hlin : ∀ w_last : W,
            slotKrausOfIso (S (Fin.last L)) w_last (o (Fin.last L)) *
              (∑ w_prev : Fin L → W,
                (Matrix.of fun x y => seqIso L (fun t => S t.castSucc)
                  (fun t => (w_prev t, Fin.init o t), x) y) * ρ *
                (Matrix.of fun x y => seqIso L (fun t => S t.castSucc)
                  (fun t => (w_prev t, Fin.init o t), x) y)ᴴ) *
            (slotKrausOfIso (S (Fin.last L)) w_last (o (Fin.last L)))ᴴ =
            ∑ w_prev : Fin L → W,
              (Matrix.of fun x y => seqIso (L + 1) S (fun t => (Fin.snoc (α := fun _ => W) w_prev w_last t, o t), x) y) * ρ *
              (Matrix.of fun x y => seqIso (L + 1) S (fun t => (Fin.snoc (α := fun _ => W) w_prev w_last t, o t), x) y)ᴴ := fun w_last => by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun w_prev _ => ?_
          rw [← hmul_comp w_prev w_last, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        simp_rw [hlin]
        rw [Finset.sum_comm]
      rw [hstep, ← Fintype.sum_prod_type']
      exact Equiv.sum_comp eW (fun w_hist =>
        (Matrix.of fun x y => seqIso (L + 1) S (fun t => (w_hist t, o t), x) y) * ρ *
        (Matrix.of fun x y => seqIso (L + 1) S (fun t => (w_hist t, o t), x) y)ᴴ)

/-- **Exact Joint Classical Record Probability Identity (`seqDiscardReset_recordProb_eq_deferred`)**:
    for EVERY `L`, EVERY sequence of slot isometries `S`, EVERY state `ω : MState d`, and EVERY
    classical record `o : Fin L → P`, the trace of the sequentially measured-discarded-reset state
    equals the deferred-measurement `seqIso` + `projBinHistPOVM` probability **IDENTICALLY**
    (including 100% of workspace leakage into `w ≠ 0` and all approximation errors!). -/
theorem seqDiscardReset_recordProb_eq_deferred {W P d : Type}
    [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype d] [DecidableEq d]
    (L : ℕ) (S : Fin L → Matrix ((W × P) × d) d ℂ) (hS : ∀ t, (S t)ᴴ * S t = 1)
    (ω : MState d) (o : Fin L → P) :
    (seqDiscardResetState L S o ω.m).trace.re =
      ((isoPullbackPOVM (seqIso L S) (seqIso_isometry L S hS)
        (projBinHistPOVM (W := W) (P := P) (d := d) L)).measure ω o : ℝ) := by
  rw [seqDiscardResetState_eq_deferred_partialTrace L S o ω.m, isoPullbackPOVM_measure_eq]
  congr 1
  rw [Matrix.trace_sum]
  change ∑ w_hist : Fin L → W,
      ((Matrix.of fun x y => seqIso L S (fun t => (w_hist t, o t), x) y) * ω.m *
        (Matrix.of fun x y => seqIso L S (fun t => (w_hist t, o t), x) y)ᴴ).trace =
      (Matrix.diagonal (fun p : (Fin L → W × P) × d =>
          if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0) *
        (seqIso L S * ω.m * (seqIso L S)ᴴ)).trace
  symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply, Fintype.sum_prod_type]
  have hdiag : ∀ (hist : Fin L → W × P) (x : d),
      (∑ h' : Fin L → W × P, ∑ x' : d,
        (if (hist, x) = (h', x') then if (fun t => (hist t).2) = o then (1 : ℂ) else 0 else 0) *
          (∑ y₁ : d, (∑ y₂ : d, seqIso L S (h', x') y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁))) =
      if (fun t => (hist t).2) = o then
        ∑ y₁ : d, (∑ y₂ : d, seqIso L S (hist, x) y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁)
      else 0 := fun hist x => by
    rw [Finset.sum_eq_single hist]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hne; simp [Ne.symm hne]
      · simp
    · intro h' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · simp
  have hsum_hist :
      ∑ hist : Fin L → W × P, ∑ x : d, ∑ h' : Fin L → W × P, ∑ x' : d,
        (if (hist, x) = (h', x') then if (fun t => (hist t).2) = o then (1 : ℂ) else 0 else 0) *
          (∑ y₁ : d, (∑ y₂ : d, seqIso L S (h', x') y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁)) =
      ∑ hist : Fin L → W × P,
        if (fun t => (hist t).2) = o then
          ∑ x : d, ∑ y₁ : d, (∑ y₂ : d, seqIso L S (hist, x) y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁)
        else 0 := by
    refine Finset.sum_congr rfl fun hist _ => ?_
    have hinner_x :
        ∑ x : d, ∑ h' : Fin L → W × P, ∑ x' : d,
          (if (hist, x) = (h', x') then if (fun t => (hist t).2) = o then (1 : ℂ) else 0 else 0) *
            (∑ y₁ : d, (∑ y₂ : d, seqIso L S (h', x') y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁)) =
        ∑ x : d, if (fun t => (hist t).2) = o then
          ∑ y₁ : d, (∑ y₂ : d, seqIso L S (hist, x) y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁)
        else 0 := Finset.sum_congr rfl fun x _ => hdiag hist x
    rw [hinner_x]
    split_ifs <;> simp
  rw [hsum_hist, ← Finset.sum_filter]
  have hbij :
      ∑ hist ∈ Finset.univ.filter (fun hist : Fin L → W × P => (fun t => (hist t).2) = o),
        ∑ x : d, ∑ y₁ : d, (∑ y₂ : d, seqIso L S (hist, x) y₂ * ω.m y₂ y₁) * star (seqIso L S (hist, x) y₁) =
      ∑ w_hist : Fin L → W,
        ∑ x : d, ∑ y₁ : d, (∑ y₂ : d, seqIso L S (fun t => (w_hist t, o t), x) y₂ * ω.m y₂ y₁) *
          star (seqIso L S (fun t => (w_hist t, o t), x) y₁) := by
    refine Finset.sum_bij (fun hist _ => fun t => (hist t).1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ hfst
      have ho₁ : (fun t => (h₁ t).2) = o := (Finset.mem_filter.mp hh₁).2
      have ho₂ : (fun t => (h₂ t).2) = o := (Finset.mem_filter.mp hh₂).2
      funext t
      exact Prod.ext (congrFun hfst t) ((congrFun ho₁ t).trans (congrFun ho₂ t).symm)
    · intro w_hist _
      exact ⟨fun t => (w_hist t, o t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro hist hhist
      have ho : (fun t => (hist t).2) = o := (Finset.mem_filter.mp hhist).2
      have hEq : (fun t => ((hist t).1, o t)) = hist := funext fun t => Prod.ext rfl (congrFun ho t).symm
      rw [hEq]
  rw [hbij]
  refine Finset.sum_congr rfl fun w_hist _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.of_apply]

/-- Genuine `ProbDistribution (Fin L → P)` defined directly from sequential measure-discard-reset
    execution on ONE recycled `(W, P)` register while retaining `d`. -/
def seqDiscardResetDist {W P d : Type}
    [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype d] [DecidableEq d]
    (L : ℕ) (S : Fin L → Matrix ((W × P) × d) d ℂ) (hS : ∀ t, (S t)ᴴ * S t = 1)
    (ω : MState d) : ProbDistribution (Fin L → P) :=
  ProbDistribution.mk'
    (fun o => (seqDiscardResetState L S o ω.m).trace.re)
    (fun o => by
      rw [seqDiscardReset_recordProb_eq_deferred L S hS ω o]
      exact prob_nonneg _ o)
    (by
      simp_rw [seqDiscardReset_recordProb_eq_deferred L S hS ω]
      exact ((isoPullbackPOVM (seqIso L S) (seqIso_isometry L S hS)
        (projBinHistPOVM (W := W) (P := P) (d := d) L)).measure ω).normalized)

/-- Full CountSketch `L`-slot sequential measure-discard-reset joint record distribution
    (drawing hash `(b, g)` from `unifHashDist`, sequentially measuring & resetting ONE `(W, QubitVec (4k))`
    workspace on retained data `ω`, and drawing `p_coin`-bit extra coins). -/
def seqResetMultiSlotDist {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (hk : 1 ≤ k) (p_coin : ℕ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (ω : MState d) : ProbDistribution (Fin L → SlotOutcome M k) :=
  letI : DecidableEq (Fin L → SlotOutcome M k) := Classical.decEq _
  probMap (slotTrajEquiv M k L).symm
    (probBind (unifHashDist M k L hk) fun bg =>
      let S_c : Fin L → Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
        fun t => compSlotIso k (V_slot (bg t).1 (bg t).2)
      probBind (seqDiscardResetDist L S_c (fun t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2)) ω)
        fun o => roundExtraCoinDist M k L p_coin (fun t => (bg t).1) o)

private lemma probMap_equiv_symm_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (e : β ≃ α) (μ : ProbDistribution α) (b : β) :
    (probMap e.symm μ b : ℝ) = (μ (e b) : ℝ) := by
  rw [probMap_apply, Finset.sum_eq_single (e b)]
  · intro x hx hne
    exfalso
    exact hne (by rw [← (Finset.mem_filter.mp hx).2]; simp)
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)

/-- **Exact Distribution Identity**: the sequential measure-discard-reset joint record distribution
    on ONE recycled workspace equals `(compMultiSlotPOVM hk p_coin V_slot hV_slot).measure ω`
    IDENTICALLY (including ALL workspace leakage `w ≠ 0`)! -/
theorem seqResetMultiSlotDist_eq_compMultiSlotPOVM {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (hk : 1 ≤ k) (p_coin : ℕ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (ω : MState d) :
    seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω =
      (compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot).measure ω := by
  ext traj
  unfold seqResetMultiSlotDist compMultiSlotPOVM
  rw [@probMap_equiv_symm_apply _ _ _ _ (Classical.decEq _),
    CostedBatchProtocol.reindexPOVM_measure, mixPostPOVM_measure]
  generalize slotTrajEquiv M k L traj = p
  rcases p with ⟨bg, o, ξ⟩
  rw [probBind_apply, probBind_apply, ← mul_assoc]
  congr 2
  dsimp only
  exact seqDiscardReset_recordProb_eq_deferred L _
    (fun t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2)) ω o

/-- Operator-norm sensitivity of `hashedSlotShiftedHam` to approximate filtered effects `QEQ_approx`:
    `‖H_approx - H_ideal‖ ≤ (∑ i, (|w i| + |lam|) / 2) * ε_QEQ`. -/
lemma hashedSlotShiftedHam_sub_norm_le {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (QEQ₁ QEQ₂ : Fin M → HermitianMat d ℂ) {ε_QEQ : ℝ}
    (herr : ∀ i, ‖(QEQ₁ i).mat - (QEQ₂ i).mat‖ ≤ ε_QEQ) :
    ‖(hashedSlotShiftedHam w lam b g QEQ₁).mat - (hashedSlotShiftedHam w lam b g QEQ₂).mat‖ ≤
      (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ := by
  -- Helper: tensoring `I` or diagonal `±1` matrix `probeZ` preserves L2 operator norm
  have hkron_I : ∀ (Δ : Matrix d d ℂ),
      ‖(Matrix.of fun p q : QubitVec (4 * k) × d => if p.1 = q.1 then Δ p.2 q.2 else 0)‖ ≤ ‖Δ‖ := by
    intro Δ
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun v => ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun p q : QubitVec (4 * k) × d => if p.1 = q.1 then Δ p.2 q.2 else 0) v‖ ^ 2 ≤
        (‖Δ‖ * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.of_apply, mul_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      let vz : EuclideanSpace ℂ d := WithLp.toLp 2 (fun x => v.ofLp (z, x))
      have hslice : ∑ x : d, ‖∑ z' : QubitVec (4 * k), ∑ y : d,
            (if z = z' then Δ x y else 0) * v.ofLp (z', y)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Δ vz‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 2
        rw [Finset.sum_eq_single z]
        · simp [vz, Matrix.mulVec, dotProduct]
        · intro z' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      rw [hslice]
      have hbound := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Δ) vz
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hbound
      have hvz_sq : ‖vz‖ ^ 2 = ∑ x : d, ‖v.ofLp (z, x)‖ ^ 2 := EuclideanSpace.norm_sq_eq vz
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Δ vz‖ ^ 2
          ≤ (‖Δ‖ * ‖vz‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖Δ‖ ^ 2 * ∑ x : d, ‖v.ofLp (z, x)‖ ^ 2 := by rw [mul_pow, hvz_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun p q : QubitVec (4 * k) × d => if p.1 = q.1 then Δ p.2 q.2 else 0) v),
      mul_nonneg (norm_nonneg Δ) (norm_nonneg v)]
  have hkron_Z : ∀ (q_idx : Fin (4 * k)) (Δ : Matrix d d ℂ),
      ‖(Matrix.of fun p q : QubitVec (4 * k) × d => probeZ (4 * k) q_idx p.1 q.1 * Δ p.2 q.2)‖ ≤ ‖Δ‖ := by
    intro q_idx Δ
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun v => ?_
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Matrix.of fun p q : QubitVec (4 * k) × d => probeZ (4 * k) q_idx p.1 q.1 * Δ p.2 q.2) v‖ ^ 2 ≤
        (‖Δ‖ * ‖v‖) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Matrix.of_apply, mul_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      let vz : EuclideanSpace ℂ d := WithLp.toLp 2 (fun x => v.ofLp (z, x))
      have hsign_norm : ‖(qubitSign (z q_idx) : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold qubitSign
        cases h : z q_idx with | mk val hlt =>
          have h01 : val = 0 ∨ val = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]
      have hslice : ∑ x : d, ‖∑ z' : QubitVec (4 * k), ∑ y : d,
            probeZ (4 * k) q_idx z z' * Δ x y * v.ofLp (z', y)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Δ vz‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsum_z : ∑ z' : QubitVec (4 * k), ∑ y : d,
              probeZ (4 * k) q_idx z z' * Δ x y * v.ofLp (z', y) =
            (qubitSign (z q_idx) : ℂ) * ∑ y : d, Δ x y * v.ofLp (z, y) := by
          rw [Finset.sum_eq_single z]
          · simp only [probeZ_apply, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · intro z' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [probeZ_apply, Ne.symm hne]
          · simp
        rw [hsum_z, norm_mul, hsign_norm, one_mul]
        rfl
      rw [hslice]
      have hbound := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Δ) vz
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hbound
      have hvz_sq : ‖vz‖ ^ 2 = ∑ x : d, ‖v.ofLp (z, x)‖ ^ 2 := EuclideanSpace.norm_sq_eq vz
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Δ vz‖ ^ 2
          ≤ (‖Δ‖ * ‖vz‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖Δ‖ ^ 2 * ∑ x : d, ‖v.ofLp (z, x)‖ ^ 2 := by rw [mul_pow, hvz_sq]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.of fun p q : QubitVec (4 * k) × d => probeZ (4 * k) q_idx p.1 q.1 * Δ p.2 q.2) v),
      mul_nonneg (norm_nonneg Δ) (norm_nonneg v)]
  have hdiff :
      (hashedSlotShiftedHam w lam b g QEQ₁).mat - (hashedSlotShiftedHam w lam b g QEQ₂).mat =
      ∑ i : Fin M,
        ((((w i / 2 : ℝ) : ℂ) •
            Matrix.of fun p q : QubitVec (4 * k) × d =>
              if p.1 = q.1 then ((QEQ₁ i).mat - (QEQ₂ i).mat) p.2 q.2 else 0) +
         (((lam * qubitSign (g i) / 2 : ℝ) : ℂ) •
            Matrix.of fun p q : QubitVec (4 * k) × d =>
              probeZ (4 * k) (b i) p.1 q.1 * ((QEQ₁ i).mat - (QEQ₂ i).mat) p.2 q.2)) := by
    change (∑ i : Fin M, _) - (∑ i : Fin M, _) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hdiff, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hgsign : |qubitSign (g i)| = 1 := by
    unfold qubitSign; cases h : g i with | mk val hlt =>
      have h01 : val = 0 ∨ val = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
  have h1 : ‖((w i / 2 : ℝ) : ℂ) •
      Matrix.of (fun p q : QubitVec (4 * k) × d =>
        if p.1 = q.1 then ((QEQ₁ i).mat - (QEQ₂ i).mat) p.2 q.2 else 0)‖ ≤ (|w i| / 2) * ε_QEQ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((hkron_I _).trans (herr i)) (by positivity)
  have h2 : ‖((lam * qubitSign (g i) / 2 : ℝ) : ℂ) •
      Matrix.of (fun p q : QubitVec (4 * k) × d =>
        probeZ (4 * k) (b i) p.1 q.1 * ((QEQ₁ i).mat - (QEQ₂ i).mat) p.2 q.2)‖ ≤ (|lam| / 2) * ε_QEQ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, hgsign, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((hkron_Z (b i) _).trans (herr i)) (by positivity)
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (|w i| / 2) * ε_QEQ + (|lam| / 2) * ε_QEQ := add_le_add h1 h2
    _ = (|w i| + |lam|) / 2 * ε_QEQ := by ring

/-- **End-to-End Sequential Measure-Discard-Reset TV Bound With Approximate Filtered Effects**:
    combines:
    1. Exact sequential-reset vs deferred-Stinespring identity (`seqResetMultiSlotDist_eq_compMultiSlotPOVM`),
    2. Approximate filtered effects `QEQ_approx` (`‖QEQ_approx i - QEQ_ideal i‖ ≤ ε_QEQ`, e.g. from
       `finiteQubitFilteredQEQ_err_le` accounting for selector + padding + BOTH sides of `Q E_i Q`),
    3. Clean-simulation workspace leakage error `≤ ξ_slot` on the approximate Hamiltonian, AND
    4. `p_coin`-bit extra-coin rounding error `2 * M * L * 2^(-p_coin)`! -/
theorem seqResetMultiSlotDist_approx_tvDist_le {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ)
    (w : Fin M → ℝ) (lam c_glob : ℝ) (hk : 1 ≤ k) (p_coin : ℕ)
    (QEQ_ideal QEQ_approx : Fin M → HermitianMat d ℂ)
    (hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_ideal + c_glob • 1)
    {ε_QEQ ξ_slot : ℝ}
    (hQEQ_err : ∀ i, ‖(QEQ_approx i).mat - (QEQ_ideal i).mat‖ ≤ ε_QEQ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (hsim_approx : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M)
      {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ_approx) 1)) χ)‖ ≤ ξ_slot)
    (ω : MState d) :
    tvDist (seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  rw [seqResetMultiSlotDist_eq_compMultiSlotPOVM]
  refine compMultiSlotPOVM_tvDist_le F R lam c_glob hk p_coin
    (fun b g => hashedSlotShiftedHam w lam b g QEQ_ideal) hH_ideal V_slot hV_slot ?_ ω
  intro b g ref _ _ χ hχ
  let U_ap := unitaryEvol (hashedSlotShiftedHam w lam b g QEQ_approx) 1
  let U_id := unitaryEvol (hashedSlotShiftedHam w lam b g QEQ_ideal) 1
  have hduh : ‖U_ap - U_id‖ ≤ (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ := by
    have h1 := duhamel_unitary_bound (hashedSlotShiftedHam w lam b g QEQ_approx)
      (hashedSlotShiftedHam w lam b g QEQ_ideal) 1
    rw [abs_of_pos zero_lt_one, one_mul] at h1
    exact h1.trans (hashedSlotShiftedHam_sub_norm_le w lam b g QEQ_approx QEQ_ideal hQEQ_err)
  -- `embedClean` preserves Euclidean norm, and `liftRef (U_ap - U_id)` has norm `≤ ‖U_ap - U_id‖`
  have hlift_diff :
      ‖embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
       embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖ ≤
      (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ := by
    have hvec_sq :
        ‖embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
         embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖ ^ 2 ≤
        (‖U_ap - U_id‖ * ‖χ‖) ^ 2 := by
      have hemb_norm :
          ‖embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
           embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U_ap - U_id)) χ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        conv_lhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : W)]
        · refine Finset.sum_congr rfl fun sr _ => ?_
          simp only [PiLp.sub_apply, embedClean, ↓reduceIte]
          congr 2
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef,
            Matrix.of_apply, Matrix.sub_apply]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun sr' _ => ?_
          split_ifs <;> ring
        · intro w' _ hne
          refine Finset.sum_eq_zero fun sr _ => ?_
          simp [embedClean, hne]
        · simp
      rw [hemb_norm, mul_pow]
      have hL_sum : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) (U_ap - U_id)) χ‖ ^ 2 =
          ∑ r : ref, ∑ s : QubitVec (4 * k) × d,
            ‖∑ s' : QubitVec (4 * k) × d, ∑ r' : ref,
              (if r = r' then (U_ap - U_id) s s' else 0) * χ.ofLp (s', r')‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef, Matrix.of_apply]
        rw [Fintype.sum_prod_type]
      have hR_sum : ‖U_ap - U_id‖ ^ 2 * ‖χ‖ ^ 2 =
          ∑ r : ref, ‖U_ap - U_id‖ ^ 2 * ∑ s : QubitVec (4 * k) × d, ‖χ.ofLp (s, r)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      rw [hL_sum, hR_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      let χr : EuclideanSpace ℂ (QubitVec (4 * k) × d) := WithLp.toLp 2 (fun s => χ.ofLp (s, r))
      have hslice : ∑ s : QubitVec (4 * k) × d,
            ‖∑ s' : QubitVec (4 * k) × d, ∑ r' : ref,
              (if r = r' then (U_ap - U_id) s s' else 0) * χ.ofLp (s', r')‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U_ap - U_id) χr‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 2
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.sum_eq_single r]
        · simp [χr]
        · intro r' _ hne; simp [Ne.symm hne]
        · simp
      rw [hslice]
      have hbound := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) (U_ap - U_id)) χr
      rw [Matrix.l2_opNorm_toEuclideanCLM] at hbound
      have hχr_sq : ‖χr‖ ^ 2 = ∑ s : QubitVec (4 * k) × d, ‖χ.ofLp (s, r)‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq χr
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U_ap - U_id) χr‖ ^ 2
          ≤ (‖U_ap - U_id‖ * ‖χr‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
        _ = ‖U_ap - U_id‖ ^ 2 * ∑ s : QubitVec (4 * k) × d, ‖χ.ofLp (s, r)‖ ^ 2 := by
            rw [mul_pow, hχr_sq]
    have hnorm_le :
        ‖embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
         embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖ ≤
        ‖U_ap - U_id‖ * ‖χ‖ := by
      nlinarith [norm_nonneg (embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
        embedClean (w := W) (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)),
        mul_nonneg (norm_nonneg (U_ap - U_id)) (norm_nonneg χ)]
    rw [hχ, mul_one] at hnorm_le
    exact hnorm_le.trans hduh
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖
      = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
            embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ)) +
          (embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
            embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ))‖ := by
        congr 1; abel
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ)‖ +
        ‖embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_id) χ)‖ := norm_add_le _ _
    _ ≤ ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) * ε_QEQ :=
        add_le_add (hsim_approx b g χ hχ) hlift_diff

/-- **Unified Finite-Qubit Stage TV Theorem (`finiteQubitStage_joint_tvDist_le`)**:
    Composes the ENTIRE stage using the **EXACT SAME** finite-qubit LCU unitary
    `U_C = finiteQubitLCU_C U_prep U_Ec` in BOTH:
    1. The pilot (`H = 4096 * (1 + k_q)` recycled `seqZeroCheckPOVM U_C` runs aggregated by the
       actual computable Word-RAM controller `ramPilotOrderStat k_q X hX`, returning `j_t : Fin X`), AND
    2. BOTH sides of every filtered effect `finiteQubitFilteredQEQ j_t.val U_C (U_E i)` feeding
       the `L`-slot sequential measure-discard-reset execution `seqResetMultiSlotDist` (with
       workspace leakage `ξ_slot` and `p_coin`-bit extra-coin rounding)!
    Proves ONE joint TV bound on `(j_t, traj) : Fin X × (Fin L → SlotOutcome M k)`. -/
theorem finiteQubitStage_joint_tvDist_le {M r k_q X k L : ℕ} {A W d : Type}
    [Fintype A] [DecidableEq A] [Zero A]
    [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (hr : M ≤ 2 ^ r) (hX : 1 ≤ X) (hk : 1 ≤ k) (p_coin : ℕ)
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (U_prep : Matrix (QubitVec r) (QubitVec r) ℂ)
    (hU_prep : U_prep ∈ Matrix.unitaryGroup (QubitVec r) ℂ)
    (U_E U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUE_H : ∀ i, (zeroBlock (U_E i)).IsHermitian)
    (hUEc_H : ∀ i, (zeroBlock (U_Ec i)).IsHermitian)
    {ε_sel ε_E ξ_slot : ℝ} (hεE : 0 ≤ ε_E)
    (hsel : Real.sqrt (∑ s : QubitVec r, ‖U_prep s 0 - paddedUniformKet M r s‖ ^ 2) ≤ ε_sel)
    (hUE_err : ∀ i, ‖zeroBlock (U_E i) - (E i).mat‖ ≤ ε_E)
    (hUEc_err : ∀ i, ‖zeroBlock (U_Ec i) - (1 - E i).mat‖ ≤ ε_E)
    (F : Fin X → HermitianMat d ℂ) (R : Fin X → Fin M → HermitianMat d ℂ)
    (w : Fin M → ℝ) (lam : ℝ) (c_glob : Fin X → ℝ)
    (hH_ideal : ∀ (j_t : Fin X) (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
      let C : HermitianMat d ℂ := 1 - P
      let Q_id : HermitianMat d ℂ := hermPow C j_t.val
      let QEQ_id : Fin M → HermitianMat d ℂ := fun i =>
        ⟨Q_id.mat * (E i).mat * Q_id.mat, by
          show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq,
            Matrix.mul_assoc]⟩
      hashedSlotHam (F j_t) (R j_t) lam b g =
        hashedSlotShiftedHam w lam b g QEQ_id + c_glob j_t • 1)
    (V_slot : Fin X → (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ j_t b g, V_slot j_t b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (hsim_approx : ∀ (j_t : Fin X) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
      {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      let U_C := finiteQubitLCU_C U_prep U_Ec
      let hUC := finiteQubitLCU_C_unitary U_prep hU_prep U_Ec hUEc
      let QEQ_ap : Fin M → HermitianMat d ℂ := fun i =>
        ⟨zeroBlock (finiteQubitFilteredQEQ j_t.val U_C (U_E i)),
          finiteQubitFilteredQEQ_isHermitian j_t.val U_C hUC (U_E i) (hUE i)
            (finiteQubitLCU_C_zeroBlock_isHermitian U_prep U_Ec hUEc_H) (hUE_H i)⟩
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot j_t b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ_ap) 1)) χ)‖ ≤ ξ_slot)
    (ω_pil ω_slot : MState d) :
    let H : ℕ := 4096 * (1 + k_q)
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let hP := avgEffects_bounds hM E hE0 hE1
    let U_C := finiteQubitLCU_C U_prep U_Ec
    let hUC := finiteQubitLCU_C_unitary U_prep hU_prep U_Ec hUEc
    let pilotActual : ProbDistribution (Fin X) :=
      probMap (fun s => (ramPilotOrderStat k_q X hX s).val)
        (probProdPi (fun _ : Fin H => (seqZeroCheckPOVM U_C hUC hX).measure ω_pil))
    let pilotIdeal : ProbDistribution (Fin X) :=
      probMap (kthOrderStat hX (1 + H / 1024))
        (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP.1 hP.2 hX).measure ω_pil))
    let actualStage : ProbDistribution (Fin X × (Fin L → SlotOutcome M k)) :=
      probBind pilotActual (fun j_t =>
        seqResetMultiSlotDist (L := L) hk p_coin (V_slot j_t) (hV_slot j_t) ω_slot)
    let idealStage : ProbDistribution (Fin X × (Fin L → SlotOutcome M k)) :=
      probBind pilotIdeal (fun j_t =>
        (multiSlotPOVM (F j_t) (R j_t) lam hk L).measure ω_slot)
    let δ_C : ℝ := 2 * ε_sel + ε_E
    tvDist actualStage idealStage ≤
      (H : ℝ) * (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C +
      (L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) *
        (2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E)) +
      2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  intro H P hP U_C hUC pilotActual pilotIdeal actualStage idealStage δ_C
  have hδC : ‖zeroBlock U_C - (1 - P).mat‖ ≤ δ_C :=
    finiteQubitLCU_C_err_le hM hr E hE0 hE1 U_prep hU_prep U_Ec hεE hsel hUEc_err
  have hδC_nn : 0 ≤ δ_C := (norm_nonneg _).trans hδC
  have hpil_tv : tvDist pilotActual pilotIdeal ≤
      (H : ℝ) * (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C :=
    pilotOrderStat_approx_tvDist_le P hP.1 hP.2 U_C hUC hδC hX k_q ω_pil
  have hslot_tv : ∀ j_t : Fin X,
      tvDist (seqResetMultiSlotDist (L := L) hk p_coin (V_slot j_t) (hV_slot j_t) ω_slot)
             ((multiSlotPOVM (F j_t) (R j_t) lam hk L).measure ω_slot) ≤
      (L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) *
        (2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E)) +
      2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := fun j_t => by
    let C : HermitianMat d ℂ := 1 - P
    let Q_id : HermitianMat d ℂ := hermPow C j_t.val
    let QEQ_id : Fin M → HermitianMat d ℂ := fun i =>
      ⟨Q_id.mat * (E i).mat * Q_id.mat, by
        show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq,
          Matrix.mul_assoc]⟩
    let QEQ_ap : Fin M → HermitianMat d ℂ := fun i =>
      ⟨zeroBlock (finiteQubitFilteredQEQ j_t.val U_C (U_E i)),
        finiteQubitFilteredQEQ_isHermitian j_t.val U_C hUC (U_E i) (hUE i)
          (finiteQubitLCU_C_zeroBlock_isHermitian U_prep U_Ec hUEc_H) (hUE_H i)⟩
    have hQEQ_err : ∀ i : Fin M,
        ‖(QEQ_ap i).mat - (QEQ_id i).mat‖ ≤ 2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E := fun i => by
      have h1 := finiteQubitFilteredQEQ_err_le j_t.val C (E i) (sub_nonneg.mpr hP.2)
        (sub_le_self 1 hP.1) (hE0 i) (hE1 i) U_C hUC (U_E i) (hUE i) hδC (hUE_err i)
      have hjle : (j_t.val : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j_t.val ≤ X - 1 by omega)
      exact h1.trans (by nlinarith)
    exact seqResetMultiSlotDist_approx_tvDist_le (F j_t) (R j_t) w lam (c_glob j_t) hk p_coin
      QEQ_id QEQ_ap (hH_ideal j_t) hQEQ_err (V_slot j_t) (hV_slot j_t) (hsim_approx j_t) ω_slot
  have hbind := tvDist_probBind_last_to_first pilotActual pilotIdeal
    (fun j_t => seqResetMultiSlotDist (L := L) hk p_coin (V_slot j_t) (hV_slot j_t) ω_slot)
    (fun j_t => (multiSlotPOVM (F j_t) (R j_t) lam hk L).measure ω_slot)
  have hexp_le :
      probExpect pilotIdeal (fun j_t =>
        tvDist (seqResetMultiSlotDist (L := L) hk p_coin (V_slot j_t) (hV_slot j_t) ω_slot)
               ((multiSlotPOVM (F j_t) (R j_t) lam hk L).measure ω_slot)) ≤
      (L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) *
        (2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E)) +
      2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
    unfold probExpect
    calc ∑ j_t : Fin X, (pilotIdeal j_t : ℝ) *
            tvDist (seqResetMultiSlotDist (L := L) hk p_coin (V_slot j_t) (hV_slot j_t) ω_slot)
                   ((multiSlotPOVM (F j_t) (R j_t) lam hk L).measure ω_slot)
        ≤ ∑ j_t : Fin X, (pilotIdeal j_t : ℝ) *
            ((L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) *
              (2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E)) +
             2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ))) :=
          Finset.sum_le_sum fun j_t _ => mul_le_mul_of_nonneg_left (hslot_tv j_t) (prob_nonneg _ _)
      _ = (∑ j_t : Fin X, (pilotIdeal j_t : ℝ)) * _ := (Finset.sum_mul _ _ _).symm
      _ = _ := by rw [pilotIdeal.normalized, one_mul]
  calc tvDist actualStage idealStage
      ≤ tvDist pilotActual pilotIdeal + _ := hbind
    _ ≤ (H : ℝ) * (X : ℝ) * ((X - 1 : ℕ) : ℝ) * δ_C +
          ((L : ℝ) * (ξ_slot + (∑ i : Fin M, (|w i| + |lam|) / 2) *
            (2 * ((X - 1 : ℕ) : ℝ) * δ_C + ε_E)) +
           2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ))) := add_le_add hpil_tv hexp_le
    _ = _ := by ring

end SequentialMeasureDiscardReset

/-! ## Section 4: Concrete Regression Theorems (R1 + Item 06 Check at `M = 3`, `L = 2`, Nonzero Error) -/

section ConcreteRegressions

open scoped Matrix.Norms.L2Operator

/-- **Concrete Regression Theorem R1 (`regression_R1_exact_pilot_schedule`)**:
    Instantiates the EXACT R1 schedule on **concrete 1-qubit Pauli observables `X, Z`**
    (`n = S = 1, a = 0, M = q = 2, k_q = 1, ε = 1/2, δ = 1/4`):
    1. Constructs concrete 1-qubit `O_XZ = ![X, Z]` (`‖O_i‖ ≤ 1`) and 0-ancilla unitary block
       encodings `U_XZ` (`a = 0 ≤ S = 1`, `zeroBlock (U_XZ i) = (O_XZ i).mat`);
    2. Derives `J = peelingLevels (1/2) = 3`, `W_cap = Nat.ceil (((1+1)*2*1)/(1/2)) = 8`, and
       `b_cap = 11 * Nat.ceil (paperLog (2 / (1/4))) + 1 = 34` directly from `UnconditionalMain.lean:192-197`;
    3. At the last level `j = 2` (`l = 0`): `peelingAExp 2 0 = 15`, `peelingX 2 0 = 32768 = 2^15`,
       `stageTVBudget 2 1 (1 / 2) ⟨2, _⟩ = 1 / 3600 < 1` (the stage ACTUALLY enters the pilot!);
    4. Reproduces the old standalone certificate failure verbatim:
       `generalTomoCtrlBudget 2 J b_cap W_cap W_cap = 2525970 < 1006510080`;
    5. Proves BOTH `RAMComp`-backed controllers (`ramFirstFailureIdx` + `ramPilotOrderStat`) at
       actual dimensions `(H = 8192, X = 32768)`:
       - `ramPilotOrderStat 1 32768 = kthOrderStat` with `totalOps ≤ 22581217 < 1006510080`;
       - `ramFirstFailureIdx 32768` finds exact first failure with `totalOps ≤ 557039`;
       - Single-pass cumulative sum across ALL `48` stages (`allLevelsPilotRAMOps 2 1 3`) AND
         median-amplified `b_cap = 34`-run cumulative sum across ALL `34 * 48 = 1632` stages
         (`allRunsPilotRAMOps 2 1 3 b_cap`) BOTH fit strictly inside `pilotOrderStatCosted`'s
         existing classical bitOps sum! -/
theorem regression_R1_exact_pilot_schedule
    (flags : Fin (peelingX 2 0 - 1) → Bool)
    (samples : Fin (4096 * (1 + 1)) → Fin (peelingX 2 0)) :
    let J := peelingLevels (1 / 2 : ℝ)
    let P_r1 : ℝ := ((1 : ℝ) + 1) * (2 : ℝ) * (1 : ℝ) / (1 / 2 : ℝ)
    let W_cap := Nat.ceil P_r1
    let b_cap := 11 * Nat.ceil (paperLog ((2 : ℝ) / (1 / 4 : ℝ))) + 1
    -- (1) Concrete 1-qubit `(X, Z)` observables with 0-ancilla unitary block encodings (`a = 0 ≤ S = 1`)
    (∃ (O : Fin 2 → HermitianMat (QubitVec 1) ℂ)
       (U : Fin 2 → Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ),
       O 0 = pauliHerm (fun _ => Pauli1.X) ∧
       O 1 = pauliHerm (fun _ => Pauli1.Z) ∧
       (∀ i, ‖(O i).mat‖ ≤ 1) ∧
       (∀ i, U i ∈ Matrix.unitaryGroup (QubitVec 0 × QubitVec 1) ℂ) ∧
       (∀ i, zeroBlock (U i) = (O i).mat)) ∧
    -- (2) Exact schedule & `UnconditionalMain.lean:192-197` cap derivation
    J = 3 ∧ W_cap = 8 ∧ b_cap = 34 ∧
    peelingAExp 2 0 = 15 ∧ peelingX 2 0 = 32768 ∧
    stageTVBudget 2 1 (1 / 2 : ℝ) ⟨2, by
      have : peelingLevels (1 / 2 : ℝ) = 3 := by
        unfold peelingLevels
        rw [dite_eq_left (by norm_num : (0 : ℝ) < 1 / 2), Nat.find_eq_iff]
        refine ⟨by norm_num, fun m hm => ?_⟩
        interval_cases m <;> norm_num
      omega⟩ = 1 / 3600 ∧
    (1 / 3600 : ℝ) < 1 ∧
    -- (3) Old certificate failure vs new `RAMComp`-backed `ramFirstFailureIdx` + `ramPilotOrderStat`
    generalTomoCtrlBudget 2 J b_cap W_cap W_cap = 2525970 ∧
    8192 * (8192 - 1) / 2 * (2 * 15) = 1006510080 ∧
    2525970 < 1006510080 ∧
    (ramFirstFailureIdx (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) flags).cost.totalOps ≤ 557039 ∧
    (ramPilotOrderStat 1 (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) samples).val =
      kthOrderStat (Nat.one_le_pow _ 2 (by norm_num)) (1 + 4096 * (1 + 1) / 1024) samples ∧
    (ramPilotOrderStat 1 (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) samples).cost.totalOps ≤
      22581217 ∧
    22581217 < 1006510080 ∧
    22581217 ≤ 4096 * (1 + 1) * peelingX 2 0 * (Nat.clog 2 (peelingX 2 0) + 1) ∧
    -- (4) Single-pass (`48` stages) AND median-amplified `b_cap = 34`-run (`1632` stages) cumulative sums
    peelingStages 2 1 2 + peelingStages 2 1 1 + peelingStages 2 1 0 = 48 ∧
    b_cap * (peelingStages 2 1 2 + peelingStages 2 1 1 + peelingStages 2 1 0) = 1632 ∧
    allLevelsPilotRAMOps 2 1 J ≤
      ∑ j : Fin J, peelingStages 2 1 (J - 1 - j.val) *
        (4096 * (1 + 1) * peelingX 2 (J - 1 - j.val) * (Nat.clog 2 2 + 1) +
         4096 * (1 + 1) * peelingX 2 (J - 1 - j.val) * (Nat.clog 2 (peelingX 2 (J - 1 - j.val)) + 1)) ∧
    allRunsPilotRAMOps 2 1 J b_cap ≤
      b_cap * ∑ j : Fin J, peelingStages 2 1 (J - 1 - j.val) *
        (4096 * (1 + 1) * peelingX 2 (J - 1 - j.val) * (Nat.clog 2 2 + 1) +
         4096 * (1 + 1) * peelingX 2 (J - 1 - j.val) * (Nat.clog 2 (peelingX 2 (J - 1 - j.val)) + 1)) := by
  intro J P_r1 W_cap b_cap
  have hJ : J = 3 := by
    dsimp only [J]; unfold peelingLevels
    rw [dite_eq_left (by norm_num : (0 : ℝ) < 1 / 2), Nat.find_eq_iff]
    refine ⟨by norm_num, fun m hm => ?_⟩
    interval_cases m <;> norm_num
  have hW_cap : W_cap = 8 := by
    dsimp only [W_cap, P_r1]
    rw [show ((1 : ℝ) + 1) * (2 : ℝ) * (1 : ℝ) / (1 / 2 : ℝ) = (8 : ℕ) by norm_num]
    exact Nat.ceil_natCast 8
  have hb_cap : b_cap = 34 := by
    dsimp only [b_cap]
    have hlog8 : paperLog ((2 : ℝ) / (1 / 4 : ℝ)) = 3 := by
      rw [show (2 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
        paperLog_eq_logb (by norm_num), Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog8, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]
  have hXZ : ∃ (O : Fin 2 → HermitianMat (QubitVec 1) ℂ)
      (U : Fin 2 → Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ),
      O 0 = pauliHerm (fun _ => Pauli1.X) ∧ O 1 = pauliHerm (fun _ => Pauli1.Z) ∧
      (∀ i, ‖(O i).mat‖ ≤ 1) ∧
      (∀ i, U i ∈ Matrix.unitaryGroup (QubitVec 0 × QubitVec 1) ℂ) ∧
      (∀ i, zeroBlock (U i) = (O i).mat) := by
    let P_xz : Fin 2 → PauliString 1 := fun i =>
      if i = 0 then (fun _ => Pauli1.X) else (fun _ => Pauli1.Z)
    let O : Fin 2 → HermitianMat (QubitVec 1) ℂ := fun i => pauliHerm (P_xz i)
    let U : Fin 2 → Matrix (QubitVec 0 × QubitVec 1) (QubitVec 0 × QubitVec 1) ℂ :=
      fun i => Matrix.of fun p q => (O i).mat p.2 q.2
    refine ⟨O, U, rfl, rfl, ?_, ?_, ?_⟩
    · intro i
      have hpu : (O i).mat ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, (O i).H.eq]
        exact pauliMat_sq_one (P_xz i)
      exact unitary_l2_opNorm_le_one hpu
    · intro i
      have hsq : (O i).mat * (O i).mat = 1 := pauliMat_sq_one (P_xz i)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
      have ha1 : a₁ = 0 := Subsingleton.elim a₁ 0
      have ha2 : a₂ = 0 := Subsingleton.elim a₂ 0
      subst ha1; subst ha2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq, true_and]
      rw [Fintype.sum_unique]
      have hxy := congrFun₂ hsq x₁ x₂
      rw [Matrix.mul_apply, Matrix.one_apply] at hxy
      rw [← hxy]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hH : (starRingEnd ℂ) ((O i).mat z x₁) = (O i).mat x₁ z :=
        congrFun₂ (O i).H.eq x₁ z
      exact congrArg (· * (O i).mat z x₂) hH
    · intro i; ext x y; simp [zeroBlock_apply, U]
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have hA0 : peelingAExp 2 0 = 15 := by unfold peelingAExp; rw [hclog2]
  have hA1 : peelingAExp 2 1 = 16 := by unfold peelingAExp; rw [hclog2]
  have hA2 : peelingAExp 2 2 = 17 := by unfold peelingAExp; rw [hclog2]
  have hX0 : peelingX 2 0 = 32768 := by unfold peelingX; rw [hA0]; norm_num
  have hS0 : peelingStages 2 1 0 = 15 := by unfold peelingStages; rw [hA0]
  have hS1 : peelingStages 2 1 1 = 16 := by unfold peelingStages; rw [hA1]
  have hS2 : peelingStages 2 1 2 = 17 := by unfold peelingStages; rw [hA2]
  have hxi : stageTVBudget 2 1 (1 / 2 : ℝ) ⟨2, by omega⟩ = 1 / 3600 := by
    unfold stageTVBudget
    simp only [show peelingLevels (1 / 2 : ℝ) = 3 from hJ, show 3 - 1 - 2 = 0 by omega, hS0]
    norm_num
  have hclogX0 : Nat.clog 2 (peelingX 2 0) = 15 := by
    unfold peelingX; rw [hA0, Nat.clog_pow 2 15 (by norm_num)]
  have hclog8192 : Nat.clog 2 8192 = 13 := by
    rw [show (8192 : ℕ) = 2 ^ 13 by norm_num, Nat.clog_pow 2 13 (by norm_num)]
  have hclog8193 : Nat.clog 2 8193 ≤ 14 :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by norm_num)
  have hscan_le :
      (ramFirstFailureIdx (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) flags).cost.totalOps ≤
        557039 := by
    have h1 := (ramFirstFailureIdx_spec (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) flags).2.2
    unfold ramFirstFailureIdxBound at h1
    have hmax32768 : max 2 (peelingX 2 0) = peelingX 2 0 := by omega
    rw [hmax32768, hclogX0] at h1
    have hnum : (peelingX 2 0 - 1) * (15 + 2) ≤ 557039 := by omega
    exact h1.trans hnum
  have hbound_val : ramPilotOrderStatBound 1 (peelingX 2 0) ≤ 22581217 := by
    unfold ramPilotOrderStatBound
    dsimp only
    rw [hclogX0]
    simp only [show 4096 * (1 + 1) = 8192 by norm_num, show max 1 15 = 15 by norm_num,
      show max 2 8192 = 8192 by norm_num, hclog8192, show max 1 (13 + 15) = 28 by norm_num,
      show max 1 (13 + 1) = 14 by norm_num]
    have htail : 18 * (Nat.clog 2 8193 + 1) + 1 ≤ 271 := by omega
    have hmul : 15 * (8192 * (12 + 4 * 28 + 4 * 14) + 18 * (Nat.clog 2 8193 + 1) + 1) ≤
        15 * (8192 * (12 + 4 * 28 + 4 * 14) + 271) := by
      have : 8192 * (12 + 4 * 28 + 4 * 14) + 18 * (Nat.clog 2 8193 + 1) + 1 ≤
          8192 * (12 + 4 * 28 + 4 * 14) + 271 := by linarith
      exact Nat.mul_le_mul_left 15 this
    linarith
  have hops_le : (ramPilotOrderStat 1 (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) samples).cost.totalOps ≤
      22581217 :=
    (ramPilotOrderStat_totalOps_le 1 (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) samples).trans hbound_val
  refine ⟨hXZ, hJ, hW_cap, hb_cap, hA0, hX0, hxi, by norm_num,
    by rw [hJ, hb_cap, hW_cap]; unfold generalTomoCtrlBudget; norm_num,
    by norm_num, by norm_num, hscan_le,
    ramPilotOrderStat_eq_kthOrderStat 1 (peelingX 2 0) (Nat.one_le_pow _ 2 (by norm_num)) samples,
    hops_le, by norm_num,
    by rw [hclogX0, hX0]; norm_num,
    by rw [hS2, hS1, hS0],
    by rw [hb_cap, hS2, hS1, hS0],
    allLevelsPilotRAMOps_le_pilotBitOpsSum 2 1 J (by norm_num) (by norm_num) (by norm_num),
    allRunsPilotRAMOps_le_pilotBitOpsSum 2 1 J b_cap (by norm_num) (by norm_num) (by norm_num)⟩

/-- Helper: concrete 1-qubit diagonal block-encoding unitary `[[a, -√(1-a²)], [√(1-a²), a]]` on
    each computational basis state `x : Qubit` for real diagonal entries `d0, d1 ∈ [0, 1]`. -/
def diagQubitBlockEnc (d0 d1 : ℝ) : Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ :=
  let val : Qubit → ℝ := fun x => if x = 0 then d0 else d1
  Matrix.of fun p q =>
    if p.2 = q.2 then
      let a := val p.2
      let b := Real.sqrt (1 - a ^ 2)
      match p.1.val, q.1.val with
      | 0, 0 => (a : ℂ)
      | 0, 1 => (-b : ℂ)
      | 1, 0 => (b : ℂ)
      | _, _ => (a : ℂ)
    else 0

lemma diagQubitBlockEnc_spec (d0 d1 : ℝ)
    (h0lo : 0 ≤ d0) (h0hi : d0 ≤ 1) (h1lo : 0 ≤ d1) (h1hi : d1 ≤ 1) :
    diagQubitBlockEnc d0 d1 ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ ∧
    zeroBlock (diagQubitBlockEnc d0 d1) =
      Matrix.diagonal (fun x : Qubit => if x = 0 then (d0 : ℂ) else (d1 : ℂ)) := by
  let val : Qubit → ℝ := fun x => if x = 0 then d0 else d1
  have hval_sq : ∀ x : Qubit, (val x) ^ 2 + (Real.sqrt (1 - (val x) ^ 2)) ^ 2 = 1 := fun x => by
    have hle1 : (val x) ^ 2 ≤ 1 := by dsimp only [val]; split_ifs <;> nlinarith
    rw [Real.sq_sqrt (by linarith)]; ring
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      diagQubitBlockEnc, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x₁ = x₂
    · subst hx
      have hsumx : ∀ a : Qubit,
          ∑ x : Qubit,
            star (if x = x₁ then
              match a.val, a₁.val with
              | 0, 0 => (val x : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x) ^ 2)) : ℂ) | _, _ => (val x : ℂ)
            else 0) *
            (if x = x₁ then
              match a.val, a₂.val with
              | 0, 0 => (val x : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x) ^ 2)) : ℂ) | _, _ => (val x : ℂ)
            else 0) =
          star (match a.val, a₁.val with
              | 0, 0 => (val x₁ : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x₁) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x₁) ^ 2)) : ℂ) | _, _ => (val x₁ : ℂ)) *
            (match a.val, a₂.val with
              | 0, 0 => (val x₁ : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x₁) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x₁) ^ 2)) : ℂ) | _, _ => (val x₁ : ℂ)) := fun a => by
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro x _ hne; simp [hne]
        · simp
      have hsum_all :
          ∑ a : Qubit, ∑ x : Qubit,
            star (if x = x₁ then
              match a.val, a₁.val with
              | 0, 0 => (val x : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x) ^ 2)) : ℂ) | _, _ => (val x : ℂ)
            else 0) *
            (if x = x₁ then
              match a.val, a₂.val with
              | 0, 0 => (val x : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x) ^ 2)) : ℂ) | _, _ => (val x : ℂ)
            else 0) =
          ∑ a : Qubit,
            star (match a.val, a₁.val with
              | 0, 0 => (val x₁ : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x₁) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x₁) ^ 2)) : ℂ) | _, _ => (val x₁ : ℂ)) *
            (match a.val, a₂.val with
              | 0, 0 => (val x₁ : ℂ) | 0, 1 => (-(Real.sqrt (1 - (val x₁) ^ 2)) : ℂ)
              | 1, 0 => ((Real.sqrt (1 - (val x₁) ^ 2)) : ℂ) | _, _ => (val x₁ : ℂ)) :=
        Finset.sum_congr rfl fun a _ => hsumx a
      rw [hsum_all, Fin.sum_univ_two]
      fin_cases a₁ <;> fin_cases a₂ <;> simp only [Fin.isValue, Fin.val_zero, Fin.val_one,
        and_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, map_neg]
      · have h := congrArg (fun r : ℝ => (r : ℂ)) (hval_sq x₁)
        push_cast at h; linear_combination h
      · simp [show (0 : Fin 2) ≠ 1 by decide]; ring
      · simp [show (1 : Fin 2) ≠ 0 by decide]; ring
      · have h := congrArg (fun r : ℝ => (r : ℂ)) (hval_sq x₁)
        push_cast at h; linear_combination h
    · simp only [hx, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : x = x₁
      · have h2 : x ≠ x₂ := fun h => hx (h1.symm.trans h); simp [h2]
      · simp [h1]
  · ext x y
    simp only [zeroBlock_apply, diagQubitBlockEnc, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.val_zero]
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]; split_ifs <;> rfl
    · simp [hxy]

private def m3DiagHerm (d0 d1 : ℝ) : HermitianMat Qubit ℂ :=
  ⟨Matrix.diagonal (fun x : Qubit => if x = 0 then (d0 : ℂ) else (d1 : ℂ)), by
    show (Matrix.diagonal _)ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]⟩

private lemma m3DiagHerm_bounds (d0 d1 : ℝ) (h0l : 0 ≤ d0) (h0h : d0 ≤ 1)
    (h1l : 0 ≤ d1) (h1h : d1 ≤ 1) :
    0 ≤ m3DiagHerm d0 d1 ∧ m3DiagHerm d0 d1 ≤ 1 := by
  constructor
  · rw [HermitianMat.zero_le_iff]
    refine Matrix.PosSemidef.diagonal fun x => ?_
    change (0 : ℂ) ≤ if x = 0 then (d0 : ℂ) else (d1 : ℂ)
    split_ifs
    · rw [RCLike.nonneg_iff]; simp [h0l]
    · rw [RCLike.nonneg_iff]; simp [h1l]
  · rw [HermitianMat.le_iff]
    have hsub : (1 - m3DiagHerm d0 d1).mat =
        Matrix.diagonal (fun x : Qubit => if x = 0 then ((1 - d0 : ℝ) : ℂ) else ((1 - d1 : ℝ) : ℂ)) := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one]
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [m3DiagHerm]; split_ifs <;> simp
      · simp [m3DiagHerm, hxy]
    rw [hsub]
    refine Matrix.PosSemidef.diagonal fun x => ?_
    change (0 : ℂ) ≤ if x = 0 then ((1 - d0 : ℝ) : ℂ) else ((1 - d1 : ℝ) : ℂ)
    split_ifs
    · rw [RCLike.nonneg_iff]; simp [sub_nonneg.mpr h0h]
    · rw [RCLike.nonneg_iff]; simp [sub_nonneg.mpr h1h]

private def m3Effects : Fin 3 → HermitianMat Qubit ℂ := fun i =>
  match i.val with
  | 0 => m3DiagHerm 1 0
  | 1 => m3DiagHerm (1 / 2) 0
  | _ => m3DiagHerm 0 1

private lemma m3Effects_nonneg (i : Fin 3) : 0 ≤ m3Effects i := by
  fin_cases i
  · exact (m3DiagHerm_bounds 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (m3DiagHerm_bounds (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (m3DiagHerm_bounds 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma m3Effects_le_one (i : Fin 3) : m3Effects i ≤ 1 := by
  fin_cases i
  · exact (m3DiagHerm_bounds 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (m3DiagHerm_bounds (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (m3DiagHerm_bounds 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private def m3U_E : Fin 3 → Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := fun i =>
  match i.val with
  | 0 => diagQubitBlockEnc 1 0
  | 1 => diagQubitBlockEnc (1 / 2) 0
  | _ => diagQubitBlockEnc 0 1

private def m3U_Ec : Fin 3 → Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ := fun i =>
  match i.val with
  | 0 => diagQubitBlockEnc 0 1
  | 1 => diagQubitBlockEnc (1 / 2) 1
  | _ => diagQubitBlockEnc 1 0

private lemma m3U_E_unitary (i : Fin 3) : m3U_E i ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ := by
  fin_cases i
  · exact (diagQubitBlockEnc_spec 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (diagQubitBlockEnc_spec (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (diagQubitBlockEnc_spec 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma m3U_Ec_unitary (i : Fin 3) : m3U_Ec i ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ := by
  fin_cases i
  · exact (diagQubitBlockEnc_spec 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (diagQubitBlockEnc_spec (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  · exact (diagQubitBlockEnc_spec 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma m3U_E_zb (i : Fin 3) : zeroBlock (m3U_E i) = (m3Effects i).mat := by
  fin_cases i
  · exact (diagQubitBlockEnc_spec 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (diagQubitBlockEnc_spec (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
  · exact (diagQubitBlockEnc_spec 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma m3U_Ec_zb (i : Fin 3) : zeroBlock (m3U_Ec i) = (1 - m3Effects i).mat := by
  fin_cases i
  · change zeroBlock (diagQubitBlockEnc 0 1) = (1 - m3DiagHerm 1 0).mat
    rw [(diagQubitBlockEnc_spec 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2,
      HermitianMat.mat_sub, HermitianMat.mat_one]
    ext x y; fin_cases x <;> fin_cases y <;> simp [m3DiagHerm]
  · change zeroBlock (diagQubitBlockEnc (1 / 2) 1) = (1 - m3DiagHerm (1 / 2) 0).mat
    rw [(diagQubitBlockEnc_spec (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2,
      HermitianMat.mat_sub, HermitianMat.mat_one]
    ext x y; fin_cases x <;> fin_cases y <;> simp [m3DiagHerm]; norm_num
  · change zeroBlock (diagQubitBlockEnc 1 0) = (1 - m3DiagHerm 0 1).mat
    rw [(diagQubitBlockEnc_spec 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2,
      HermitianMat.mat_sub, HermitianMat.mat_one]
    ext x y; fin_cases x <;> fin_cases y <;> simp [m3DiagHerm]

private def m3VPert : QubitVec 2 → ℝ := fun q => if pilotQubitVecToNat q < 3 then 209 / 362 else 1 / 362

private lemma sum_qubitVec2 (f : QubitVec 2 → ℝ) :
    ∑ q : QubitVec 2, f q =
      f (pilotNatToQubitVec 2 0) + f (pilotNatToQubitVec 2 1) +
      f (pilotNatToQubitVec 2 2) + f (pilotNatToQubitVec 2 3) := by
  have hbij : ∑ q : QubitVec 2, f q = ∑ n : Fin 4, f (pilotNatToQubitVec 2 n.val) := by
    refine Finset.sum_bij (fun q _ => ⟨pilotQubitVecToNat q, pilotQubitVecToNat_lt q⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab; exact qubitVecToNat_injective (congrArg Fin.val hab)
    · intro n _
      refine ⟨pilotNatToQubitVec 2 n.val, Finset.mem_univ _, Fin.ext ?_⟩
      exact pilotQubitVecToNat_natToQubitVec 2 n.val n.isLt
    · intro q _; rw [pilotNatToQubitVec_qubitVecToNat]
  rw [hbij, Fin.sum_univ_four]
  rfl

private lemma m3VPert_unit : ∑ q : QubitVec 2, (m3VPert q) ^ 2 = 1 := by
  rw [sum_qubitVec2]
  simp only [m3VPert,
    pilotQubitVecToNat_natToQubitVec 2 0 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 1 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 2 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 3 (by norm_num)]
  norm_num

private def m3U_prep : Matrix (QubitVec 2) (QubitVec 2) ℂ := finiteQubitStatePrep m3VPert

private lemma m3U_prep_spec :
    m3U_prep ∈ Matrix.unitaryGroup (QubitVec 2) ℂ ∧
    ∀ s : QubitVec 2, m3U_prep s 0 = (m3VPert s : ℂ) :=
  finiteQubitStatePrep_spec m3VPert m3VPert_unit

private lemma m3_sel_err :
    Real.sqrt (∑ s : QubitVec 2, ‖m3U_prep s 0 - paddedUniformKet 3 2 s‖ ^ 2) ≤ 1 / 350 := by
  have hsq_le : ∑ s : QubitVec 2, ‖m3U_prep s 0 - paddedUniformKet 3 2 s‖ ^ 2 ≤ (1 / 350 : ℝ) ^ 2 := by
    have hterm : ∀ s : QubitVec 2,
        ‖m3U_prep s 0 - paddedUniformKet 3 2 s‖ ^ 2 = (m3VPert s - paddedUniformVec 3 2 s) ^ 2 := fun s => by
      rw [m3U_prep_spec.2 s]
      unfold paddedUniformKet
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hterm]
    rw [sum_qubitVec2]
    simp only [m3VPert, paddedUniformVec,
      pilotQubitVecToNat_natToQubitVec 2 0 (by norm_num),
      pilotQubitVecToNat_natToQubitVec 2 1 (by norm_num),
      pilotQubitVecToNat_natToQubitVec 2 2 (by norm_num),
      pilotQubitVecToNat_natToQubitVec 2 3 (by norm_num),
      show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
      show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte, sub_zero, Nat.cast_ofNat]
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_le : Real.sqrt 3 ≤ 1732051 / 1000000 := by
      have h1 : (Real.sqrt 3) ^ 2 ≤ (1732051 / 1000000 : ℝ) ^ 2 := by rw [hsq3]; norm_num
      nlinarith
    have hinv3 : (1000000 / 1732051 : ℝ) ≤ (Real.sqrt 3)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hsqrt3_pos]
      linarith
    have hexp :
        (209 / 362 - (Real.sqrt 3)⁻¹) ^ 2 + (209 / 362 - (Real.sqrt 3)⁻¹) ^ 2 +
        (209 / 362 - (Real.sqrt 3)⁻¹) ^ 2 + (1 / 362) ^ 2 =
        2 - 627 / 181 * (Real.sqrt 3)⁻¹ := by
      have h3inv : 3 * ((Real.sqrt 3)⁻¹) ^ 2 = 1 := by
        rw [inv_pow, hsq3]; norm_num
      nlinarith [h3inv]
    rw [hexp]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq_le⟩

private def m3P : HermitianMat Qubit ℂ := ((3 : ℝ)⁻¹) • ∑ i : Fin 3, m3Effects i

private def m3C : HermitianMat Qubit ℂ := 1 - m3P

private def m3U_C : Matrix ((QubitVec 2 × Qubit) × Qubit) ((QubitVec 2 × Qubit) × Qubit) ℂ :=
  finiteQubitLCU_C m3U_prep m3U_Ec

private lemma m3C_diag :
    m3C.mat = Matrix.diagonal (fun x : Qubit => if x = 0 then (1 / 2 : ℂ) else (2 / 3 : ℂ)) := by
  ext x y
  dsimp only [m3C, m3P]
  rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Fin.sum_univ_three, Complex.real_smul]
  fin_cases x <;> fin_cases y <;> simp [m3Effects, m3DiagHerm] <;> norm_num

private lemma m3UC_00 : zeroBlock m3U_C 0 0 = (131045 / 262088 : ℂ) := by
  dsimp only [m3U_C]
  rw [finiteQubitLCU_C_zeroBlock, Matrix.sum_apply]
  have hre : ∀ s : QubitVec 2,
      (((‖m3U_prep s 0‖ ^ 2 : ℝ) : ℂ) •
        (if h : pilotQubitVecToNat s < 3 then zeroBlock (m3U_Ec ⟨pilotQubitVecToNat s, h⟩) else 1)) 0 0 =
      (((m3VPert s) ^ 2 *
        (if h : pilotQubitVecToNat s < 3 then
          match (⟨pilotQubitVecToNat s, h⟩ : Fin 3).val with | 0 => (0 : ℝ) | 1 => 1 / 2 | _ => 1
         else 1) : ℝ) : ℂ) := fun s => by
    rw [Matrix.smul_apply, smul_eq_mul, m3U_prep_spec.2 s,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
    congr 1
    split_ifs with hlt
    · have hval : pilotQubitVecToNat s = 0 ∨ pilotQubitVecToNat s = 1 ∨ pilotQubitVecToNat s = 2 := by omega
      rcases hval with h0 | h1 | h2
      · have hi : (⟨pilotQubitVecToNat s, hlt⟩ : Fin 3) = 0 := Fin.ext h0
        rw [hi, m3U_Ec_zb 0, HermitianMat.mat_sub, HermitianMat.mat_one]
        simp [m3Effects, m3DiagHerm]
      · have hi : (⟨pilotQubitVecToNat s, hlt⟩ : Fin 3) = 1 := Fin.ext h1
        rw [hi, m3U_Ec_zb 1, HermitianMat.mat_sub, HermitianMat.mat_one]
        simp [m3Effects, m3DiagHerm]; norm_num
      · have hi : (⟨pilotQubitVecToNat s, hlt⟩ : Fin 3) = 2 := Fin.ext h2
        rw [hi, m3U_Ec_zb 2, HermitianMat.mat_sub, HermitianMat.mat_one]
        simp [m3Effects, m3DiagHerm]
    · simp
  simp_rw [hre, ← Complex.ofReal_sum]
  rw [sum_qubitVec2]
  simp only [m3VPert,
    pilotQubitVecToNat_natToQubitVec 2 0 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 1 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 2 (by norm_num),
    pilotQubitVecToNat_natToQubitVec 2 3 (by norm_num),
    show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    show ¬ (3 : ℕ) < 3 by omega, ↓reduceIte]
  norm_num

private lemma m3_C_err_pos : 0 < ‖zeroBlock m3U_C - m3C.mat‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) ?_
  intro h0
  have hmat0 : zeroBlock m3U_C - m3C.mat = 0 := norm_eq_zero.mp h0.symm
  have h00 := congrFun₂ hmat0 0 0
  have hC00 : m3C.mat 0 0 = (1 / 2 : ℂ) := by rw [m3C_diag]; simp
  simp only [Matrix.sub_apply, Matrix.zero_apply, m3UC_00, hC00] at h00
  norm_num at h00

private lemma m3_C_err_le : ‖zeroBlock m3U_C - m3C.mat‖ ≤ 1 / 175 := by
  have h := finiteQubitLCU_C_err_le (by norm_num : 1 ≤ 3) (by norm_num : 3 ≤ 2 ^ 2)
    m3Effects m3Effects_nonneg m3Effects_le_one
    m3U_prep m3U_prep_spec.1 m3U_Ec (ε_sel := 1 / 350) (ε_E := 0) le_rfl m3_sel_err
    (fun i => by rw [m3U_Ec_zb i, sub_self, norm_zero])
  exact h.trans (by norm_num)

private lemma m3_QEQ_nontrivial :
    (hermPow m3C 2).mat * (m3Effects 0).mat * (hermPow m3C 2).mat ≠ (m3Effects 0).mat ∧
    (hermPow m3C 2).mat * (m3Effects 0).mat * (hermPow m3C 2).mat ≠ 0 := by
  have hE0_eq : (m3Effects 0).mat = (m3DiagHerm 1 0).mat := rfl
  have hQEQ00 : ((hermPow m3C 2).mat * (m3Effects 0).mat * (hermPow m3C 2).mat) 0 0 = (1 / 16 : ℂ) := by
    change (m3C.mat ^ 2 * (m3Effects 0).mat * m3C.mat ^ 2) 0 0 = (1 / 16 : ℂ)
    rw [m3C_diag, hE0_eq]
    simp only [m3DiagHerm, sq, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    norm_num
  constructor
  · intro h
    have h00 := congrFun₂ h 0 0
    have hd00 : (m3DiagHerm 1 0).mat 0 0 = (1 : ℂ) := by simp [m3DiagHerm]
    rw [hQEQ00, hE0_eq, hd00] at h00
    norm_num at h00
  · intro h
    have h00 := congrFun₂ h 0 0
    rw [hQEQ00] at h00
    norm_num at h00

private lemma m3_QEQ_err :
    ∀ t : ℕ, t = 2 → ∀ i : Fin 3,
      ‖zeroBlock (finiteQubitFilteredQEQ t m3U_C (m3U_E i)) -
        ((hermPow m3C t).mat * (m3Effects i).mat * (hermPow m3C t).mat)‖ ≤ 4 / 175 := by
  intro t ht i
  have hP := avgEffects_bounds (by norm_num : 1 ≤ 3) m3Effects m3Effects_nonneg m3Effects_le_one
  have hUC := finiteQubitLCU_C_unitary m3U_prep m3U_prep_spec.1 m3U_Ec m3U_Ec_unitary
  have h := finiteQubitFilteredQEQ_err_le t m3C (m3Effects i) (sub_nonneg.mpr hP.2) (sub_le_self 1 hP.1)
    (m3Effects_nonneg i) (m3Effects_le_one i) m3U_C hUC (m3U_E i) (m3U_E_unitary i)
    m3_C_err_le (by rw [m3U_E_zb i, sub_self, norm_zero])
  exact h.trans (by rw [ht]; norm_num)

private lemma m3_pilot_tv :
    ∀ ω : MState Qubit,
      tvDist ((seqZeroCheckPOVM m3U_C
          (finiteQubitLCU_C_unitary m3U_prep m3U_prep_spec.1 m3U_Ec m3U_Ec_unitary)
          (by norm_num : 1 ≤ 4)).measure ω)
        ((pilotStepPOVM m3P
          (avgEffects_bounds (by norm_num : 1 ≤ 3) m3Effects m3Effects_nonneg m3Effects_le_one).1
          (avgEffects_bounds (by norm_num : 1 ≤ 3) m3Effects m3Effects_nonneg m3Effects_le_one).2
          (by norm_num : 1 ≤ 4)).measure ω) ≤ 12 / 175 := by
  intro ω
  have hP := avgEffects_bounds (by norm_num : 1 ≤ 3) m3Effects m3Effects_nonneg m3Effects_le_one
  have hUC := finiteQubitLCU_C_unitary m3U_prep m3U_prep_spec.1 m3U_Ec m3U_Ec_unitary
  have h := seqZeroCheckPOVM_tvDist_le m3P hP.1 hP.2 m3U_C hUC m3_C_err_le (by norm_num : 1 ≤ 4) ω
  exact h.trans (by norm_num)

/-- Concrete Pythagorean 1-qubit workspace-leakage unitary (`201² + 20200² = 20201²`),
    with strictly nonzero leakage amplitude `201 / 20201` onto `w = 1` and norm error `≤ 1 / 100`. -/
private def m3LeakRotW : Matrix Qubit Qubit ℂ :=
  Matrix.of fun a b =>
    match a.val, b.val with
    | 0, 0 => (20200 / 20201 : ℂ)
    | 0, 1 => (-(201 / 20201) : ℂ)
    | 1, 0 => (201 / 20201 : ℂ)
    | _, _ => (20200 / 20201 : ℂ)

private lemma m3LeakRotW_unitary : m3LeakRotW ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp [m3LeakRotW] <;> norm_num

private def m3QEQIdeal (i : Fin 3) : HermitianMat Qubit ℂ :=
  ⟨(hermPow m3C 2).mat * (m3Effects i).mat * (hermPow m3C 2).mat, by
    show ((hermPow m3C 2).mat * (m3Effects i).mat * (hermPow m3C 2).mat)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hermPow m3C 2).H.eq,
      (m3Effects i).H.eq, Matrix.mul_assoc]⟩

private def m3QEQApprox (i : Fin 3) : HermitianMat Qubit ℂ :=
  ⟨(zeroBlock m3U_C) ^ 2 * zeroBlock (m3U_E i) * (zeroBlock m3U_C) ^ 2, by
    have hUC_H : (zeroBlock m3U_C).IsHermitian :=
      finiteQubitLCU_C_zeroBlock_isHermitian m3U_prep m3U_Ec (fun j => by
        rw [m3U_Ec_zb j]; exact (1 - m3Effects j).H)
    have hUE_H : (zeroBlock (m3U_E i)).IsHermitian := by
      rw [m3U_E_zb i]; exact (m3Effects i).H
    show ((zeroBlock m3U_C) ^ 2 * zeroBlock (m3U_E i) * (zeroBlock m3U_C) ^ 2)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow,
      hUC_H.eq, hUE_H.eq, Matrix.mul_assoc]⟩

private lemma m3QEQApprox_err (i : Fin 3) :
    ‖(m3QEQApprox i).mat - (m3QEQIdeal i).mat‖ ≤ 4 / 175 := by
  have hUC := finiteQubitLCU_C_unitary m3U_prep m3U_prep_spec.1 m3U_Ec m3U_Ec_unitary
  have hspec := (finiteQubitFilteredQEQ_spec 2 m3U_C hUC (m3U_E i) (m3U_E_unitary i)).2
  have h := m3_QEQ_err 2 rfl i
  rwa [hspec] at h

private def m3LeakV_slot (b : Fin 3 → Fin (4 * 1)) (g : QubitVec 3) :
    Matrix (Qubit × (QubitVec (4 * 1) × Qubit)) (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ :=
  let U_ap := unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1
  Matrix.of fun p q => m3LeakRotW p.1 q.1 * U_ap p.2 q.2

private lemma m3LeakV_slot_unitary (b : Fin 3 → Fin (4 * 1)) (g : QubitVec 3) :
    m3LeakV_slot b g ∈ Matrix.unitaryGroup (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ := by
  have hR := (Matrix.mem_unitaryGroup_iff').mp m3LeakRotW_unitary
  have hU := (Matrix.mem_unitaryGroup_iff').mp
    (unitaryEvol_unitary (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1)
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨w₁, s₁⟩ ⟨w₂, s₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    m3LeakV_slot, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, star_mul']
  rw [Fintype.sum_prod_type]
  have hfac : ∀ w : Qubit, ∑ s : QubitVec (4 * 1) × Qubit,
      star (m3LeakRotW w w₁) * star (unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1 s s₁) *
        (m3LeakRotW w w₂ * unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1 s s₂) =
      (star (m3LeakRotW w w₁) * m3LeakRotW w w₂) *
        ∑ s : QubitVec (4 * 1) × Qubit,
          star (unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1 s s₁) *
            unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1 s s₂ := fun w => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hfac, ← Finset.sum_mul]
  have h1 := congrFun₂ hR w₁ w₂
  have h2 := congrFun₂ hU s₁ s₂
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] at h1 h2
  rw [h1, h2]
  by_cases hw : w₁ = w₂ <;> by_cases hs : s₁ = s₂ <;> simp [hw, hs]

private lemma m3LeakV_slot_sim_err (b : Fin 3 → Fin (4 * 1)) (g : QubitVec 3)
    {ref : Type} [Fintype ref] [DecidableEq ref]
    (χ : EuclideanSpace ℂ ((QubitVec (4 * 1) × Qubit) × ref)) (hχ : ‖χ‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (m3LeakV_slot b g)) (embedClean χ) -
      embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1)) χ)‖ ≤
      1 / 100 := by
  let U_ap := unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1
  have hU_ap : U_ap ∈ Matrix.unitaryGroup (QubitVec (4 * 1) × Qubit) ℂ := unitaryEvol_unitary _ _
  let v := Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U_ap) χ
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    have hUU := (Matrix.mem_unitaryGroup_iff').mp hU_ap
    have hnorm : ‖v‖ ^ 2 = ‖χ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      conv_lhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hL : ∑ s : QubitVec (4 * 1) × Qubit, ‖v.ofLp (s, r)‖ ^ 2 =
          (∑ s : QubitVec (4 * 1) × Qubit,
            star (∑ s' : QubitVec (4 * 1) × Qubit, U_ap s s' * χ.ofLp (s', r)) *
              (∑ s' : QubitVec (4 * 1) × Qubit, U_ap s s' * χ.ofLp (s', r))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hvs : v.ofLp (s, r) = ∑ s' : QubitVec (4 * 1) × Qubit, U_ap s s' * χ.ofLp (s', r) := by
          simp only [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef,
            Matrix.of_apply]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s' _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hne; simp [Ne.symm hne]
          · simp
        rw [hvs, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hL]
      have hR : (∑ s : QubitVec (4 * 1) × Qubit,
            star (∑ s' : QubitVec (4 * 1) × Qubit, U_ap s s' * χ.ofLp (s', r)) *
              (∑ s' : QubitVec (4 * 1) × Qubit, U_ap s s' * χ.ofLp (s', r))) =
          ∑ s' : QubitVec (4 * 1) × Qubit, star (χ.ofLp (s', r)) * χ.ofLp (s', r) := by
        simp_rw [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext s₁
          rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single s₁]
        · have hfac : ∑ s : QubitVec (4 * 1) × Qubit,
              star (U_ap s s₁) * star (χ.ofLp (s₁, r)) * (U_ap s s₁ * χ.ofLp (s₁, r)) =
            (∑ s : QubitVec (4 * 1) × Qubit, star (U_ap s s₁) * U_ap s s₁) *
              (star (χ.ofLp (s₁, r)) * χ.ofLp (s₁, r)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [hfac]
          have h1 := congrFun₂ hUU s₁ s₁
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply, ↓reduceIte] at h1
          rw [h1, one_mul]
        · intro s₂ _ hne
          have hfac : ∑ s : QubitVec (4 * 1) × Qubit,
              star (U_ap s s₁) * star (χ.ofLp (s₁, r)) * (U_ap s s₂ * χ.ofLp (s₂, r)) =
            (∑ s : QubitVec (4 * 1) × Qubit, star (U_ap s s₁) * U_ap s s₂) *
              (star (χ.ofLp (s₁, r)) * χ.ofLp (s₂, r)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          rw [hfac]
          have h1 := congrFun₂ hUU s₁ s₂
          simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply, Ne.symm hne, ↓reduceIte] at h1
          rw [h1, zero_mul]
        · simp
      rw [hR, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, hχ]; norm_num
  have hsq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (m3LeakV_slot b g)) (embedClean χ) -
        embedClean v‖ ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type]
    have hpt : ∀ (w : Qubit) (sr : (QubitVec (4 * 1) × Qubit) × ref),
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (m3LeakV_slot b g)) (embedClean χ) -
          embedClean v).ofLp (w, sr) =
        (m3LeakRotW w 0 - if w = 0 then 1 else 0) * v.ofLp sr := fun w sr => by
      simp only [PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        liftWorkRef, embedClean, Matrix.of_apply, m3LeakV_slot]
      conv_lhs => arg 1; rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Qubit)]
      · simp only [↓reduceIte]
        have hv_sr : v.ofLp sr =
            ∑ sr' : (QubitVec (4 * 1) × Qubit) × ref,
              (if sr.2 = sr'.2 then U_ap sr.1 sr'.1 else 0) * χ.ofLp sr' := by
          simp only [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef,
            Matrix.of_apply]
        rw [hv_sr, sub_mul, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun sr' _ => by split_ifs <;> ring
        · split_ifs <;> simp
      · intro w' _ hne; refine Finset.sum_eq_zero fun sr' _ => by simp [hne]
      · simp
    simp_rw [hpt, norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq v, hv_sq,
      mul_one, Fin.sum_univ_two]
    simp only [m3LeakRotW, Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show (1 : Qubit) ≠ 0 by decide, sub_zero]
    have h0 : ‖(20200 / 20201 : ℂ) - 1‖ ^ 2 = (1 / 20201 : ℝ) ^ 2 := by
      have hrew : (20200 / 20201 : ℂ) - 1 = ((-1 / 20201 : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.norm_real, Real.norm_eq_abs, sq_abs]; norm_num
    have h1 : ‖(201 / 20201 : ℂ)‖ ^ 2 = (201 / 20201 : ℝ) ^ 2 := by
      have hrew : (201 / 20201 : ℂ) = ((201 / 20201 : ℝ) : ℂ) := by push_cast; rfl
      rw [hrew, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0, h1]
    norm_num
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
    (liftWorkRef (ref := ref) (m3LeakV_slot b g)) (embedClean χ) - embedClean v)]

private lemma m3_two_slot_reset
    (V_slot : (Fin 3 → Fin (4 * 1)) → QubitVec 3 →
      Matrix (Qubit × (QubitVec (4 * 1) × Qubit)) (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ)
    (ω : MState Qubit) :
    seqResetMultiSlotDist (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8 V_slot hV_slot ω =
      (compMultiSlotPOVM (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8 V_slot hV_slot).measure ω :=
  seqResetMultiSlotDist_eq_compMultiSlotPOVM (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8 V_slot hV_slot ω

private lemma hashedSlotHam_zero_eq_shifted {M k : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (QEQ : Fin M → HermitianMat d ℂ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    hashedSlotHam 0 (fun i => (1 / 2 : ℝ) • QEQ i) lam b g =
      hashedSlotShiftedHam (fun _ => 0) lam b g QEQ + (0 : ℝ) • 1 := by
  apply Subtype.ext
  rw [zero_smul, add_zero]
  change blockDiag (fun z => (hashedBranchH 0 (fun i => (1 / 2 : ℝ) • QEQ i) lam b g z).mat) =
    (hashedSlotShiftedHam (fun _ => 0) lam b g QEQ).mat
  ext ⟨z₁, x₁⟩ ⟨z₂, x₂⟩
  have hS : (hashedSlotShiftedHam (fun _ => 0) lam b g QEQ).mat (z₁, x₁) (z₂, x₂) =
      ∑ i : Fin M, (((lam * qubitSign (g i) / 2 : ℝ) : ℂ) *
        (probeZ (4 * k) (b i) z₁ z₂ * (QEQ i).mat x₁ x₂)) := by
    change (∑ i : Fin M, _ : Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ) _ _ = _
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.add_apply, Matrix.of_apply]
  rw [hS]
  simp only [blockDiag, Matrix.of_apply, probeZ_apply]
  by_cases hz : z₁ = z₂
  · subst hz
    simp only [↓reduceIte, hashedBranchH_eq_sum, zero_add, HermitianMat.mat_finset_sum,
      HermitianMat.mat_smul, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  · simp [hz]

private lemma m3_two_slot_end_to_end_tv (ω : MState Qubit) :
    let R_id : Fin 3 → HermitianMat Qubit ℂ := fun i => (1 / 2 : ℝ) • m3QEQIdeal i
    tvDist (seqResetMultiSlotDist (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8
              m3LeakV_slot m3LeakV_slot_unitary ω)
           ((multiSlotPOVM 0 R_id (1 / 2 : ℝ) (by norm_num : 1 ≤ 1) 2).measure ω) ≤ 1 / 8 := by
  intro R_id
  have htv := seqResetMultiSlotDist_approx_tvDist_le (M := 3) (k := 1) (L := 2)
    0 R_id (fun _ => 0) (1 / 2 : ℝ) 0 (by norm_num : 1 ≤ 1) 8
    m3QEQIdeal m3QEQApprox (fun b g => hashedSlotHam_zero_eq_shifted m3QEQIdeal (1 / 2 : ℝ) b g)
    m3QEQApprox_err m3LeakV_slot m3LeakV_slot_unitary m3LeakV_slot_sim_err ω
  have hpow : (2 : ℝ) ^ (-((8 : ℕ) : ℝ)) = 1 / 256 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsum : (∑ _i : Fin 3, (|(0 : ℝ)| + |(1 / 2 : ℝ)|) / 2) = 3 / 4 := by
    simp; norm_num
  refine htv.trans ?_
  rw [hsum, hpow]
  norm_num

/-- **Concrete Regression Theorem for Item 06 Check (`regression_item06_M3_two_slots_nonzero_err`)**:
    Instantiates the EXACT Item 06 check with **STRICTLY NONTRIVIAL `< 1` BOUNDS EVERYWHERE**:
    - **`M = 3`** (non-power-of-two! Realized on `selQubits 3 = 2` selector qubits `QubitVec 2`,
      with `2^2 = 4` states and 1 padded state `s = 3`);
    - Concrete 1-qubit diagonal effects `E₀ = diag(1, 0)`, `E₁ = diag(1/2, 0)`, `E₂ = diag(0, 1)`
      giving nontrivial `P = diag(1/2, 1/3)`, `C = 1 - P = diag(1/2, 2/3)`, and nontrivial `t = 2`
      filtering `Q = C^2 = diag(1/4, 4/9)` (`Q E₀ Q = diag(1/16, 0) ≠ E₀`, `≠ 0`);
    - Concrete **perturbed rational unit selector vector `v_pert = (209/362, 209/362, 209/362, 1/362)`**
      (`3*209² + 1² = 362²`, nonzero padding weight `1/131044 > 0`, `ℓ₂` error `≤ 1/350`),
      compiled into explicit finite-qubit unitary `U_prep = finiteQubitStatePrep v_pert ∈ U(QubitVec 2)`;
    - Proves:
      1. **Strictly nonzero tight approximation error** `0 < ‖zeroBlock U_C - C.mat‖ ≤ 1/175 < 1`
         (exact discrepancy `131045/262088 - 1/2 = 1/262088 > 0` on `|0⟩`!);
      2. **Nontrivial `t = 2` filtering & tight `< 1` both-sides filtered-effect bound**:
         `‖zeroBlock (U_QEQ i) - (Q * E_i * Q).mat‖ ≤ 4/175 < 1` and `Q E₀ Q ≠ E₀ ∧ ≠ 0`;
      3. **Tight `< 1` pilot first-failure TV bound** at `X = 4` (`tvDist ≤ 12/175 < 1`), PLUS
         operational single-ancilla sequential reset equivalence `seqPilotResetState = seqZeroCheckPOVM`;
      4. **`L = 2`-slot sequential measure-discard-reset joint record law** `= deferred seqIso` law
         AND **concrete `< 1/8 < 1` end-to-end 2-slot TV bound to ideal `multiSlotPOVM`** with
         explicit nonzero Pythagorean workspace leakage `m3LeakRotW 1 0 = 201/20201 ≠ 0` (`ξ_slot = 1/100`),
         approximate `t = 2` `QEQ`, and `p_coin = 8`;
      5. **Operational workspace recycling aligned 1-to-1 with Clause (4)'s actual qubit dimensions**
         (`d = Qubit (1)`, `W = Qubit (1)`, `P = QubitVec 4 (4)`, `L = 2`):
         proves old workspace drops to `⟨1, 0, 0⟩` BEFORE slot 1 reuses it, peak live qubits over
         BOTH slots `= 1 + 1 + 4 = 6 < 1 + 2 * 1 + 4 = 7`, and early stop preserves `peakLive ≤ 6`! -/
theorem regression_item06_M3_two_slots_nonzero_err :
    selQubits 3 = 2 ∧
    ∃ (E : Fin 3 → HermitianMat Qubit ℂ)
      (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
      (U_prep : Matrix (QubitVec 2) (QubitVec 2) ℂ)
      (U_E U_Ec : Fin 3 → Matrix (Qubit × Qubit) (Qubit × Qubit) ℂ)
      (hU_prep : U_prep ∈ Matrix.unitaryGroup (QubitVec 2) ℂ)
      (hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ)
      (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (Qubit × Qubit) ℂ),
      let P : HermitianMat Qubit ℂ := ((3 : ℝ)⁻¹) • ∑ i : Fin 3, E i
      let hP := avgEffects_bounds (by norm_num : 1 ≤ 3) E hE0 hE1
      let C : HermitianMat Qubit ℂ := 1 - P
      let Q : HermitianMat Qubit ℂ := hermPow C 2
      let U_C := finiteQubitLCU_C U_prep U_Ec
      let hUC := finiteQubitLCU_C_unitary U_prep hU_prep U_Ec hUEc
      -- (1) Strictly nonzero tight `< 1` approximation error on finite-qubit padded selector (`M = 3, r = 2`)
      0 < ‖zeroBlock U_C - C.mat‖ ∧
      ‖zeroBlock U_C - C.mat‖ ≤ 1 / 175 ∧
      -- (2) Nontrivial `t = 2` filtering and tight `< 1` both-sides filtered-effect error bound
      Q.mat * (E 0).mat * Q.mat ≠ (E 0).mat ∧
      Q.mat * (E 0).mat * Q.mat ≠ 0 ∧
      (∀ t : ℕ, t = 2 → ∀ i : Fin 3,
        ‖zeroBlock (finiteQubitFilteredQEQ t U_C (U_E i)) -
          ((hermPow C t).mat * (E i).mat * (hermPow C t).mat)‖ ≤ 4 / 175) ∧
      -- (3) Tight `< 1` pilot first-failure TV bound at `X = 4` + single-ancilla sequential reset law
      (∀ ω : MState Qubit,
        tvDist ((seqZeroCheckPOVM U_C hUC (by norm_num : 1 ≤ 4)).measure ω)
               ((pilotStepPOVM P hP.1 hP.2 (by norm_num : 1 ≤ 4)).measure ω) ≤ 12 / 175) ∧
      (∀ (ω : MState Qubit) (j : Fin 4),
        (seqPilotResetState U_C j ω.m).trace.re =
          ((seqZeroCheckPOVM U_C hUC (by norm_num : 1 ≤ 4)).measure ω j : ℝ)) ∧
      -- (4) 2-slot sequential measure-discard-reset = deferred `seqIso` AND `< 1/8` TV to ideal `multiSlotPOVM`
      --     with concrete nonzero workspace leakage (`201/20201 ≠ 0`), approx `t = 2` `QEQ`, and `p_coin = 8`
      (∀ (V_slot : (Fin 3 → Fin (4 * 1)) → QubitVec 3 →
            Matrix (Qubit × (QubitVec (4 * 1) × Qubit)) (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ)
          (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ)
          (ω : MState Qubit),
        seqResetMultiSlotDist (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8 V_slot hV_slot ω =
          (compMultiSlotPOVM (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8 V_slot hV_slot).measure ω) ∧
      (∃ (V_leak : (Fin 3 → Fin (4 * 1)) → QubitVec 3 →
            Matrix (Qubit × (QubitVec (4 * 1) × Qubit)) (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ)
         (hV_leak : ∀ b g, V_leak b g ∈ Matrix.unitaryGroup (Qubit × (QubitVec (4 * 1) × Qubit)) ℂ),
         -- Strictly nonzero workspace leakage into `w = 1`
         (∀ b g, ∃ s : QubitVec (4 * 1) × Qubit, V_leak b g (1, s) (0, 0) ≠ 0) ∧
         -- Concrete `< 1/8 < 1` end-to-end 2-slot TV bound to ideal `multiSlotPOVM`
         (∀ ω : MState Qubit,
           let R_id : Fin 3 → HermitianMat Qubit ℂ := fun i =>
             (1 / 2 : ℝ) • ⟨Q.mat * (E i).mat * Q.mat, by
               show (Q.mat * (E i).mat * Q.mat)ᴴ = _
               rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q.H.eq, (E i).H.eq,
                 Matrix.mul_assoc]⟩
           tvDist (seqResetMultiSlotDist (M := 3) (k := 1) (L := 2) (by norm_num : 1 ≤ 1) 8
                    V_leak hV_leak ω)
                  ((multiSlotPOVM 0 R_id (1 / 2 : ℝ) (by norm_num : 1 ≤ 1) 2).measure ω) ≤ 1 / 8)) ∧
      -- (5) Aligned with Clause (4)'s actual qubit dimensions (`nData = 1`, `wSlot = 1`, `pSlot = 4`, `L = 2`):
      --     old workspace drops to 0 before slot 1 reuse, single-slot peak `6 < 7`, early stop preserved
      execMemFinal ⟨0, 0, 0⟩
        (.allocData 1 :: repeatMemOps 1 [.allocWorkProbe 1 4, .measureDiscardResetWorkProbe]) = ⟨1, 0, 0⟩ ∧
      peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ (slotShotMemOps 1 1 4 2)) = 6 ∧
      6 < 1 + 2 * 1 + 4 ∧
      peakLiveOfTrace (execMemTrace ⟨0, 0, 0⟩ ((slotShotMemOps 1 1 4 2).take 3 ++ [.discardAll])) ≤ 6 := by
  have hsel3 : selQubits 3 = 2 := by
    unfold selQubits
    have hcl : Nat.clog 2 3 = 2 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by norm_num)
      · exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by norm_num)
    rw [hcl]; norm_num
  refine ⟨hsel3, m3Effects, m3Effects_nonneg, m3Effects_le_one,
    m3U_prep, m3U_E, m3U_Ec, m3U_prep_spec.1, m3U_E_unitary, m3U_Ec_unitary, ?_⟩
  have hleak_nz : ∀ b g, ∃ s : QubitVec (4 * 1) × Qubit, m3LeakV_slot b g (1, s) (0, 0) ≠ 0 := by
    intro b g
    let U_ap := unitaryEvol (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1
    have hU := (Matrix.mem_unitaryGroup_iff').mp (unitaryEvol_unitary
      (hashedSlotShiftedHam (fun _ => 0) (1 / 2) b g m3QEQApprox) 1)
    by_contra hall
    push Not at hall
    have hcol : ∀ s, U_ap s 0 = 0 := fun s => by
      have hs := hall s
      simp only [m3LeakV_slot, Matrix.of_apply, m3LeakRotW, Fin.val_one, Fin.val_zero] at hs
      have hne : (201 / 20201 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hs).resolve_left hne
    have h00 := congrFun₂ hU 0 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, ↓reduceIte] at h00
    have hz : (∑ s : QubitVec (4 * 1) × Qubit, star (U_ap s 0) * U_ap s 0) = 0 :=
      Finset.sum_eq_zero fun s _ => by simp [hcol s]
    rw [hz] at h00
    exact zero_ne_one h00
  have hdrop := slotShotMemOps_drops_work_before_reuse 1 1 4 1
  have hpeak := slotShotMemOps_peakLive_eq 1 1 4 2 (by norm_num)
  have hearly := (earlyStop_prefix_peakLive_le ⟨0, 0, 0⟩ (slotShotMemOps 1 1 4 2) 3).trans_eq hpeak
  exact ⟨m3_C_err_pos, m3_C_err_le, m3_QEQ_nontrivial.1, m3_QEQ_nontrivial.2, m3_QEQ_err, m3_pilot_tv,
    fun ω j => seqPilotResetState_prob_eq_seqZeroCheckPOVM m3U_C
      (finiteQubitLCU_C_unitary m3U_prep m3U_prep_spec.1 m3U_Ec m3U_Ec_unitary) (by norm_num) ω j,
    m3_two_slot_reset, ⟨m3LeakV_slot, m3LeakV_slot_unitary, hleak_nz, m3_two_slot_end_to_end_tv⟩,
    hdrop, hpeak, by norm_num, hearly⟩

end ConcreteRegressions

end QuantumExactPilotAndSpace

end WUP.GeneralTomography

