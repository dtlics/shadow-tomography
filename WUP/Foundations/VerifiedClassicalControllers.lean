import WUP.Foundations.BitCost
import WUP.Foundations.CompiledProtocol
import WUP.PauliTomography.CompiledRuntime
import WUP.PauliTomography.PairCompiled
import WUP.GeneralTomography.CompiledMain
import WUP.ADAPTGradients.CompiledRuns

/-!
# Verified Executable Bit-Level Classical Controllers (`WUP.Foundations.VerifiedClassicalControllers`)

Connects EVERY classical subroutine of:
- **Main Theorem 1** (`WUP.PauliTomography.CompiledRuntime`),
- **Proposition E.4** (`WUP.PauliTomography.PairCompiled`),
- **Main Theorem 2 & Theorem H.8** (`WUP.GeneralTomography.CompiledMain`, `CompiledRetained`,
  `CompiledFresh`, `CompiledSpace`), and
- **Corollary L.1** (`WUP.ADAPTGradients.CompiledRuns`, `CompiledStage1`)

to **purely computable** 1-bit-gate implementations built on `WUP.Foundations.BitCost.BitComp`,
proving BOTH:
1. **Exact functional / distributional agreement** with the mathematical specifications
   (`pauliId` dedup & `(pauliCommMatrix P).rank`, binary-search `ctrlCumSampleBin` matching
   `roundCumProbDist` & `compiledSuffixDist` in `O(log D * (p_bits + log D))` 1-bit gates,
   `realMedian`, `kthOrderStat`, `nextPeelingSigns`, `peelingMidAt`, `gridMid`,
   CountSketch `ZMod 2` decoding, feedback linear combinations, voting step & majority sign,
   and tied-gradient matrix-vector combination), AND
2. **Protocol-level bit-gate certification** (`CostedBatchProtocol.bitCertify`,
   `bitCertifyTwoStage`): upgrades every compiled protocol so that **every single executable
   `BitComp` subroutine's actual 1-bit gate step count (`exec.steps`) is explicitly proved
   `≤` the protocol's charged `transcriptBitOps τ` (resp. `stage1BitOps`, `prepBitOpsPerCopyOf τ.1`,
   `actualBitOps τ`) along EVERY transcript `τ`**, while preserving `toProtocol`, `compiledRunLaw`,
   copy counts, peak live qubits, oracle counts, polynomial worst-case `transcriptWork` / `actualWork`,
   and `≥ 1 - δ` Born-rule simultaneous accuracy!
-/

namespace WUP.Foundations

open BigOperators Matrix

/-! ## Section 1: Purely Computable Classical Controllers (`ZERO noncomputable`) -/

section ComputableControllers

/-- 1. Computable Pauli deduplication and `GF(2)` commutation-rank controller
    (`steps ≤ 16 * M^2 * (n + M + 1)`). -/
def ctrlPauliDedupAndRank (n M : ℕ) (P : Fin M → PauliString n) : BitComp (ℕ × ℕ) :=
  bitPauliDedupAndRank n M P

lemma ctrlPauliDedupAndRank_steps_le (n M : ℕ) (P : Fin M → PauliString n) :
    (ctrlPauliDedupAndRank n M P).steps ≤ 16 * M ^ 2 * (n + M + 1) :=
  bitPauliDedupAndRank_steps_le n M P

/-- 2a. Computable linear-scan `p_bits`-bit dyadic CDF sampler (`steps ≤ 16 * D * p_bits`
    for `1 ≤ p_bits`). -/
def ctrlCumSample (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) : BitComp (Fin D) :=
  bitCumSample D p_bits hD F_nat coin

lemma ctrlCumSample_steps_le_add_one (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (ctrlCumSample D p_bits hD F_nat coin).steps ≤ 16 * D * (p_bits + 1) :=
  bitCumSample_steps_le_add_one D p_bits hD F_nat coin

lemma ctrlCumSample_steps_le (D p_bits : ℕ) (hD : 0 < D) (hp : 1 ≤ p_bits)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (ctrlCumSample D p_bits hD F_nat coin).steps ≤ 16 * D * p_bits :=
  bitCumSample_steps_le D p_bits hD hp F_nat coin

/-- Zero-cost 1-bit wire right-shift (`x ↦ x / 2` in unsigned binary). -/
def wordShr1 : {w : ℕ} → BitWord w → BitWord w
  | 0, _ => Fin.elim0
  | w + 1, x => snocBit (fun i : Fin w => x i.succ) false

lemma wordToNat_wordShr1 : ∀ {w : ℕ} (x : BitWord w), wordToNat (wordShr1 x) = wordToNat x / 2
  | 0, x => by simp [wordToNat]
  | w + 1, x => by
      change wordToNat (snocBit (fun i : Fin w => x i.succ) false) =
        ((x 0).toNat + 2 * wordToNat (fun i : Fin w => x i.succ)) / 2
      rw [wordToNat_snocBit]
      cases x 0
      · simp
      · simp; omega

/-- Single binary-search bracket update on `(lo, hi)` using 1-bit-gate `rippleAdd`, zero-cost
    `wordShr1`, `bitCumSampleEntry`, and two `wordMux` gates (`≤ 7 * w_idx + 7 * p_bits + 3` steps). -/
def ctrlCumSampleBinStep (D p_bits w_idx : ℕ)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits)
    (st : BitWord w_idx × BitWord w_idx) : BitComp (BitWord w_idx × BitWord w_idx) :=
  (rippleAdd w_idx st.1 st.2 false).bind fun sumRes =>
    let mid : BitWord w_idx := wordShr1 sumRes.1
    let midIdx : Fin (D + 1) :=
      if h : wordToNat mid ≤ D then ⟨wordToNat mid, Nat.lt_succ_of_le h⟩ else Fin.last D
    (bitCumSampleEntry p_bits (F_nat midIdx) coin).bind fun ok =>
      (wordMux w_idx ok mid st.1).bind fun lo' =>
        (wordMux w_idx ok st.2 mid).map fun hi' => (lo', hi')

lemma ctrlCumSampleBinStep_steps_le (D p_bits w_idx : ℕ)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits)
    (st : BitWord w_idx × BitWord w_idx) :
    (ctrlCumSampleBinStep D p_bits w_idx F_nat coin st).steps ≤ 7 * w_idx + 7 * p_bits + 3 := by
  simp only [ctrlCumSampleBinStep, BitComp.bind_steps, BitComp.map_steps, rippleAdd_steps,
    wordMux_steps]
  have h := bitCumSampleEntry_steps_le p_bits
    (F_nat (if h : wordToNat (wordShr1 (rippleAdd w_idx st.1 st.2 false).val.1) ≤ D
      then ⟨wordToNat (wordShr1 (rippleAdd w_idx st.1 st.2 false).val.1), Nat.lt_succ_of_le h⟩
      else Fin.last D)) coin
  omega

/-- 2b. **Computable binary-search `p_bits`-bit dyadic CDF sampler** running in
    `O(log D * (p_bits + log D))` 1-bit gates (`≤ 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 1)`),
    polylogarithmic in `D` (crucial for exponentially large suffix spaces `|ι| = 2^n` in
    Corollary L.1!). -/
def ctrlCumSampleBin (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) : BitComp (Fin D) :=
  let depth := Nat.clog 2 D
  let w_idx := depth + 1
  (BitComp.iter depth (zeroWord w_idx, natToWord w_idx D)
      (fun _ st => ctrlCumSampleBinStep D p_bits w_idx F_nat coin st)).map fun res =>
    if h : wordToNat res.1 < D then ⟨wordToNat res.1, h⟩ else ⟨0, hD⟩

lemma ctrlCumSampleBin_steps_le (D p_bits : ℕ) (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1)) (coin : BitWord p_bits) :
    (ctrlCumSampleBin D p_bits hD F_nat coin).steps ≤
      16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 1) := by
  simp only [ctrlCumSampleBin, BitComp.map_steps]
  set depth := Nat.clog 2 D
  set w_idx := depth + 1
  have hit := BitComp.iter_steps_le depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ctrlCumSampleBinStep D p_bits w_idx F_nat coin st)
    (7 * w_idx + 7 * p_bits + 3)
    (fun _ st => ctrlCumSampleBinStep_steps_le D p_bits w_idx F_nat coin st)
  have hdepth_le : depth ≤ Nat.clog 2 (max 2 D) := Nat.clog_mono_right 2 (le_max_right 2 D)
  have hstep_le : 7 * w_idx + 7 * p_bits + 3 ≤ 16 * (p_bits + Nat.clog 2 (max 2 D) + 1) := by
    dsimp only [w_idx]; omega
  calc (BitComp.iter depth _ _).steps
      ≤ depth * (7 * w_idx + 7 * p_bits + 3) := hit
    _ ≤ Nat.clog 2 (max 2 D) * (16 * (p_bits + Nat.clog 2 (max 2 D) + 1)) :=
        Nat.mul_le_mul hdepth_le hstep_le
    _ = 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 1) := by ring

/-- Exact equivalence of binary-search `ctrlCumSampleBin` and linear-scan `bitCumSample` on EVERY
    monotone `p_bits`-bit CDF table `F_nat` and EVERY coin `coin : BitWord p_bits`! -/
theorem ctrlCumSampleBin_val_eq_bitCumSample {D p_bits : ℕ} (hD : 0 < D)
    (F_nat : Fin (D + 1) → BitWord (p_bits + 1))
    (h0 : wordToNat (F_nat 0) = 0)
    (h1 : wordToNat (F_nat (Fin.last D)) = 2 ^ p_bits)
    (hmono : ∀ j : Fin D, wordToNat (F_nat j.castSucc) ≤ wordToNat (F_nat j.succ))
    (coin : BitWord p_bits) :
    (ctrlCumSampleBin D p_bits hD F_nat coin).val = (bitCumSample D p_bits hD F_nat coin).val := by
  set depth := Nat.clog 2 D
  set w_idx := depth + 1
  have hD_le_pow : D ≤ 2 ^ depth := Nat.le_pow_clog (by omega) D
  have h2D_le : 2 * D ≤ 2 ^ w_idx := by
    dsimp only [w_idx]; rw [pow_succ']; omega
  have hcoin_lt : wordToNat coin < 2 ^ p_bits := wordToNat_lt coin
  let Inv : ℕ → BitWord w_idx × BitWord w_idx → Prop := fun k st =>
    ∃ (hlo_lt : wordToNat st.1 < wordToNat st.2) (hhi_le : wordToNat st.2 ≤ D),
      wordToNat (F_nat ⟨wordToNat st.1, by omega⟩) ≤ wordToNat coin ∧
      wordToNat coin < wordToNat (F_nat ⟨wordToNat st.2, by omega⟩) ∧
      (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k < D
  have hbase : Inv 0 (zeroWord w_idx, natToWord w_idx D) := by
    have hlo0 : wordToNat (zeroWord w_idx) = 0 := wordToNat_zeroWord w_idx
    have hhiD : wordToNat (natToWord w_idx D) = D := wordToNat_natToWord_of_lt (by omega)
    refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_⟩
    · dsimp only
      have hf0 : (⟨wordToNat (zeroWord w_idx), by omega⟩ : Fin (D + 1)) = 0 := Fin.ext hlo0
      rw [hf0, h0]; exact Nat.zero_le _
    · dsimp only
      have hf1 : (⟨wordToNat (natToWord w_idx D), by omega⟩ : Fin (D + 1)) = Fin.last D := Fin.ext hhiD
      rw [hf1, h1]; exact hcoin_lt
    · dsimp only; rw [hlo0, hhiD, pow_zero, mul_one]; omega
  have hstep : ∀ (k : ℕ) (st : BitWord w_idx × BitWord w_idx),
      Inv k st → Inv (k + 1) (ctrlCumSampleBinStep D p_bits w_idx F_nat coin st).val := by
    intro k st ⟨hlo_lt, hhi_le, hF_lo, hF_hi, hgap⟩
    simp only [ctrlCumSampleBinStep, BitComp.bind_val, BitComp.map_val, bitCumSampleEntry_val,
      wordMux_val]
    have hadd := rippleAdd_spec w_idx st.1 st.2 false
    have hsum_lt : wordToNat st.1 + wordToNat st.2 < 2 ^ w_idx := by omega
    have hcout0 : (rippleAdd w_idx st.1 st.2 false).val.2 = false := by
      cases hc : (rippleAdd w_idx st.1 st.2 false).val.2
      · rfl
      · rw [hc] at hadd; simp at hadd; omega
    have hsum_eq : wordToNat (rippleAdd w_idx st.1 st.2 false).val.1 =
        wordToNat st.1 + wordToNat st.2 := by
      rw [hcout0] at hadd; simpa using hadd
    set mid := wordShr1 (rippleAdd w_idx st.1 st.2 false).val.1
    have hmid_eq : wordToNat mid = (wordToNat st.1 + wordToNat st.2) / 2 := by
      dsimp only [mid]; rw [wordToNat_wordShr1, hsum_eq]
    have hmid_ge : wordToNat st.1 ≤ wordToNat mid := by omega
    have hmid_lt : wordToNat mid < wordToNat st.2 := by omega
    have hmid_leD : wordToNat mid ≤ D := by omega
    have hmidIdx :
        (if h : wordToNat mid ≤ D then (⟨wordToNat mid, Nat.lt_succ_of_le h⟩ : Fin (D + 1)) else Fin.last D) =
          ⟨wordToNat mid, by omega⟩ := by
      simp only [hmid_leD, ↓reduceDIte]
    rw [hmidIdx]
    by_cases hok : wordToNat (F_nat ⟨wordToNat mid, by omega⟩) ≤ wordToNat coin
    · simp only [hok, decide_true, ↓reduceIte]
      refine ⟨hmid_lt, hhi_le, hok, hF_hi, ?_⟩
      have hshrink : 2 * (wordToNat st.2 - wordToNat mid - 1) ≤ wordToNat st.2 - wordToNat st.1 - 1 := by
        omega
      calc (wordToNat st.2 - wordToNat mid - 1) * 2 ^ (k + 1)
          = (2 * (wordToNat st.2 - wordToNat mid - 1)) * 2 ^ k := by rw [pow_succ']; ring
        _ ≤ (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k := Nat.mul_le_mul_right _ hshrink
        _ < D := hgap
    · simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmid_gt : wordToNat st.1 < wordToNat mid := by
        by_contra hle
        have heq : wordToNat mid = wordToNat st.1 := by omega
        have hfin : (⟨wordToNat mid, by omega⟩ : Fin (D + 1)) = ⟨wordToNat st.1, by omega⟩ :=
          Fin.ext heq
        rw [hfin] at hok; exact hok hF_lo
      refine ⟨hmid_gt, hmid_leD, hF_lo, Nat.lt_of_not_ge hok, ?_⟩
      have hshrink : 2 * (wordToNat mid - wordToNat st.1 - 1) ≤ wordToNat st.2 - wordToNat st.1 - 1 := by
        omega
      calc (wordToNat mid - wordToNat st.1 - 1) * 2 ^ (k + 1)
          = (2 * (wordToNat mid - wordToNat st.1 - 1)) * 2 ^ k := by rw [pow_succ']; ring
        _ ≤ (wordToNat st.2 - wordToNat st.1 - 1) * 2 ^ k := Nat.mul_le_mul_right _ hshrink
        _ < D := hgap
  have hiter_inv : ∀ k : ℕ,
      Inv k (BitComp.iter k (zeroWord w_idx, natToWord w_idx D)
        (fun _ st => ctrlCumSampleBinStep D p_bits w_idx F_nat coin st)).val := by
    intro k
    induction k with
    | zero => exact hbase
    | succ k ih =>
        simp only [BitComp.iter, BitComp.bind_val]
        exact hstep k _ ih
  obtain ⟨hlo_lt, hhi_le, hF_lo, hF_hi, hgap⟩ := hiter_inv depth
  set res := (BitComp.iter depth (zeroWord w_idx, natToWord w_idx D)
    (fun _ st => ctrlCumSampleBinStep D p_bits w_idx F_nat coin st)).val
  have hdiff0 : wordToNat res.2 - wordToNat res.1 - 1 = 0 := by
    by_contra hne
    have hge1 : 1 ≤ wordToNat res.2 - wordToNat res.1 - 1 := by omega
    have : 2 ^ depth ≤ (wordToNat res.2 - wordToNat res.1 - 1) * 2 ^ depth :=
      Nat.le_mul_of_pos_left _ hge1
    omega
  have hhi_eq : wordToNat res.2 = wordToNat res.1 + 1 := by omega
  have hlo_lt_D : wordToNat res.1 < D := by omega
  let out : Fin D := ⟨wordToNat res.1, hlo_lt_D⟩
  have hval : (ctrlCumSampleBin D p_bits hD F_nat coin).val = out := by
    change (if h : wordToNat res.1 < D then (⟨wordToNat res.1, h⟩ : Fin D) else ⟨0, hD⟩) = out
    simp only [hlo_lt_D, ↓reduceDIte, out]
  rw [hval]
  symm
  rw [bitCumSample_val_eq_iff hD F_nat h0 h1 hmono coin out]
  refine ⟨?_, ?_⟩
  · exact hF_lo
  · have hsucc : out.succ = ⟨wordToNat res.2, by omega⟩ := Fin.ext (by simp [out, hhi_eq])
    rw [hsucc]; exact hF_hi

/-- 3a. Computable coordinatewise signed median across `M` coordinates and `2 * k + 1` runs
    (`steps ≤ 16 * M * (2 * k + 1)^2 * w`). -/
def ctrlCoordMedian (M k w : ℕ) (v : Fin (2 * k + 1) → Fin M → BitWord w) :
    BitComp (Fin M → BitWord w) :=
  BitComp.mapFin M fun i => bitMedian k w (fun r => v r i)

lemma ctrlCoordMedian_steps_le (M k w : ℕ) (v : Fin (2 * k + 1) → Fin M → BitWord w) :
    (ctrlCoordMedian M k w v).steps ≤ 16 * M * (2 * k + 1) ^ 2 * w := by
  have h := BitComp.mapFin_steps_le M (fun i => bitMedian k w (fun r => v r i))
    (16 * (2 * k + 1) ^ 2 * w) (fun i => bitMedian_steps_le k w (fun r => v r i))
  calc (ctrlCoordMedian M k w v).steps ≤ M * (16 * (2 * k + 1) ^ 2 * w) := h
    _ = 16 * M * (2 * k + 1) ^ 2 * w := by ring

/-- 3b. Computable coordinatewise unsigned median across `M` coordinates and `2 * k + 1` runs
    (`steps ≤ 16 * M * (2 * k + 1)^2 * w`, used for Stage 1 QPE unsigned phase outcomes). -/
def ctrlCoordMedianNat (M k w : ℕ) (v : Fin (2 * k + 1) → Fin M → BitWord w) :
    BitComp (Fin M → BitWord w) :=
  BitComp.mapFin M fun i => bitMedianNat k w (fun r => v r i)

lemma ctrlCoordMedianNat_steps_le (M k w : ℕ) (v : Fin (2 * k + 1) → Fin M → BitWord w) :
    (ctrlCoordMedianNat M k w v).steps ≤ 16 * M * (2 * k + 1) ^ 2 * w := by
  have h := BitComp.mapFin_steps_le M (fun i => bitMedianNat k w (fun r => v r i))
    (16 * (2 * k + 1) ^ 2 * w) (fun i => bitMedianNat_steps_le k w (fun r => v r i))
  calc (ctrlCoordMedianNat M k w v).steps ≤ M * (16 * (2 * k + 1) ^ 2 * w) := h
    _ = 16 * M * (2 * k + 1) ^ 2 * w := by ring

/-- 4. Computable `k`-th order statistic controller for pilot threshold selection
    (`steps ≤ 16 * H^2 * w`). -/
def ctrlPilotOrderStat (H w k : ℕ) (x : Fin H → BitWord w) : BitComp (BitWord w) :=
  bitOrderStat H w k x

lemma ctrlPilotOrderStat_steps_le (H w k : ℕ) (x : Fin H → BitWord w) :
    (ctrlPilotOrderStat H w k x).steps ≤ 16 * H ^ 2 * w :=
  bitOrderStat_steps_le H w k x

/-- 5. Computable peeling sign-flip update controller (`steps ≤ 8 * M * (w + 1)`). -/
def ctrlPeelingUpdate (M w : ℕ) (σ : Fin M → Bool) (h_hat : Fin M → BitWord w)
    (quarter : BitWord w) : BitComp (Fin M → Bool) :=
  bitPeelingUpdate M w σ h_hat quarter

lemma ctrlPeelingUpdate_steps_le (M w : ℕ) (σ : Fin M → Bool) (h_hat : Fin M → BitWord w)
    (quarter : BitWord w) :
    (ctrlPeelingUpdate M w σ h_hat quarter).steps ≤ 8 * M * (w + 1) :=
  bitPeelingUpdate_steps_le M w σ h_hat quarter

/-- 6a. Exact dyadic numerator step `3^t * 4^(J - 1 - t)` for peeling level `t < J`
    (representing `peelingWidth t / 8 = 3^t / 4^(t + 1)` over common denominator `2^(2 * J)`). -/
def peelingStepNat (J : ℕ) (t : Fin J) : ℕ :=
  3 ^ t.val * 4 ^ (J - 1 - t.val)

lemma peelingStepNat_lt (J : ℕ) (t : Fin J) : peelingStepNat J t < 2 ^ (2 * J) := by
  unfold peelingStepNat
  have ht : t.val < J := t.isLt
  have h1 : 3 ^ t.val ≤ 4 ^ t.val := Nat.pow_le_pow_left (by omega) t.val
  have h2 : 4 ^ t.val * 4 ^ (J - 1 - t.val) = 4 ^ (J - 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : 4 ^ (J - 1) < 4 ^ J := Nat.pow_lt_pow_right (by omega) (by omega)
  have h4 : 4 ^ J = 2 ^ (2 * J) := by rw [pow_mul]; rfl
  calc 3 ^ t.val * 4 ^ (J - 1 - t.val)
      ≤ 4 ^ t.val * 4 ^ (J - 1 - t.val) := Nat.mul_le_mul_right _ h1
    _ = 4 ^ (J - 1) := h2
    _ < 4 ^ J := h3
    _ = 2 ^ (2 * J) := h4

/-- 6b. Computable exact peeling midpoint reconstruction (`peelingMidAt J hist` over denominator `2^(2 * J)`,
    `steps ≤ 16 * M * J * (3 * J + 1)`). -/
def ctrlPeelingMidAt (M J : ℕ) (hist : Fin J → Fin M → Bool) :
    BitComp (Fin M → BitWord (2 * J + J + 1)) :=
  bitMidpointGrid M J (2 * J) hist (fun t => natToWord (2 * J) (peelingStepNat J t))

lemma ctrlPeelingMidAt_steps_le (M J : ℕ) (hist : Fin J → Fin M → Bool) :
    (ctrlPeelingMidAt M J hist).steps ≤ 16 * M * J * (3 * J + 1) := by
  unfold ctrlPeelingMidAt
  have h := bitMidpointGrid_steps_le M J (2 * J) hist (fun t => natToWord (2 * J) (peelingStepNat J t))
  simpa only [show 2 * J + J + 1 = 3 * J + 1 by omega] using h

/-- 6c. Computable combined peeling-trajectory reconstruction + coordinatewise median
    (exact bit-level implementation of `costedMedianAmp`'s post-processor,
    `steps ≤ 64 * M * (2 * k_med + 1)^2 * (J + 1)^2`). -/
def ctrlPeelingMedian (M J k_med : ℕ) (runs : Fin (2 * k_med + 1) → Fin J → Fin M → Bool) :
    BitComp (Fin M → BitWord (2 * J + J + 1)) :=
  (BitComp.mapFin (2 * k_med + 1) fun r => ctrlPeelingMidAt M J (runs r)).bind fun mids =>
    ctrlCoordMedian M k_med (2 * J + J + 1) mids

lemma ctrlPeelingMedian_steps_le (M J k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin J → Fin M → Bool) :
    (ctrlPeelingMedian M J k_med runs).steps ≤ 64 * M * (2 * k_med + 1) ^ 2 * (J + 1) ^ 2 := by
  simp only [ctrlPeelingMedian, BitComp.bind_steps]
  let b := 2 * k_med + 1
  have hb1 : 1 ≤ b := by dsimp only [b]; omega
  have h1 : (BitComp.mapFin (2 * k_med + 1) fun r => ctrlPeelingMidAt M J (runs r)).steps ≤
      b * (16 * M * J * (3 * J + 1)) :=
    BitComp.mapFin_steps_le (2 * k_med + 1) _ _ fun r => ctrlPeelingMidAt_steps_le M J (runs r)
  have h2 : (ctrlCoordMedian M k_med (2 * J + J + 1)
      (BitComp.mapFin (2 * k_med + 1) fun r => ctrlPeelingMidAt M J (runs r)).val).steps ≤
      16 * M * b ^ 2 * (2 * J + J + 1) :=
    ctrlCoordMedian_steps_le M k_med (2 * J + J + 1) _
  have hb2 : b ≤ b ^ 2 := by nlinarith
  have hsum : b * (16 * M * J * (3 * J + 1)) + 16 * M * b ^ 2 * (2 * J + J + 1) ≤
      64 * M * b ^ 2 * (J + 1) ^ 2 := by
    have hA : J * (3 * J + 1) + (2 * J + J + 1) ≤ 4 * (J + 1) ^ 2 := by nlinarith
    have hB : b * (J * (3 * J + 1)) + b ^ 2 * (2 * J + J + 1) ≤
        b ^ 2 * (J * (3 * J + 1) + (2 * J + J + 1)) := by
      have hmul : b * (J * (3 * J + 1)) ≤ b ^ 2 * (J * (3 * J + 1)) :=
        Nat.mul_le_mul_right _ hb2
      have hdist : b ^ 2 * (J * (3 * J + 1) + (2 * J + J + 1)) =
          b ^ 2 * (J * (3 * J + 1)) + b ^ 2 * (2 * J + J + 1) := Nat.mul_add _ _ _
      omega
    calc b * (16 * M * J * (3 * J + 1)) + 16 * M * b ^ 2 * (2 * J + J + 1)
        = 16 * M * (b * (J * (3 * J + 1)) + b ^ 2 * (2 * J + J + 1)) := by ring
      _ ≤ 16 * M * (b ^ 2 * (J * (3 * J + 1) + (2 * J + J + 1))) := Nat.mul_le_mul_left _ hB
      _ ≤ 16 * M * (b ^ 2 * (4 * (J + 1) ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
      _ = 64 * M * b ^ 2 * (J + 1) ^ 2 := by ring
  exact (Nat.add_le_add h1 h2).trans hsum

/-- 6d. Computable retained-batch dyadic grid midpoint map `c ↦ 2 * c + 1` (prepending LSB `1`,
    0 gate steps, matching `gridMid p c = (2 * c + 1) / 2^(p + 1)`). -/
def ctrlRetainedGridMid (T p : ℕ) (c : Fin T → BitWord p) : BitComp (Fin T → BitWord (p + 1)) :=
  BitComp.pure fun j => consBit true (c j)

lemma ctrlRetainedGridMid_steps (T p : ℕ) (c : Fin T → BitWord p) :
    (ctrlRetainedGridMid T p c).steps = 0 := rfl

/-- 7. Computable CountSketch logical sign-decoding controller (`steps = M`). -/
def ctrlCountSketchDecode (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) : BitComp (Fin M → Bool) :=
  bitCountSketchDecode M k b g z_bin

lemma ctrlCountSketchDecode_steps (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) :
    (ctrlCountSketchDecode M k b g z_bin).steps = M :=
  bitCountSketchDecode_steps M k b g z_bin

/-- 8. Computable feedback linear-combination controller (`steps ≤ 32 * M * T * (w + T + 1)^2`). -/
def ctrlFeedbackLinearComb (M T w : ℕ) (coeffs vals : Fin T → Fin M → BitWord w) :
    BitComp (Fin M → BitWord (2 * w + T)) :=
  bitFeedbackLinearComb M T w coeffs vals

lemma ctrlFeedbackLinearComb_steps_le (M T w : ℕ) (coeffs vals : Fin T → Fin M → BitWord w) :
    (ctrlFeedbackLinearComb M T w coeffs vals).steps ≤ 32 * M * T * (w + T + 1) ^ 2 :=
  bitFeedbackLinearComb_steps_le M T w coeffs vals

/-- 9a. Computable weighted-voting count/threshold step (`steps ≤ 16 * L * (w + 1)`). -/
def ctrlVotingStep (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) : BitComp ((Fin L → BitWord w) × (Fin L → Bool)) :=
  bitVotingStep L w counts votes thresh

lemma ctrlVotingStep_steps_le (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) :
    (ctrlVotingStep L w counts votes thresh).steps ≤ 16 * L * (w + 1) :=
  bitVotingStep_steps_le L w counts votes thresh

/-- 9b. Computable final majority-vote sign selector `decide (negVotes l ≤ posVotes l)`
    (`steps ≤ 8 * L * w`). -/
def ctrlVotingMajority (L w : ℕ) (posVotes negVotes : Fin L → BitWord w) :
    BitComp (Fin L → Bool) :=
  BitComp.mapFin L fun l => bitCmp w (negVotes l) (posVotes l)

lemma ctrlVotingMajority_steps_le (L w : ℕ) (posVotes negVotes : Fin L → BitWord w) :
    (ctrlVotingMajority L w posVotes negVotes).steps ≤ 8 * L * w := by
  have h := BitComp.mapFin_steps_le L (fun l => bitCmp w (negVotes l) (posVotes l)) (8 * w)
    fun l => bitCmp_steps_le w (negVotes l) (posVotes l)
  calc (ctrlVotingMajority L w posVotes negVotes).steps ≤ L * (8 * w) := h
    _ = 8 * L * w := by ring

lemma ctrlVotingMajority_val (L w : ℕ) (posVotes negVotes : Fin L → BitWord w) (l : Fin L) :
    (ctrlVotingMajority L w posVotes negVotes).val l =
      decide (wordToNat (negVotes l) ≤ wordToNat (posVotes l)) := by
  simp only [ctrlVotingMajority, BitComp.mapFin_val, bitCmp_val]

/-- 10a. Computable single-row tied-gradient linear combination
    `∑ j, β_row j * (scale * est j)` (`steps ≤ 64 * M * (2 * w + M + 1)^2`). -/
def ctrlTiedGradRow (M w : ℕ) (β_row : Fin M → BitWord w) (scale : BitWord w)
    (est : Fin M → BitWord w) : BitComp (BitWord (2 * (2 * w) + M)) :=
  match w with
  | 0 => BitComp.pure (zeroWord (2 * (2 * 0) + M))
  | w' + 1 =>
      (bitTiedGradCombine M (w' + 1) scale est).bind fun scaled =>
        let β_ext : Fin M → BitWord (2 * (w' + 1)) := fun j i =>
          signExtendBy w' (w' + 1) (β_row j) ⟨i.val, by omega⟩
        bitSignedDotAux (2 * (w' + 1)) M β_ext scaled

lemma ctrlTiedGradRow_steps_le (M w : ℕ) (β_row : Fin M → BitWord w) (scale : BitWord w)
    (est : Fin M → BitWord w) :
    (ctrlTiedGradRow M w β_row scale est).steps ≤ 64 * M * (2 * w + M + 1) ^ 2 := by
  cases w with
  | zero => simp [ctrlTiedGradRow]
  | succ w' =>
      simp only [ctrlTiedGradRow, BitComp.bind_steps]
      have h1 := bitTiedGradCombine_steps_le M (w' + 1) scale est
      have h2 := bitSignedDotAux_steps_le (2 * (w' + 1)) M
        (fun j i => signExtendBy w' (w' + 1) (β_row j) ⟨i.val, by omega⟩)
        (bitTiedGradCombine M (w' + 1) scale est).val
      have hsq : ((w' + 1) + 1) ^ 2 ≤ (2 * (w' + 1) + M + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h1' : 32 * M * ((w' + 1) + 1) ^ 2 ≤ 32 * M * (2 * (w' + 1) + M + 1) ^ 2 :=
        Nat.mul_le_mul_left _ hsq
      calc (bitTiedGradCombine M (w' + 1) scale est).steps + (bitSignedDotAux _ M _ _).steps
          ≤ 32 * M * (2 * (w' + 1) + M + 1) ^ 2 + 32 * M * (2 * (w' + 1) + M + 1) ^ 2 :=
            Nat.add_le_add (h1.trans h1') h2
        _ = 64 * M * (2 * (w' + 1) + M + 1) ^ 2 := by ring

lemma ctrlTiedGradRow_spec (M w : ℕ) (β_row : Fin M → BitWord w) (scale : BitWord w)
    (est : Fin M → BitWord w) :
    intWordToInt (ctrlTiedGradRow M w β_row scale est).val =
      ∑ j : Fin M, intWordToInt (β_row j) * (intWordToInt scale * intWordToInt (est j)) := by
  cases w with
  | zero =>
      simp only [ctrlTiedGradRow, BitComp.pure_val]
      rw [intWordToInt_zeroWord]
      simp [intWordToInt]
  | succ w' =>
      simp only [ctrlTiedGradRow, BitComp.bind_val]
      rw [bitSignedDotAux_spec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bitTiedGradCombine_spec]
      congr 1
      rw [intWordToInt_cast (by omega : w' + (w' + 1) + 1 = 2 * (w' + 1)), intWordToInt_signExtendBy]

/-- 10b. Computable full tied-gradient matrix-vector post-processor across all `B_tied`
    output coordinates (`steps ≤ 64 * B_tied * M * (2 * w + M + 1)^2`). -/
def ctrlTiedGradMatrix (B_tied M w : ℕ) (β_mat : Fin B_tied → Fin M → BitWord w)
    (scale : BitWord w) (est : Fin M → BitWord w) :
    BitComp (Fin B_tied → BitWord (2 * (2 * w) + M)) :=
  BitComp.mapFin B_tied fun b => ctrlTiedGradRow M w (β_mat b) scale est

lemma ctrlTiedGradMatrix_steps_le (B_tied M w : ℕ) (β_mat : Fin B_tied → Fin M → BitWord w)
    (scale : BitWord w) (est : Fin M → BitWord w) :
    (ctrlTiedGradMatrix B_tied M w β_mat scale est).steps ≤
      64 * B_tied * M * (2 * w + M + 1) ^ 2 := by
  have h := BitComp.mapFin_steps_le B_tied _ (64 * M * (2 * w + M + 1) ^ 2)
    fun b => ctrlTiedGradRow_steps_le M w (β_mat b) scale est
  calc (ctrlTiedGradMatrix B_tied M w β_mat scale est).steps
      ≤ B_tied * (64 * M * (2 * w + M + 1) ^ 2) := h
    _ = 64 * B_tied * M * (2 * w + M + 1) ^ 2 := by ring

end ComputableControllers

/-! ## Section 2: Exact Functional & Distributional Bridges to Protocol Specifications -/

noncomputable section FunctionalBridges

/-- 1. `ctrlPauliDedupAndRank` matches the exact deduplicated non-identity Pauli cardinality and
    commutation-matrix rank used in `CompiledRuntime` and `PairCompiled`. -/
theorem ctrlPauliDedupAndRank_spec (n M : ℕ) (P : Fin M → PauliString n) :
    (ctrlPauliDedupAndRank n M P).val.1 =
      ((Finset.univ.image P).erase (WUP.PauliTomography.pauliId n)).card ∧
    (ctrlPauliDedupAndRank n M P).val.2 = (pauliCommMatrix P).rank ∧
    (ctrlPauliDedupAndRank n M P).val.2 / 2 = (pauliCommMatrix P).rank / 2 ∧
    (ctrlPauliDedupAndRank n M P).steps ≤ 16 * M ^ 2 * (n + M + 1) := by
  have h := bitPauliDedupAndRank_spec n M P
  refine ⟨h.1, h.2, by dsimp only [ctrlPauliDedupAndRank]; rw [h.2], ctrlPauliDedupAndRank_steps_le n M P⟩

/-- Uniform probability distribution over `p_bits`-bit words `BitWord p_bits`. -/
def unifBitWordDist (p_bits : ℕ) : ProbDistribution (BitWord p_bits) :=
  ProbDistribution.mk'
    (fun _ => (1 : ℝ) / (2 : ℝ) ^ p_bits)
    (fun _ => by positivity)
    (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp)

/-- Integer encoding of `WUP.GeneralTomography.roundCumProbTable q p_bits` into `BitWord (p_bits + 1)`. -/
def roundCumIntTable {D : ℕ} (q : ProbDistribution (Fin D)) (p_bits : ℕ) :
    Fin (D + 1) → BitWord (p_bits + 1) :=
  fun k =>
    natToWord (p_bits + 1)
      (if k = Fin.last D then 2 ^ p_bits
       else Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋)

private lemma roundCumIntTable_val {D : ℕ} (q : ProbDistribution (Fin D)) (p_bits : ℕ)
    (k : Fin (D + 1)) :
    (wordToNat (roundCumIntTable q p_bits k) : ℝ) / (2 : ℝ) ^ p_bits =
      WUP.GeneralTomography.roundCumProbTable q p_bits k := by
  unfold roundCumIntTable WUP.GeneralTomography.roundCumProbTable
  by_cases hlast : k = Fin.last D
  · simp only [hlast, ↓reduceIte]
    have hlt : 2 ^ p_bits < 2 ^ (p_bits + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p_bits)
    rw [wordToNat_natToWord_of_lt hlt, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  · simp only [hlast, ↓reduceIte]
    have hc_nn : 0 ≤ WUP.GeneralTomography.cumProb q k := by
      unfold WUP.GeneralTomography.cumProb
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact prob_nonneg q j; exact le_rfl]
    have hc_le1 : WUP.GeneralTomography.cumProb q k ≤ 1 := by
      rw [← WUP.GeneralTomography.cumProb_last q]
      exact WUP.GeneralTomography.cumProb_mono q (Fin.le_last k)
    have hfl_nn : (0 : ℤ) ≤ ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg hc_nn (by positivity))
    have hfl_le : (⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℝ) ≤ (2 : ℝ) ^ p_bits := by
      calc (⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℝ)
          ≤ WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits := Int.floor_le _
        _ ≤ 1 * (2 : ℝ) ^ p_bits := mul_le_mul_of_nonneg_right hc_le1 (by positivity)
        _ = (2 : ℝ) ^ p_bits := one_mul _
    have hnat_le : Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ ≤ 2 ^ p_bits := by
      have hcast : ((Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℕ) : ℝ) ≤
          ((2 ^ p_bits : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have h1 : (Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℤ) =
            ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ := Int.toNat_of_nonneg hfl_nn
        have h2 : ((Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℕ) : ℝ) =
            (⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℝ) := by
          exact_mod_cast h1
        rw [h2]; exact hfl_le
      exact_mod_cast hcast
    have hlt : Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ < 2 ^ (p_bits + 1) :=
      lt_of_le_of_lt hnat_le (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p_bits))
    rw [wordToNat_natToWord_of_lt hlt]
    congr 1
    have h1 : (Int.toNat ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ : ℤ) =
        ⌊WUP.GeneralTomography.cumProb q k * (2 : ℝ) ^ p_bits⌋ := Int.toNat_of_nonneg hfl_nn
    exact_mod_cast h1

private lemma roundCumIntTable_props {D : ℕ} (hD : 0 < D) (q : ProbDistribution (Fin D)) (p_bits : ℕ) :
    wordToNat (roundCumIntTable q p_bits 0) = 0 ∧
    wordToNat (roundCumIntTable q p_bits (Fin.last D)) = 2 ^ p_bits ∧
    ∀ j : Fin D,
      wordToNat (roundCumIntTable q p_bits j.castSucc) ≤
        wordToNat (roundCumIntTable q p_bits j.succ) := by
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p_bits := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h0ne : (0 : Fin (D + 1)) ≠ Fin.last D := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hval := roundCumIntTable_val q p_bits 0
    simp only [WUP.GeneralTomography.roundCumProbTable, h0ne, ↓reduceIte,
      WUP.GeneralTomography.cumProb_zero, zero_mul, Int.floor_zero, Int.cast_zero, zero_div] at hval
    have hzero : (wordToNat (roundCumIntTable q p_bits 0) : ℝ) = 0 :=
      (div_eq_zero_iff.mp hval).resolve_right h2p_pos.ne'
    exact_mod_cast hzero
  · unfold roundCumIntTable
    simp only [↓reduceIte]
    exact wordToNat_natToWord_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self p_bits))
  · intro j
    have hle_r : WUP.GeneralTomography.roundCumProbTable q p_bits j.castSucc ≤
        WUP.GeneralTomography.roundCumProbTable q p_bits j.succ := by
      have hnn := prob_nonneg (WUP.GeneralTomography.roundCumProbDist q p_bits) j
      change 0 ≤ WUP.GeneralTomography.roundCumProbTable q p_bits j.succ -
        WUP.GeneralTomography.roundCumProbTable q p_bits j.castSucc at hnn
      linarith
    rw [← roundCumIntTable_val q p_bits j.castSucc, ← roundCumIntTable_val q p_bits j.succ,
      div_le_div_iff_of_pos_right h2p_pos] at hle_r
    exact_mod_cast hle_r

/-- 2a. Passing uniform `p_bits`-bit coins through `ctrlCumSample` induces the **EXACT**
    distribution `WUP.GeneralTomography.roundCumProbDist q p_bits`! -/
theorem ctrlCumSample_probMap_eq_roundCumProbDist {D : ℕ} (hD : 0 < D)
    (q : ProbDistribution (Fin D)) (p_bits : ℕ) :
    probMap (fun coin => (ctrlCumSample D p_bits hD (roundCumIntTable q p_bits) coin).val)
        (unifBitWordDist p_bits) =
      WUP.GeneralTomography.roundCumProbDist q p_bits := by
  obtain ⟨h0, h1, hmono⟩ := roundCumIntTable_props hD q p_bits
  unfold ctrlCumSample
  ext i
  rw [probMap_apply]
  change ∑ _c ∈ Finset.univ.filter (fun coin : BitWord p_bits =>
      (bitCumSample D p_bits hD (roundCumIntTable q p_bits) coin).val = i),
      ((1 : ℝ) / (2 : ℝ) ^ p_bits) =
    WUP.GeneralTomography.roundCumProbTable q p_bits i.succ -
      WUP.GeneralTomography.roundCumProbTable q p_bits i.castSucc
  rw [Finset.sum_const, nsmul_eq_mul, bitCumSample_count_eq hD _ h0 h1 hmono i,
    Nat.cast_sub (hmono i), mul_one_div, sub_div,
    roundCumIntTable_val q p_bits i.succ, roundCumIntTable_val q p_bits i.castSucc]

/-- 2b. Passing uniform `p_bits`-bit coins through the `O(log D * (p_bits + log D))`
    **binary-search** circuit `ctrlCumSampleBin` induces the **EXACT** distribution
    `WUP.GeneralTomography.roundCumProbDist q p_bits`! -/
theorem ctrlCumSampleBin_probMap_eq_roundCumProbDist {D : ℕ} (hD : 0 < D)
    (q : ProbDistribution (Fin D)) (p_bits : ℕ) :
    probMap (fun coin => (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).val)
        (unifBitWordDist p_bits) =
      WUP.GeneralTomography.roundCumProbDist q p_bits := by
  obtain ⟨h0, h1, hmono⟩ := roundCumIntTable_props hD q p_bits
  have hfun : (fun coin => (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).val) =
      (fun coin => (ctrlCumSample D p_bits hD (roundCumIntTable q p_bits) coin).val) :=
    funext fun coin => ctrlCumSampleBin_val_eq_bitCumSample hD _ h0 h1 hmono coin
  rw [hfun]
  exact ctrlCumSample_probMap_eq_roundCumProbDist hD q p_bits

/-- 2c. Exact distributional agreement of the `O(log |ι| * (p_bits + log |ι|))` binary-search
    `ctrlCumSampleBin` circuit with Stage 2 suffix sampler `WUP.ADAPTGradients.compiledSuffixDist`! -/
theorem ctrlCumSampleBin_probMap_eq_compiledSuffixDist {ι : Type} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (p_suf : ProbDistribution ι) (p_bits : ℕ) :
    let e := Fintype.equivFin ι
    let hD : 0 < Fintype.card ι := Fintype.card_pos
    probMap (fun coin => e.symm (ctrlCumSampleBin (Fintype.card ι) p_bits hD
        (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val)
        (unifBitWordDist p_bits) =
      WUP.ADAPTGradients.compiledSuffixDist p_suf p_bits := by
  intro e hD
  have hcomp :
      probMap (fun coin => e.symm (ctrlCumSampleBin (Fintype.card ι) p_bits hD
          (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val)
          (unifBitWordDist p_bits) =
        probMap e.symm (probMap (fun coin => (ctrlCumSampleBin (Fintype.card ι) p_bits hD
          (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val)
          (unifBitWordDist p_bits)) := by
    ext x
    simp only [probMap_apply]
    have hfilt :
        Finset.univ.filter (fun coin : BitWord p_bits =>
          e.symm (ctrlCumSampleBin (Fintype.card ι) p_bits hD
            (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val = x) =
        Finset.univ.filter (fun coin : BitWord p_bits =>
          (ctrlCumSampleBin (Fintype.card ι) p_bits hD
            (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val = e x) := by
      ext coin; simp [Equiv.symm_apply_eq]
    rw [hfilt]
    have hsing : Finset.univ.filter (fun y : Fin (Fintype.card ι) => e.symm y = x) = {e x} := by
      ext y; simp [Equiv.symm_apply_eq]
    rw [hsing, Finset.sum_singleton]
  rw [hcomp, ctrlCumSampleBin_probMap_eq_roundCumProbDist hD (ProbDistribution.congr e p_suf) p_bits]
  ext x
  simp only [WUP.ADAPTGradients.compiledSuffixDist, probMap_apply, ProbDistribution.congr]
  have hsing : Finset.univ.filter (fun y : Fin (Fintype.card ι) => e.symm y = x) = {e x} := by
    ext y; simp [Equiv.symm_apply_eq]
  rw [hsing, Finset.sum_singleton]
  rfl

/-- 3a. Exact agreement of computable `ctrlCoordMedian` with coordinatewise `realMedian` on any
    signed dyadic scaling `2^(-s)`! -/
theorem ctrlCoordMedian_eq_realMedian (M k w s : ℕ)
    (v : Fin (2 * k + 1) → Fin M → BitWord w) (i : Fin M) :
    (intWordToInt ((ctrlCoordMedian M k w v).val i) : ℝ) / (2 : ℝ) ^ s =
      realMedian (fun r => (intWordToInt (v r i) : ℝ) / (2 : ℝ) ^ s) := by
  simp only [ctrlCoordMedian, BitComp.mapFin_val]
  exact bitMedian_eq_realMedian k w s (fun r => v r i)

/-- 3b. Exact agreement of computable `ctrlCoordMedianNat` with coordinatewise `realMedian` on any
    unsigned dyadic scaling `2^(-s)`! -/
theorem ctrlCoordMedianNat_eq_realMedian (M k w s : ℕ)
    (v : Fin (2 * k + 1) → Fin M → BitWord w) (i : Fin M) :
    (wordToNat ((ctrlCoordMedianNat M k w v).val i) : ℝ) / (2 : ℝ) ^ s =
      realMedian (fun r => (wordToNat (v r i) : ℝ) / (2 : ℝ) ^ s) := by
  simp only [ctrlCoordMedianNat, BitComp.mapFin_val]
  exact bitMedianNat_eq_realMedian k w s (fun r => v r i)

/-- 4. Exact agreement of computable `ctrlPilotOrderStat` with `WUP.GeneralTomography.kthOrderStat`! -/
theorem ctrlPilotOrderStat_eq_kthOrderStat {H X w k : ℕ}
    (hX : 1 ≤ X) (hXw : X ≤ 2 ^ w) (hk1 : 1 ≤ k) (hkH : k ≤ H) (x : Fin H → Fin X) :
    wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val =
      (WUP.GeneralTomography.kthOrderStat hX k x).val := by
  have henc : ∀ r : Fin H, wordToNat (natToWord w (x r).val) = (x r).val :=
    fun r => wordToNat_natToWord_of_lt (lt_of_lt_of_le (x r).isLt hXw)
  have hiff : ∀ t : ℕ, t ≤ X →
      (t ≤ wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val ↔
        t ≤ (WUP.GeneralTomography.kthOrderStat hX k x).val) := by
    intro t ht
    rw [ctrlPilotOrderStat, bitOrderStat_ge_iff hk1 hkH,
      WUP.GeneralTomography.kthOrderStat_ge_iff hX hk1 hkH ht]
    simp_rw [henc]
  have hlt_X : wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val < X := by
    by_contra hge
    push Not at hge
    have h1 := (hiff X le_rfl).mp hge
    have h2 := (WUP.GeneralTomography.kthOrderStat hX k x).isLt
    omega
  have hle1 : wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val ≤
      (WUP.GeneralTomography.kthOrderStat hX k x).val :=
    (hiff _ (le_of_lt hlt_X)).mp le_rfl
  have hle2 : (WUP.GeneralTomography.kthOrderStat hX k x).val ≤
      wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val :=
    (hiff _ (le_of_lt (WUP.GeneralTomography.kthOrderStat hX k x).isLt)).mpr le_rfl
  exact le_antisymm hle1 hle2

/-- 5. Exact agreement of computable `ctrlPeelingUpdate` with `WUP.GeneralTomography.nextPeelingSigns`! -/
theorem ctrlPeelingUpdate_eq_nextPeelingSigns {M w s : ℕ} (hs : 2 ≤ s) (hsw : 2 ^ (s - 2) < 2 ^ w)
    (σ : WUP.GeneralTomography.PeelingSigns M) (h_hat : Fin M → BitWord w) :
    (ctrlPeelingUpdate M w σ h_hat (natToWord w (2 ^ (s - 2)))).val =
      WUP.GeneralTomography.nextPeelingSigns σ (fun i => (wordToNat (h_hat i) : ℝ) / (2 : ℝ) ^ s) := by
  funext i
  rw [ctrlPeelingUpdate, bitPeelingUpdate_spec, wordToNat_natToWord_of_lt hsw]
  unfold WUP.GeneralTomography.nextPeelingSigns
  have hiff : 2 ^ (s - 2) < wordToNat (h_hat i) ↔ (1 / 4 : ℝ) < (wordToNat (h_hat i) : ℝ) / (2 : ℝ) ^ s := by
    have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hpow : (2 : ℝ) ^ s = 4 * (2 : ℝ) ^ (s - 2) := by
      have : s = (s - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [lt_div_iff₀ h2s, hpow]
    have hcast : (2 ^ (s - 2) : ℝ) = ((2 ^ (s - 2) : ℕ) : ℝ) := by push_cast; rfl
    constructor
    · intro hlt
      have hr : ((2 ^ (s - 2) : ℕ) : ℝ) < (wordToNat (h_hat i) : ℝ) := by exact_mod_cast hlt
      linarith
    · intro hlt
      have hr : ((2 ^ (s - 2) : ℕ) : ℝ) < (wordToNat (h_hat i) : ℝ) := by linarith
      exact_mod_cast hr
  by_cases h : 2 ^ (s - 2) < wordToNat (h_hat i)
  · simp only [h, hiff.mp h, ↓reduceIte]
  · simp only [h, mt hiff.mpr h, ↓reduceIte]

private lemma peelingMidAt_eq_sum {M : ℕ} :
    ∀ (j : ℕ) (hist : Fin j → WUP.GeneralTomography.PeelingSigns M) (i : Fin M),
      WUP.GeneralTomography.peelingMidAt j hist i =
        ∑ t : Fin j, -(if hist t i then (1 : ℝ) else -1) * (3 ^ t.val / (4 : ℝ) ^ (t.val + 1))
  | 0, _, _ => by simp [WUP.GeneralTomography.peelingMidAt]
  | j + 1, hist, i => by
      simp only [WUP.GeneralTomography.peelingMidAt, WUP.GeneralTomography.peelingNextMid,
        WUP.GeneralTomography.signsToReal, WUP.GeneralTomography.peelingWidth, Fin.sum_univ_castSucc]
      rw [peelingMidAt_eq_sum j (fun t => hist t.castSucc) i]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hterm : (2 * (3 / 4 : ℝ) ^ j) / 8 = 3 ^ j / (4 : ℝ) ^ (j + 1) := by
        rw [div_pow, pow_succ]; ring
      rw [hterm]; ring

/-- 6a. Exact agreement of computable `ctrlPeelingMidAt` with `WUP.GeneralTomography.peelingMidAt`! -/
theorem ctrlPeelingMidAt_eq_peelingMidAt (M J : ℕ)
    (hist : Fin J → WUP.GeneralTomography.PeelingSigns M) (i : Fin M) :
    (intWordToInt ((ctrlPeelingMidAt M J hist).val i) : ℝ) / (2 : ℝ) ^ (2 * J) =
      WUP.GeneralTomography.peelingMidAt J hist i := by
  rw [ctrlPeelingMidAt, bitMidpointGrid_spec, peelingMidAt_eq_sum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [wordToNat_natToWord_of_lt (peelingStepNat_lt J t)]
  unfold peelingStepNat
  push_cast
  have ht : t.val < J := t.isLt
  have hden : (2 : ℝ) ^ (2 * J) = (4 : ℝ) ^ (t.val + 1) * (4 : ℝ) ^ (J - 1 - t.val) := by
    rw [← pow_add, show (t.val + 1) + (J - 1 - t.val) = J by omega, pow_mul]; norm_num
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (J - 1 - t.val) := by positivity
  rw [hden]
  cases hist t i <;> field_simp [h4pos.ne']

/-- 6b. Exact agreement of computable `ctrlPeelingMedian` with `costedMedianAmp`'s real median
    `fun i => realMedian (fun r => peelingMidAt J (runs r) i)`! -/
theorem ctrlPeelingMedian_eq_realMedian (M J k_med : ℕ)
    (runs : Fin (2 * k_med + 1) → Fin J → WUP.GeneralTomography.PeelingSigns M) (i : Fin M) :
    (intWordToInt ((ctrlPeelingMedian M J k_med runs).val i) : ℝ) / (2 : ℝ) ^ (2 * J) =
      realMedian (fun r => WUP.GeneralTomography.peelingMidAt J (runs r) i) := by
  simp only [ctrlPeelingMedian, BitComp.bind_val]
  rw [ctrlCoordMedian_eq_realMedian]
  congr 1; funext r
  simp only [BitComp.mapFin_val]
  exact ctrlPeelingMidAt_eq_peelingMidAt M J (runs r) i

/-- 6c. Exact agreement of computable `ctrlRetainedGridMid` with `WUP.GeneralTomography.gridMid`! -/
theorem ctrlRetainedGridMid_eq_gridMid (T p : ℕ) (c : Fin T → BitWord p) (j : Fin T) :
    (wordToNat ((ctrlRetainedGridMid T p c).val j) : ℝ) / (2 : ℝ) ^ (p + 1) =
      WUP.GeneralTomography.gridMid p ⟨wordToNat (c j), wordToNat_lt (c j)⟩ := by
  simp only [ctrlRetainedGridMid, BitComp.pure_val, wordToNat_consBit, Bool.toNat_true,
    WUP.GeneralTomography.gridMid]
  push_cast; ring

/-- 7. Exact agreement of computable `ctrlCountSketchDecode` with `ZMod 2` (`Qubit`) parity! -/
theorem ctrlCountSketchDecode_zmod2 (M k : ℕ) (b : Fin M → Fin (4 * k))
    (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool) (i : Fin M) :
    boolToZMod2 ((ctrlCountSketchDecode M k b g z_bin).val i) =
      boolToZMod2 (g i) + boolToZMod2 (z_bin (b i)) :=
  bitCountSketchDecode_zmod2 M k b g z_bin i

/-- 8. Exact dyadic real agreement of computable `ctrlFeedbackLinearComb`! -/
theorem ctrlFeedbackLinearComb_real_eq (M T w s₁ s₂ : ℕ)
    (coeffs vals : Fin T → Fin M → BitWord w) (i : Fin M) :
    (intWordToInt ((ctrlFeedbackLinearComb M T w coeffs vals).val i) : ℝ) / (2 : ℝ) ^ (s₁ + s₂) =
      ∑ t : Fin T,
        ((intWordToInt (coeffs t i) : ℝ) / (2 : ℝ) ^ s₁) *
          ((intWordToInt (vals t i) : ℝ) / (2 : ℝ) ^ s₂) := by
  rw [ctrlFeedbackLinearComb, bitFeedbackLinearComb_spec]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [pow_add, mul_div_mul_comm]

/-- 9. Exact specification of computable `ctrlVotingStep`! -/
theorem ctrlVotingStep_spec (L w : ℕ) (counts : Fin L → BitWord w) (votes : Fin L → Bool)
    (thresh : BitWord w) (i : Fin L) (hno : wordToNat (counts i) + (votes i).toNat < 2 ^ w) :
    wordToNat ((ctrlVotingStep L w counts votes thresh).val.1 i) =
      wordToNat (counts i) + (votes i).toNat ∧
    (ctrlVotingStep L w counts votes thresh).val.2 i =
      decide (wordToNat thresh ≤ wordToNat (counts i) + (votes i).toNat) :=
  bitVotingStep_spec L w counts votes thresh i hno

/-- 10. Exact dyadic real agreement of computable `ctrlTiedGradMatrix` with the tied-gradient
    post-processor `∑ j, β_mat b j * (T * est j)` in `WUP.ADAPTGradients.CompiledRuns`! -/
theorem ctrlTiedGradMatrix_real_eq (B_tied M w s_β s_T s_e : ℕ)
    (β_mat : Fin B_tied → Fin M → BitWord w) (scale : BitWord w) (est : Fin M → BitWord w)
    (b : Fin B_tied) :
    (intWordToInt ((ctrlTiedGradMatrix B_tied M w β_mat scale est).val b) : ℝ) /
        (2 : ℝ) ^ (s_β + s_T + s_e) =
      ∑ j : Fin M,
        ((intWordToInt (β_mat b j) : ℝ) / (2 : ℝ) ^ s_β) *
          (((intWordToInt scale : ℝ) / (2 : ℝ) ^ s_T) *
            ((intWordToInt (est j) : ℝ) / (2 : ℝ) ^ s_e)) := by
  simp only [ctrlTiedGradMatrix, BitComp.mapFin_val]
  rw [ctrlTiedGradRow_spec]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_add]
  ring

end FunctionalBridges

/-! ## Section 3: Protocol-Level Bit-Gate Certification (`scaleBitOps`, `bitCertify`, `bitCertifyTwoStage`) -/

noncomputable section ProtocolBitCertification

variable {d : Type} [Fintype d] [DecidableEq d] {Out : Type} {B : ℕ}

/-- Scale every classical `bitOps` / `postBitOps` charge in a `CostedBatchProtocol` by `K_bit`,
    leaving every quantum measurement `Λ`, batch size `k`, gate count `gateOps`, oracle count
    `oracleCalls`, live-qubit count `liveQubits`, adaptive continuation `next`, and output `out`
    **100% identical**. -/
def CostedBatchProtocol.scaleBitOps (K_bit : ℕ) :
    CostedBatchProtocol d Out B → CostedBatchProtocol d Out B
  | .halt out b q => .halt out (K_bit * b) q
  | .step k hk m hm Λ g o b q next =>
      .step k hk m hm Λ g o (K_bit * b) q (fun y => (next y).scaleBitOps K_bit)

@[simp]
lemma CostedBatchProtocol.toProtocol_scaleBitOps (K_bit : ℕ) :
    ∀ P : CostedBatchProtocol d Out B, (P.scaleBitOps K_bit).toProtocol = P.toProtocol
  | .halt _ _ _ => rfl
  | .step _ _ _ _ _ _ _ _ _ next => by
      change AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => ((next y).scaleBitOps K_bit).toProtocol) =
        AdaptiveBatchProtocol.step _ _ _ _ _ (fun y => (next y).toProtocol)
      congr 1; funext y; exact toProtocol_scaleBitOps K_bit (next y)

/-- Structural transcript equivalence between `P.scaleBitOps K_bit` and `P`. -/
def CostedBatchProtocol.scaleBitOpsTranscriptEquiv (K_bit : ℕ) :
    (P : CostedBatchProtocol d Out B) → (P.scaleBitOps K_bit).Transcript ≃ P.Transcript
  | .halt _ _ _ => Equiv.refl _
  | .step _ _ _ _ _ _ _ _ _ next =>
      Equiv.sigmaCongrRight fun y => scaleBitOpsTranscriptEquiv K_bit (next y)

lemma CostedBatchProtocol.scaleBitOps_transcriptOut (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptOut τ = transcriptOut (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ next, ⟨y, t⟩ => scaleBitOps_transcriptOut K_bit (next y) t

lemma CostedBatchProtocol.scaleBitOps_transcriptCopies (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptCopies τ = transcriptCopies (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step k _ _ _ _ _ _ _ _ next, ⟨y, t⟩ => by
      change k + transcriptCopies t = k + transcriptCopies (scaleBitOpsTranscriptEquiv K_bit (next y) t)
      rw [scaleBitOps_transcriptCopies K_bit (next y) t]

lemma CostedBatchProtocol.scaleBitOps_transcriptGates (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptGates τ = transcriptGates (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ g _ _ _ next, ⟨y, t⟩ => by
      change g + transcriptGates t = g + transcriptGates (scaleBitOpsTranscriptEquiv K_bit (next y) t)
      rw [scaleBitOps_transcriptGates K_bit (next y) t]

lemma CostedBatchProtocol.scaleBitOps_transcriptOracleCalls (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptOracleCalls τ = transcriptOracleCalls (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ o _ _ next, ⟨y, t⟩ => by
      change o + transcriptOracleCalls t =
        o + transcriptOracleCalls (scaleBitOpsTranscriptEquiv K_bit (next y) t)
      rw [scaleBitOps_transcriptOracleCalls K_bit (next y) t]

lemma CostedBatchProtocol.scaleBitOps_transcriptPeakQubits (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptPeakQubits τ = transcriptPeakQubits (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ _ q next, ⟨y, t⟩ => by
      change max q (transcriptPeakQubits t) =
        max q (transcriptPeakQubits (scaleBitOpsTranscriptEquiv K_bit (next y) t))
      rw [scaleBitOps_transcriptPeakQubits K_bit (next y) t]

lemma CostedBatchProtocol.scaleBitOps_transcriptBitOps (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript),
      transcriptBitOps τ = K_bit * transcriptBitOps (scaleBitOpsTranscriptEquiv K_bit P τ)
  | .halt _ _ _, _ => rfl
  | .step _ _ _ _ _ _ _ b _ next, ⟨y, t⟩ => by
      change K_bit * b + transcriptBitOps t =
        K_bit * (b + transcriptBitOps (scaleBitOpsTranscriptEquiv K_bit (next y) t))
      rw [scaleBitOps_transcriptBitOps K_bit (next y) t, Nat.mul_add]

lemma CostedBatchProtocol.scaleBitOps_transcriptWork_le (K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.scaleBitOps K_bit).Transcript) :
    transcriptWork τ ≤ max 1 K_bit * transcriptWork (scaleBitOpsTranscriptEquiv K_bit P τ) := by
  unfold transcriptWork
  rw [scaleBitOps_transcriptGates, scaleBitOps_transcriptOracleCalls, scaleBitOps_transcriptBitOps]
  set eτ := scaleBitOpsTranscriptEquiv K_bit P τ
  have h1 : 1 ≤ max 1 K_bit := le_max_left 1 K_bit
  have hK : K_bit ≤ max 1 K_bit := le_max_right 1 K_bit
  have hg : transcriptGates eτ ≤ max 1 K_bit * transcriptGates eτ :=
    Nat.le_mul_of_pos_left _ (by omega)
  have ho : transcriptOracleCalls eτ ≤ max 1 K_bit * transcriptOracleCalls eτ :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hb : K_bit * transcriptBitOps eτ ≤ max 1 K_bit * transcriptBitOps eτ :=
    Nat.mul_le_mul_right _ hK
  calc transcriptGates eτ + transcriptOracleCalls eτ + K_bit * transcriptBitOps eτ
      ≤ max 1 K_bit * transcriptGates eτ + max 1 K_bit * transcriptOracleCalls eτ +
          max 1 K_bit * transcriptBitOps eτ := by omega
    _ = max 1 K_bit * (transcriptGates eτ + transcriptOracleCalls eτ + transcriptBitOps eτ) := by ring

/-- Bit-gate-certified wrapper adding verified executable classical `BitComp` step budgets
    `initBitOps` at entry and scaling every per-step classical `bitOps` charge by `K_bit`, leaving
    the underlying quantum protocol, Born-rule law, copies, peak qubits, quantum gates, and oracle
    calls **100% unchanged**. -/
def CostedBatchProtocol.bitCertify (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) : CostedBatchProtocol d Out B :=
  CostedBatchProtocol.addEntryCost initBitOps 0 (P.scaleBitOps K_bit)

@[simp]
lemma CostedBatchProtocol.toProtocol_bitCertify (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) :
    (P.bitCertify initBitOps K_bit).toProtocol = P.toProtocol := by
  unfold bitCertify
  rw [toProtocol_addEntryCost, toProtocol_scaleBitOps]

def CostedBatchProtocol.bitCertifyTranscriptEquiv (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) : (P.bitCertify initBitOps K_bit).Transcript ≃ P.Transcript :=
  (addEntryCostTranscriptEquiv initBitOps 0 (P.scaleBitOps K_bit)).trans
    (scaleBitOpsTranscriptEquiv K_bit P)

lemma CostedBatchProtocol.bitCertify_transcriptCopies (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.bitCertify initBitOps K_bit).Transcript) :
    transcriptCopies τ = transcriptCopies (bitCertifyTranscriptEquiv initBitOps K_bit P τ) :=
  (addEntryCost_transcriptCopies initBitOps 0 (P.scaleBitOps K_bit) τ).trans
    (scaleBitOps_transcriptCopies K_bit P _)

lemma CostedBatchProtocol.bitCertify_transcriptOracleCalls (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.bitCertify initBitOps K_bit).Transcript) :
    transcriptOracleCalls τ =
      transcriptOracleCalls (bitCertifyTranscriptEquiv initBitOps K_bit P τ) :=
  (addEntryCost_transcriptOracleCalls initBitOps 0 (P.scaleBitOps K_bit) τ).trans
    (scaleBitOps_transcriptOracleCalls K_bit P _)

lemma CostedBatchProtocol.bitCertify_transcriptPeakQubits (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.bitCertify initBitOps K_bit).Transcript) :
    transcriptPeakQubits τ =
      transcriptPeakQubits (bitCertifyTranscriptEquiv initBitOps K_bit P τ) :=
  (addEntryCost_transcriptPeakQubits initBitOps 0 (P.scaleBitOps K_bit) τ).trans
    ((Nat.zero_max _).trans (scaleBitOps_transcriptPeakQubits K_bit P _))

lemma CostedBatchProtocol.bitCertify_transcriptBitOps (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.bitCertify initBitOps K_bit).Transcript) :
    transcriptBitOps τ =
      initBitOps + K_bit * transcriptBitOps (bitCertifyTranscriptEquiv initBitOps K_bit P τ) :=
  (addEntryCost_transcriptBitOps initBitOps 0 (P.scaleBitOps K_bit) τ).trans
    (congrArg (initBitOps + ·) (scaleBitOps_transcriptBitOps K_bit P _))

lemma CostedBatchProtocol.bitCertify_transcriptWork_le (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (τ : (P.bitCertify initBitOps K_bit).Transcript) :
    transcriptWork τ ≤
      initBitOps + max 1 K_bit * transcriptWork (bitCertifyTranscriptEquiv initBitOps K_bit P τ) :=
  (addEntryCost_transcriptWork initBitOps 0 (P.scaleBitOps K_bit) τ).le.trans
    (Nat.add_le_add_left (scaleBitOps_transcriptWork_le K_bit P _) initBitOps)

lemma CostedBatchProtocol.bitCertify_probEvent_out (initBitOps K_bit : ℕ)
    (P : CostedBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
    (E : Out → Prop) [DecidablePred E] :
    probEvent ((P.bitCertify initBitOps K_bit).toProtocol.transcriptLaw sup)
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) =
      probEvent (P.toProtocol.transcriptLaw sup)
        (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ)) := by
  have h := toProtocol_bitCertify initBitOps K_bit P
  exact congrArg (fun Q : AdaptiveBatchProtocol d Out B =>
    probEvent (Q.transcriptLaw sup) (fun τ => E (AdaptiveBatchProtocol.transcriptOut τ))) h

/-- Bit-gate-certified wrapper for `WUP.ADAPTGradients.CompiledTwoStageGradProtocol`: adds
    `initBitOps` to `stage1BitOps`, adds `extraPrepBitOps` to EVERY copy's `prepBitOpsPerCopyOf`
    (explicitly charging the `O(log |ι| * (p_bits + log |ι|))` binary-search suffix CDF sampler
    `ctrlCumSampleBin`!), and scales Stage 1, Stage 2 prep, and Stage 2 tomography `bitOps` by
    `K_bit`, preserving `compiledRunLaw`, `stage1LiveQubits`, `batchSize`, `stage2LiveQubits`,
    `totalQueries`, and `output` identically! -/
def bitCertifyTwoStage {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out) :
    WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out where
  m_bits := P.m_bits
  k_med := P.k_med
  p_qft := P.p_qft
  hp_qft := P.hp_qft
  runStage1 := P.runStage1
  stage1BitOps := initBitOps + K_bit * P.stage1BitOps
  rOf := P.rOf
  pSufBitsOf := P.pSufBitsOf
  batchOf := P.batchOf
  prepBitOpsPerCopyOf := fun runs => extraPrepBitOps + K_bit * P.prepBitOpsPerCopyOf runs
  stage2CostedOf := fun runs => (P.stage2CostedOf runs).scaleBitOps K_bit

def bitCertifyTwoStageEquiv {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript ≃ P.Transcript :=
  Equiv.sigmaCongrRight fun runs =>
    CostedBatchProtocol.scaleBitOpsTranscriptEquiv K_bit (P.stage2CostedOf runs)

lemma bitCertifyTwoStage_stage1LiveQubits {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).stage1LiveQubits = P.stage1LiveQubits := rfl

lemma bitCertifyTwoStage_batchSize {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).batchSize τ =
      P.batchSize (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := rfl

lemma bitCertifyTwoStage_stage2LiveQubits {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).stage2LiveQubits τ =
      P.stage2LiveQubits (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := by
  rcases τ with ⟨runs, t⟩
  exact congrArg (· + a_H)
    (CostedBatchProtocol.scaleBitOps_transcriptPeakQubits K_bit (P.stage2CostedOf runs) t)

lemma bitCertifyTwoStage_totalQueries {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).totalQueries τ =
      P.totalQueries (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := by
  rcases τ with ⟨runs, t⟩
  unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.totalQueries
  dsimp only [bitCertifyTwoStage, bitCertifyTwoStageEquiv, Equiv.sigmaCongrRight_apply]
  exact congrArg (fun c => P.calQueries + 4 * (2 * P.rOf runs + 1) * c)
    (CostedBatchProtocol.scaleBitOps_transcriptCopies K_bit (P.stage2CostedOf runs) t)

lemma bitCertifyTwoStage_output {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).output τ =
      P.output (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := by
  rcases τ with ⟨runs, t⟩
  exact CostedBatchProtocol.scaleBitOps_transcriptOut K_bit (P.stage2CostedOf runs) t

lemma bitCertifyTwoStage_actualBitOps {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).actualBitOps τ =
      initBitOps +
        extraPrepBitOps *
          (P.stage2CostedOf (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ).1).transcriptCopies
            (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ).2 +
        K_bit * P.actualBitOps (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := by
  rcases τ with ⟨runs, t⟩
  have haux : ∀ (a ep b c d₁ d₂ e₁ e₂ : ℕ), d₁ = d₂ → e₁ = K_bit * e₂ →
      a + K_bit * b + (ep + K_bit * c) * d₁ + e₁ = a + ep * d₂ + K_bit * (b + c * d₂ + e₂) := by
    intro a ep b c d₁ d₂ e₁ e₂ hd he; subst hd; subst he; ring
  exact haux initBitOps extraPrepBitOps P.stage1BitOps (P.prepBitOpsPerCopyOf runs) _ _ _ _
    (CostedBatchProtocol.scaleBitOps_transcriptCopies K_bit (P.stage2CostedOf runs) t)
    (CostedBatchProtocol.scaleBitOps_transcriptBitOps K_bit (P.stage2CostedOf runs) t)

lemma bitCertifyTwoStage_actualWork_le {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript) :
    (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).actualWork τ ≤
      initBitOps +
        (extraPrepBitOps + max 1 K_bit) *
          P.actualWork (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ) := by
  rcases τ with ⟨runs, t⟩
  set eτ := bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P ⟨runs, t⟩
  have hcopies_eq := CostedBatchProtocol.scaleBitOps_transcriptCopies K_bit (P.stage2CostedOf runs) t
  have hgates_eq := CostedBatchProtocol.scaleBitOps_transcriptGates K_bit (P.stage2CostedOf runs) t
  have horacles_eq := CostedBatchProtocol.scaleBitOps_transcriptOracleCalls K_bit (P.stage2CostedOf runs) t
  have hbit_eq := bitCertifyTwoStage_actualBitOps initBitOps extraPrepBitOps K_bit P ⟨runs, t⟩
  have haux3 : ∀ (a b c₁ c₂ d₁ d₂ : ℕ), c₁ = c₂ → d₁ = d₂ → a + b * c₁ + d₁ = a + b * c₂ + d₂ := by
    intro a b c₁ c₂ d₁ d₂ hc hd; subst hc; subst hd; rfl
  have hg : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).actualGates ⟨runs, t⟩ =
      P.actualGates eτ :=
    haux3 _ _ _ _ _ _ hcopies_eq hgates_eq
  have ho : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).actualOracleCalls ⟨runs, t⟩ =
      P.actualOracleCalls eτ :=
    haux3 _ _ _ _ _ _ hcopies_eq horacles_eq
  -- Since `prepOraclesPerCopyOf runs = 4 * (2 * r + 1) + 1 ≥ 1`, `copies ≤ P.actualOracleCalls eτ ≤ P.actualWork eτ`!
  have hcop_le_work : (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 ≤ P.actualWork eτ := by
    have hprep1 : 1 ≤ P.prepOraclesPerCopyOf eτ.1 := by
      unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.prepOraclesPerCopyOf; omega
    have h1 : (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 ≤
        P.prepOraclesPerCopyOf eτ.1 * (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 :=
      Nat.le_mul_of_pos_left _ hprep1
    have h2 : P.prepOraclesPerCopyOf eτ.1 * (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 ≤
        P.actualOracleCalls eτ := by
      unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.actualOracleCalls; omega
    have h3 : P.actualOracleCalls eτ ≤ P.actualWork eτ := by
      unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.actualWork; omega
    exact h1.trans (h2.trans h3)
  unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.actualWork
  rw [hg, ho, hbit_eq]
  have h1 : 1 ≤ max 1 K_bit := le_max_left 1 K_bit
  have hK : K_bit ≤ max 1 K_bit := le_max_right 1 K_bit
  have hg' : P.actualGates eτ ≤ max 1 K_bit * P.actualGates eτ := Nat.le_mul_of_pos_left _ (by omega)
  have ho' : P.actualOracleCalls eτ ≤ max 1 K_bit * P.actualOracleCalls eτ :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hb' : K_bit * P.actualBitOps eτ ≤ max 1 K_bit * P.actualBitOps eτ :=
    Nat.mul_le_mul_right _ hK
  have hep : extraPrepBitOps * (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 ≤
      extraPrepBitOps * P.actualWork eτ := Nat.mul_le_mul_left _ hcop_le_work
  have hW_eq : P.actualWork eτ = P.actualGates eτ + P.actualOracleCalls eτ + P.actualBitOps eτ := rfl
  have hsum : P.actualGates eτ + P.actualOracleCalls eτ +
      (initBitOps + extraPrepBitOps * (P.stage2CostedOf eτ.1).transcriptCopies eτ.2 + K_bit * P.actualBitOps eτ) ≤
      initBitOps + extraPrepBitOps * P.actualWork eτ + max 1 K_bit * P.actualWork eτ := by
    rw [hW_eq]
    have hmul : max 1 K_bit * (P.actualGates eτ + P.actualOracleCalls eτ + P.actualBitOps eτ) =
        max 1 K_bit * P.actualGates eτ + max 1 K_bit * P.actualOracleCalls eτ + max 1 K_bit * P.actualBitOps eτ := by
      ring
    rw [hW_eq] at hep
    omega
  calc _ ≤ initBitOps + extraPrepBitOps * P.actualWork eτ + max 1 K_bit * P.actualWork eτ := hsum
    _ = initBitOps + (extraPrepBitOps + max 1 K_bit) * P.actualWork eτ := by ring

private lemma costedScaleBitOps_transcriptLaw_apply (K_bit : ℕ) :
    ∀ (P : CostedBatchProtocol d Out B) (sup : AdaptiveBatchProtocol.BatchSupply d B)
      (τ : (P.scaleBitOps K_bit).Transcript),
      ((P.scaleBitOps K_bit).transcriptLaw sup τ : ℝ) =
        (P.transcriptLaw sup (CostedBatchProtocol.scaleBitOpsTranscriptEquiv K_bit P τ) : ℝ)
  | .halt _ _ _, _, _ => rfl
  | .step _ _ _ _ _ _ _ _ _ next, sup, ⟨y, t⟩ => by
      change (_ : ℝ) * ((next y).scaleBitOps K_bit |>.transcriptLaw sup t : ℝ) =
        (_ : ℝ) * ((next y).transcriptLaw sup (CostedBatchProtocol.scaleBitOpsTranscriptEquiv K_bit (next y) t) : ℝ)
      rw [costedScaleBitOps_transcriptLaw_apply K_bit (next y) sup t]

lemma bitCertifyTwoStage_probEvent_eq {sk : SolovayKitaevSpec} {n a_H : ℕ} {Out : Type}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (initBitOps extraPrepBitOps K_bit : ℕ)
    (P : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H Out)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hU_H : U_H ∈ Matrix.unitaryGroup (QubitVec a_H × QubitVec n) ℂ)
    (p_suf : ProbDistribution ι)
    (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    (ψ : Ket (QubitVec n))
    (E : P.Transcript → Prop) [DecidablePred E] :
    probEvent ((bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).compiledRunLaw U_H hU_H p_suf V_suf hV_suf ψ)
        (fun τ => E (bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P τ)) =
      probEvent (P.compiledRunLaw U_H hU_H p_suf V_suf hV_suf ψ) E := by
  let e := bitCertifyTwoStageEquiv initBitOps extraPrepBitOps K_bit P
  unfold probEvent
  have hfilt :
      (Finset.univ.filter fun τ : (bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).Transcript => E (e τ)) =
        Finset.image e.symm (Finset.univ.filter E) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hE; exact ⟨e τ, hE, e.symm_apply_apply τ⟩
    · rintro ⟨τ', hE, rfl⟩; simpa only [Equiv.apply_symm_apply] using hE
  change ∑ τ ∈ Finset.univ.filter (fun τ => E (e τ)),
      ((bitCertifyTwoStage initBitOps extraPrepBitOps K_bit P).compiledRunLaw U_H hU_H p_suf V_suf hV_suf ψ τ : ℝ) = _
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => e.symm.injective h)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rcases τ with ⟨runs, t⟩
  unfold WUP.ADAPTGradients.CompiledTwoStageGradProtocol.compiledRunLaw
  dsimp only [e, bitCertifyTwoStageEquiv, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply,
    bitCertifyTwoStage]
  change (WUP.ADAPTGradients.compiledQpeCalDist sk U_H hU_H P.m_bits P.k_med P.p_qft P.hp_qft ψ runs : ℝ) *
      (((P.stage2CostedOf runs).scaleBitOps K_bit).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (WUP.ADAPTGradients.compiledAmpSuffixState U_H hU_H p_suf (P.pSufBitsOf runs) V_suf hV_suf (P.rOf runs) ψ))
        ((CostedBatchProtocol.scaleBitOpsTranscriptEquiv K_bit (P.stage2CostedOf runs)).symm t) : ℝ) =
    (WUP.ADAPTGradients.compiledQpeCalDist sk U_H hU_H P.m_bits P.k_med P.p_qft P.hp_qft ψ runs : ℝ) *
      ((P.stage2CostedOf runs).transcriptLaw
        (AdaptiveBatchProtocol.iidSupply
          (WUP.ADAPTGradients.compiledAmpSuffixState U_H hU_H p_suf (P.pSufBitsOf runs) V_suf hV_suf (P.rOf runs) ψ))
        t : ℝ)
  congr 1
  rw [costedScaleBitOps_transcriptLaw_apply]
  simp only [Equiv.apply_symm_apply]

end ProtocolBitCertification

/-! ## Section 4: Per-Theorem Executable Classical Controller Certificates & Bit-Certified Theorems -/

noncomputable section CertifiedProtocolSuites

private lemma clog_max_two_le_two_paperLog (c : ℕ) :
    (Nat.clog 2 (max 2 c) : ℝ) ≤ 2 * paperLog (c : ℝ) := by
  have hpl1 : 1 ≤ paperLog (c : ℝ) := paperLog_ge_one _
  by_cases hc : c ≤ 2
  · have hm : max 2 c = 2 := max_eq_left hc
    rw [hm, show Nat.clog 2 2 = 1 by decide, Nat.cast_one]
    linarith
  · push Not at hc
    have hm : max 2 c = c := max_eq_right (by omega)
    rw [hm]
    have hclog_ge1 : 1 ≤ Nat.clog 2 c := Nat.clog_pos (by omega) (by omega)
    have hpow_lt : 2 ^ (Nat.clog 2 c - 1) < c := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by omega)).mpr hge
      omega
    have hpow_r : (2 : ℝ) ^ (Nat.clog 2 c - 1) < (c : ℝ) := by exact_mod_cast hpow_lt
    have hlog_lt : ((Nat.clog 2 c - 1 : ℕ) : ℝ) < Real.logb 2 (c : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity : (0 : ℝ) < (c : ℝ)), Real.rpow_natCast]
      exact hpow_r
    have hsub : ((Nat.clog 2 c - 1 : ℕ) : ℝ) = (Nat.clog 2 c : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_ge1, Nat.cast_one]
    have hlog_pl := logb_two_le_paperLog (c : ℝ)
    linarith

/-- Executable `BitComp` classical controller certificate for **Main Theorem 1** and
    **Proposition E.4** (Pauli tomography) at explicit scale cap `W_cap`, explicitly linking
    EVERY executable `BitComp` controller's step count to a single charged `budget : ℕ`
    (which is proved `≤ prot.transcriptBitOps τ` along EVERY transcript `τ`!). -/
structure PauliBitControllerCert (n M W_cap budget : ℕ) (P : Fin M → PauliString n) : Prop where
  hdedup_card : (ctrlPauliDedupAndRank n M P).val.1 =
      ((Finset.univ.image P).erase (WUP.PauliTomography.pauliId n)).card
  hrank_eq : (ctrlPauliDedupAndRank n M P).val.2 = (pauliCommMatrix P).rank
  hdedup_steps_le_budget : (ctrlPauliDedupAndRank n M P).steps ≤ budget
  hcs_decode : ∀ (k : ℕ) (b : Fin M → Fin (4 * k)) (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool),
    (ctrlCountSketchDecode M k b g z_bin).steps ≤ budget ∧
    ∀ i, boolToZMod2 ((ctrlCountSketchDecode M k b g z_bin).val i) =
      boolToZMod2 (g i) + boolToZMod2 (z_bin (b i))
  hcdf_sample : ∀ (D p_bits : ℕ) (hD : 0 < D) (_hlog : Nat.clog 2 (max 2 D) ≤ W_cap)
      (_hp : p_bits ≤ W_cap) (q : ProbDistribution (Fin D)),
    (∀ coin, (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).steps ≤ budget) ∧
    probMap (fun coin => (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).val)
      (unifBitWordDist p_bits) = WUP.GeneralTomography.roundCumProbDist q p_bits
  hfeedback : ∀ (T w s₁ s₂ : ℕ) (_hT : T ≤ W_cap) (_hw : w ≤ W_cap)
      (coeffs vals : Fin T → Fin M → BitWord w),
    (ctrlFeedbackLinearComb M T w coeffs vals).steps ≤ budget ∧
    ∀ i, (intWordToInt ((ctrlFeedbackLinearComb M T w coeffs vals).val i) : ℝ) / (2 : ℝ) ^ (s₁ + s₂) =
      ∑ t : Fin T, ((intWordToInt (coeffs t i) : ℝ) / (2 : ℝ) ^ s₁) *
        ((intWordToInt (vals t i) : ℝ) / (2 : ℝ) ^ s₂)
  hvoting_step : ∀ (L w : ℕ) (_hL : L ≤ M) (_hw : w ≤ W_cap)
      (counts : Fin L → BitWord w) (votes : Fin L → Bool) (thresh : BitWord w),
    (ctrlVotingStep L w counts votes thresh).steps ≤ budget ∧
    ∀ i, wordToNat (counts i) + (votes i).toNat < 2 ^ w →
      wordToNat ((ctrlVotingStep L w counts votes thresh).val.1 i) =
        wordToNat (counts i) + (votes i).toNat ∧
      (ctrlVotingStep L w counts votes thresh).val.2 i =
        decide (wordToNat thresh ≤ wordToNat (counts i) + (votes i).toNat)
  hvoting_maj : ∀ (L w : ℕ) (_hL : L ≤ M) (_hw : w ≤ W_cap) (posVotes negVotes : Fin L → BitWord w),
    (ctrlVotingMajority L w posVotes negVotes).steps ≤ budget ∧
    ∀ l, (ctrlVotingMajority L w posVotes negVotes).val l =
      decide (wordToNat (negVotes l) ≤ wordToNat (posVotes l))
  hmedian : ∀ (k w s : ℕ) (_hb : 2 * k + 1 ≤ W_cap) (_hw : w ≤ W_cap)
      (v : Fin (2 * k + 1) → Fin M → BitWord w),
    (ctrlCoordMedian M k w v).steps ≤ budget ∧
    ∀ i, (intWordToInt ((ctrlCoordMedian M k w v).val i) : ℝ) / (2 : ℝ) ^ s =
      realMedian (fun r => (intWordToInt (v r i) : ℝ) / (2 : ℝ) ^ s)

/-- Concrete worst-case sum of all 7 Pauli executable controller step budgets at scale `W_cap`. -/
def pauliCtrlBudget (n M W_cap : ℕ) (P : Fin M → PauliString n) : ℕ :=
  (ctrlPauliDedupAndRank n M P).steps +
    M +
    16 * W_cap * (2 * W_cap + 1) +
    32 * M * W_cap * (2 * W_cap + 1) ^ 2 +
    16 * M * (W_cap + 1) +
    8 * M * W_cap +
    16 * M * W_cap ^ 2 * W_cap

/-- Construct the executable `PauliBitControllerCert` proving EVERY one of the 7 Pauli controllers'
    actual `BitComp.steps` is `≤ pauliCtrlBudget n M W_cap P`. -/
theorem mkPauliBitControllerCert (n M W_cap : ℕ) (P : Fin M → PauliString n) :
    PauliBitControllerCert n M W_cap (pauliCtrlBudget n M W_cap P) P where
  hdedup_card := (ctrlPauliDedupAndRank_spec n M P).1
  hrank_eq := (ctrlPauliDedupAndRank_spec n M P).2.1
  hdedup_steps_le_budget := by unfold pauliCtrlBudget; omega
  hcs_decode := fun k b g z_bin =>
    ⟨by rw [ctrlCountSketchDecode_steps]; unfold pauliCtrlBudget; omega,
     ctrlCountSketchDecode_zmod2 M k b g z_bin⟩
  hcdf_sample := fun D p_bits hD hlog hp q =>
    ⟨fun coin => (ctrlCumSampleBin_steps_le D p_bits hD _ coin).trans (by
        have h1 : 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 1) ≤
            16 * W_cap * (2 * W_cap + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hlog) (by omega)
        unfold pauliCtrlBudget; omega),
     ctrlCumSampleBin_probMap_eq_roundCumProbDist hD q p_bits⟩
  hfeedback := fun T w s₁ s₂ hT hw coeffs vals =>
    ⟨(ctrlFeedbackLinearComb_steps_le M T w coeffs vals).trans (by
        have h1 : 32 * M * T * (w + T + 1) ^ 2 ≤ 32 * M * W_cap * (2 * W_cap + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) (Nat.pow_le_pow_left (by omega) 2)
        unfold pauliCtrlBudget; omega),
     ctrlFeedbackLinearComb_real_eq M T w s₁ s₂ coeffs vals⟩
  hvoting_step := fun L w hL hw counts votes thresh =>
    ⟨(ctrlVotingStep_steps_le L w counts votes thresh).trans (by
        have h1 : 16 * L * (w + 1) ≤ 16 * M * (W_cap + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hL) (by omega)
        unfold pauliCtrlBudget; omega),
     fun i hno => ctrlVotingStep_spec L w counts votes thresh i hno⟩
  hvoting_maj := fun L w hL hw posVotes negVotes =>
    ⟨(ctrlVotingMajority_steps_le L w posVotes negVotes).trans (by
        have h1 : 8 * L * w ≤ 8 * M * W_cap :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 hL) hw
        unfold pauliCtrlBudget; omega),
     ctrlVotingMajority_val L w posVotes negVotes⟩
  hmedian := fun k w s hb hw v =>
    ⟨(ctrlCoordMedian_steps_le M k w v).trans (by
        have h1 : 16 * M * (2 * k + 1) ^ 2 * w ≤ 16 * M * W_cap ^ 2 * W_cap :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)) hw
        unfold pauliCtrlBudget; omega),
     ctrlCoordMedian_eq_realMedian M k w s v⟩

private lemma pauliCtrlBudget_le_real {n M W_cap : ℕ} {X : ℝ} (P : Fin M → PauliString n)
    (hX1 : 1 ≤ X) (hn_X : (n : ℝ) ≤ X) (hM_X : (M : ℝ) ≤ X) (hW_X : (W_cap : ℝ) ≤ 8 * X) :
    (pauliCtrlBudget n M W_cap P : ℝ) ≤ 100000 * X ^ 4 := by
  have hX0 : 0 ≤ X := by linarith
  have hX_mono : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => pow_le_pow_right₀ hX1 h
  have hded : ((ctrlPauliDedupAndRank n M P).steps : ℝ) ≤ 64 * X ^ 4 := by
    have h1 : ((ctrlPauliDedupAndRank n M P).steps : ℝ) ≤ 16 * (M : ℝ) ^ 2 * ((n : ℝ) + (M : ℝ) + 1) := by
      exact_mod_cast ctrlPauliDedupAndRank_steps_le n M P
    have h2 : (M : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_X 2
    have h3 : (n : ℝ) + (M : ℝ) + 1 ≤ 3 * X := by linarith
    have h4 : X ^ 3 ≤ X ^ 4 := hX_mono (by omega)
    calc ((ctrlPauliDedupAndRank n M P).steps : ℝ)
        ≤ 16 * X ^ 2 * (3 * X) := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
          h3 (by positivity) (by positivity))
      _ = 48 * X ^ 3 := by ring
      _ ≤ 64 * X ^ 4 := by nlinarith [pow_nonneg hX0 3]
  have h2W1 : 2 * (W_cap : ℝ) + 1 ≤ 17 * X := by linarith
  have h2W1_sq : (2 * (W_cap : ℝ) + 1) ^ 2 ≤ 289 * X ^ 2 := by
    calc (2 * (W_cap : ℝ) + 1) ^ 2 ≤ (17 * X) ^ 2 := pow_le_pow_left₀ (by positivity) h2W1 2
      _ = 289 * X ^ 2 := by ring
  have hW_sq : (W_cap : ℝ) ^ 2 ≤ 64 * X ^ 2 := by
    calc (W_cap : ℝ) ^ 2 ≤ (8 * X) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_X 2
      _ = 64 * X ^ 2 := by ring
  have hcdf : 16 * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ≤ 2176 * X ^ 4 := by
    have h1 : 16 * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ≤ 16 * (8 * X) * (17 * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW_X (by norm_num)) h2W1 (by positivity) (by positivity)
    have h2 : X ^ 2 ≤ X ^ 4 := hX_mono (by omega)
    nlinarith [pow_nonneg hX0 2]
  have hfb : 32 * (M : ℝ) * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ^ 2 ≤ 73984 * X ^ 4 := by
    have h1 : 32 * (M : ℝ) * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ^ 2 ≤
        32 * X * (8 * X) * (289 * X ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hM_X (by norm_num)) hW_X
        (Nat.cast_nonneg _) (by positivity)) h2W1_sq (by positivity) (by positivity)
    linarith [show 32 * X * (8 * X) * (289 * X ^ 2) = 73984 * X ^ 4 by ring]
  have hvs : 16 * (M : ℝ) * ((W_cap : ℝ) + 1) ≤ 144 * X ^ 4 := by
    have hW1 : (W_cap : ℝ) + 1 ≤ 9 * X := by linarith
    have h1 : 16 * (M : ℝ) * ((W_cap : ℝ) + 1) ≤ 16 * X * (9 * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_X (by norm_num)) hW1 (by positivity) (by positivity)
    have h2 : X ^ 2 ≤ X ^ 4 := hX_mono (by omega)
    nlinarith [pow_nonneg hX0 2]
  have hvm : 8 * (M : ℝ) * (W_cap : ℝ) ≤ 64 * X ^ 4 := by
    have h1 : 8 * (M : ℝ) * (W_cap : ℝ) ≤ 8 * X * (8 * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_X (by norm_num)) hW_X (Nat.cast_nonneg _) (by positivity)
    have h2 : X ^ 2 ≤ X ^ 4 := hX_mono (by omega)
    nlinarith [pow_nonneg hX0 2]
  have hmed : 16 * (M : ℝ) * (W_cap : ℝ) ^ 2 * (W_cap : ℝ) ≤ 8192 * X ^ 4 := by
    have h1 : 16 * (M : ℝ) * (W_cap : ℝ) ^ 2 * (W_cap : ℝ) ≤ 16 * X * (64 * X ^ 2) * (8 * X) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hM_X (by norm_num)) hW_sq
        (by positivity) (by positivity)) hW_X (Nat.cast_nonneg _) (by positivity)
    linarith [show 16 * X * (64 * X ^ 2) * (8 * X) = 8192 * X ^ 4 by ring]
  have hM4 : (M : ℝ) ≤ X ^ 4 := hM_X.trans (by simpa only [pow_one] using hX_mono (show 1 ≤ 4 by omega))
  unfold pauliCtrlBudget; push_cast
  linarith

/-- Executable `BitComp` classical controller certificate for **Main Theorem 2** &
    **Theorem H.8** (General Tomography), explicitly linking EVERY applicable controller's
    `BitComp.steps` to a single charged `budget : ℕ` (proved `≤ P.transcriptBitOps τ` along
    EVERY transcript `τ`!). -/
structure GeneralTomoBitControllerCert (M J b_cap W_cap H_cap budget : ℕ) : Prop where
  hpeeling_update : ∀ (w s : ℕ) (_hw : w ≤ W_cap) (_hs : 2 ≤ s) (_hsw : 2 ^ (s - 2) < 2 ^ w)
      (σ : WUP.GeneralTomography.PeelingSigns M) (h_hat : Fin M → BitWord w),
    (ctrlPeelingUpdate M w σ h_hat (natToWord w (2 ^ (s - 2)))).steps ≤ budget ∧
    (ctrlPeelingUpdate M w σ h_hat (natToWord w (2 ^ (s - 2)))).val =
      WUP.GeneralTomography.nextPeelingSigns σ (fun i => (wordToNat (h_hat i) : ℝ) / (2 : ℝ) ^ s)
  hpeeling_median : ∀ (k_med : ℕ) (_hb : 2 * k_med + 1 ≤ b_cap)
      (runs : Fin (2 * k_med + 1) → Fin J → WUP.GeneralTomography.PeelingSigns M),
    (ctrlPeelingMedian M J k_med runs).steps ≤ budget ∧
    ∀ i, (intWordToInt ((ctrlPeelingMedian M J k_med runs).val i) : ℝ) / (2 : ℝ) ^ (2 * J) =
      realMedian (fun r => WUP.GeneralTomography.peelingMidAt J (runs r) i)
  hgrid_mid : ∀ (T p : ℕ) (c : Fin T → BitWord p),
    (ctrlRetainedGridMid T p c).steps ≤ budget ∧
    ∀ j, (wordToNat ((ctrlRetainedGridMid T p c).val j) : ℝ) / (2 : ℝ) ^ (p + 1) =
      WUP.GeneralTomography.gridMid p ⟨wordToNat (c j), wordToNat_lt (c j)⟩
  hpilot_order : ∀ (H X w k : ℕ) (_hH : H ≤ H_cap) (_hw : w ≤ W_cap)
      (hX : 1 ≤ X) (_hXw : X ≤ 2 ^ w) (_hk1 : 1 ≤ k) (_hkH : k ≤ H) (x : Fin H → Fin X),
    (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).steps ≤ budget ∧
    wordToNat (ctrlPilotOrderStat H w k (fun r => natToWord w (x r).val)).val =
      (WUP.GeneralTomography.kthOrderStat hX k x).val
  hcdf_sample : ∀ (D p_bits : ℕ) (hD : 0 < D) (_hlog : Nat.clog 2 (max 2 D) ≤ W_cap)
      (_hp : p_bits ≤ W_cap) (q : ProbDistribution (Fin D)),
    (∀ coin, (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).steps ≤ budget) ∧
    probMap (fun coin => (ctrlCumSampleBin D p_bits hD (roundCumIntTable q p_bits) coin).val)
      (unifBitWordDist p_bits) = WUP.GeneralTomography.roundCumProbDist q p_bits
  hcs_decode : ∀ (k : ℕ) (b : Fin M → Fin (4 * k)) (g : Fin M → Bool) (z_bin : Fin (4 * k) → Bool),
    (ctrlCountSketchDecode M k b g z_bin).steps ≤ budget ∧
    ∀ i, boolToZMod2 ((ctrlCountSketchDecode M k b g z_bin).val i) =
      boolToZMod2 (g i) + boolToZMod2 (z_bin (b i))
  hfeedback : ∀ (T w s₁ s₂ : ℕ) (_hT : T ≤ W_cap) (_hw : w ≤ W_cap)
      (coeffs vals : Fin T → Fin M → BitWord w),
    (ctrlFeedbackLinearComb M T w coeffs vals).steps ≤ budget ∧
    ∀ i, (intWordToInt ((ctrlFeedbackLinearComb M T w coeffs vals).val i) : ℝ) / (2 : ℝ) ^ (s₁ + s₂) =
      ∑ t : Fin T, ((intWordToInt (coeffs t i) : ℝ) / (2 : ℝ) ^ s₁) *
        ((intWordToInt (vals t i) : ℝ) / (2 : ℝ) ^ s₂)

/-- Concrete sum of all 7 General Tomography executable controller step budgets. -/
def generalTomoCtrlBudget (M J b_cap W_cap H_cap : ℕ) : ℕ :=
  8 * M * (W_cap + 1) +
    64 * M * b_cap ^ 2 * (J + 1) ^ 2 +
    16 * H_cap ^ 2 * W_cap +
    16 * W_cap * (2 * W_cap + 1) +
    M +
    32 * M * W_cap * (2 * W_cap + 1) ^ 2

theorem mkGeneralTomoBitControllerCert (M J b_cap W_cap H_cap : ℕ) :
    GeneralTomoBitControllerCert M J b_cap W_cap H_cap (generalTomoCtrlBudget M J b_cap W_cap H_cap) where
  hpeeling_update := fun w _s hw hs hsw σ h_hat =>
    ⟨(ctrlPeelingUpdate_steps_le M w σ h_hat _).trans (by
        have h1 : 8 * M * (w + 1) ≤ 8 * M * (W_cap + 1) := Nat.mul_le_mul_left _ (by omega)
        unfold generalTomoCtrlBudget; omega),
     ctrlPeelingUpdate_eq_nextPeelingSigns hs hsw σ h_hat⟩
  hpeeling_median := fun k_med hb runs =>
    ⟨(ctrlPeelingMedian_steps_le M J k_med runs).trans (by
        have h1 : 64 * M * (2 * k_med + 1) ^ 2 * (J + 1) ^ 2 ≤ 64 * M * b_cap ^ 2 * (J + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2))
        unfold generalTomoCtrlBudget; omega),
     ctrlPeelingMedian_eq_realMedian M J k_med runs⟩
  hgrid_mid := fun T p c =>
    ⟨by rw [ctrlRetainedGridMid_steps]; exact Nat.zero_le _,
     ctrlRetainedGridMid_eq_gridMid T p c⟩
  hpilot_order := fun H _X w k hH hw hX hXw hk1 hkH x =>
    ⟨(ctrlPilotOrderStat_steps_le H w k _).trans (by
        have h1 : 16 * H ^ 2 * w ≤ 16 * H_cap ^ 2 * W_cap :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hH 2)) hw
        unfold generalTomoCtrlBudget; omega),
     ctrlPilotOrderStat_eq_kthOrderStat hX hXw hk1 hkH x⟩
  hcdf_sample := fun D p_bits hD hlog hp q =>
    ⟨fun coin => (ctrlCumSampleBin_steps_le D p_bits hD _ coin).trans (by
        have h1 : 16 * Nat.clog 2 (max 2 D) * (p_bits + Nat.clog 2 (max 2 D) + 1) ≤
            16 * W_cap * (2 * W_cap + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 hlog) (by omega)
        unfold generalTomoCtrlBudget; omega),
     ctrlCumSampleBin_probMap_eq_roundCumProbDist hD q p_bits⟩
  hcs_decode := fun k b g z_bin =>
    ⟨by rw [ctrlCountSketchDecode_steps]; unfold generalTomoCtrlBudget; omega,
     ctrlCountSketchDecode_zmod2 M k b g z_bin⟩
  hfeedback := fun T w s₁ s₂ hT hw coeffs vals =>
    ⟨(ctrlFeedbackLinearComb_steps_le M T w coeffs vals).trans (by
        have h1 : 32 * M * T * (w + T + 1) ^ 2 ≤ 32 * M * W_cap * (2 * W_cap + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) (Nat.pow_le_pow_left (by omega) 2)
        unfold generalTomoCtrlBudget; omega),
     ctrlFeedbackLinearComb_real_eq M T w s₁ s₂ coeffs vals⟩

/-- Executable `BitComp` classical controller certificate for **Corollary L.1** linking:
    - Stage 1 unsigned QPE median `≤ stage1Budget` (proved `≤ P.stage1BitOps ≤ P.actualBitOps τ`),
    - Stage 2 `O(log |ι| * (p_bits + log |ι|))` binary-search suffix CDF sampler
      `≤ prepBudget` (proved `≤ P.prepBitOpsPerCopyOf τ.1` per copy!), and
    - Tied-gradient matrix-vector combination `≤ postBudget` (proved `≤ P.actualBitOps τ`)! -/
structure AdaptGradBitControllerCert (M B_tied W_cap stage1Budget prepBudget postBudget : ℕ)
    (ι : Type) [Fintype ι] [DecidableEq ι] : Prop where
  hstage1_median : ∀ (k_med m_bits : ℕ) (_hb : 2 * k_med + 1 ≤ W_cap) (_hm : m_bits ≤ W_cap)
      (runs : Fin (2 * k_med + 1) → Fin 1 → BitWord m_bits),
    (ctrlCoordMedianNat 1 k_med m_bits runs).steps ≤ stage1Budget ∧
    (wordToNat ((ctrlCoordMedianNat 1 k_med m_bits runs).val 0) : ℝ) / (2 : ℝ) ^ m_bits =
      realMedian (fun r => (wordToNat (runs r 0) : ℝ) / (2 : ℝ) ^ m_bits)
  hsuffix_sample : ∀ [Nonempty ι] (p_suf : ProbDistribution ι) (p_bits : ℕ) (_hp : p_bits ≤ W_cap),
    let e := Fintype.equivFin ι
    let hD : 0 < Fintype.card ι := Fintype.card_pos
    (∀ coin, (ctrlCumSampleBin (Fintype.card ι) p_bits hD
        (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).steps ≤ prepBudget) ∧
    probMap (fun coin => e.symm (ctrlCumSampleBin (Fintype.card ι) p_bits hD
        (roundCumIntTable (ProbDistribution.congr e p_suf) p_bits) coin).val)
        (unifBitWordDist p_bits) =
      WUP.ADAPTGradients.compiledSuffixDist p_suf p_bits
  htied_grad : ∀ (w s_β s_T s_e : ℕ) (_hw : w ≤ W_cap) (β_mat : Fin B_tied → Fin M → BitWord w)
      (scale : BitWord w) (est : Fin M → BitWord w),
    (ctrlTiedGradMatrix B_tied M w β_mat scale est).steps ≤ postBudget ∧
    ∀ b, (intWordToInt ((ctrlTiedGradMatrix B_tied M w β_mat scale est).val b) : ℝ) /
        (2 : ℝ) ^ (s_β + s_T + s_e) =
      ∑ j : Fin M, ((intWordToInt (β_mat b j) : ℝ) / (2 : ℝ) ^ s_β) *
        (((intWordToInt scale : ℝ) / (2 : ℝ) ^ s_T) *
          ((intWordToInt (est j) : ℝ) / (2 : ℝ) ^ s_e))

def adaptGradStage1Budget (W_cap : ℕ) : ℕ := 16 * W_cap ^ 2 * W_cap
def adaptGradPrepBudget (W_cap : ℕ) (ι : Type) [Fintype ι] : ℕ :=
  16 * Nat.clog 2 (max 2 (Fintype.card ι)) * (W_cap + Nat.clog 2 (max 2 (Fintype.card ι)) + 1)
def adaptGradPostBudget (M B_tied W_cap : ℕ) : ℕ := 64 * B_tied * M * (2 * W_cap + M + 1) ^ 2

theorem mkAdaptGradBitControllerCert (M B_tied W_cap : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    AdaptGradBitControllerCert M B_tied W_cap
      (adaptGradStage1Budget W_cap) (adaptGradPrepBudget W_cap ι)
      (adaptGradPostBudget M B_tied W_cap) ι where
  hstage1_median := fun k_med m_bits hb hm runs =>
    ⟨by
       have h1 := ctrlCoordMedianNat_steps_le 1 k_med m_bits runs
       have h2 : 16 * 1 * (2 * k_med + 1) ^ 2 * m_bits ≤ adaptGradStage1Budget W_cap := by
         unfold adaptGradStage1Budget
         have hp : (2 * k_med + 1) ^ 2 ≤ W_cap ^ 2 := Nat.pow_le_pow_left hb 2
         have hm1 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 hp) hm
         simpa only [mul_one] using hm1
       exact h1.trans h2,
     ctrlCoordMedianNat_eq_realMedian 1 k_med m_bits m_bits runs 0⟩
  hsuffix_sample := fun p_suf p_bits hp =>
    ⟨fun coin => (ctrlCumSampleBin_steps_le (Fintype.card ι) p_bits Fintype.card_pos _ coin).trans (by
        unfold adaptGradPrepBudget
        exact Nat.mul_le_mul_left _ (by omega)),
     ctrlCumSampleBin_probMap_eq_compiledSuffixDist p_suf p_bits⟩
  htied_grad := fun w s_β s_T s_e hw β_mat scale est =>
    ⟨(ctrlTiedGradMatrix_steps_le B_tied M w β_mat scale est).trans (by
        unfold adaptGradPostBudget
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)),
     ctrlTiedGradMatrix_real_eq B_tied M w s_β s_T s_e β_mat scale est⟩

/-- **Bit-Gate-Certified Main Theorem 1 (`thm_main_pauli_bit_certified`):**
    Upgrades `WUP.PauliTomography.thm_main_pauli_compiled_full_runtime sk` via `bitCertify`
    so that **ALL 7 executable `BitComp` Pauli controllers** (Pauli dedup+rank, CountSketch decode,
    binary-search CDF sampler, feedback linear combination, voting step, voting majority,
    coordinatewise median — at full polynomial scale `W_cap`) satisfy
    **`exec.steps ≤ budget ≤ prot.transcriptBitOps τ` along EVERY transcript `τ`**, while
    preserving `B ≤ 2`, copies, `peakQubits ≤ 2 * n`, `oracleCalls = 0`, polynomial
    `transcriptWork`, and `≥ 1 - δ` Born-rule accuracy `∀ ρ`! -/
theorem thm_main_pauli_bit_certified (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let W_cap : ℕ := 4 * (n + M + Nat.ceil ε⁻¹ + Nat.ceil (paperLog (1 / δ)) + 1)
        let budget : ℕ := pauliCtrlBudget n M W_cap P
        ∃ (B : ℕ) (prot : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B),
          PauliBitControllerCert n M W_cap budget P ∧
          B ≤ 2 ∧
          (∀ τ : prot.Transcript, budget ≤ prot.transcriptBitOps τ) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : prot.Transcript, prot.transcriptPeakQubits τ ≤ 2 * n) ∧
          (∀ τ : prot.Transcript, prot.transcriptOracleCalls τ = 0) ∧
          (∀ τ : prot.Transcript,
            (prot.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (prot.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC, hT, hmain⟩ :=
    WUP.PauliTomography.thm_main_pauli_compiled_full_runtime sk
  refine ⟨constC, max polyDeg 4 + 2, 256 * timeConst + 100000, hC, by positivity, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀ W_cap budget
  obtain ⟨B, prot0, hB2, hcop0, hpk0, hor0, hwk0, hacc0⟩ :=
    hmain n M hM P ε δ hε0 hε1 hδ0 hδ1
  let K_bit : ℕ := 64 * (M + 1) ^ 2
  let prot := prot0.bitCertify budget K_bit
  refine ⟨B, prot, mkPauliBitControllerCert n M W_cap P, hB2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptBitOps]
    exact Nat.le_add_right _ _
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptCopies]
    exact hcop0 _
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]
    exact hpk0 _
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptOracleCalls]
    exact hor0 _
  · intro τ
    set X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    have hX1 : 1 ≤ X := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hM_X : (M : ℝ) ≤ X := by
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hn_X : (n : ℝ) ≤ X := by
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hW_X : (W_cap : ℝ) ≤ 8 * X := by
      have hc1 : (Nat.ceil ε⁻¹ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc2 : (Nat.ceil (paperLog (1 / δ)) : ℝ) < paperLog (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (by linarith [paperLog_ge_one (1 / δ)])
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hε1' : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hX4 : 4 ≤ X := by
        have := paperLog_ge_one (1 / δ); dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [W_cap]; push_cast; dsimp only [X] at hX4 ⊢; linarith
    have hbud_r : (budget : ℝ) ≤ 100000 * X ^ 4 :=
      pauliCtrlBudget_le_real P hX1 hn_X hM_X hW_X
    have hK_r : ((max 1 K_bit : ℕ) : ℝ) ≤ 256 * X ^ 2 := by
      have hK1 : 1 ≤ K_bit := by dsimp only [K_bit]; nlinarith
      rw [max_eq_right hK1]
      dsimp only [K_bit]; push_cast
      have hM1 : (M : ℝ) + 1 ≤ 2 * X := by linarith
      have hsq : ((M : ℝ) + 1) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hM1 2
      nlinarith
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget K_bit prot0 τ
    have hw_r : (prot.transcriptWork τ : ℝ) ≤
        (budget : ℝ) + ((max 1 K_bit : ℕ) : ℝ) *
          (prot0.transcriptWork (CostedBatchProtocol.bitCertifyTranscriptEquiv _ _ prot0 τ) : ℝ) := by
      exact_mod_cast hw_nat
    have hbase := hwk0 (CostedBatchProtocol.bitCertifyTranscriptEquiv _ _ prot0 τ)
    have hpow1 : X ^ 4 ≤ X ^ (max polyDeg 4 + 2) := pow_le_pow_right₀ hX1 (by omega)
    have hpow2 : X ^ (2 + polyDeg) ≤ X ^ (max polyDeg 4 + 2) := pow_le_pow_right₀ hX1 (by omega)
    calc (prot.transcriptWork τ : ℝ)
        ≤ 100000 * X ^ 4 + (256 * X ^ 2) * (timeConst * X ^ polyDeg) :=
          hw_r.trans (add_le_add hbud_r (mul_le_mul hK_r hbase (Nat.cast_nonneg _) (by positivity)))
      _ = 100000 * X ^ 4 + (256 * timeConst) * X ^ (2 + polyDeg) := by rw [pow_add]; ring
      _ ≤ 100000 * X ^ (max polyDeg 4 + 2) + (256 * timeConst) * X ^ (max polyDeg 4 + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow1 (by norm_num))
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = (256 * timeConst + 100000) * X ^ (max polyDeg 4 + 2) := by ring
  · intro ρ
    dsimp only [prot]
    rw [CostedBatchProtocol.bitCertify_probEvent_out
      (E := fun est : Fin M → ℝ => ∀ i : Fin M, |est i - ρ.exp_val (pauliHerm (P i))| ≤ ε)]
    exact hacc0 ρ

/-- **Bit-Gate-Certified Proposition E.4 (`prop_pair_nocap_bit_certified`):**
    Upgrades `WUP.PauliTomography.prop_pair_nocap_compiled sk` via `bitCertify` so that ALL 7
    executable `BitComp` Pauli controllers satisfy `exec.steps ≤ budget ≤ P_costed.transcriptBitOps τ`
    along EVERY transcript `τ`, preserving `B = 2`, copies, `peakQubits ≤ 2 * n + 2 * M`,
    polynomial `transcriptWork`, and `≥ 1 - δ` Born-rule accuracy `∀ ρ`! -/
theorem prop_pair_nocap_bit_certified (sk : SolovayKitaevSpec) :
    ∃ (constC : ℝ) (polyDeg : ℕ) (timeConst : ℝ),
      0 < constC ∧ 0 < timeConst ∧
      ∀ (n M : ℕ) (_hM : 2 ≤ M) (P : Fin M → PauliString n)
        (ε δ : ℝ) (_hε0 : 0 < ε) (_hε1 : ε < 1) (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2),
        let d₀ : ℕ := (pauliCommMatrix P).rank / 2
        let W_cap : ℕ := 4 * (n + M + Nat.ceil ε⁻¹ + Nat.ceil (paperLog (1 / δ)) + 1)
        let budget : ℕ := pauliCtrlBudget n M W_cap P
        ∃ (P_costed : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) 2),
          PauliBitControllerCert n M W_cap budget P ∧
          (∀ τ : P_costed.Transcript, budget ≤ P_costed.transcriptBitOps τ) ∧
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptCopies τ : ℝ) ≤
              constC * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
          (∀ τ : P_costed.Transcript, P_costed.transcriptPeakQubits τ ≤ 2 * n + 2 * M) ∧
          (∀ τ : P_costed.Transcript,
            (P_costed.transcriptWork τ : ℝ) ≤
              timeConst * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ polyDeg) ∧
          ∀ (ρ : MState (QubitVec n)),
            1 - δ ≤ probEvent (P_costed.toProtocol.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ)) (fun τ =>
              ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨constC, polyDeg, timeConst, hC, hT, hmain⟩ :=
    WUP.PauliTomography.prop_pair_nocap_compiled sk
  refine ⟨constC, max polyDeg 4 + 2, 256 * timeConst + 100000, hC, by positivity, ?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀ W_cap budget
  obtain ⟨prot0, hcop0, hpk0, hwk0, hacc0⟩ := hmain n M hM P ε δ hε0 hε1 hδ0 hδ1
  let K_bit : ℕ := 64 * (M + 1) ^ 2
  let prot := prot0.bitCertify budget K_bit
  refine ⟨prot, mkPauliBitControllerCert n M W_cap P, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptBitOps]
    exact Nat.le_add_right _ _
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptCopies]
    exact hcop0 _
  · intro τ
    rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]
    exact hpk0 _
  · intro τ
    set X : ℝ := (n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)
    have hX1 : 1 ≤ X := by
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hM_X : (M : ℝ) ≤ X := by
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hn_X : (n : ℝ) ≤ X := by
      have := paperLog_ge_one (1 / δ)
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have : (0 : ℝ) < ε⁻¹ := inv_pos.mpr hε0
      dsimp only [X]; linarith
    have hW_X : (W_cap : ℝ) ≤ 8 * X := by
      have hc1 : (Nat.ceil ε⁻¹ : ℝ) < ε⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc2 : (Nat.ceil (paperLog (1 / δ)) : ℝ) < paperLog (1 / δ) + 1 :=
        Nat.ceil_lt_add_one (by linarith [paperLog_ge_one (1 / δ)])
      have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hε1' : 1 < ε⁻¹ := (one_lt_inv₀ hε0).mpr hε1
      have hX4 : 4 ≤ X := by
        have := paperLog_ge_one (1 / δ); dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [W_cap]; push_cast; dsimp only [X] at hX4 ⊢; linarith
    have hbud_r : (budget : ℝ) ≤ 100000 * X ^ 4 :=
      pauliCtrlBudget_le_real P hX1 hn_X hM_X hW_X
    have hK_r : ((max 1 K_bit : ℕ) : ℝ) ≤ 256 * X ^ 2 := by
      have hK1 : 1 ≤ K_bit := by dsimp only [K_bit]; nlinarith
      rw [max_eq_right hK1]
      dsimp only [K_bit]; push_cast
      have hM1 : (M : ℝ) + 1 ≤ 2 * X := by linarith
      have hsq : ((M : ℝ) + 1) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hM1 2
      nlinarith
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget K_bit prot0 τ
    have hw_r : (prot.transcriptWork τ : ℝ) ≤
        (budget : ℝ) + ((max 1 K_bit : ℕ) : ℝ) *
          (prot0.transcriptWork (CostedBatchProtocol.bitCertifyTranscriptEquiv _ _ prot0 τ) : ℝ) := by
      exact_mod_cast hw_nat
    have hbase := hwk0 (CostedBatchProtocol.bitCertifyTranscriptEquiv _ _ prot0 τ)
    have hpow1 : X ^ 4 ≤ X ^ (max polyDeg 4 + 2) := pow_le_pow_right₀ hX1 (by omega)
    have hpow2 : X ^ (2 + polyDeg) ≤ X ^ (max polyDeg 4 + 2) := pow_le_pow_right₀ hX1 (by omega)
    calc (prot.transcriptWork τ : ℝ)
        ≤ 100000 * X ^ 4 + (256 * X ^ 2) * (timeConst * X ^ polyDeg) :=
          hw_r.trans (add_le_add hbud_r (mul_le_mul hK_r hbase (Nat.cast_nonneg _) (by positivity)))
      _ = 100000 * X ^ 4 + (256 * timeConst) * X ^ (2 + polyDeg) := by rw [pow_add]; ring
      _ ≤ 100000 * X ^ (max polyDeg 4 + 2) + (256 * timeConst) * X ^ (max polyDeg 4 + 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow1 (by norm_num))
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = (256 * timeConst + 100000) * X ^ (max polyDeg 4 + 2) := by ring
  · intro ρ
    dsimp only [prot]
    rw [CostedBatchProtocol.bitCertify_probEvent_out
      (E := fun est : Fin M → ℝ => ∀ i : Fin M, |est i - ρ.exp_val (pauliHerm (P i))| ≤ ε)]
    exact hacc0 ρ

private lemma general_kbit_bound {M n S : ℕ} {ε δ : ℝ}
    (hM : 1 ≤ M) (hS : 1 ≤ S) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (_hδ0 : 0 < δ) :
    let ε' : ℝ := min ε (1 / 2)
    let J := WUP.GeneralTomography.peelingLevels ε'
    let b_cap : ℕ := 11 * Nat.ceil (paperLog ((M : ℝ) / δ)) + 1
    let K_bit : ℕ := 64 * b_cap * (J + 1)
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    1 ≤ K_bit ∧
    (J : ℝ) + 1 ≤ 12 * L_gate ∧
    (b_cap : ℝ) ≤ 24 * paperLog ((M : ℝ) / δ) ∧
    (K_bit : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) * L_gate := by
  intro ε' J b_cap K_bit L_gate
  have h1 : 1 ≤ K_bit := by dsimp only [K_bit, b_cap]; nlinarith
  have hPLMd : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hLgate1 : 1 ≤ L_gate := paperLog_ge_one _
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hε'ge : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hJ_le : (J : ℝ) + 1 ≤ 12 * L_gate := by
    have hlog := WUP.GeneralTomography.peelingLevels_le_log hε'0 hε'1
    have h1div : 1 / ε' ≤ 2 / ε := by
      rw [div_le_div_iff₀ hε'0 hε0]; linarith
    have h2div_le : 2 / ε ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hprod : 1 ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hn1) hS1
      have hdiv : 1 / ε ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε :=
        div_le_div_of_nonneg_right hprod hε0.le
      have hmx : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε ≤
          max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := le_max_right _ _
      rw [show (2 : ℝ) / ε = (1 / ε) * 2 by ring]
      exact mul_le_mul_of_nonneg_right (hdiv.trans hmx) (by norm_num)
    have hlb : Real.logb 2 (1 / ε') ≤ L_gate + 1 := by
      calc Real.logb 2 (1 / ε')
          ≤ Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) * 2) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (h1div.trans h2div_le)
        _ = Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) + Real.logb 2 2 :=
            Real.logb_mul (by positivity) (by norm_num)
        _ = Real.logb 2 (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) + 1 := by
            rw [Real.logb_self_eq_one one_lt_two]
        _ ≤ L_gate + 1 := by linarith [logb_two_le_paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))]
    dsimp only [J] at hlog ⊢
    linarith
  have hb_le : (b_cap : ℝ) ≤ 24 * paperLog ((M : ℝ) / δ) := by
    have hceil : (Nat.ceil (paperLog ((M : ℝ) / δ)) : ℝ) < paperLog ((M : ℝ) / δ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    dsimp only [b_cap]; push_cast; linarith
  refine ⟨h1, hJ_le, hb_le, ?_⟩
  dsimp only [K_bit]; push_cast
  calc 64 * (b_cap : ℝ) * ((J : ℝ) + 1)
      ≤ 64 * (24 * paperLog ((M : ℝ) / δ)) * (12 * L_gate) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hb_le (by norm_num)) hJ_le (by positivity) (by positivity)
    _ = 18432 * paperLog ((M : ℝ) / δ) * L_gate := by ring
    _ ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) * L_gate := by
        have hnn : 0 ≤ paperLog ((M : ℝ) / δ) * L_gate := by positivity
        nlinarith [show (18432 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) by norm_num]

private lemma generalTomoCtrlBudget_le_quasi {M J b_cap W_cap H_cap : ℕ} {PLMd L_gate : ℝ}
    (hM : 1 ≤ M) (hPLMd : 1 ≤ PLMd) (hLg : 1 ≤ L_gate)
    (hb : (b_cap : ℝ) ≤ 24 * PLMd) (hJ : (J : ℝ) + 1 ≤ 24 * L_gate)
    (hW : (W_cap : ℝ) ≤ 2 * L_gate) (hH : (H_cap : ℝ) ≤ 2 * L_gate) :
    (generalTomoCtrlBudget M J b_cap W_cap H_cap : ℝ) ≤
      (2 : ℝ) ^ (25 : ℕ) * PLMd ^ 2 * (M : ℝ) * L_gate ^ 3 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hPL2 : 1 ≤ PLMd ^ 2 := one_le_pow₀ hPLMd
  have hLg2 : L_gate ≤ L_gate ^ 2 := by simpa using pow_le_pow_right₀ hLg (show 1 ≤ 2 by omega)
  have hLg3 : L_gate ^ 2 ≤ L_gate ^ 3 := pow_le_pow_right₀ hLg (show 2 ≤ 3 by omega)
  have hLg13 : L_gate ≤ L_gate ^ 3 := hLg2.trans hLg3
  have h13 : 1 ≤ L_gate ^ 3 := one_le_pow₀ hLg
  have h2W1 : 2 * (W_cap : ℝ) + 1 ≤ 5 * L_gate := by linarith
  have h2W1_sq : (2 * (W_cap : ℝ) + 1) ^ 2 ≤ 25 * L_gate ^ 2 := by
    calc (2 * (W_cap : ℝ) + 1) ^ 2 ≤ (5 * L_gate) ^ 2 := pow_le_pow_left₀ (by positivity) h2W1 2
      _ = 25 * L_gate ^ 2 := by ring
  have hb_sq : (b_cap : ℝ) ^ 2 ≤ 576 * PLMd ^ 2 := by
    calc (b_cap : ℝ) ^ 2 ≤ (24 * PLMd) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2
      _ = 576 * PLMd ^ 2 := by ring
  have hJ_sq : ((J : ℝ) + 1) ^ 2 ≤ 576 * L_gate ^ 2 := by
    calc ((J : ℝ) + 1) ^ 2 ≤ (24 * L_gate) ^ 2 := pow_le_pow_left₀ (by positivity) hJ 2
      _ = 576 * L_gate ^ 2 := by ring
  have hH_sq : (H_cap : ℝ) ^ 2 ≤ 4 * L_gate ^ 2 := by
    calc (H_cap : ℝ) ^ 2 ≤ (2 * L_gate) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2
      _ = 4 * L_gate ^ 2 := by ring
  have hbase_nn : 0 ≤ PLMd ^ 2 * (M : ℝ) * L_gate ^ 3 := by positivity
  have h1 : 8 * (M : ℝ) * ((W_cap : ℝ) + 1) ≤ 24 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have hW1 : (W_cap : ℝ) + 1 ≤ 3 * L_gate := by linarith
    have ha : 8 * (M : ℝ) * ((W_cap : ℝ) + 1) ≤ 24 * ((M : ℝ) * L_gate) := by
      have := mul_le_mul_of_nonneg_left hW1 (show 0 ≤ 8 * (M : ℝ) by positivity)
      linarith
    have hb' : (M : ℝ) * L_gate ≤ PLMd ^ 2 * (M : ℝ) * L_gate ^ 3 := by
      have hA : (M : ℝ) * L_gate ≤ (M : ℝ) * L_gate ^ 3 := mul_le_mul_of_nonneg_left hLg13 (by positivity)
      have hB : 1 * ((M : ℝ) * L_gate ^ 3) ≤ PLMd ^ 2 * ((M : ℝ) * L_gate ^ 3) :=
        mul_le_mul_of_nonneg_right hPL2 (by positivity)
      linarith
    linarith
  have h2 : 64 * (M : ℝ) * (b_cap : ℝ) ^ 2 * ((J : ℝ) + 1) ^ 2 ≤
      21233664 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have ha : 64 * (M : ℝ) * (b_cap : ℝ) ^ 2 * ((J : ℝ) + 1) ^ 2 ≤
        64 * (M : ℝ) * (576 * PLMd ^ 2) * (576 * L_gate ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb_sq (by positivity)) hJ_sq (by positivity) (by positivity)
    have hb' : 64 * (M : ℝ) * (576 * PLMd ^ 2) * (576 * L_gate ^ 2) =
        21233664 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 2) := by ring
    have hc : PLMd ^ 2 * (M : ℝ) * L_gate ^ 2 ≤ PLMd ^ 2 * (M : ℝ) * L_gate ^ 3 :=
      mul_le_mul_of_nonneg_left hLg3 (by positivity)
    linarith
  have h3 : 16 * (H_cap : ℝ) ^ 2 * (W_cap : ℝ) ≤ 128 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have ha : 16 * (H_cap : ℝ) ^ 2 * (W_cap : ℝ) ≤ 16 * (4 * L_gate ^ 2) * (2 * L_gate) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH_sq (by norm_num)) hW (Nat.cast_nonneg _) (by positivity)
    have hb' : 16 * (4 * L_gate ^ 2) * (2 * L_gate) = 128 * L_gate ^ 3 := by ring
    have hc : 1 * L_gate ^ 3 ≤ (PLMd ^ 2 * (M : ℝ)) * L_gate ^ 3 :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hPL2 hM1) (by positivity)
    linarith
  have h4 : 16 * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ≤ 160 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have ha : 16 * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ≤ 16 * (2 * L_gate) * (5 * L_gate) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) h2W1 (by positivity) (by positivity)
    have hb' : 16 * (2 * L_gate) * (5 * L_gate) = 160 * L_gate ^ 2 := by ring
    have hc : 1 * L_gate ^ 2 ≤ (PLMd ^ 2 * (M : ℝ)) * L_gate ^ 3 :=
      mul_le_mul (one_le_mul_of_one_le_of_one_le hPL2 hM1) hLg3 (by positivity) (by positivity)
    linarith
  have h5 : (M : ℝ) ≤ 1 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have hA : 1 * (M : ℝ) ≤ (PLMd ^ 2 * L_gate ^ 3) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hPL2 h13) (Nat.cast_nonneg _)
    linarith
  have h6 : 32 * (M : ℝ) * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ^ 2 ≤
      1600 * (PLMd ^ 2 * (M : ℝ) * L_gate ^ 3) := by
    have ha : 32 * (M : ℝ) * (W_cap : ℝ) * (2 * (W_cap : ℝ) + 1) ^ 2 ≤
        32 * (M : ℝ) * (2 * L_gate) * (25 * L_gate ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW (by positivity)) h2W1_sq (by positivity) (by positivity)
    have hb' : 32 * (M : ℝ) * (2 * L_gate) * (25 * L_gate ^ 2) = 1600 * ((M : ℝ) * L_gate ^ 3) := by ring
    have hc : 1 * ((M : ℝ) * L_gate ^ 3) ≤ PLMd ^ 2 * ((M : ℝ) * L_gate ^ 3) :=
      mul_le_mul_of_nonneg_right hPL2 (by positivity)
    linarith
  unfold generalTomoCtrlBudget; push_cast
  have hsum : (24 + 21233664 + 128 + 160 + 1 + 1600 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
  have htot := mul_le_mul_of_nonneg_right hsum hbase_nn
  linarith

/-- **Bit-Gate-Certified Theorem H.8 (`thm_probe_space_bit_certified`):**
    Upgrades `WUP.GeneralTomography.thm_probe_space_compiled_full` via `bitCertify` so that
    **ALL 7 executable `BitComp` General Tomography controllers** satisfy
    **`exec.steps ≤ budget ≤ P_s.transcriptBitOps τ` along EVERY transcript `τ`**, preserving ALL
    batch, TV, copy, peak-qubit, polynomial work, and `≤ δ` failure guarantees! -/
theorem thm_probe_space_bit_certified {n M a S k_q : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let J := WUP.GeneralTomography.peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε
    let b_cap : ℕ := 11 * Nat.ceil (paperLog ((M : ℝ) / δ)) + 1
    let W_cap : ℕ := Nat.ceil P
    let budget : ℕ := generalTomoCtrlBudget M J b_cap W_cap W_cap
    ∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      GeneralTomoBitControllerCert M J b_cap W_cap W_cap budget ∧
      (∀ τ : P_s.Transcript, budget ≤ P_s.transcriptBitOps τ) ∧
      (B_s : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.hashedCHash * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (41 : ℕ) * paperLog WUP.GeneralTomography.hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)))) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (92 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 3 *
            P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ) := by
  intro J q P b_cap W_cap budget
  obtain ⟨B_s, P_s_one, idealLaw_s, P_s0, hBs, htv, hCs, hQs, hWs, hfail⟩ :=
    WUP.GeneralTomography.thm_probe_space_compiled_full hn hM haS hS hε0 hε1 hMeps2 hδ0 hδ1
      hkq hkq_le O hO U_O hU_O hU_zb sk
  let K_bit : ℕ := 64 * b_cap * (WUP.GeneralTomography.peelingLevels (min ε (1 / 2)) + 1)
  have hKb := general_kbit_bound (n := n) hM hS hε0 hε1 hδ0
  let P_s := P_s0.bitCertify budget K_bit
  refine ⟨B_s, P_s_one, idealLaw_s, P_s, mkGeneralTomoBitControllerCert M J b_cap W_cap W_cap,
    fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptBitOps]; exact Nat.le_add_right _ _,
    hBs, htv, ?_, ?_, ?_, ?_⟩
  · intro τ; rw [CostedBatchProtocol.bitCertify_transcriptCopies]; exact hCs _
  · intro τ; rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]; exact hQs _
  · intro τ
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget K_bit P_s0 τ
    rw [max_eq_right hKb.1] at hw_nat
    have hw_r : (P_s.transcriptWork τ : ℝ) ≤
        (budget : ℝ) + (K_bit : ℝ) *
          (P_s0.transcriptWork (CostedBatchProtocol.bitCertifyTranscriptEquiv budget K_bit P_s0 τ) : ℝ) := by
      exact_mod_cast hw_nat
    have hP2 : 2 ≤ P := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (M : ℝ) / ε ≤ P := by
        dsimp only [P]
        have hmul : (M : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
          have : 1 ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
          nlinarith [Nat.cast_nonneg (α := ℝ) M]
        exact div_le_div_of_nonneg_right hmul hε0.le
      linarith
    have hM_P : (M : ℝ) ≤ P := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (M : ℝ) ≤ (M : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
      have h2 : (M : ℝ) / ε ≤ P := by
        dsimp only [P]
        have : 1 ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
        exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) M]) hε0.le
      exact h1.trans h2
    have hLg_le : paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ≤ 2 * P := by
      have heq : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε = P := by
        dsimp only [P]; push_cast; ring
      rw [heq, max_eq_right hP2]
      unfold paperLog
      refine max_le (by linarith) ?_
      have hlog : Real.logb 2 P ≤ 2 * P := by
        have hln := Real.log_le_sub_one_of_pos (show 0 < P by linarith)
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
        nlinarith
      linarith
    have hPLMd : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
    have hW_le : (W_cap : ℝ) ≤ 2 * P := by
      have hc : (Nat.ceil P : ℝ) < P + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [W_cap]; linarith
    have hJ_le : (J : ℝ) + 1 ≤ 12 * P := by
      have h1 : (J : ℝ) ≤ 4 * paperLog ((M : ℝ) / ε) :=
        WUP.GeneralTomography.peelingLevels_le_four_paperLog hM hε0 hε1 hMeps2
      have h2 : paperLog ((M : ℝ) / ε) ≤ 2 * P := by
        have hMe_P : (M : ℝ) / ε ≤ P := by
          dsimp only [P]
          have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have : 1 ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
          exact div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) M]) hε0.le
        unfold paperLog; refine max_le (by linarith) ?_
        have hl1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hMe_P
        have hl2 : Real.logb 2 P ≤ 2 * P := by
          have hln := Real.log_le_sub_one_of_pos (show 0 < P by linarith)
          have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
          rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
        linarith
      linarith
    have hbud_r : (budget : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ 4 := by
      have h1 := generalTomoCtrlBudget_le_quasi hM hPLMd (by linarith : 1 ≤ P) hKb.2.2.1 (by linarith : (J : ℝ) + 1 ≤ 24 * P) hW_le hW_le
      calc (budget : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * (M : ℝ) * P ^ 3 := h1
        _ ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P * P ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_P (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P ^ 4 := by ring
    have hK_P : (K_bit : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * paperLog ((M : ℝ) / δ) * P := by
      calc (K_bit : ℝ)
          ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) *
              paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) := hKb.2.2.2
        _ ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) * (2 * P) :=
            mul_le_mul_of_nonneg_left hLg_le (by positivity)
        _ = (2 : ℝ) ^ (16 : ℕ) * paperLog ((M : ℝ) / δ) * P := by norm_num; ring
    have hbase := hWs (CostedBatchProtocol.bitCertifyTranscriptEquiv budget K_bit P_s0 τ)
    have hmain_term : (K_bit : ℝ) *
        (P_s0.transcriptWork (CostedBatchProtocol.bitCertifyTranscriptEquiv budget K_bit P_s0 τ) : ℝ) ≤
        WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (91 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 3 *
          P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39) := by
      calc (K_bit : ℝ) * (P_s0.transcriptWork _ : ℝ)
          ≤ ((2 : ℝ) ^ (16 : ℕ) * paperLog ((M : ℝ) / δ) * P) *
              (WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
                max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (75 : ℕ) *
                (paperLog ((M : ℝ) / δ)) ^ 2 *
                P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 38)) :=
            mul_le_mul hK_P hbase (Nat.cast_nonneg _) (by positivity)
        _ = WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
              max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (91 : ℕ) *
              (paperLog ((M : ℝ) / δ)) ^ 3 *
              P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39) := by
            rw [show 70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39 =
              (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 38) + 1 by omega,
              pow_succ, show (2 : ℝ) ^ (91 : ℕ) = (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (75 : ℕ) by norm_num]
            ring
    have hbud_dom : (budget : ℝ) ≤
        WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
          max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (91 : ℕ) *
          (paperLog ((M : ℝ) / δ)) ^ 3 *
          P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39) := by
      have hSW := WUP.GeneralTomography.spaceStageWorkConst_ge_one
      have hCH := WUP.GeneralTomography.hashedCHash_ge1
      have hSK : (1 : ℝ) ≤ max 1 sk.constC := le_max_left 1 _
      have h16 : (1 : ℝ) ≤ (16800 : ℝ) ^ sk.polyDeg := one_le_pow₀ (by norm_num)
      have hP4 : P ^ 4 ≤ P ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hPL23 : (paperLog ((M : ℝ) / δ)) ^ 2 ≤ (paperLog ((M : ℝ) / δ)) ^ 3 :=
        pow_le_pow_right₀ hPLMd (by omega)
      have hpref : (2 : ℝ) ^ (25 : ℕ) ≤
          WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (91 : ℕ) := by
        have hprod1 : (1 : ℝ) ≤ WUP.GeneralTomography.spaceStageWorkConst *
            WUP.GeneralTomography.hashedCHash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hSW hCH) hSK) h16
        have h25 : (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (91 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hmul := mul_le_mul_of_nonneg_right hprod1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (91 : ℕ) by positivity)
        linarith
      exact hbud_r.trans (mul_le_mul (mul_le_mul hpref hPL23 (by positivity) (by positivity)) hP4
        (by positivity) (by positivity))
    have h92 : (2 : ℝ) ^ (92 : ℕ) = 2 * (2 : ℝ) ^ (91 : ℕ) := by norm_num
    linarith [hw_r, hmain_term, hbud_dom, h92]
  · intro ρ
    have h := CostedBatchProtocol.bitCertify_probEvent_out budget K_bit P_s0
      (AdaptiveBatchProtocol.iidSupply ρ) (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (O i)|)
    exact h.le.trans (hfail ρ)

private lemma general_branch_work_add {W C_pref PL Q_term Lg : ℝ} {K_bit bud work0 e0 e1 d0 : ℕ}
    (he : 25 ≤ e1) (hC : 1 ≤ C_pref) (hPL : 0 ≤ PL) (hQ : 0 ≤ Q_term) (hLg : 0 ≤ Lg)
    (hw : W ≤ (bud : ℝ) + (K_bit : ℝ) * (work0 : ℝ))
    (hK : (K_bit : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) * PL * Lg)
    (hbase : (work0 : ℝ) ≤ C_pref * (2 : ℝ) ^ e0 * PL ^ 2 * Q_term * Lg ^ d0)
    (hbud : (bud : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * PL ^ 3 * Q_term * Lg ^ (d0 + 1))
    (he1 : (2 : ℝ) ^ e1 = (2 : ℝ) ^ (15 : ℕ) * (2 : ℝ) ^ e0) :
    W ≤ C_pref * (2 : ℝ) ^ (e1 + 1) * PL ^ 3 * Q_term * Lg ^ (d0 + 1) := by
  have hmain : (K_bit : ℝ) * (work0 : ℝ) ≤ C_pref * (2 : ℝ) ^ e1 * PL ^ 3 * Q_term * Lg ^ (d0 + 1) := by
    calc (K_bit : ℝ) * (work0 : ℝ)
        ≤ ((2 : ℝ) ^ (15 : ℕ) * PL * Lg) * (C_pref * (2 : ℝ) ^ e0 * PL ^ 2 * Q_term * Lg ^ d0) :=
          mul_le_mul hK hbase (Nat.cast_nonneg _) (by positivity)
      _ = C_pref * ((2 : ℝ) ^ (15 : ℕ) * (2 : ℝ) ^ e0) * (PL * PL ^ 2) * Q_term * (Lg * Lg ^ d0) := by ring
      _ = C_pref * (2 : ℝ) ^ e1 * PL ^ 3 * Q_term * Lg ^ (d0 + 1) := by
          rw [← he1, pow_succ' Lg d0]; ring
  have h25 : (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ e1 := pow_le_pow_right₀ (by norm_num) he
  have hpref : (2 : ℝ) ^ (25 : ℕ) ≤ C_pref * (2 : ℝ) ^ e1 := by
    have hmul := mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ (2 : ℝ) ^ e1 by positivity)
    linarith
  have hbud_dom : (bud : ℝ) ≤ C_pref * (2 : ℝ) ^ e1 * PL ^ 3 * Q_term * Lg ^ (d0 + 1) :=
    hbud.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (by positivity)) hQ) (by positivity))
  have hpow : (2 : ℝ) ^ (e1 + 1) = 2 * (2 : ℝ) ^ e1 := by rw [pow_succ]; ring
  have hstep : W ≤ 2 * (C_pref * (2 : ℝ) ^ e1 * PL ^ 3 * Q_term * Lg ^ (d0 + 1)) := by linarith
  calc W ≤ 2 * (C_pref * (2 : ℝ) ^ e1 * PL ^ 3 * Q_term * Lg ^ (d0 + 1)) := hstep
    _ = C_pref * (2 * (2 : ℝ) ^ e1) * PL ^ 3 * Q_term * Lg ^ (d0 + 1) := by ring
    _ = C_pref * (2 : ℝ) ^ (e1 + 1) * PL ^ 3 * Q_term * Lg ^ (d0 + 1) := by rw [← hpow]

private lemma general_branch_work_add_poly {W C_pref PL P' : ℝ} {K_bit bud work0 d0 : ℕ}
    (hd4 : 4 ≤ d0 + 1) (hC : 1 ≤ C_pref) (hPL1 : 1 ≤ PL) (hP1 : 1 ≤ P')
    (hw : W ≤ (bud : ℝ) + (K_bit : ℝ) * (work0 : ℝ))
    (hK : (K_bit : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * PL * P')
    (hbase : (work0 : ℝ) ≤ C_pref * (2 : ℝ) ^ (75 : ℕ) * PL ^ 2 * P' ^ d0)
    (hbud : (bud : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * PL ^ 2 * P' ^ 4) :
    W ≤ C_pref * (2 : ℝ) ^ (92 : ℕ) * PL ^ 3 * P' ^ (d0 + 1) := by
  have hmain : (K_bit : ℝ) * (work0 : ℝ) ≤ C_pref * (2 : ℝ) ^ (91 : ℕ) * PL ^ 3 * P' ^ (d0 + 1) := by
    calc (K_bit : ℝ) * (work0 : ℝ)
        ≤ ((2 : ℝ) ^ (16 : ℕ) * PL * P') * (C_pref * (2 : ℝ) ^ (75 : ℕ) * PL ^ 2 * P' ^ d0) :=
          mul_le_mul hK hbase (Nat.cast_nonneg _) (by positivity)
      _ = C_pref * ((2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (75 : ℕ)) * (PL * PL ^ 2) * (P' * P' ^ d0) := by ring
      _ = C_pref * (2 : ℝ) ^ (91 : ℕ) * PL ^ 3 * P' ^ (d0 + 1) := by
          rw [show (2 : ℝ) ^ (16 : ℕ) * (2 : ℝ) ^ (75 : ℕ) = (2 : ℝ) ^ (91 : ℕ) by norm_num,
            pow_succ' P' d0]; ring
  have hPL23 : PL ^ 2 ≤ PL ^ 3 := pow_le_pow_right₀ hPL1 (by omega)
  have hP4 : P' ^ 4 ≤ P' ^ (d0 + 1) := pow_le_pow_right₀ hP1 hd4
  have hpref : (2 : ℝ) ^ (25 : ℕ) ≤ C_pref * (2 : ℝ) ^ (91 : ℕ) := by
    have h25 : (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (91 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hC (show (0 : ℝ) ≤ (2 : ℝ) ^ (91 : ℕ) by positivity)
    linarith
  have hbud_dom : (bud : ℝ) ≤ C_pref * (2 : ℝ) ^ (91 : ℕ) * PL ^ 3 * P' ^ (d0 + 1) :=
    hbud.trans (mul_le_mul (mul_le_mul hpref hPL23 (by positivity) (by positivity)) hP4
      (by positivity) (by positivity))
  have h92 : (2 : ℝ) ^ (92 : ℕ) = 2 * (2 : ℝ) ^ (91 : ℕ) := by norm_num
  have hstep : W ≤ 2 * (C_pref * (2 : ℝ) ^ (91 : ℕ) * PL ^ 3 * P' ^ (d0 + 1)) := by linarith
  calc W ≤ 2 * (C_pref * (2 : ℝ) ^ (91 : ℕ) * PL ^ 3 * P' ^ (d0 + 1)) := hstep
    _ = C_pref * (2 * (2 : ℝ) ^ (91 : ℕ)) * PL ^ 3 * P' ^ (d0 + 1) := by ring
    _ = C_pref * (2 : ℝ) ^ (92 : ℕ) * PL ^ 3 * P' ^ (d0 + 1) := by rw [← h92]

/-- **Bit-Gate-Certified Main Theorem 2 (`thm_main_general_bit_certified`):**
    Upgrades ALL THREE branches of `WUP.GeneralTomography.thm_main_general_compiled_full`
    (Retained unseeded, Fresh unfiltered, Fresh space-optimal CountSketch) via `bitCertify` so
    that **ALL 7 executable `BitComp` General Tomography controllers** satisfy
    **`exec.steps ≤ budget ≤ transcriptBitOps τ` along EVERY transcript `τ`** in EVERY branch,
    while preserving the EXACT quasi-linear work scaling of Branches 1 & 2, polynomial work of
    Branch 3, and ALL batch, TV, copy, peak-qubit, and `≤ δ` failure bounds! -/
theorem thm_main_general_bit_certified {n M a S : ℕ} {ε δ : ℝ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO : open scoped Matrix.Norms.L2Operator in ∀ i, ‖(O i).mat‖ ≤ 1)
    (U_O : Fin M → Matrix (QubitVec a × QubitVec n) (QubitVec a × QubitVec n) ℂ)
    (hU_O : ∀ i, U_O i ∈ Matrix.unitaryGroup (QubitVec a × QubitVec n) ℂ)
    (hU_zb : ∀ i, zeroBlock (U_O i) = (O i).mat)
    (sk : SolovayKitaevSpec) :
    let ε' : ℝ := min ε (1 / 2)
    let J := WUP.GeneralTomography.peelingLevels ε'
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    let b_cap : ℕ := 11 * Nat.ceil (paperLog ((M : ℝ) / δ)) + 1
    let L_cap : ℕ := Nat.ceil L_gate
    let budget_rf : ℕ := generalTomoCtrlBudget M J b_cap L_cap L_cap
    let P' : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) / ε'
    let W_cap_s : ℕ := Nat.ceil P'
    let budget_s : ℕ := generalTomoCtrlBudget M J b_cap W_cap_s W_cap_s
    -- Branch 1: Bit-certified Retained batch
    (∃ (B_r : ℕ)
      (P_r_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_r)
      (idealLaw_r : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_r : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_r),
      GeneralTomoBitControllerCert M J b_cap L_cap L_cap budget_rf ∧
      (∀ τ : P_r.Transcript, budget_rf ≤ P_r.transcriptBitOps τ) ∧
      (B_r : ℝ) ≤ (4 * 10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_r_one.protocolLaw ρ) (idealLaw_r ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.retainedStageWorkConst * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg *
            (2 : ℝ) ^ (196 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 14)) ∧
      (∀ τ : P_r.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          WUP.GeneralTomography.retainedStageQubitConst * (2 : ℝ) ^ (56 : ℕ) *
            ((S : ℝ) + (M : ℝ) * (paperLog ((M : ℝ) / ε)) ^ 2 + (n : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_r.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 2: Bit-certified Fresh unfiltered
    (∃ (B_f : ℕ)
      (P_f_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_f)
      (idealLaw_f : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_f : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_f),
      GeneralTomoBitControllerCert M J b_cap L_cap L_cap budget_rf ∧
      (∀ τ : P_f.Transcript, budget_rf ≤ P_f.transcriptBitOps τ) ∧
      (B_f : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_f_one.protocolLaw ρ) (idealLaw_f ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (44 * 4 * 2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.C_fresh *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.freshStageWorkConst *
            WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
            (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (199 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 14)) ∧
      (∀ τ : P_f.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (37 : ℕ) *
            ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_f.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) ∧
    -- Branch 3: Bit-certified Fresh space-optimal CountSketch
    (∃ (B_s : ℕ)
      (P_s_one : CostedBatchProtocol (QubitVec n) (Fin J → WUP.GeneralTomography.PeelingSigns M) B_s)
      (idealLaw_s : MState (QubitVec n) → ProbDistribution (Fin J → WUP.GeneralTomography.PeelingSigns M))
      (P_s : CostedBatchProtocol (QubitVec n) (Fin M → ℝ) B_s),
      GeneralTomoBitControllerCert M J b_cap W_cap_s W_cap_s budget_s ∧
      (∀ τ : P_s.Transcript, budget_s ≤ P_s.transcriptBitOps τ) ∧
      (B_s : ℝ) ≤ (4 * 18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2 ∧
      (∀ ρ : MState (QubitVec n),
        tvDist (P_s_one.protocolLaw ρ) (idealLaw_s ρ) ≤ 1 / (20 * (M : ℝ) ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptCopies τ : ℝ) ≤
          (4 * 4 * 11 * 2 * 27 * 8193 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) *
            WUP.GeneralTomography.hashedCHash *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) / ε ^ 2) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptPeakQubits τ : ℝ) ≤
          (2 : ℝ) ^ (43 : ℕ) * paperLog WUP.GeneralTomography.hashedCStar *
            ((S : ℝ) + (n : ℝ) * (paperLog (M : ℝ)) ^ 2 / ε ^ 2)) ∧
      (∀ τ : P_s.Transcript,
        (CostedBatchProtocol.transcriptWork τ : ℝ) ≤
          WUP.GeneralTomography.spaceStageWorkConst * WUP.GeneralTomography.hashedCHash *
            max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg * (2 : ℝ) ^ (92 : ℕ) *
            (paperLog ((M : ℝ) / δ)) ^ 3 *
            P' ^ (70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 39)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (P_s.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |CostedBatchProtocol.transcriptOut τ i - ρ.exp_val (O i)|) ≤ δ)) := by
  intro ε' J L_gate b_cap L_cap budget_rf P' W_cap_s budget_s
  obtain ⟨⟨B_r, P_r_one, idealLaw_r, P_r0, hBr, _, htv_r, hCr, hWr, hQr, hfail_r⟩,
          ⟨B_f, P_f_one, idealLaw_f, P_f0, hBf, _, htv_f, hCf, hWf, hQf, hfail_f⟩,
          ⟨B_s, P_s_one, idealLaw_s, P_s0, hBs, htv_s, hCs, hQs, hWs, hfail_s⟩⟩ :=
    WUP.GeneralTomography.thm_main_general_compiled_full hn hM haS hS hε0 hε1 hδ0 hδ1
      O hO U_O hU_O hU_zb sk
  let K_bit : ℕ := 64 * b_cap * (J + 1)
  have hKb := general_kbit_bound (n := n) hM hS hε0 hε1 hδ0
  have hPLMd : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hLg1 : 1 ≤ L_gate := paperLog_ge_one _
  have hLcap_le : (L_cap : ℝ) ≤ 2 * L_gate := by
    have hc : (Nat.ceil L_gate : ℝ) < L_gate + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [L_cap]; linarith
  have hM_le_quasi : (M : ℝ) ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have h1 : (M : ℝ) ≤ (M : ℝ) ^ 2 * (S : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hMε : (M : ℝ) * ε ≤ (M : ℝ) := by nlinarith
      have hMS : (M : ℝ) ≤ (M : ℝ) ^ 2 * (S : ℝ) := by nlinarith
      linarith
    have h2 : 0 ≤ (M : ℝ) * (n : ℝ) / ε ^ 2 := by positivity
    linarith
  have hbud_rf : (budget_rf : ℝ) ≤
      (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
        ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 14) := by
    have h1 := generalTomoCtrlBudget_le_quasi hM hPLMd hLg1 hKb.2.2.1 (by linarith [hKb.2.1] : (J : ℝ) + 1 ≤ 24 * L_gate) hLcap_le hLcap_le
    have hPL23 : (paperLog ((M : ℝ) / δ)) ^ 2 ≤ (paperLog ((M : ℝ) / δ)) ^ 3 :=
      pow_le_pow_right₀ hPLMd (by omega)
    have hLg3p : L_gate ^ 3 ≤ L_gate ^ (sk.polyDeg + 14) := pow_le_pow_right₀ hLg1 (by omega)
    calc (budget_rf : ℝ)
        ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * (M : ℝ) * L_gate ^ 3 := h1
      _ ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 3 *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) * L_gate ^ (sk.polyDeg + 14) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPL23 (by norm_num)) hM_le_quasi
            (Nat.cast_nonneg _) (by positivity)) hLg3p (by positivity) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1
    let P_r := P_r0.bitCertify budget_rf K_bit
    refine ⟨B_r, P_r_one, idealLaw_r, P_r, mkGeneralTomoBitControllerCert M J b_cap L_cap L_cap,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptBitOps]; exact Nat.le_add_right _ _,
      hBr, htv_r,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptCopies]; exact hCr _, ?_,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]; exact hQr _,
      fun ρ => (CostedBatchProtocol.bitCertify_probEvent_out budget_rf K_bit P_r0
        (AdaptiveBatchProtocol.iidSupply ρ)
        (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (O i)|)).le.trans (hfail_r ρ)⟩
    intro τ
    let eτ := CostedBatchProtocol.bitCertifyTranscriptEquiv budget_rf K_bit P_r0 τ
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget_rf K_bit P_r0 τ
    rw [max_eq_right hKb.1] at hw_nat
    have hw_r : (P_r.transcriptWork τ : ℝ) ≤
        (budget_rf : ℝ) + (K_bit : ℝ) * (P_r0.transcriptWork eτ : ℝ) := by
      exact_mod_cast hw_nat
    have hC1 : (1 : ℝ) ≤ WUP.GeneralTomography.retainedStageWorkConst * max 1 sk.constC *
        (16800 : ℝ) ^ sk.polyDeg :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le WUP.GeneralTomography.retainedStageWorkConst_ge_one (le_max_left 1 _))
        (one_le_pow₀ (by norm_num))
    exact general_branch_work_add (e0 := 180) (e1 := 195) (d0 := sk.polyDeg + 13)
      (by omega) hC1 (by linarith) (by positivity) (by linarith) hw_r hKb.2.2.2 (hWr eτ) hbud_rf
      (by norm_num)
  · -- Branch 2
    let P_f := P_f0.bitCertify budget_rf K_bit
    refine ⟨B_f, P_f_one, idealLaw_f, P_f, mkGeneralTomoBitControllerCert M J b_cap L_cap L_cap,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptBitOps]; exact Nat.le_add_right _ _,
      hBf, htv_f,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptCopies]; exact hCf _, ?_,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]; exact hQf _,
      fun ρ => (CostedBatchProtocol.bitCertify_probEvent_out budget_rf K_bit P_f0
        (AdaptiveBatchProtocol.iidSupply ρ)
        (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (O i)|)).le.trans (hfail_f ρ)⟩
    intro τ
    let eτ := CostedBatchProtocol.bitCertifyTranscriptEquiv budget_rf K_bit P_f0 τ
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget_rf K_bit P_f0 τ
    rw [max_eq_right hKb.1] at hw_nat
    have hw_r : (P_f.transcriptWork τ : ℝ) ≤
        (budget_rf : ℝ) + (K_bit : ℝ) * (P_f0.transcriptWork eτ : ℝ) := by
      exact_mod_cast hw_nat
    have hC1 : (1 : ℝ) ≤ WUP.GeneralTomography.freshStageWorkConst *
        WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.C_fresh * max 1 sk.constC *
        (16800 : ℝ) ^ sk.polyDeg :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le WUP.GeneralTomography.freshStageWorkConst_ge_one
            WUP.GeneralTomography.freshL2EngineSpec_of_feedbackInfo.hC_fresh)
          (le_max_left 1 _))
        (one_le_pow₀ (by norm_num))
    exact general_branch_work_add (e0 := 183) (e1 := 198) (d0 := sk.polyDeg + 13)
      (by omega) hC1 (by linarith) (by positivity) (by linarith) hw_r hKb.2.2.2 (hWf eτ) hbud_rf
      (by norm_num)
  · -- Branch 3
    let P_s := P_s0.bitCertify budget_s K_bit
    refine ⟨B_s, P_s_one, idealLaw_s, P_s, mkGeneralTomoBitControllerCert M J b_cap W_cap_s W_cap_s,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptBitOps]; exact Nat.le_add_right _ _,
      hBs, htv_s,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptCopies]; exact hCs _,
      fun τ => by rw [CostedBatchProtocol.bitCertify_transcriptPeakQubits]; exact hQs _, ?_,
      fun ρ => (CostedBatchProtocol.bitCertify_probEvent_out budget_s K_bit P_s0
        (AdaptiveBatchProtocol.iidSupply ρ)
        (fun est => ∃ i : Fin M, ε < |est i - ρ.exp_val (O i)|)).le.trans (hfail_s ρ)⟩
    intro τ
    have hw_nat := CostedBatchProtocol.bitCertify_transcriptWork_le budget_s K_bit P_s0 τ
    rw [max_eq_right hKb.1] at hw_nat
    have hw_r : (P_s.transcriptWork τ : ℝ) ≤
        (budget_s : ℝ) + (K_bit : ℝ) *
          (P_s0.transcriptWork (CostedBatchProtocol.bitCertifyTranscriptEquiv budget_s K_bit P_s0 τ) : ℝ) := by
      exact_mod_cast hw_nat
    have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
    have hε'le : ε' ≤ ε := min_le_left _ _
    have hε'half : ε' ≤ 1 / 2 := min_le_right _ _
    have hP'2 : 2 ≤ P' := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hprod : 1 ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hM1) hS1
      dsimp only [P']
      rw [le_div_iff₀ hε'0]; linarith
    have hM_P' : (M : ℝ) ≤ P' := by
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (M : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (S : ℝ) := by
        have : 1 ≤ ((n : ℝ) + 1) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      dsimp only [P']; rw [le_div_iff₀ hε'0]; nlinarith
    have hLg_le : L_gate ≤ 2 * P' := by
      have harg_le : max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) ≤ P' := by
        refine max_le hP'2 ?_
        have hrew : (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε =
            (((n : ℝ) + 1) * (M : ℝ) * (S : ℝ)) / ε := by push_cast; ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) hε'0 hε'le
      dsimp only [L_gate]; unfold paperLog
      refine max_le (by linarith) ?_
      have hlog1 := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
      have hlog2 : Real.logb 2 P' ≤ 2 * P' := by
        have hln := Real.log_le_sub_one_of_pos (show 0 < P' by linarith)
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
      linarith
    have hW_le : (W_cap_s : ℝ) ≤ 2 * P' := by
      have hc : (Nat.ceil P' : ℝ) < P' + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [W_cap_s]; linarith
    have hJ_leP' : (J : ℝ) + 1 ≤ 24 * P' := by linarith [hKb.2.1, hLg_le]
    have hbud_s : (budget_s : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P' ^ 4 := by
      have h1 := generalTomoCtrlBudget_le_quasi hM hPLMd (by linarith : 1 ≤ P') hKb.2.2.1 hJ_leP' hW_le hW_le
      calc (budget_s : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * (M : ℝ) * P' ^ 3 := h1
        _ ≤ (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P' * P' ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_P' (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (25 : ℕ) * (paperLog ((M : ℝ) / δ)) ^ 2 * P' ^ 4 := by ring
    have hK_P : (K_bit : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ) * paperLog ((M : ℝ) / δ) * P' := by
      calc (K_bit : ℝ)
          ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) * L_gate := hKb.2.2.2
        _ ≤ (2 : ℝ) ^ (15 : ℕ) * paperLog ((M : ℝ) / δ) * (2 * P') :=
            mul_le_mul_of_nonneg_left hLg_le (by positivity)
        _ = (2 : ℝ) ^ (16 : ℕ) * paperLog ((M : ℝ) / δ) * P' := by norm_num; ring
    let eτ := CostedBatchProtocol.bitCertifyTranscriptEquiv budget_s K_bit P_s0 τ
    have hC1 : (1 : ℝ) ≤ WUP.GeneralTomography.spaceStageWorkConst *
        WUP.GeneralTomography.hashedCHash * max 1 sk.constC * (16800 : ℝ) ^ sk.polyDeg :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le WUP.GeneralTomography.spaceStageWorkConst_ge_one
            WUP.GeneralTomography.hashedCHash_ge1)
          (le_max_left 1 _))
        (one_le_pow₀ (by norm_num))
    exact general_branch_work_add_poly (d0 := 70 * WUP.GeneralTomography.spaceStageWorkDeg + sk.polyDeg + 38)
      (by omega) hC1 hPLMd (by linarith) hw_r hK_P (hWs eτ) hbud_s

private lemma adaptGrad_s1_post_prep_bounds {M B_tied W_cap : ℕ} {ι : Type} [Fintype ι] {S_base : ℝ}
    (hS1 : 1 ≤ S_base) (hM_S : (M : ℝ) ≤ S_base) (hBt_S : (B_tied : ℝ) ≤ S_base)
    (hW_S : (W_cap : ℝ) ≤ 8 * S_base) (hpl_S : paperLog (Fintype.card ι : ℝ) ≤ S_base) :
    (adaptGradStage1Budget W_cap : ℝ) ≤ 8192 * S_base ^ 4 ∧
    (adaptGradPostBudget M B_tied W_cap : ℝ) ≤ 25000 * S_base ^ 4 ∧
    (adaptGradPrepBudget W_cap ι : ℝ) ≤ 768 * S_base ^ 2 ∧
    ((max 1 (64 * (M + 1) ^ 2) : ℕ) : ℝ) ≤ 256 * S_base ^ 2 := by
  have hS0 : 0 ≤ S_base := by linarith
  have hS34 : S_base ^ 3 ≤ S_base ^ 4 := pow_le_pow_right₀ hS1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hW_sq : (W_cap : ℝ) ^ 2 ≤ 64 * S_base ^ 2 := by
      calc (W_cap : ℝ) ^ 2 ≤ (8 * S_base) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hW_S 2
        _ = 64 * S_base ^ 2 := by ring
    have h1 : 16 * (W_cap : ℝ) ^ 2 * (W_cap : ℝ) ≤ 16 * (64 * S_base ^ 2) * (8 * S_base) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW_sq (by norm_num)) hW_S (Nat.cast_nonneg _) (by positivity)
    have h2 : 16 * (64 * S_base ^ 2) * (8 * S_base) = 8192 * S_base ^ 3 := by ring
    unfold adaptGradStage1Budget; push_cast; linarith
  · have hlin : 2 * (W_cap : ℝ) + (M : ℝ) + 1 ≤ 18 * S_base := by linarith
    have hsq : (2 * (W_cap : ℝ) + (M : ℝ) + 1) ^ 2 ≤ 324 * S_base ^ 2 := by
      calc _ ≤ (18 * S_base) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
        _ = 324 * S_base ^ 2 := by ring
    have h1 : 64 * (B_tied : ℝ) * (M : ℝ) * (2 * (W_cap : ℝ) + (M : ℝ) + 1) ^ 2 ≤
        64 * S_base * S_base * (324 * S_base ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hBt_S (by norm_num)) hM_S
        (Nat.cast_nonneg _) (by positivity)) hsq (by positivity) (by positivity)
    have h2 : 64 * S_base * S_base * (324 * S_base ^ 2) = 20736 * S_base ^ 4 := by ring
    have hnn4 : 0 ≤ S_base ^ 4 := pow_nonneg hS0 4
    unfold adaptGradPostBudget; push_cast; linarith
  · have hcl : (Nat.clog 2 (max 2 (Fintype.card ι)) : ℝ) ≤ 2 * S_base :=
      (clog_max_two_le_two_paperLog (Fintype.card ι)).trans (by linarith)
    have hsum : (W_cap : ℝ) + (Nat.clog 2 (max 2 (Fintype.card ι)) : ℝ) + 1 ≤ 11 * S_base := by linarith
    have hnn2 : 0 ≤ S_base ^ 2 := pow_nonneg hS0 2
    unfold adaptGradPrepBudget; push_cast
    calc 16 * (Nat.clog 2 (max 2 (Fintype.card ι)) : ℝ) *
          ((W_cap : ℝ) + (Nat.clog 2 (max 2 (Fintype.card ι)) : ℝ) + 1)
        ≤ 16 * (2 * S_base) * (11 * S_base) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcl (by norm_num)) hsum (by positivity) (by positivity)
      _ = 352 * S_base ^ 2 := by ring
      _ ≤ 768 * S_base ^ 2 := by linarith
  · have hK1 : 1 ≤ 64 * (M + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos M))
    rw [max_eq_right hK1]; push_cast
    have hM1 : (M : ℝ) + 1 ≤ 2 * S_base := by linarith
    have hsq : ((M : ℝ) + 1) ^ 2 ≤ 4 * S_base ^ 2 := by
      calc ((M : ℝ) + 1) ^ 2 ≤ (2 * S_base) ^ 2 := pow_le_pow_left₀ (by positivity) hM1 2
        _ = 4 * S_base ^ 2 := by ring
    linarith

private lemma adaptGrad_work_combine {initB prepB K_bit deg0 : ℕ} {S_base C0 initCap work0 work1 : ℝ}
    (hS1 : 1 ≤ S_base) (hC0 : 0 ≤ C0) (hinitCap : 0 ≤ initCap)
    (hwork0_nn : 0 ≤ work0)
    (hstep : work1 ≤ (initB : ℝ) + ((prepB : ℝ) + ((max 1 K_bit : ℕ) : ℝ)) * work0)
    (hinit : (initB : ℝ) ≤ initCap * S_base ^ 4)
    (hmult : (prepB : ℝ) + ((max 1 K_bit : ℕ) : ℝ) ≤ 1024 * S_base ^ 2)
    (hbase : work0 ≤ C0 * S_base ^ deg0) :
    work1 ≤ (1024 * C0 + initCap) * S_base ^ (max deg0 4 + 2) := by
  have hS0 : 0 ≤ S_base := by linarith
  have hpow1 : S_base ^ 4 ≤ S_base ^ (max deg0 4 + 2) := pow_le_pow_right₀ hS1 (by omega)
  have hpow2 : S_base ^ (2 + deg0) ≤ S_base ^ (max deg0 4 + 2) := pow_le_pow_right₀ hS1 (by omega)
  calc work1
      ≤ initCap * S_base ^ 4 + (1024 * S_base ^ 2) * (C0 * S_base ^ deg0) :=
        hstep.trans (add_le_add hinit (mul_le_mul hmult hbase hwork0_nn (by positivity)))
    _ = initCap * S_base ^ 4 + (1024 * C0) * S_base ^ (2 + deg0) := by rw [pow_add]; ring
    _ ≤ initCap * S_base ^ (max deg0 4 + 2) + (1024 * C0) * S_base ^ (max deg0 4 + 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow1 hinitCap)
          (mul_le_mul_of_nonneg_left hpow2 (by positivity))
    _ = (1024 * C0 + initCap) * S_base ^ (max deg0 4 + 2) := by ring

/-- **Bit-Gate-Certified Corollary L.1 — Pauli Branch (`cor_adapt_uccsd_bit_certified`):**
    Upgrades `WUP.ADAPTGradients.cor_adapt_uccsd_compiled_full sk` via `bitCertifyTwoStage` so
    that along EVERY transcript `τ`:
    - ALL 7 executable Pauli controllers satisfy `exec.steps ≤ pauliBudget ≤ P_comp.actualBitOps τ`,
    - Stage 1 unsigned QPE median satisfies `exec.steps ≤ stage1Budget ≤ P_comp.stage1BitOps ≤ P_comp.actualBitOps τ`,
    - Stage 2 **`O(log |ι| * (p_bits + log |ι|))` binary-search suffix CDF sampler**
      (`ctrlCumSampleBin`) satisfies **`exec.steps ≤ prepBudget ≤ P_comp.prepBitOpsPerCopyOf τ.1`**
      (polylogarithmic in `|ι|`!), and
    - Tied-gradient matrix-vector combination satisfies `exec.steps ≤ postBudget ≤ P_comp.actualBitOps τ`,
    while preserving `stage1LiveQubits`, `batchSize ≤ 2`, `stage2LiveQubits`, `totalQueries`,
    polynomial `actualWork ≤ C_work * S_base ^ D_work`, and `≥ 1 - δ` accuracy `∀ ψ`! -/
theorem cor_adapt_uccsd_bit_certified (sk : SolovayKitaevSpec)
    {n M a_H B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (P : Fin M → PauliString n)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let ptomo := WUP.ADAPTGradients.pauliTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let d₀ : ℕ := (pauliCommMatrix P).rank / 2
    let D_work : ℕ := max (max ptomo.polyDeg (sk.polyDeg + 8)) 4 + 2
    let C_work : ℝ := 1024 * (50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ (max ptomo.polyDeg (sk.polyDeg + 8))) + 200000
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let W_cap : ℕ := 4 * (Nat.ceil S_base + 1)
    let pBudget : ℕ := pauliCtrlBudget n M W_cap P
    let s1Budget : ℕ := adaptGradStage1Budget W_cap
    let prepBudget : ℕ := adaptGradPrepBudget W_cap ι
    let postBudget : ℕ := adaptGradPostBudget M B_tied W_cap
    ∃ (P_comp : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ)),
      PauliBitControllerCert n M W_cap pBudget P ∧
      AdaptGradBitControllerCert M B_tied W_cap s1Budget prepBudget postBudget ι ∧
      P_comp.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_comp.stage1BitOps ∧
      (∀ τ : P_comp.Transcript,
        pBudget ≤ P_comp.actualBitOps τ ∧
        s1Budget ≤ P_comp.actualBitOps τ ∧
        prepBudget ≤ P_comp.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_comp.actualBitOps τ ∧
        P_comp.batchSize τ ≤ 2 ∧
        P_comp.stage2LiveQubits τ ≤ 2 * (n + 1) + a_H ∧
        (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (pauliHerm (P j)))))
        1 - δ ≤ probEvent (P_comp.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_comp.totalQueries τ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
            paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
          (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_comp.output τ b - target b| ≤ ε / 2)) := by
  intro ptomo L d₀ D_work C_work S_base W_cap pBudget s1Budget prepBudget postBudget
  obtain ⟨P0, hq1, hdet, hacc⟩ := WUP.ADAPTGradients.cor_adapt_uccsd_compiled_full sk hM H hlam
    U_H hBE_H P p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1
  let initBitOps : ℕ := pBudget + s1Budget + postBudget
  let K_bit : ℕ := 64 * (M + 1) ^ 2
  let P_comp := bitCertifyTwoStage initBitOps prepBudget K_bit P0
  have hS1 : 1 ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) M,
      Nat.cast_nonneg (α := ℝ) B_tied]
  have hM_S : (M : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) B_tied]
  have hBt_S : (B_tied : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) M]
  have hn_S : (n : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    have hna : (n : ℝ) ≤ ((n + a_H : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n a_H
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hpl_S : paperLog (Fintype.card ι : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) M,
      Nat.cast_nonneg (α := ℝ) B_tied]
  have hW_S : (W_cap : ℝ) ≤ 8 * S_base := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS4 : 4 ≤ S_base := by
      have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
      have : 0 ≤ β * L := by dsimp only [L]; positivity
      dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) B_tied]
    have hc : (Nat.ceil S_base : ℝ) < S_base + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [W_cap]; push_cast; linarith
  have hBds := adaptGrad_s1_post_prep_bounds hS1 hM_S hBt_S hW_S hpl_S
  have hp_r : (pBudget : ℝ) ≤ 100000 * S_base ^ 4 :=
    pauliCtrlBudget_le_real P hS1 hn_S hM_S hW_S
  have hinit_r : (initBitOps : ℝ) ≤ 200000 * S_base ^ 4 := by
    dsimp only [initBitOps]; push_cast
    linarith [hp_r, hBds.1, hBds.2.1, pow_nonneg (by linarith : 0 ≤ S_base) 4]
  have hmult : (prepBudget : ℝ) + ((max 1 K_bit : ℕ) : ℝ) ≤ 1024 * S_base ^ 2 := by
    linarith [hBds.2.2.1, hBds.2.2.2]
  have hC0_nn : 0 ≤ 50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ (max ptomo.polyDeg (sk.polyDeg + 8)) := by
    have := ptomo.constC_pos; have := ptomo.timeConst_pos; have := sk.constC_pos; positivity
  have hwork_all : ∀ τ : P_comp.Transcript, (P_comp.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work := by
    intro τ
    have hw_r : (P_comp.actualWork τ : ℝ) ≤
        (initBitOps : ℝ) + ((prepBudget : ℝ) + ((max 1 K_bit : ℕ) : ℝ)) *
          (P0.actualWork (bitCertifyTwoStageEquiv initBitOps prepBudget K_bit P0 τ) : ℝ) := by
      exact_mod_cast bitCertifyTwoStage_actualWork_le initBitOps prepBudget K_bit P0 τ
    exact adaptGrad_work_combine hS1 hC0_nn (by norm_num) (Nat.cast_nonneg _) hw_r hinit_r hmult
      (hdet (bitCertifyTwoStageEquiv initBitOps prepBudget K_bit P0 τ)).2.2
  refine ⟨P_comp, mkPauliBitControllerCert n M W_cap P, mkAdaptGradBitControllerCert M B_tied W_cap ι, hq1,
    by dsimp only [P_comp, bitCertifyTwoStage, initBitOps]; omega, fun τ =>
    ⟨by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
     by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
     by dsimp only [P_comp, bitCertifyTwoStage]; exact Nat.le_add_right _ _,
     by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
     by rw [bitCertifyTwoStage_batchSize]; exact (hdet _).1,
     by rw [bitCertifyTwoStage_stage2LiveQubits]; exact (hdet _).2.1,
     hwork_all τ⟩, ?_⟩
  intro ψ E Δ x target
  let E0 : P0.Transcript → Prop := fun τ₀ =>
    (P0.totalQueries τ₀ : ℝ) ≤ (25500000 * (1 + ptomo.constC)) * β ^ 5 * L * x ^ 3 *
      paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) ∧
    (P0.actualWork τ₀ : ℝ) ≤ (50000000 * (1 + ptomo.constC + ptomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ (max ptomo.polyDeg (sk.polyDeg + 8))) *
      S_base ^ (max ptomo.polyDeg (sk.polyDeg + 8)) ∧
    (∀ b : Fin B_tied, |P0.output τ₀ b - target b| ≤ ε / 2)
  have h1 := hacc ψ
  have heq := bitCertifyTwoStage_probEvent_eq initBitOps prepBudget K_bit P0
    U_H hBE_H.1 p_suf V_suf hV_suf ψ E0
  refine (h1.trans_eq heq.symm).trans (probEvent_mono _ fun τ hτ => ?_)
  refine ⟨?_, hwork_all τ, ?_⟩
  · rw [bitCertifyTwoStage_totalQueries]; exact hτ.1
  · intro b; rw [bitCertifyTwoStage_output]; exact hτ.2.2 b

/-- **Bit-Gate-Certified Corollary L.1 — General Fresh & Retained Branches
    (`cor_adapt_uccsd_general_bit_certified`):**
    Upgrades BOTH branches of `WUP.ADAPTGradients.cor_adapt_uccsd_compiled_general_full sk` via
    `bitCertifyTwoStage`, explicitly proving `s1Budget ≤ stage1BitOps ≤ actualBitOps τ`,
    `prepBudget ≤ prepBitOpsPerCopyOf τ.1` (polylogarithmic `ctrlCumSampleBin`), and
    `postBudget ≤ actualBitOps τ` along EVERY transcript `τ` in BOTH branches! -/
theorem cor_adapt_uccsd_general_bit_certified (sk : SolovayKitaevSpec)
    {n M a_H a_Q S_Q B_tied : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hM : 2 ≤ M) (hSQ : a_Q ≤ S_Q)
    (H : HermitianMat (QubitVec n) ℂ) {lamH : ℝ} (hlam : 0 < lamH)
    (U_H : Matrix (QubitVec a_H × QubitVec n) (QubitVec a_H × QubitVec n) ℂ)
    (hBE_H : IsBlockEncoding U_H (((lamH⁻¹ : ℝ) : ℂ) • H.mat) 1 0)
    (Q : Fin M → HermitianMat (QubitVec n) ℂ)
    (hQ : open scoped Matrix.Norms.L2Operator in ∀ j, ‖(Q j).mat‖ ≤ 1)
    (U_Q : Fin M → Matrix (QubitVec a_Q × QubitVec n) (QubitVec a_Q × QubitVec n) ℂ)
    (hBE_Q : ∀ j, IsBlockEncoding (U_Q j) (Q j).mat 1 0)
    (p_suf : ProbDistribution ι) (V_suf : ι → Matrix (QubitVec n) (QubitVec n) ℂ)
    (hV_suf : ∀ s, V_suf s ∈ Matrix.unitaryGroup (QubitVec n) ℂ)
    {T : ℝ} (hT : 0 < T)
    (β_mat : Fin B_tied → Fin M → ℝ) {β : ℝ} (hβ : 1 ≤ β)
    (hβ_row : ∀ b : Fin B_tied, ∑ j : Fin M, |β_mat b j| ≤ β)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    let gtomo := WUP.ADAPTGradients.generalTomoCompiledFullOracle sk
    let L := lamH * T / ε
    let D_work : ℕ := max (max gtomo.polyDeg (sk.polyDeg + 10)) 4 + 2
    let C_work : ℝ := 1024 * (6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ (max gtomo.polyDeg (sk.polyDeg + 10))) + 40000
    let S_base : ℝ := ((n + a_H : ℕ) : ℝ) + (S_Q : ℝ) + (M : ℝ) + (B_tied : ℝ) + (1 + β * L) +
      paperLog (1 / δ) + paperLog (Fintype.card ι : ℝ)
    let W_cap : ℕ := 4 * (Nat.ceil S_base + 1)
    let s1Budget : ℕ := adaptGradStage1Budget W_cap
    let prepBudget : ℕ := adaptGradPrepBudget W_cap ι
    let postBudget : ℕ := adaptGradPostBudget M B_tied W_cap
    AdaptGradBitControllerCert M B_tied W_cap s1Budget prepBudget postBudget ι ∧
    (∃ P_fresh : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_fresh.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_fresh.stage1BitOps ∧
      (∀ τ : P_fresh.Transcript,
        s1Budget ≤ P_fresh.actualBitOps τ ∧
        prepBudget ≤ P_fresh.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_fresh.actualBitOps τ ∧
        (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_fresh.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_fresh.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
          (P_fresh.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
          (P_fresh.stage2LiveQubits τ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
            ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
          (P_fresh.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_fresh.output τ b - target b| ≤ ε / 2))) ∧
    (∃ P_ret : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ),
      P_ret.stage1LiveQubits ≤ n + a_H + Nat.clog 2 (Nat.ceil (16384 * β * L)) ∧
      s1Budget ≤ P_ret.stage1BitOps ∧
      (∀ τ : P_ret.Transcript,
        s1Budget ≤ P_ret.actualBitOps τ ∧
        prepBudget ≤ P_ret.prepBitOpsPerCopyOf τ.1 ∧
        postBudget ≤ P_ret.actualBitOps τ ∧
        (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work) ∧
      ∀ (ψ : Ket (QubitVec n)),
        let E := (MState.pure ψ).exp_val H
        let Δ := WUP.ADAPTGradients.vecNorm ((H.mat - (E : ℂ) • 1) *ᵥ ψ.vec)
        let x := max 1 (Δ * T / ε)
        let target : Fin B_tied → ℝ := fun b =>
          ∑ j : Fin M, β_mat b j * (T * probExpect p_suf (fun s =>
            WUP.ADAPTGradients.gradDir H (MState.pure ψ)
              (WUP.ADAPTGradients.unitaryConjHerm (V_suf s) (Q j))))
        1 - δ ≤ probEvent (P_ret.compiledRunLaw U_H hBE_H.1 p_suf V_suf hV_suf ψ) (fun τ =>
          (P_ret.totalQueries τ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
            (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
          (P_ret.batchSize τ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
          (P_ret.actualWork τ : ℝ) ≤ C_work * S_base ^ D_work ∧
          (∀ b : Fin B_tied, |P_ret.output τ b - target b| ≤ ε / 2))) := by
  intro gtomo L D_work C_work S_base W_cap s1Budget prepBudget postBudget
  obtain ⟨⟨Pf0, hqf1, hwf0, hacc_f⟩, ⟨Pr0, hqr1, hwr0, hacc_r⟩⟩ :=
    WUP.ADAPTGradients.cor_adapt_uccsd_compiled_general_full sk hM hSQ H hlam
      U_H hBE_H Q hQ U_Q hBE_Q p_suf V_suf hV_suf hT β_mat hβ hβ_row hε hδ0 hδ1
  let initBitOps : ℕ := s1Budget + postBudget
  let K_bit : ℕ := 64 * (M + 1) ^ 2
  have hS1 : 1 ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) S_Q,
      Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hM_S : (M : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) S_Q,
      Nat.cast_nonneg (α := ℝ) B_tied]
  have hBt_S : (B_tied : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
    have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) S_Q,
      Nat.cast_nonneg (α := ℝ) M]
  have hpl_S : paperLog (Fintype.card ι : ℝ) ≤ S_base := by
    have := paperLog_ge_one (1 / δ); have : 0 ≤ β * L := by dsimp only [L]; positivity
    dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) S_Q,
      Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) B_tied]
  have hW_S : (W_cap : ℝ) ≤ 8 * S_base := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hS4 : 4 ≤ S_base := by
      have := paperLog_ge_one (1 / δ); have := paperLog_ge_one (Fintype.card ι : ℝ)
      have : 0 ≤ β * L := by dsimp only [L]; positivity
      dsimp only [S_base]; linarith [Nat.cast_nonneg (α := ℝ) (n + a_H), Nat.cast_nonneg (α := ℝ) S_Q,
        Nat.cast_nonneg (α := ℝ) B_tied]
    have hc : (Nat.ceil S_base : ℝ) < S_base + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp only [W_cap]; push_cast; linarith
  have hBds := adaptGrad_s1_post_prep_bounds hS1 hM_S hBt_S hW_S hpl_S
  have hinit_r : (initBitOps : ℝ) ≤ 40000 * S_base ^ 4 := by
    dsimp only [initBitOps]; push_cast
    linarith [hBds.1, hBds.2.1, pow_nonneg (by linarith : 0 ≤ S_base) 4]
  have hmult : (prepBudget : ℝ) + ((max 1 K_bit : ℕ) : ℝ) ≤ 1024 * S_base ^ 2 := by
    linarith [hBds.2.2.1, hBds.2.2.2]
  have hC0_nn : 0 ≤ 6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
      (1 + sk.constC) * (32 : ℝ) ^ (max gtomo.polyDeg (sk.polyDeg + 10)) := by
    have := gtomo.constC_pos; have := gtomo.timeConst_pos; have := sk.constC_pos; positivity
  have hscale_work : ∀ (P0 : WUP.ADAPTGradients.CompiledTwoStageGradProtocol sk n a_H (Fin B_tied → ℝ)),
      (∀ τ₀ : P0.Transcript, (P0.actualWork τ₀ : ℝ) ≤
        (6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
          (1 + sk.constC) * (32 : ℝ) ^ (max gtomo.polyDeg (sk.polyDeg + 10))) *
          S_base ^ (max gtomo.polyDeg (sk.polyDeg + 10))) →
      ∀ τ : (bitCertifyTwoStage initBitOps prepBudget K_bit P0).Transcript,
        ((bitCertifyTwoStage initBitOps prepBudget K_bit P0).actualWork τ : ℝ) ≤
          C_work * S_base ^ D_work := by
    intro P0 hP0 τ
    have hw_r : ((bitCertifyTwoStage initBitOps prepBudget K_bit P0).actualWork τ : ℝ) ≤
        (initBitOps : ℝ) + ((prepBudget : ℝ) + ((max 1 K_bit : ℕ) : ℝ)) *
          (P0.actualWork (bitCertifyTwoStageEquiv initBitOps prepBudget K_bit P0 τ) : ℝ) := by
      exact_mod_cast bitCertifyTwoStage_actualWork_le initBitOps prepBudget K_bit P0 τ
    exact adaptGrad_work_combine hS1 hC0_nn (by norm_num) (Nat.cast_nonneg _) hw_r hinit_r hmult
      (hP0 (bitCertifyTwoStageEquiv initBitOps prepBudget K_bit P0 τ))
  refine ⟨mkAdaptGradBitControllerCert M B_tied W_cap ι, ?_, ?_⟩
  · -- Fresh branch
    let Pf := bitCertifyTwoStage initBitOps prepBudget K_bit Pf0
    have hwf := hscale_work Pf0 hwf0
    refine ⟨Pf, hqf1, by dsimp only [Pf, bitCertifyTwoStage, initBitOps]; omega, fun τ =>
      ⟨by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
       by dsimp only [Pf, bitCertifyTwoStage]; exact Nat.le_add_right _ _,
       by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
       hwf τ⟩, ?_⟩
    intro ψ E Δ x target
    let E0 : Pf0.Transcript → Prop := fun τ₀ =>
      (Pf0.totalQueries τ₀ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
        (paperLog (M : ℝ)) ^ 5 * paperLog ((M : ℝ) / δ) ∧
      (Pf0.batchSize τ₀ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2 ∧
      (Pf0.stage2LiveQubits τ₀ : ℝ) ≤ (576 * (1 + gtomo.constC)) *
        ((S_Q + a_H : ℝ) + ((n + 1 : ℕ) : ℝ) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 2) ∧
      (Pf0.actualWork τ₀ : ℝ) ≤ (6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
        (1 + sk.constC) * (32 : ℝ) ^ (max gtomo.polyDeg (sk.polyDeg + 10))) *
        S_base ^ (max gtomo.polyDeg (sk.polyDeg + 10)) ∧
      (∀ b : Fin B_tied, |Pf0.output τ₀ b - target b| ≤ ε / 2)
    have h1 := hacc_f ψ
    have heq := bitCertifyTwoStage_probEvent_eq initBitOps prepBudget K_bit Pf0
      U_H hBE_H.1 p_suf V_suf hV_suf ψ E0
    refine (h1.trans_eq heq.symm).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨?_, ?_, ?_, hwf τ, ?_⟩
    · rw [bitCertifyTwoStage_totalQueries]; exact hτ.1
    · rw [bitCertifyTwoStage_batchSize]; exact hτ.2.1
    · rw [bitCertifyTwoStage_stage2LiveQubits]; exact hτ.2.2.1
    · intro b; rw [bitCertifyTwoStage_output]; exact hτ.2.2.2.2 b
  · -- Retained branch
    let Pr := bitCertifyTwoStage initBitOps prepBudget K_bit Pr0
    have hwr := hscale_work Pr0 hwr0
    refine ⟨Pr, hqr1, by dsimp only [Pr, bitCertifyTwoStage, initBitOps]; omega, fun τ =>
      ⟨by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
       by dsimp only [Pr, bitCertifyTwoStage]; exact Nat.le_add_right _ _,
       by rw [bitCertifyTwoStage_actualBitOps]; dsimp only [initBitOps]; omega,
       hwr τ⟩, ?_⟩
    intro ψ E Δ x target
    let E0 : Pr0.Transcript → Prop := fun τ₀ =>
      (Pr0.totalQueries τ₀ : ℝ) ≤ (1500000 * (1 + gtomo.constC)) * β ^ 3 * L * x *
        (paperLog (M : ℝ)) ^ 4 * paperLog ((M : ℝ) / δ) ∧
      (Pr0.batchSize τ₀ : ℝ) ≤ (576 * gtomo.constC) * β ^ 2 * x ^ 2 * (paperLog (M : ℝ)) ^ 4 ∧
      (Pr0.actualWork τ₀ : ℝ) ≤ (6000000 * (1 + gtomo.constC + gtomo.timeConst) ^ 2 *
        (1 + sk.constC) * (32 : ℝ) ^ (max gtomo.polyDeg (sk.polyDeg + 10))) *
        S_base ^ (max gtomo.polyDeg (sk.polyDeg + 10)) ∧
      (∀ b : Fin B_tied, |Pr0.output τ₀ b - target b| ≤ ε / 2)
    have h1 := hacc_r ψ
    have heq := bitCertifyTwoStage_probEvent_eq initBitOps prepBudget K_bit Pr0
      U_H hBE_H.1 p_suf V_suf hV_suf ψ E0
    refine (h1.trans_eq heq.symm).trans (probEvent_mono _ fun τ hτ => ?_)
    refine ⟨?_, ?_, hwr τ, ?_⟩
    · rw [bitCertifyTwoStage_totalQueries]; exact hτ.1
    · rw [bitCertifyTwoStage_batchSize]; exact hτ.2.1
    · intro b; rw [bitCertifyTwoStage_output]; exact hτ.2.2.2 b

end CertifiedProtocolSuites

end WUP.Foundations
