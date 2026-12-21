/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.CompiledSpaceCore:
Genuine Finite-Precision Compiled Space-Optimal CountSketch Stage Protocol (Theorem H.8 /
`thm:probe-space` and space-optimal fresh branch of Main Theorem 2):
- Section 1: Exact block-encoded survival-time pilot (`seqZeroCheckPOVM`, `pilotOrderStatCosted`,
  exact `TV = 0` match to `pilotOrderStatProto`).
- Section 2: Deferred-measurement Stinespring sequential multi-slot CountSketch clean simulation
  (`seqIso`, `compSlotIso`, `idealSlotIso`, `mixPostPOVM`, `roundExtraCoinDist`,
  `compMultiSlotPOVM`, and uniform Born-rule TV bound `compMultiSlotPOVM_tvDist_le`).
- Section 3: Deterministic parameter, readout, block-encoding scale, bin-count, and qubit bounds.
- Section 4: Compiled CountSketch hashed feedback engine (`compiledHashedFeedbackCosted`).
- Section 5: Locked stage exports (`spaceStageWorkConst`, `spaceStageWorkDeg`,
  `compiledProbeSpaceStageCosted`, `_copies_real_le`, `_tvLe`, `_peakQubits_le`, `_work_le`).
-/

import WUP.GeneralTomography.CompiledProtoCore

set_option linter.unusedVariables false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

/-! ## Section 1: Exact Block-Encoded Survival-Time Pilot (`pilotOrderStatCosted`) -/

section CompiledPilot

/-- Kraus operator `⟨a|_A U |0⟩_A` on data space `d` for ancilla outcome `a : A`
    of a block-encoding unitary `U ∈ U(A × d)`. -/
def blockEncKraus {A d : Type} [Zero A]
    (U : Matrix (A × d) (A × d) ℂ) (a : A) : Matrix d d ℂ :=
  Matrix.of fun x y => U (a, x) (0, y)

lemma blockEncKraus_zero {A d : Type} [Zero A]
    (U : Matrix (A × d) (A × d) ℂ) :
    blockEncKraus U 0 = zeroBlock U := rfl

lemma blockEncKraus_complete {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    ∑ a : A, (blockEncKraus U a)ᴴ * blockEncKraus U a = 1 := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  ext x y
  rw [Matrix.sum_apply]
  have hxy := congrFun₂ hUU (0, x) (0, y)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at hxy
  simpa [blockEncKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply] using hxy

lemma blockEncKraus_nonzero_sum {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0), (blockEncKraus U a)ᴴ * blockEncKraus U a =
      1 - (zeroBlock U)ᴴ * zeroBlock U := by
  have hfull := blockEncKraus_complete U hU
  have hsplit : ∑ a : A, (blockEncKraus U a)ᴴ * blockEncKraus U a =
      (blockEncKraus U 0)ᴴ * blockEncKraus U 0 +
      ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0), (blockEncKraus U a)ᴴ * blockEncKraus U a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : A))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a; simp
  rw [blockEncKraus_zero] at hsplit
  rw [hsplit] at hfull
  exact eq_sub_of_add_eq' hfull

lemma blockEnc_zeroBlock_sq_le_one {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ) :
    ((1 : Matrix d d ℂ) - (zeroBlock U)ᴴ * zeroBlock U).PosSemidef := by
  rw [← blockEncKraus_nonzero_sum U hU]
  exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self _

/-- Exact sequential ancilla zero-check POVM on `d` implementing up to `X - 1` coherent calls
    to block-encoding unitary `U ∈ U(A × d)` with mid-circuit computational-basis ancilla check
    (`a = 0` continues, `a ≠ 0` halts and outputs `j`, survival to `X - 1` outputs `X - 1`). -/
def seqZeroCheckPOVM {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U : Matrix (A × d) (A × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ)
    {X : ℕ} (hX : 1 ≤ X) : POVM (Fin X) d :=
  let M_of : Fin X → HermitianMat d ℂ := fun j =>
    if j.val + 1 < X then
      ⟨∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
          (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val),
        by
          show (∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0), _ )ᴴ = _
          rw [Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun a _ => by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
    else
      ⟨((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val), by
        show (((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val))ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]⟩
  { mats := M_of
    nonneg := fun j => by
      by_cases hj : j.val + 1 < X
      · have hmat : (M_of j).mat =
            ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
              (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val) := by
          simp [M_of, hj]
        rw [HermitianMat.zero_le_iff, hmat]
        exact Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_conjTranspose_mul_self _
      · have hmat : (M_of j).mat = ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val) := by
          simp [M_of, hj]
        rw [HermitianMat.zero_le_iff, hmat]
        exact Matrix.posSemidef_conjTranspose_mul_self _
    normalized := by
      let G : ℕ → Matrix d d ℂ := fun r =>
        if r < X then ((zeroBlock U) ^ r)ᴴ * ((zeroBlock U) ^ r) else 0
      have hterm : ∀ j : Fin X, (M_of j).mat = G j.val - G (j.val + 1) := by
        intro j
        by_cases h : j.val + 1 < X
        · have hmat : (M_of j).mat =
              ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
                (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val) := by
            simp [M_of, h]
          have hG : G j.val - G (j.val + 1) =
              ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val) -
              ((zeroBlock U) ^ (j.val + 1))ᴴ * ((zeroBlock U) ^ (j.val + 1)) := by
            simp [G, j.isLt, h]
          rw [hmat, hG]
          have hpull :
              ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
                (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val) =
              ((zeroBlock U) ^ j.val)ᴴ *
                (∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0), (blockEncKraus U a)ᴴ * blockEncKraus U a) *
                ((zeroBlock U) ^ j.val) := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          rw [hpull, blockEncKraus_nonzero_sum U hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
          congr 1
          rw [pow_succ', Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        · have hmat : (M_of j).mat = ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val) := by
            simp [M_of, h]
          have hG : G j.val - G (j.val + 1) = ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val) := by
            simp [G, j.isLt, h]
          rw [hmat, hG]
      apply Subtype.ext
      change (∑ j : Fin X, M_of j).mat = (1 : HermitianMat d ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun r => G r - G (r + 1)), Finset.sum_range_sub']
      dsimp only [G]
      simp only [show 0 < X by omega, lt_irrefl, ↓reduceIte, pow_zero, Matrix.conjTranspose_one,
        Matrix.mul_one, sub_zero] }

/-- Exact matrix-for-matrix identity (`TV = 0`): `seqZeroCheckPOVM` for any exact zero-block
    encoding `U` of `1 - P` implements `pilotStepPOVM P hP0 hP1 hX` identically. -/
theorem seqZeroCheckPOVM_eq_pilotStepPOVM {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (U : Matrix (A × d) (A × d) ℂ) (hU : U ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hzb : zeroBlock U = (1 - P).mat)
    {X : ℕ} (hX : 1 ≤ X) :
    seqZeroCheckPOVM U hU hX = pilotStepPOVM P hP0 hP1 hX := by
  have hpowH : ∀ r : ℕ, ((1 - P).mat ^ r)ᴴ = (1 - P).mat ^ r := fun r => (hermPow (1 - P) r).H.eq
  have hsq : ∀ r : ℕ, ((1 - P).mat ^ r)ᴴ * (1 - P).mat ^ r = (1 - P).mat ^ (2 * r) := fun r => by
    rw [hpowH r, ← pow_add, two_mul]
  cases h : seqZeroCheckPOVM U hU hX with
  | mk mats₁ nn₁ norm₁ =>
    cases h' : pilotStepPOVM P hP0 hP1 hX with
    | mk mats₂ nn₂ norm₂ =>
      congr 1
      funext j
      have h1 : mats₁ j = (seqZeroCheckPOVM U hU hX).mats j := by rw [h]
      have h2 : mats₂ j = (pilotStepPOVM P hP0 hP1 hX).mats j := by rw [h']
      rw [h1, h2]
      apply Subtype.ext
      change ((seqZeroCheckPOVM U hU hX).mats j).mat = ((pilotStepPOVM P hP0 hP1 hX).mats j).mat
      by_cases hj : j.val + 1 < X
      · have hL : ((seqZeroCheckPOVM U hU hX).mats j).mat =
            ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
              (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val) := by
          simp [seqZeroCheckPOVM, hj]
        have hR : ((pilotStepPOVM P hP0 hP1 hX).mats j).mat =
            (1 - P).mat ^ (2 * j.val) - (1 - P).mat ^ (2 * (j.val + 1)) := by
          simp only [pilotStepPOVM, hj, ↓reduceIte, HermitianMat.mat_sub]; rfl
        rw [hL, hR]
        have hpull :
            ∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0),
              (blockEncKraus U a * (zeroBlock U) ^ j.val)ᴴ * (blockEncKraus U a * (zeroBlock U) ^ j.val) =
            ((zeroBlock U) ^ j.val)ᴴ *
              (∑ a ∈ Finset.univ.filter (fun a : A => a ≠ 0), (blockEncKraus U a)ᴴ * blockEncKraus U a) *
              ((zeroBlock U) ^ j.val) := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        rw [hpull, blockEncKraus_nonzero_sum U hU, hzb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          hsq j.val]
        congr 1
        rw [hpowH j.val, (1 - P).H.eq]
        calc (1 - P).mat ^ j.val * ((1 - P).mat * (1 - P).mat) * (1 - P).mat ^ j.val
            = (1 - P).mat ^ j.val * (1 - P).mat ^ 2 * (1 - P).mat ^ j.val := by rw [sq]
          _ = (1 - P).mat ^ (j.val + 2 + j.val) := by rw [← pow_add, ← pow_add]
          _ = (1 - P).mat ^ (2 * (j.val + 1)) := by congr 1; omega
      · have hL : ((seqZeroCheckPOVM U hU hX).mats j).mat =
            ((zeroBlock U) ^ j.val)ᴴ * ((zeroBlock U) ^ j.val) := by
          simp [seqZeroCheckPOVM, hj]
        have hR : ((pilotStepPOVM P hP0 hP1 hX).mats j).mat = (1 - P).mat ^ (2 * j.val) := by
          simp only [pilotStepPOVM, hj, ↓reduceIte]; rfl
        rw [hL, hR, hzb, hsq j.val]

/-- Helper: `P = (1/M) ∑ E_i` satisfies `0 ≤ P ≤ 1` when `0 ≤ E_i ≤ 1`. -/
lemma avgEffects_bounds {M : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M) (E : Fin M → HermitianMat d ℂ)
    (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    0 ≤ P ∧ P ≤ 1 := by
  intro P
  have hM_pos : 0 < M := by omega
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  refine ⟨?_, ?_⟩
  · dsimp only [P]; rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    have hsum : (∑ i : Fin M, E i).mat.PosSemidef := by
      rw [HermitianMat.mat_finset_sum]
      exact Matrix.posSemidef_sum Finset.univ fun i _ => HermitianMat.zero_le_iff.mp (hE0 i)
    exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg M))
  · dsimp only [P]; rw [HermitianMat.le_iff]
    have hdiff : (1 - ((M : ℝ)⁻¹ • ∑ i : Fin M, E i)).mat =
        (M : ℝ)⁻¹ • ∑ i : Fin M, (1 - E i).mat := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul, HermitianMat.mat_finset_sum]
      have h1 : (1 : Matrix d d ℂ) = (M : ℝ)⁻¹ • ∑ _i : Fin M, (1 : Matrix d d ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M,
          smul_smul, inv_mul_cancel₀ hMposR.ne', one_smul]
      conv_lhs => rw [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]; rfl
    rw [hdiff]
    exact (Matrix.posSemidef_sum Finset.univ fun i _ =>
      HermitianMat.le_iff.mp (hE1 i)).smul (inv_nonneg.mpr hMposR.le)

open scoped Matrix.Norms.L2Operator in
/-- Exact zero-block encoding `U_C` of `1 - P` built from `effectBlockEnc` false-blocks
    via `filteredEffectBlockEnc`. -/
def compiledOneSubPAnc {n M K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D] [NeZero M]
    (hM : 1 ≤ M)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M) :
    let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
      fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    { U_C : Matrix ((Fin M × EffectAnc W_anc (Fin D) 0) × (Fin K → QubitVec n))
                   ((Fin M × EffectAnc W_anc (Fin D) 0) × (Fin K → QubitVec n)) ℂ //
      U_C ∈ Matrix.unitaryGroup ((Fin M × EffectAnc W_anc (Fin D) 0) × (Fin K → QubitVec n)) ℂ ∧
      zeroBlock U_C = (1 - P).mat } :=
  let acc := stageAccTable z p_mid Δ k σ
  let hacc := stageAccTable_le_one z p_mid Δ k σ
  let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
    fun i => compiledEffect (b := 0) V hV acc i
  let hfb := filteredEffectBlockEnc (t := 0) hM E
    (effectBlockEnc V acc true) (effectBlockEnc V acc false)
    (fun i => effectBlockEnc_unitary V hV acc true i)
    (fun i => effectBlockEnc_unitary V hV acc false i)
    (fun i => effectBlockEnc_true_zeroBlock V hV acc (by simpa using hacc) i)
    (fun i => effectBlockEnc_false_zeroBlock V hV acc (by simpa using hacc) i)
  ⟨hfb.choose,
    hfb.choose_spec.choose_spec.choose_spec.1.1,
    by
      have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hfb.choose_spec.choose_spec.choose_spec.1.2)
      simpa using h0.symm⟩

/-- Single-copy compiled survival-time pilot protocol using `seqZeroCheckPOVM` on `U_C`. -/
def pilotStepCosted {n M X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (Fin X) 1 :=
  letI : NeZero M := ⟨by omega⟩
  let UC := compiledOneSubPAnc hM V hV z p_mid Δ k σ
  let gates : ℕ := X * M * (perCallGates + 16 * (Nat.clog 2 M + 1))
  let oracles : ℕ := X * M * perCallOracles
  let bitOps : ℕ := X * (Nat.clog 2 M + 1)
  let liveQubits : ℕ := n * K + auxQubits + Nat.clog 2 M + 1
  .step 1 le_rfl X hX (singleCopyPOVM (seqZeroCheckPOVM UC.1 UC.2.1 hX))
    gates oracles bitOps liveQubits (fun j => .halt j 0 liveQubits)

/-- Full compiled order-statistic survival-time pilot protocol (`4096 (1 + k_q)` copies),
    matching `pilotOrderStatProto` with exact `TV = 0`. -/
def pilotOrderStatCosted {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ) :
    CostedBatchProtocol (Fin K → QubitVec n) (Fin X) 1 :=
  let H : ℕ := 4096 * (1 + k_q)
  let k_ord : ℕ := 1 + H / 1024
  let postBitOps : ℕ := H * X * (Nat.clog 2 X + 1)
  CostedBatchProtocol.costedMap (kthOrderStat hX k_ord) postBitOps 0
    (CostedBatchProtocol.costedRepeat H
      (pilotStepCosted hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits))

lemma pilotStepCosted_protocolLaw {n M X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
      fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p_mid Δ k σ) i).1
    let hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p_mid Δ k σ) i).2
    let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let hP := avgEffects_bounds hM E hE0 hE1
    (pilotStepCosted hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits).protocolLaw ω =
      (pilotStepPOVM P hP.1 hP.2 hX).measure ω := by
  intro E hE0 hE1 P hP
  let _ : NeZero M := ⟨by omega⟩
  let UC := compiledOneSubPAnc hM V hV z p_mid Δ k σ
  have hpovm : seqZeroCheckPOVM UC.1 UC.2.1 hX = pilotStepPOVM P hP.1 hP.2 hX :=
    seqZeroCheckPOVM_eq_pilotStepPOVM P hP.1 hP.2 UC.1 UC.2.1 UC.2.2 hX
  ext j
  have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
      (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := fun μ a => by
    unfold probExpect; rw [Finset.sum_eq_single a]; · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hpt, hpt]
  change probExpect (AdaptiveBatchProtocol.outputLaw
      (protoSingleStep 1 le_rfl X hX (singleCopyPOVM (seqZeroCheckPOVM UC.1 UC.2.1 hX)) id)
      (AdaptiveBatchProtocol.iidSupply ω)) _ = _
  unfold AdaptiveBatchProtocol.outputLaw
  rw [probExpect_map, probExpect_transcriptLaw_protoSingleStep (h := fun x => if x = j then (1 : ℝ) else 0)]
  change probExpect ((singleCopyPOVM (seqZeroCheckPOVM UC.1 UC.2.1 hX)).measure (ω ⊗ᴹ^ 1)) _ = _
  rw [singleCopyPOVM_measure, hpovm]
  rfl

/-- Exact Born-rule equality (`TV = 0`) between `pilotOrderStatCosted` and `pilotOrderStatProto`. -/
theorem pilotOrderStatCosted_protocolLaw {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ)
    (ω : MState (Fin K → QubitVec n)) :
    let E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ :=
      fun i => compiledEffect (b := 0) V hV (stageAccTable z p_mid Δ k σ) i
    let hE0 : ∀ i, 0 ≤ E i := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p_mid Δ k σ) i).1
    let hE1 : ∀ i, E i ≤ 1 := fun i => (compiledEffect_bounds V hV _ (stageAccTable_le_one z p_mid Δ k σ) i).2
    let P : HermitianMat (Fin K → QubitVec n) ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let hP := avgEffects_bounds hM E hE0 hE1
    (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits).protocolLaw ω =
      (pilotOrderStatProto P hP.1 hP.2 hX k_q).protocolLaw ω := by
  intro E hE0 hE1 P hP
  let H : ℕ := 4096 * (1 + k_q)
  let k_ord : ℕ := 1 + H / 1024
  have hcomp :
      (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits).protocolLaw ω =
        probMap (kthOrderStat hX k_ord)
          (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP.1 hP.2 hX).measure ω)) := by
    change AdaptiveBatchProtocol.outputLaw
        (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits).toProtocol
        (AdaptiveBatchProtocol.iidSupply ω) = _
    unfold pilotOrderStatCosted
    rw [CostedBatchProtocol.toProtocol_costedMap, CostedBatchProtocol.toProtocol_costedRepeat,
      batchMap_eq_protoMapOut, outputLaw_protoMapOut]
    congr 1
    unfold batchRepeat
    rw [batchSeq_outputLaw]
    congr 1; funext _
    exact pilotStepCosted_protocolLaw hM hX V hV z p_mid Δ k σ perCallGates perCallOracles auxQubits ω
  have hid :
      (pilotOrderStatProto P hP.1 hP.2 hX k_q).protocolLaw ω =
        probMap (kthOrderStat hX k_ord)
          (probProdPi (fun _ : Fin H => (pilotStepPOVM P hP.1 hP.2 hX).measure ω)) := by
    unfold pilotOrderStatProto AdaptiveBatchProtocol.protocolLaw
    rw [outputLaw_protoMapOut, outputLaw_protoRepeatIndep]
    congr 1; congr 1; funext _
    ext j
    have hpt : ∀ {β : Type} [Fintype β] [DecidableEq β] (μ : ProbDistribution β) (a : β),
        (μ a : ℝ) = probExpect μ (fun x => if x = a then (1 : ℝ) else 0) := fun μ a => by
      unfold probExpect; rw [Finset.sum_eq_single a]; · simp
      · intro x _ hx; simp [hx]
      · simp
    rw [hpt, hpt]
    unfold AdaptiveBatchProtocol.outputLaw
    rw [probExpect_map, probExpect_transcriptLaw_protoSingleStep (h := fun x => if x = j then (1 : ℝ) else 0)]
    change probExpect ((singleCopyPOVM (pilotStepPOVM P hP.1 hP.2 hX)).measure (ω ⊗ᴹ^ 1)) _ = _
    rw [singleCopyPOVM_measure]; rfl
  rw [hcomp, hid]

lemma pilotOrderStatCosted_copies_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ
      perCallGates perCallOracles auxQubits).Transcript) :
    CostedBatchProtocol.transcriptCopies τ ≤ 4096 * (1 + k_q) := by
  unfold pilotOrderStatCosted at τ ⊢
  refine CostedBatchProtocol.costedMap_transcriptCopies_le _ _ 0 _ (fun τ' => ?_) τ
  have h := CostedBatchProtocol.costedRepeat_transcriptCopies_le (4096 * (1 + k_q)) _
    (C := 1) (fun t => by unfold pilotStepCosted at t; rcases t with ⟨_, ⟨⟩⟩; exact le_rfl) τ'
  simpa using h

lemma pilotOrderStatCosted_peakQubits_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ
      perCallGates perCallOracles auxQubits).Transcript) :
    CostedBatchProtocol.transcriptPeakQubits τ ≤ n * K + auxQubits + Nat.clog 2 M + 1 := by
  unfold pilotOrderStatCosted at τ ⊢
  refine (CostedBatchProtocol.costedMap_transcriptPeakQubits_le _ _ 0 _
    (CostedBatchProtocol.costedRepeat_transcriptPeakQubits_le _ _
      (Q := n * K + auxQubits + Nat.clog 2 M + 1) (fun t => by
        unfold pilotStepCosted at t; rcases t with ⟨_, ⟨⟩⟩; exact max_le le_rfl le_rfl)) τ).trans
    (max_le le_rfl (Nat.zero_le _))

lemma pilotOrderStatCosted_work_le {n M k_q X K D : ℕ} {W_anc : Type}
    [Fintype W_anc] [DecidableEq W_anc] [Zero W_anc] [NeZero D]
    (hM : 1 ≤ M) (hX : 1 ≤ X)
    (V : Fin M → Matrix ((W_anc × Fin D) × (Fin K → QubitVec n))
      ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (hV : ∀ i, V i ∈ Matrix.unitaryGroup ((W_anc × Fin D) × (Fin K → QubitVec n)) ℂ)
    (z : Fin D → ℝ) (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (perCallGates perCallOracles auxQubits : ℕ)
    (τ : (pilotOrderStatCosted (k_q := k_q) hM hX V hV z p_mid Δ k σ
      perCallGates perCallOracles auxQubits).Transcript) :
    CostedBatchProtocol.transcriptWork τ ≤
      4096 * (1 + k_q) *
        (X * M * (perCallGates + 16 * (Nat.clog 2 M + 1)) +
         X * M * perCallOracles +
         X * (Nat.clog 2 M + 1)) +
      4096 * (1 + k_q) * X * (Nat.clog 2 X + 1) := by
  unfold pilotOrderStatCosted at τ ⊢
  refine CostedBatchProtocol.costedMap_transcriptWork_le _ _ 0 _
    (CostedBatchProtocol.costedRepeat_transcriptWork_le _ _ (fun t => by
      unfold pilotStepCosted at t; rcases t with ⟨_, ⟨⟩⟩
      change (X * M * (perCallGates + 16 * (Nat.clog 2 M + 1)) + 0) +
        (X * M * perCallOracles + 0) + (X * (Nat.clog 2 M + 1) + 0) ≤ _
      omega)) τ

end CompiledPilot

/-! ## Section 2: Deferred-Measurement Stinespring Multi-Slot Clean Simulation & Rounding -/

section StinespringMultiSlot

/-- Sequential composition of `L` single-step isometries `S t : d → E × d` into a coherent
    deferred-measurement Stinespring isometry `d → (Fin L → E) × d`. -/
def seqIso {E d : Type} [Fintype E] [DecidableEq E] [Fintype d] [DecidableEq d] :
    (L : ℕ) → (Fin L → Matrix (E × d) d ℂ) → Matrix ((Fin L → E) × d) d ℂ
  | 0, _ => Matrix.of fun p y => if p.2 = y then 1 else 0
  | L + 1, S =>
      Matrix.of fun p y =>
        ∑ z : d, S (Fin.last L) (p.1 (Fin.last L), p.2) z *
          seqIso L (fun t => S t.castSucc) (Fin.init p.1, z) y

lemma seqIso_isometry {E d : Type} [Fintype E] [DecidableEq E] [Fintype d] [DecidableEq d] :
    ∀ (L : ℕ) (S : Fin L → Matrix (E × d) d ℂ),
      (∀ t, (S t)ᴴ * S t = 1) → (seqIso L S)ᴴ * seqIso L S = 1
  | 0, _, _ => by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, seqIso, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply]
      have huniq : (∑ _h : Fin 0 → E, ∑ z : d, (if z = x then (1 : ℂ) else 0) * (if z = y then 1 else 0)) =
          ∑ z : d, (if z = x then (1 : ℂ) else 0) * (if z = y then 1 else 0) := by
        rw [Fintype.sum_unique]
      have hstar : ∀ z : d, star (if z = x then (1 : ℂ) else 0) = if z = x then 1 else 0 := fun z => by
        split_ifs <;> simp
      simp_rw [hstar]
      rw [huniq, Finset.sum_eq_single x]
      · by_cases hxy : x = y <;> simp [hxy]
      · intro z _ hzx; simp [hzx]
      · simp
  | L + 1, S, hS => by
      have ih := seqIso_isometry L (fun t => S t.castSucc) (fun t => hS t.castSucc)
      have hlast := hS (Fin.last L)
      let eHist : (Fin L → E) × E ≃ (Fin (L + 1) → E) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun h => (Fin.init h, h (Fin.last L))
          left_inv := fun ⟨p, e⟩ => by ext <;> simp [Fin.init, Fin.snoc]
          right_inv := fun h => by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init] }
      ext x y
      rw [Matrix.mul_apply, Fintype.sum_prod_type, ← Equiv.sum_comp eHist, Fintype.sum_prod_type]
      simp only [Matrix.conjTranspose_apply, seqIso, Matrix.of_apply, eHist, Equiv.coe_fn_mk,
        Fin.snoc_last, Fin.init_snoc, star_sum, star_mul']
      have hswap : ∀ h : Fin L → E,
          ∑ e : E, ∑ w : d,
            (∑ z₁ : d, star (S (Fin.last L) (e, w) z₁) * star (seqIso L (fun t => S t.castSucc) (h, z₁) x)) *
            (∑ z₂ : d, S (Fin.last L) (e, w) z₂ * seqIso L (fun t => S t.castSucc) (h, z₂) y) =
          ∑ z₁ : d, star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
            seqIso L (fun t => S t.castSucc) (h, z₁) y := fun h => by
        have hexp : ∀ (e : E) (w : d),
            (∑ z₁ : d, star (S (Fin.last L) (e, w) z₁) * star (seqIso L (fun t => S t.castSucc) (h, z₁) x)) *
            (∑ z₂ : d, S (Fin.last L) (e, w) z₂ * seqIso L (fun t => S t.castSucc) (h, z₂) y) =
            ∑ z₁ : d, ∑ z₂ : d,
              (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
              (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                seqIso L (fun t => S t.castSucc) (h, z₂) y) := fun e w => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => by ring
        simp_rw [hexp]
        have hreord :
            (∑ e : E, ∑ w : d, ∑ z₁ : d, ∑ z₂ : d,
              (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
              (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                seqIso L (fun t => S t.castSucc) (h, z₂) y)) =
            ∑ z₁ : d, ∑ z₂ : d,
              (∑ e : E, ∑ w : d, star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
              (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                seqIso L (fun t => S t.castSucc) (h, z₂) y) := by
          trans ∑ z₁ : d, ∑ e : E, ∑ w : d, ∑ z₂ : d,
              (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
              (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                seqIso L (fun t => S t.castSucc) (h, z₂) y)
          · rw [Finset.sum_comm]
            trans ∑ e : E, ∑ z₁ : d, ∑ w : d, ∑ z₂ : d,
                (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
                (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                  seqIso L (fun t => S t.castSucc) (h, z₂) y)
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun z₁ _ => ?_
            trans ∑ z₂ : d, ∑ e : E, ∑ w : d,
                (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
                (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                  seqIso L (fun t => S t.castSucc) (h, z₂) y)
            · trans ∑ e : E, ∑ z₂ : d, ∑ w : d,
                  (star (S (Fin.last L) (e, w) z₁) * S (Fin.last L) (e, w) z₂) *
                  (star (seqIso L (fun t => S t.castSucc) (h, z₁) x) *
                    seqIso L (fun t => S t.castSucc) (h, z₂) y)
              · refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
              · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun z₂ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul]
        rw [hreord]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_eq_single z₁]
        · have hz := congrFun₂ hlast z₁ z₁
          rw [Matrix.mul_apply, Fintype.sum_prod_type] at hz
          simp only [Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hz
          rw [hz, one_mul]
        · intro z₂ _ hne
          have hz := congrFun₂ hlast z₁ z₂
          rw [Matrix.mul_apply, Fintype.sum_prod_type] at hz
          simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hne, ↓reduceIte] at hz
          rw [hz, zero_mul]
        · simp
      have hbody :
          ∑ h : Fin L → E, ∑ e : E, ∑ w : d,
            (∑ z₁ : d, star (S (Fin.last L) (e, w) z₁) * star (seqIso L (fun t => S t.castSucc) (h, z₁) x)) *
            (∑ z₂ : d, S (Fin.last L) (e, w) z₂ * seqIso L (fun t => S t.castSucc) (h, z₂) y) =
          ∑ h : Fin L → E, ∑ z₁ : d,
            star (seqIso L (fun t => S t.castSucc) (h, z₁) x) * seqIso L (fun t => S t.castSucc) (h, z₁) y :=
        Finset.sum_congr rfl fun h _ => hswap h
      rw [hbody]
      have hih := congrFun₂ ih x y
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hih
      simpa [Matrix.conjTranspose_apply] using hih

/-- Lift an isometry `S : d → E × d` to `S ⊗ I_ref : d × ref → (E × d) × ref`. -/
def liftRefIso {E d ref : Type} [DecidableEq ref]
    (S : Matrix (E × d) d ℂ) : Matrix ((E × d) × ref) (d × ref) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then S p.1 q.1 else 0

lemma liftRefIso_isometry {E d ref : Type} [Fintype E] [DecidableEq E]
    [Fintype d] [DecidableEq d] [Fintype ref] [DecidableEq ref]
    (S : Matrix (E × d) d ℂ) (hS : Sᴴ * S = 1) :
    (liftRefIso (ref := ref) S)ᴴ * liftRefIso (ref := ref) S = 1 := by
  ext ⟨x₁, r₁⟩ ⟨x₂, r₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, liftRefIso, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [and_true]
    have hinner : ∀ p : E × d,
        ∑ r : ref, star (if r = r₁ then S p x₁ else 0) * (if r = r₁ then S p x₂ else 0) =
          star (S p x₁) * S p x₂ := fun p => by
      rw [Finset.sum_eq_single r₁]
      · simp
      · intro r _ hne; simp [hne]
      · simp
    simp_rw [hinner]
    have h1 := congrFun₂ hS x₁ x₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  · simp only [hr, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r = r₁
    · subst h1; simp [hr]
    · simp [h1]

lemma isometry_norm_mulVec {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂] [DecidableEq D₁]
    (V : Matrix D₂ D₁ ℂ) (hV : Vᴴ * V = 1) (v : EuclideanSpace ℂ D₁) :
    ‖WithLp.toLp 2 (V *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 (V *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    have hC : ((‖WithLp.toLp 2 (V *ᵥ v.ofLp)‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_sum]
      have hterm : ∀ {X : Type} [Fintype X] (u : X → ℂ),
          ∑ i : X, ((‖u i‖ ^ 2 : ℝ) : ℂ) = ∑ i : X, star (u i) * u i := fun u =>
        Finset.sum_congr rfl fun i _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hterm, hterm]
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
      have hL : ∑ j : D₂, (∑ x : D₁, star (V j x) * star (v.ofLp x)) * (∑ y : D₁, V j y * v.ofLp y) =
          ∑ x : D₁, ∑ y : D₁, (∑ j : D₂, star (V j x) * V j y) * (star (v.ofLp x) * v.ofLp y) := by
        have hexp : ∀ j : D₂,
            (∑ x : D₁, star (V j x) * star (v.ofLp x)) * (∑ y : D₁, V j y * v.ofLp y) =
            ∑ x : D₁, ∑ y : D₁, (star (V j x) * V j y) * (star (v.ofLp x) * v.ofLp y) := fun j => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      rw [hL]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · have hx := congrFun₂ hV x x
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hx
        rw [hx, one_mul]
      · intro y _ hne
        have hx := congrFun₂ hV x y
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Ne.symm hne, ↓reduceIte] at hx
        rw [hx, zero_mul]
      · simp
    exact Complex.ofReal_injective hC
  nlinarith [norm_nonneg (WithLp.toLp 2 (V *ᵥ v.ofLp)), norm_nonneg v]

/-- **Telescoping vector error for `seqIso`:** if each step isometry `S₁ t` approximates `S₂ t`
    within vector error `≤ ξ t` with arbitrary reference system `ref`, then their `L`-step
    coherent Stinespring composition has vector error `≤ ∑_{t < L} ξ t`. -/
theorem seqIso_vec_err {E d : Type} [Fintype E] [DecidableEq E] [Fintype d] [DecidableEq d] :
    ∀ (L : ℕ) (S₁ S₂ : Fin L → Matrix (E × d) d ℂ)
      (hS₁ : ∀ t, (S₁ t)ᴴ * S₁ t = 1) (hS₂ : ∀ t, (S₂ t)ᴴ * S₂ t = 1)
      (ξ : Fin L → ℝ)
      (herr : ∀ (t : Fin L) {ref : Type} [Fintype ref] [DecidableEq ref]
        (v : EuclideanSpace ℂ (d × ref)), ‖v‖ = 1 →
        ‖WithLp.toLp 2 (liftRefIso (ref := ref) (S₁ t) *ᵥ v.ofLp) -
         WithLp.toLp 2 (liftRefIso (ref := ref) (S₂ t) *ᵥ v.ofLp)‖ ≤ ξ t)
      (ψ : Ket d),
      ‖WithLp.toLp 2 (seqIso L S₁ *ᵥ ψ.vec) - WithLp.toLp 2 (seqIso L S₂ *ᵥ ψ.vec)‖ ≤
        ∑ t : Fin L, ξ t
  | 0, _, _, _, _, _, _, _ => by
      simp [seqIso]
  | L + 1, S₁, S₂, hS₁, hS₂, ξ, herr, ψ => by
      rw [Fin.sum_univ_castSucc]
      have ih := seqIso_vec_err L (fun t => S₁ t.castSucc) (fun t => S₂ t.castSucc)
        (fun t => hS₁ t.castSucc) (fun t => hS₂ t.castSucc) (fun t => ξ t.castSucc)
        (fun t => herr t.castSucc) ψ
      let eIn : d × (Fin L → E) ≃ (Fin L → E) × d := Equiv.prodComm d (Fin L → E)
      let eOut : (E × d) × (Fin L → E) ≃ (Fin (L + 1) → E) × d :=
        { toFun := fun p => (Fin.snoc p.2 p.1.1, p.1.2)
          invFun := fun q => ((q.1 (Fin.last L), q.2), Fin.init q.1)
          left_inv := fun ⟨⟨e, x⟩, h⟩ => by
            ext <;> simp [Fin.snoc, Fin.init]
          right_inv := fun ⟨h, x⟩ => Prod.ext (by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init]) rfl }
      let u₁ : EuclideanSpace ℂ (d × (Fin L → E)) :=
        WithLp.toLp 2 (fun p => (seqIso L (fun t => S₁ t.castSucc) *ᵥ ψ.vec) (eIn p))
      let u₂ : EuclideanSpace ℂ (d × (Fin L → E)) :=
        WithLp.toLp 2 (fun p => (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec) (eIn p))
      have hu_diff : ‖u₁ - u₂‖ =
          ‖WithLp.toLp 2 (seqIso L (fun t => S₁ t.castSucc) *ᵥ ψ.vec) -
           WithLp.toLp 2 (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec)‖ := by
        have hsq : ‖u₁ - u₂‖ ^ 2 =
            ‖WithLp.toLp 2 (seqIso L (fun t => S₁ t.castSucc) *ᵥ ψ.vec) -
             WithLp.toLp 2 (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec)‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, u₁, u₂]
          exact Equiv.sum_comp eIn (fun q => ‖(seqIso L (fun t => S₁ t.castSucc) *ᵥ ψ.vec) q -
            (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec) q‖ ^ 2)
        nlinarith [norm_nonneg (u₁ - u₂),
          norm_nonneg (WithLp.toLp 2 (seqIso L (fun t => S₁ t.castSucc) *ᵥ ψ.vec) -
            WithLp.toLp 2 (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec))]
      have hu₂_norm : ‖u₂‖ = 1 := by
        have hsq : ‖u₂‖ ^ 2 = ‖WithLp.toLp 2 (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec)‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, u₂]
          exact Equiv.sum_comp eIn (fun q => ‖(seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec) q‖ ^ 2)
        have h1 : ‖WithLp.toLp 2 (seqIso L (fun t => S₂ t.castSucc) *ᵥ ψ.vec)‖ = 1 := by
          have hiso := isometry_norm_mulVec (seqIso L (fun t => S₂ t.castSucc))
            (seqIso_isometry L _ (fun t => hS₂ t.castSucc)) (WithLp.toLp 2 ψ.vec)
          have hψ1 : ‖(WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ d)‖ = 1 := by
            have : ‖(WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ d)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]; exact ψ.normalized'
            nlinarith [norm_nonneg (WithLp.toLp 2 ψ.vec : EuclideanSpace ℂ d)]
          exact hiso.trans hψ1
        nlinarith [norm_nonneg u₂]
      have hfactor : ∀ (S : Fin (L + 1) → Matrix (E × d) d ℂ) (p : (E × d) × (Fin L → E)),
          (seqIso (L + 1) S *ᵥ ψ.vec) (eOut p) =
          (liftRefIso (ref := Fin L → E) (S (Fin.last L)) *ᵥ
            (fun q : d × (Fin L → E) => (seqIso L (fun t => S t.castSucc) *ᵥ ψ.vec) (eIn q))) p := by
        intro S ⟨⟨e, x⟩, h⟩
        simp only [Matrix.mulVec, dotProduct, seqIso, liftRefIso, Matrix.of_apply, eOut, eIn,
          Equiv.coe_fn_mk, Equiv.prodComm_apply, Prod.swap_prod_mk, Fin.snoc_last, Fin.init_snoc,
          Fintype.sum_prod_type]
        have hR : ∑ z : d, ∑ h' : Fin L → E,
            (if h = h' then S (Fin.last L) (e, x) z else 0) *
              ∑ y : d, seqIso L (fun t => S t.castSucc) (h', z) y * ψ.vec y =
            ∑ z : d, S (Fin.last L) (e, x) z *
              ∑ y : d, seqIso L (fun t => S t.castSucc) (h, z) y * ψ.vec y := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_eq_single h]
          · simp
          · intro h' _ hh'; simp [Ne.symm hh']
          · simp
        rw [hR]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      have hnorm_eq :
          ‖WithLp.toLp 2 (seqIso (L + 1) S₁ *ᵥ ψ.vec) - WithLp.toLp 2 (seqIso (L + 1) S₂ *ᵥ ψ.vec)‖ =
          ‖WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp) -
           WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₂ (Fin.last L)) *ᵥ u₂.ofLp)‖ := by
        have hsq :
            ‖WithLp.toLp 2 (seqIso (L + 1) S₁ *ᵥ ψ.vec) - WithLp.toLp 2 (seqIso (L + 1) S₂ *ᵥ ψ.vec)‖ ^ 2 =
            ‖WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp) -
             WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₂ (Fin.last L)) *ᵥ u₂.ofLp)‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply]
          rw [← Equiv.sum_comp eOut]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hfactor S₁ p, hfactor S₂ p]
        nlinarith [norm_nonneg (WithLp.toLp 2 (seqIso (L + 1) S₁ *ᵥ ψ.vec) -
            WithLp.toLp 2 (seqIso (L + 1) S₂ *ᵥ ψ.vec)),
          norm_nonneg (WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp) -
            WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₂ (Fin.last L)) *ᵥ u₂.ofLp))]
      rw [hnorm_eq]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp))
        (WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₂.ofLp))
        (WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₂ (Fin.last L)) *ᵥ u₂.ofLp))
      have hlin :
          WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp) -
          WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₂.ofLp) =
          WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ (u₁ - u₂).ofLp) := by
        ext p; simp [Matrix.mulVec_sub]
      have h1 :
          ‖WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₁.ofLp) -
           WithLp.toLp 2 (liftRefIso (ref := Fin L → E) (S₁ (Fin.last L)) *ᵥ u₂.ofLp)‖ ≤
          ∑ t : Fin L, ξ t.castSucc := by
        rw [hlin, isometry_norm_mulVec _ (liftRefIso_isometry _ (hS₁ (Fin.last L))), hu_diff]
        exact ih
      have h2 := herr (Fin.last L) u₂ hu₂_norm
      linarith

/-- Unitary basis-change matrix rotating the `4k` bin measurement basis `binMeasKet` to the
    computational basis. -/
def binBasisUnitary (k : ℕ) : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ :=
  Matrix.of fun o z => star (binMeasKet k o z)

lemma binBasisUnitary_unitary (k : ℕ) :
    binBasisUnitary k ∈ Matrix.unitaryGroup (QubitVec (4 * k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext z₁ z₂
  have hsum := congrFun₂ (binMeasProj_sum k) z₁ z₂
  simpa [binBasisUnitary, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    binMeasProj, Matrix.of_apply] using hsum

/-- Single-slot compiled Stinespring isometry on `d → (W × QubitVec (4k)) × d`: prepares clean
    ancilla `|0⟩_W` and probe `|+⟩^{⊗ 4k}`, applies `V ∈ U(W × (QubitVec (4k) × d))`, and rotates
    the `4k` bin qubits into the `Y`/`X` measurement basis. -/
def compSlotIso {W d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d] [DecidableEq d] (k : ℕ)
    (V : Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ) :
    Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
  Matrix.of fun p y =>
    ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
      star (binMeasKet k p.1.2 z₁) * V (p.1.1, (z₁, p.2)) (0, (z₂, y)) * (ketPlusAll (4 * k)).vec z₂

/-- Single-slot ideal Stinespring isometry on `d → (W × QubitVec (4k)) × d`: leaves clean ancilla
    in `|0⟩_W`, prepares probe `|+⟩^{⊗ 4k}`, applies `U ∈ U(QubitVec (4k) × d)`, and rotates the
    `4k` bin qubits into the `Y`/`X` measurement basis. -/
def idealSlotIso {W d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d] [DecidableEq d] (k : ℕ)
    (U : Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ) :
    Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
  Matrix.of fun p y =>
    if p.1.1 = 0 then
      ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
        star (binMeasKet k p.1.2 z₁) * U (z₁, p.2) (z₂, y) * (ketPlusAll (4 * k)).vec z₂
    else 0

lemma compSlotIso_isometry {W d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d] [DecidableEq d] (k : ℕ)
    (V : Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ) :
    (compSlotIso k V)ᴴ * compSlotIso k V = 1 := by
  have hVV : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  have hBB : (binBasisUnitary k)ᴴ * binBasisUnitary k = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (binBasisUnitary_unitary k)
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, compSlotIso, Matrix.of_apply, Fintype.sum_prod_type,
    star_sum, star_mul', star_star]
  have hsum_o : ∀ (a : W) (w : d),
      ∑ o : QubitVec (4 * k),
        (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
          binMeasKet k o z₁ * star (V (a, (z₁, w)) (0, (z₂, x))) * star ((ketPlusAll (4 * k)).vec z₂)) *
        (∑ z₃ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
          star (binMeasKet k o z₃) * V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄) =
      ∑ z₁ : QubitVec (4 * k),
        (∑ z₂ : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z₂) * star (V (a, (z₁, w)) (0, (z₂, x)))) *
        (∑ z₄ : QubitVec (4 * k), V (a, (z₁, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄) := fun a w => by
    have hexp : ∀ o : QubitVec (4 * k),
        (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
          binMeasKet k o z₁ * star (V (a, (z₁, w)) (0, (z₂, x))) * star ((ketPlusAll (4 * k)).vec z₂)) *
        (∑ z₃ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
          star (binMeasKet k o z₃) * V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄) =
        ∑ z₁ : QubitVec (4 * k), ∑ z₃ : QubitVec (4 * k),
          (binMeasKet k o z₁ * star (binMeasKet k o z₃)) *
          ((∑ z₂ : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z₂) * star (V (a, (z₁, w)) (0, (z₂, x)))) *
           (∑ z₄ : QubitVec (4 * k), V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄)) := fun o => by
      have h1 : (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            binMeasKet k o z₁ * star (V (a, (z₁, w)) (0, (z₂, x))) * star ((ketPlusAll (4 * k)).vec z₂)) =
          ∑ z₁ : QubitVec (4 * k), binMeasKet k o z₁ *
            ∑ z₂ : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z₂) * star (V (a, (z₁, w)) (0, (z₂, x))) :=
        Finset.sum_congr rfl fun z₁ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₂ _ => by ring
      have h2 : (∑ z₃ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
            star (binMeasKet k o z₃) * V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄) =
          ∑ z₃ : QubitVec (4 * k), star (binMeasKet k o z₃) *
            ∑ z₄ : QubitVec (4 * k), V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄ :=
        Finset.sum_congr rfl fun z₃ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₄ _ => by ring
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₃ _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single z₁]
    · rw [← Finset.sum_mul]
      have hb := congrFun₂ hBB z₁ z₁
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, binBasisUnitary, Matrix.of_apply,
        star_star, Matrix.one_apply, ↓reduceIte] at hb
      rw [hb, one_mul]
    · intro z₃ _ hne
      rw [← Finset.sum_mul]
      have hb := congrFun₂ hBB z₁ z₃
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, binBasisUnitary, Matrix.of_apply,
        star_star, Matrix.one_apply, Ne.symm hne, ↓reduceIte] at hb
      rw [hb, zero_mul]
    · simp
  have hreord :
      (∑ a : W, ∑ o : QubitVec (4 * k), ∑ w : d,
        (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
          binMeasKet k o z₁ * star (V (a, (z₁, w)) (0, (z₂, x))) * star ((ketPlusAll (4 * k)).vec z₂)) *
        (∑ z₃ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
          star (binMeasKet k o z₃) * V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄)) =
      ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
        (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
        (∑ a : W, ∑ z₁ : QubitVec (4 * k), ∑ w : d,
          star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) := by
    have h1 : ∀ a : W,
        ∑ o : QubitVec (4 * k), ∑ w : d,
          (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            binMeasKet k o z₁ * star (V (a, (z₁, w)) (0, (z₂, x))) * star ((ketPlusAll (4 * k)).vec z₂)) *
          (∑ z₃ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
            star (binMeasKet k o z₃) * V (a, (z₃, w)) (0, (z₄, y)) * (ketPlusAll (4 * k)).vec z₄) =
        ∑ z₁ : QubitVec (4 * k), ∑ w : d, ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
          (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
          (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) := fun a => by
      rw [Finset.sum_comm]; simp_rw [hsum_o a]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₄ _ => by ring
    simp_rw [h1]
    have hstep1 :
        (∑ a : W, ∑ z₁ : QubitVec (4 * k), ∑ w : d, ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
          (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
          (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y)))) =
        ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k), ∑ a : W, ∑ z₁ : QubitVec (4 * k), ∑ w : d,
          (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
          (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) := by
      have ha : ∀ a : W,
          (∑ z₁ : QubitVec (4 * k), ∑ w : d, ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
            (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
            (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y)))) =
          ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k), ∑ z₁ : QubitVec (4 * k), ∑ w : d,
            (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
            (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) := fun a => by
        have hinner : ∀ z₁ : QubitVec (4 * k),
            (∑ w : d, ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k),
              (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
              (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y)))) =
            ∑ z₂ : QubitVec (4 * k), ∑ z₄ : QubitVec (4 * k), ∑ w : d,
              (star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₄) *
              (star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) := fun z₁ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z₂ _ => Finset.sum_comm
        simp_rw [hinner]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z₂ _ => Finset.sum_comm
      simp_rw [ha]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z₂ _ => Finset.sum_comm
    rw [hstep1]
    refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₄ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z₁ _ => by rw [Finset.mul_sum]
  rw [hreord]
  have hunit : ∀ z₂ z₄ : QubitVec (4 * k),
      (∑ a : W, ∑ z₁ : QubitVec (4 * k), ∑ w : d,
        star (V (a, (z₁, w)) (0, (z₂, x))) * V (a, (z₁, w)) (0, (z₄, y))) =
      if z₂ = z₄ ∧ x = y then 1 else 0 := fun z₂ z₄ => by
    have hv := congrFun₂ hVV (0, (z₂, x)) (0, (z₄, y))
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at hv
    simp_rw [Fintype.sum_prod_type] at hv
    simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using hv
  simp_rw [hunit]
  by_cases hxy : x = y
  · subst hxy
    simp only [and_true, Matrix.one_apply, ↓reduceIte]
    have hnorm : ∑ z₂ : QubitVec (4 * k),
        star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₂ = 1 := by
      have hC : ∑ z₂ : QubitVec (4 * k), star ((ketPlusAll (4 * k)).vec z₂) * (ketPlusAll (4 * k)).vec z₂ =
          ((∑ z₂ : QubitVec (4 * k), ‖(ketPlusAll (4 * k)).vec z₂‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z₂ _ => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hC, (ketPlusAll (4 * k)).normalized', Complex.ofReal_one]
    conv_rhs => rw [← hnorm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.sum_eq_single z₂]
    · simp
    · intro z₄ _ hne; simp [Ne.symm hne]
    · simp
  · simp only [hxy, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, Matrix.one_apply]

lemma idealSlotIso_isometry {W d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype d] [DecidableEq d] (k : ℕ)
    (U : Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QubitVec (4 * k) × d) ℂ) :
    (idealSlotIso (W := W) k U)ᴴ * idealSlotIso (W := W) k U = 1 := by
  let V : Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then U p.2 q.2 else 0
  have hV : V ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ := by
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, p₁⟩ ⟨a₂, p₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single a₁]
      · simp only [↓reduceIte, true_and]
        have hp := congrFun₂ hUU p₁ p₂
        rw [Matrix.mul_apply, Fintype.sum_prod_type] at hp
        simpa [Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] using hp
      · intro a _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · simp
    · simp only [ha, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases h1 : a₁ = a
      · subst h1; simp [Ne.symm ha]
      · simp [h1]
  have heq : idealSlotIso (W := W) k U = compSlotIso k V := by
    ext ⟨⟨a, o⟩, x⟩ y
    simp only [idealSlotIso, compSlotIso, V, Matrix.of_apply]
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]
  rw [heq]
  exact compSlotIso_isometry k V hV

/-- Vector-error bridge: clean-workspace error `≤ ξ` on `V` vs `U` (with arbitrary reference)
    immediately transfers to `liftRefIso (compSlotIso k V)` vs `liftRefIso (idealSlotIso k U)`. -/
lemma compSlotIso_sub_idealSlotIso_vec_err {W d ref : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    [Fintype ref] [DecidableEq ref] (k : ℕ)
    (V : Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (U : Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ)
    {ξ : ℝ}
    (herr : ∀ (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) χ)‖ ≤ ξ)
    (v : EuclideanSpace ℂ (d × ref)) (hv : ‖v‖ = 1) :
    ‖WithLp.toLp 2 (liftRefIso (ref := ref) (compSlotIso k V) *ᵥ v.ofLp) -
     WithLp.toLp 2 (liftRefIso (ref := ref) (idealSlotIso (W := W) k U) *ᵥ v.ofLp)‖ ≤ ξ := by
  let χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref) :=
    WithLp.toLp 2 (fun p => (ketPlusAll (4 * k)).vec p.1.1 * v.ofLp (p.1.2, p.2))
  have hχ_norm : ‖χ‖ = 1 := by
    have hsq : ‖χ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      change ∑ z : QubitVec (4 * k), ∑ x : d, ∑ r : ref,
        ‖(ketPlusAll (4 * k)).vec z * v.ofLp (x, r)‖ ^ 2 = 1
      simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
      have hv2 : ∑ x : d, ∑ r : ref, ‖v.ofLp (x, r)‖ ^ 2 = 1 := by
        have := EuclideanSpace.norm_sq_eq v
        rw [hv, one_pow, Fintype.sum_prod_type] at this
        exact this.symm
      simp_rw [hv2, mul_one]
      exact (ketPlusAll (4 * k)).normalized'
    nlinarith [norm_nonneg χ]
  let δ : EuclideanSpace ℂ (W × ((QubitVec (4 * k) × d) × ref)) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) V) (embedClean χ) -
      embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftRef (ref := ref) U) χ)
  have hδ : ‖δ‖ ≤ ξ := herr χ hχ_norm
  let B : Matrix ((W × QubitVec (4 * k)) × d × ref) (W × ((QubitVec (4 * k) × d) × ref)) ℂ :=
    Matrix.of fun p q =>
      if p.1.1 = q.1 ∧ p.2.1 = q.2.1.2 ∧ p.2.2 = q.2.2 then
        binBasisUnitary k p.1.2 q.2.1.1
      else 0
  have hB_iso : Bᴴ * B = 1 := by
    have hBB : (binBasisUnitary k)ᴴ * binBasisUnitary k = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp (binBasisUnitary_unitary k)
    ext ⟨a₁, ⟨z₁, x₁⟩, r₁⟩ ⟨a₂, ⟨z₂, x₂⟩, r₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hrest : a₁ = a₂ ∧ x₁ = x₂ ∧ r₁ = r₂
    · rcases hrest with ⟨rfl, rfl, rfl⟩
      simp only [true_and, and_true]
      rw [Finset.sum_eq_single a₁]
      · have hinner : ∀ o : QubitVec (4 * k),
            ∑ x : d, ∑ r : ref,
              star (if a₁ = a₁ ∧ x = x₁ ∧ r = r₁ then binBasisUnitary k o z₁ else 0) *
              (if a₁ = a₁ ∧ x = x₁ ∧ r = r₁ then binBasisUnitary k o z₂ else 0) =
              star (binBasisUnitary k o z₁) * binBasisUnitary k o z₂ := fun o => by
          rw [Finset.sum_eq_single x₁]
          · rw [Finset.sum_eq_single r₁]; · simp
            · intro r _ hne; simp [hne]
            · simp
          · intro x _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · simp
        refine (Finset.sum_congr rfl fun o _ => hinner o).trans ?_
        have hb := congrFun₂ hBB z₁ z₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hb
      · intro a _ hne
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [hne]
      · simp
    · have hne : ¬ (a₁ = a₂ ∧ (z₁ = z₂ ∧ x₁ = x₂) ∧ r₁ = r₂) := fun h => hrest ⟨h.1, h.2.1.2, h.2.2⟩
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : a = a₁ ∧ x = x₁ ∧ r = r₁
      · have h2 : ¬ (a = a₂ ∧ x = x₂ ∧ r = r₂) :=
          fun h2 => hrest ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1, h1.2.2.symm.trans h2.2.2⟩
        rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]
  let eReassoc : ((W × QubitVec (4 * k)) × d) × ref ≃ (W × QubitVec (4 * k)) × d × ref :=
    Equiv.prodAssoc (W × QubitVec (4 * k)) d ref
  have hmatch : ∀ p : ((W × QubitVec (4 * k)) × d) × ref,
      (liftRefIso (ref := ref) (compSlotIso k V) *ᵥ v.ofLp) p -
      (liftRefIso (ref := ref) (idealSlotIso (W := W) k U) *ᵥ v.ofLp) p =
      (B *ᵥ δ.ofLp) (eReassoc p) := by
    intro ⟨⟨⟨a, o⟩, x⟩, r⟩
    have hB_eval : (B *ᵥ δ.ofLp) ((a, o), (x, r)) =
        ∑ z₁ : QubitVec (4 * k), star (binMeasKet k o z₁) * δ.ofLp (a, ((z₁, x), r)) := by
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · have hinner : ∀ z₁ : QubitVec (4 * k),
            ∑ x' : d, ∑ r' : ref,
              (if a = a ∧ x = x' ∧ r = r' then binBasisUnitary k o z₁ else 0) * δ.ofLp (a, ((z₁, x'), r')) =
            star (binMeasKet k o z₁) * δ.ofLp (a, ((z₁, x), r)) := fun z₁ => by
          rw [Finset.sum_eq_single x]
          · rw [Finset.sum_eq_single r]; · simp [binBasisUnitary]
            · intro r' _ hne; simp [Ne.symm hne]
            · simp
          · intro x' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · simp
        exact Finset.sum_congr rfl fun z₁ _ => hinner z₁
      · intro a' _ hne
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Ne.symm hne]
      · simp
    change _ = (B *ᵥ δ.ofLp) ((a, o), (x, r))
    rw [hB_eval]
    have hδ_eval : ∀ z₁ : QubitVec (4 * k),
        δ.ofLp (a, ((z₁, x), r)) =
        (∑ z₂ : QubitVec (4 * k), ∑ y : d,
          V (a, (z₁, x)) (0, (z₂, y)) * ((ketPlusAll (4 * k)).vec z₂ * v.ofLp (y, r))) -
        (if a = 0 then
          ∑ z₂ : QubitVec (4 * k), ∑ y : d,
            U (z₁, x) (z₂, y) * ((ketPlusAll (4 * k)).vec z₂ * v.ofLp (y, r))
         else 0) := fun z₁ => by
      simp only [δ, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        liftWorkRef, embedClean, liftRef, Matrix.of_apply, χ]
      congr 1
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : W)]
        · rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hne; simp [Ne.symm hne]
          · simp
        · intro a' _ hne
          refine Finset.sum_eq_zero fun _ _ => by simp [hne]
        · simp
      · split_ifs with ha
        · rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hne; simp [Ne.symm hne]
          · simp
        · rfl
    simp_rw [hδ_eval, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp only [Matrix.mulVec, dotProduct, liftRefIso, compSlotIso, Matrix.of_apply,
        Fintype.sum_prod_type]
      have hL : ∑ y : d, ∑ r' : ref,
          (if r = r' then ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            star (binMeasKet k o z₁) * V (a, (z₁, x)) (0, (z₂, y)) * (ketPlusAll (4 * k)).vec z₂ else 0) *
          v.ofLp (y, r') =
          ∑ y : d, (∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            star (binMeasKet k o z₁) * V (a, (z₁, x)) (0, (z₂, y)) * (ketPlusAll (4 * k)).vec z₂) *
          v.ofLp (y, r) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_eq_single r]; · simp
          · intro r' _ hne; simp [Ne.symm hne]
          · simp
      rw [hL]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun y _ => by ring
    · simp only [Matrix.mulVec, dotProduct, liftRefIso, idealSlotIso, Matrix.of_apply,
        Fintype.sum_prod_type]
      have hL : ∑ y : d, ∑ r' : ref,
          (if r = r' then if a = 0 then ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            star (binMeasKet k o z₁) * U (z₁, x) (z₂, y) * (ketPlusAll (4 * k)).vec z₂ else 0 else 0) *
          v.ofLp (y, r') =
          ∑ y : d, (if a = 0 then ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            star (binMeasKet k o z₁) * U (z₁, x) (z₂, y) * (ketPlusAll (4 * k)).vec z₂ else 0) *
          v.ofLp (y, r) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_eq_single r]; · simp
          · intro r' _ hne; simp [Ne.symm hne]
          · simp
      rw [hL]
      by_cases ha : a = 0
      · simp only [ha, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun y _ => by ring
      · simp [ha]
  have hnorm_eq :
      ‖WithLp.toLp 2 (liftRefIso (ref := ref) (compSlotIso k V) *ᵥ v.ofLp) -
       WithLp.toLp 2 (liftRefIso (ref := ref) (idealSlotIso (W := W) k U) *ᵥ v.ofLp)‖ =
      ‖WithLp.toLp 2 (B *ᵥ δ.ofLp)‖ := by
    have hsq :
        ‖WithLp.toLp 2 (liftRefIso (ref := ref) (compSlotIso k V) *ᵥ v.ofLp) -
         WithLp.toLp 2 (liftRefIso (ref := ref) (idealSlotIso (W := W) k U) *ᵥ v.ofLp)‖ ^ 2 =
        ‖WithLp.toLp 2 (B *ᵥ δ.ofLp)‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply]
      rw [← Equiv.sum_comp eReassoc]
      exact Finset.sum_congr rfl fun p _ => by rw [hmatch p]
    nlinarith [norm_nonneg (WithLp.toLp 2 (liftRefIso (ref := ref) (compSlotIso k V) *ᵥ v.ofLp) -
        WithLp.toLp 2 (liftRefIso (ref := ref) (idealSlotIso (W := W) k U) *ᵥ v.ofLp)),
      norm_nonneg (WithLp.toLp 2 (B *ᵥ δ.ofLp))]
  rw [hnorm_eq, isometry_norm_mulVec B hB_iso δ]
  exact hδ

/-- Marginal computational-basis readout of the `L` bin-outcome registers `o : Fin L → P`,
    discarding the clean-workspace registers `Fin L → W` and final data register `d`. -/
def projBinHistPOVM {W P d : Type} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P]
    [Fintype d] [DecidableEq d] (L : ℕ) :
    POVM (Fin L → P) ((Fin L → W × P) × d) :=
  let M_of : (Fin L → P) → HermitianMat ((Fin L → W × P) × d) ℂ := fun o =>
    ⟨Matrix.diagonal (fun p => if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0), by
      show (Matrix.diagonal _ )ᴴ = Matrix.diagonal _
      rw [Matrix.diagonal_conjTranspose]
      congr 1; funext p
      by_cases h : (fun t => (p.1 t).2) = o <;> simp [h]⟩
  { mats := M_of
    nonneg := fun o => by
      rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.diagonal fun p => ?_
      split_ifs <;> norm_num
    normalized := by
      apply Subtype.ext
      change (∑ o : Fin L → P, M_of o).mat = (1 : HermitianMat ((Fin L → W × P) × d) ℂ).mat
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
      ext p q
      simp only [Matrix.sum_apply, M_of, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (fun t => (p.1 t).2)]
        · simp
        · intro o _ hne; simp [Ne.symm hne]
        · simp
      · simp [hpq] }

/-- Exact Born-rule match: the ideal Stinespring `seqIso` + `projBinHistPOVM` reproduces the exact
    `trajKraus` probability `Re Tr(K_traj ω K_traj†)` (invariant under global scalar shift `c_glob`). -/
lemma isoPullbackPOVM_idealSeq_eq_trajKraus {M k : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam c_glob : ℝ)
    (L : ℕ) (b : Fin L → Fin M → Fin (4 * k)) (g : Fin L → QubitVec M)
    (H_shift : Fin L → HermitianMat (QubitVec (4 * k) × d) ℂ)
    (hH_eq : ∀ t : Fin L, hashedSlotHam F R lam (b t) (g t) = H_shift t + c_glob • 1)
    (ω : MState d) (o : Fin L → QubitVec (4 * k)) :
    let U : Fin L → Matrix (QubitVec (4 * k) × d) (QubitVec (4 * k) × d) ℂ :=
      fun t => unitaryEvol (H_shift t) 1
    let S_id : Fin L → Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
      fun t => idealSlotIso (W := W) k (U t)
    ((isoPullbackPOVM (seqIso L S_id)
        (seqIso_isometry L S_id (fun t => idealSlotIso_isometry k (U t) (unitaryEvol_unitary _ 1)))
        (projBinHistPOVM (W := W) (P := QubitVec (4 * k)) (d := d) L)).measure ω o : ℝ) =
      (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) * ω.m *
        (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)))ᴴ).trace.re := by
  intro U S_id
  -- Relate `idealSlotIso` block to `e^{i c_glob} • slotKraus`
  have hslot_entry : ∀ (t : Fin L) (o_t : QubitVec (4 * k)) (x y : d),
      S_id t ((0, o_t), x) y =
        Complex.exp (Complex.I * (c_glob : ℂ)) * slotKraus F R lam (b t) (g t) o_t x y := by
    intro t o_t x y
    have hU_rel : U t = Complex.exp (Complex.I * (c_glob : ℂ)) •
        unitaryEvol (hashedSlotHam F R lam (b t) (g t)) 1 := by
      have h1 := unitaryEvol_add_smul_one_eq (H_shift t) c_glob 1
      rw [← hH_eq t, mul_one] at h1
      rw [h1, smul_smul, ← Complex.exp_add]
      have h0 : Complex.I * (c_glob : ℂ) + -Complex.I * (c_glob : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul]
    have hbd : unitaryEvol (hashedSlotHam F R lam (b t) (g t)) 1 =
        blockDiag (fun z_bin => unitaryEvol (hashedBranchH F R lam (b t) (g t) z_bin) 1) :=
      unitaryEvol_blockDiag (hashedBranchH F R lam (b t) (g t)) 1
    simp only [S_id, idealSlotIso, Matrix.of_apply, ↓reduceIte, hU_rel, hbd,
      Matrix.smul_apply, blockDiag, smul_eq_mul, slotKraus, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_eq_single z₁]
    · simp only [↓reduceIte]; ring
    · intro z₂ _ hne; simp [Ne.symm hne]
    · simp
  -- Inductively compute `seqIso L S_id (hist, x) y`
  have hseq_entry : ∀ (t : ℕ)
      (b' : Fin t → Fin M → Fin (4 * k)) (g' : Fin t → QubitVec M)
      (H' : Fin t → HermitianMat (QubitVec (4 * k) × d) ℂ)
      (_hH' : ∀ s : Fin t, hashedSlotHam F R lam (b' s) (g' s) = H' s + c_glob • 1)
      (hist : Fin t → W × QubitVec (4 * k)) (x y : d),
      seqIso t (fun s => idealSlotIso (W := W) k (unitaryEvol (H' s) 1)) (hist, x) y =
      if ∀ s : Fin t, (hist s).1 = 0 then
        (Complex.exp (Complex.I * (c_glob : ℂ)) ^ t) *
          trajKraus F R lam t (fun s => (b' s, g' s, (hist s).2, fun _ => 0)) x y
      else 0 := by
    intro t
    induction t with
    | zero =>
        intro b' g' H' _ hist x y
        simp [seqIso, trajKraus, Matrix.one_apply]
    | succ t ih =>
        intro b' g' H' hH' hist x y
        have hlast_entry : ∀ (o_t : QubitVec (4 * k)) (x' z : d),
            idealSlotIso (W := W) k (unitaryEvol (H' (Fin.last t)) 1) ((0, o_t), x') z =
              Complex.exp (Complex.I * (c_glob : ℂ)) *
                slotKraus F R lam (b' (Fin.last t)) (g' (Fin.last t)) o_t x' z := by
          intro o_t x' z
          have hU_rel : unitaryEvol (H' (Fin.last t)) 1 =
              Complex.exp (Complex.I * (c_glob : ℂ)) •
                unitaryEvol (hashedSlotHam F R lam (b' (Fin.last t)) (g' (Fin.last t))) 1 := by
            have h1 := unitaryEvol_add_smul_one_eq (H' (Fin.last t)) c_glob 1
            rw [← hH' (Fin.last t), mul_one] at h1
            rw [h1, smul_smul, ← Complex.exp_add]
            have h0 : Complex.I * (c_glob : ℂ) + -Complex.I * (c_glob : ℂ) = 0 := by ring
            rw [h0, Complex.exp_zero, one_smul]
          have hbd : unitaryEvol (hashedSlotHam F R lam (b' (Fin.last t)) (g' (Fin.last t))) 1 =
              blockDiag (fun z_bin => unitaryEvol (hashedBranchH F R lam (b' (Fin.last t)) (g' (Fin.last t)) z_bin) 1) :=
            unitaryEvol_blockDiag _ 1
          simp only [idealSlotIso, Matrix.of_apply, ↓reduceIte, hU_rel, hbd,
            Matrix.smul_apply, blockDiag, smul_eq_mul, slotKraus, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_eq_single z₁]
          · simp only [↓reduceIte]; ring
          · intro z₂ _ hne; simp [Ne.symm hne]
          · simp
        simp only [seqIso, Matrix.of_apply]
        by_cases hall : ∀ s : Fin (t + 1), (hist s).1 = 0
        · rw [ite_eq_left hall]
          have h0_last : (hist (Fin.last t)).1 = 0 := hall (Fin.last t)
          have h0_init : ∀ s : Fin t, (Fin.init hist s).1 = 0 := fun s => hall s.castSucc
          have htraj_mul :
              trajKraus F R lam (t + 1) (fun s => (b' s, g' s, (hist s).2, fun _ => 0)) x y =
              ∑ z : d, slotKraus F R lam (b' (Fin.last t)) (g' (Fin.last t)) (hist (Fin.last t)).2 x z *
                trajKraus F R lam t (fun s => (b' s.castSucc, g' s.castSucc, (Fin.init hist s).2, fun _ => 0)) z y := by
            simp only [trajKraus, Matrix.mul_apply]; rfl
          rw [htraj_mul, pow_succ', Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hprev := ih (fun s => b' s.castSucc) (fun s => g' s.castSucc)
            (fun s => H' s.castSucc) (fun s => hH' s.castSucc) (Fin.init hist) z y
          rw [ite_eq_left h0_init] at hprev
          change idealSlotIso (W := W) k (unitaryEvol (H' (Fin.last t)) 1) (hist (Fin.last t), x) z *
              seqIso t (fun s => idealSlotIso (W := W) k (unitaryEvol (H' s.castSucc) 1)) (Fin.init hist, z) y = _
          rw [hprev]
          have hl : idealSlotIso (W := W) k (unitaryEvol (H' (Fin.last t)) 1) (hist (Fin.last t), x) z =
              Complex.exp (Complex.I * (c_glob : ℂ)) *
                slotKraus F R lam (b' (Fin.last t)) (g' (Fin.last t)) (hist (Fin.last t)).2 x z := by
            have heq : hist (Fin.last t) = (0, (hist (Fin.last t)).2) := Prod.ext h0_last rfl
            rw [heq]; exact hlast_entry (hist (Fin.last t)).2 x z
          rw [hl]; ring
        · rw [ite_eq_right hall]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases h0_last : (hist (Fin.last t)).1 = 0
          · have hnot_init : ¬ ∀ s : Fin t, (Fin.init hist s).1 = 0 := by
              intro hinit; apply hall; intro s
              refine Fin.lastCases h0_last (fun s' => hinit s') s
            have hprev := ih (fun s => b' s.castSucc) (fun s => g' s.castSucc)
              (fun s => H' s.castSucc) (fun s => hH' s.castSucc) (Fin.init hist) z y
            rw [ite_eq_right hnot_init] at hprev
            change idealSlotIso (W := W) k (unitaryEvol (H' (Fin.last t)) 1) (hist (Fin.last t), x) z *
                seqIso t (fun s => idealSlotIso (W := W) k (unitaryEvol (H' s.castSucc) 1)) (Fin.init hist, z) y = 0
            rw [hprev, mul_zero]
          · have hl : idealSlotIso (W := W) k (unitaryEvol (H' (Fin.last t)) 1) (hist (Fin.last t), x) z = 0 := by
              simp [idealSlotIso, h0_last]
            rw [hl, zero_mul]
  rw [isoPullbackPOVM_measure_eq]
  congr 1
  change (Matrix.diagonal (fun p : (Fin L → W × QubitVec (4 * k)) × d =>
      if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0) *
      (seqIso L S_id * ω.m * (seqIso L S_id)ᴴ)).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  let hist₀ : Fin L → W × QubitVec (4 * k) := fun t => (0, o t)
  have houter : ∀ hist : Fin L → W × QubitVec (4 * k),
      (∑ x : d, ∑ h' : Fin L → W × QubitVec (4 * k), ∑ x' : d,
        (Matrix.diagonal (fun p : (Fin L → W × QubitVec (4 * k)) × d =>
          if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0)) (hist, x) (h', x') *
          (∑ y₁ : d, (∑ y₂ : d, seqIso L S_id (h', x') y₂ * ω.m y₂ y₁) * star (seqIso L S_id (hist, x) y₁))) =
      if hist = hist₀ then
        ∑ x : d, ∑ y₁ : d, (∑ y₂ : d,
          ((Complex.exp (Complex.I * (c_glob : ℂ)) ^ L) *
            trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₂) * ω.m y₂ y₁) *
          star ((Complex.exp (Complex.I * (c_glob : ℂ)) ^ L) *
            trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₁)
      else 0 := by
    intro hist
    have hdiag : ∀ x : d,
        (∑ h' : Fin L → W × QubitVec (4 * k), ∑ x' : d,
          (Matrix.diagonal (fun p : (Fin L → W × QubitVec (4 * k)) × d =>
            if (fun t => (p.1 t).2) = o then (1 : ℂ) else 0)) (hist, x) (h', x') *
            (∑ y₁ : d, (∑ y₂ : d, seqIso L S_id (h', x') y₂ * ω.m y₂ y₁) * star (seqIso L S_id (hist, x) y₁))) =
        (if (fun t => (hist t).2) = o then (1 : ℂ) else 0) *
          (∑ y₁ : d, (∑ y₂ : d, seqIso L S_id (hist, x) y₂ * ω.m y₂ y₁) * star (seqIso L S_id (hist, x) y₁)) := fun x => by
      rw [Finset.sum_eq_single hist]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro x' _ hne; simp [Ne.symm hne]
        · simp
      · intro h' _ hne; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · simp
    simp_rw [hdiag]
    by_cases hEq : hist = hist₀
    · subst hEq
      simp only [↓reduceIte, one_mul, hist₀]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y₁ _ => ?_
      congr 1
      · refine Finset.sum_congr rfl fun y₂ _ => ?_
        congr 1
        simpa [S_id, U, hist₀] using hseq_entry L b g H_shift hH_eq (fun t => (0, o t)) x y₂
      · congr 1
        simpa [S_id, U, hist₀] using hseq_entry L b g H_shift hH_eq (fun t => (0, o t)) x y₁
    · simp only [hEq, ↓reduceIte]
      by_cases ho : (fun t => (hist t).2) = o
      · have hnot0 : ¬ ∀ t : Fin L, (hist t).1 = 0 := by
          intro hall; apply hEq; funext t
          exact Prod.ext (hall t) (congrFun ho t)
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [ho, ↓reduceIte, one_mul]
        refine Finset.sum_eq_zero fun y₁ _ => ?_
        have h0 := hseq_entry L b g H_shift hH_eq hist x y₁
        rw [ite_eq_right hnot0] at h0
        change _ * star (seqIso L S_id (hist, x) y₁) = 0
        rw [show seqIso L S_id (hist, x) y₁ = 0 from h0, star_zero, mul_zero]
      · simp [ho]
  refine (Finset.sum_congr rfl fun hist _ => houter hist).trans ?_
  rw [Finset.sum_eq_single hist₀]
  · simp only [↓reduceIte]
    have hphase : Complex.exp (Complex.I * (c_glob : ℂ)) ^ L *
        star (Complex.exp (Complex.I * (c_glob : ℂ)) ^ L) = 1 := by
      rw [star_pow, ← mul_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one, one_pow]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_mul]
    have hL : ∑ y₂ : d,
        Complex.exp (Complex.I * (c_glob : ℂ)) ^ L *
          trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₂ * ω.m y₂ y₁ *
          star (Complex.exp (Complex.I * (c_glob : ℂ)) ^ L *
            trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₁) =
        ∑ y₂ : d,
          trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₂ * ω.m y₂ y₁ *
            star (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₁) := by
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [star_mul']
      calc Complex.exp (Complex.I * (c_glob : ℂ)) ^ L *
              trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₂ * ω.m y₂ y₁ *
              (star (Complex.exp (Complex.I * (c_glob : ℂ)) ^ L) *
                star (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₁))
          = (Complex.exp (Complex.I * (c_glob : ℂ)) ^ L *
              star (Complex.exp (Complex.I * (c_glob : ℂ)) ^ L)) *
            (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₂ * ω.m y₂ y₁ *
              star (trajKraus F R lam L (fun t => (b t, g t, o t, fun _ => 0)) x y₁)) := by ring
        _ = _ := by rw [hphase, one_mul]
    rw [hL, ← Finset.sum_mul]
  · intro hist _ hne; simp [hne]
  · simp

/-- Classical pre-mixing + quantum POVM + classical post-sampling composite POVM. -/
def mixPostPOVM {Pre Mid Post d : Type} [Fintype Pre] [Fintype Mid] [Fintype Post]
    [Fintype d] [DecidableEq d]
    (μ : ProbDistribution Pre)
    (Λ : Pre → POVM Mid d)
    (K : Pre → Mid → ProbDistribution Post) : POVM (Pre × Mid × Post) d where
  mats p := ((μ p.1 : ℝ) * (K p.1 p.2.1 p.2.2 : ℝ)) • (Λ p.1).mats p.2.1
  nonneg p := by
    rw [HermitianMat.zero_le_iff, HermitianMat.mat_smul]
    exact (HermitianMat.zero_le_iff.mp ((Λ p.1).nonneg p.2.1)).smul
      (mul_nonneg (prob_nonneg μ p.1) (prob_nonneg (K p.1 p.2.1) p.2.2))
  normalized := by
    apply Subtype.ext
    change (∑ p : Pre × Mid × Post,
      ((μ p.1 : ℝ) * (K p.1 p.2.1 p.2.2 : ℝ)) • (Λ p.1).mats p.2.1).mat =
      (1 : HermitianMat d ℂ).mat
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (pre : Pre) (mid : Mid),
        ∑ post : Post, ((μ pre : ℝ) * (K pre mid post : ℝ)) • (Λ pre).mats mid =
          (μ pre : ℝ) • (Λ pre).mats mid := fun pre mid => by
      rw [← Finset.sum_smul, ← Finset.mul_sum, (K pre mid).normalized, mul_one]
    simp_rw [hinner, ← Finset.smul_sum, (Λ _).normalized, ← Finset.sum_smul, μ.normalized, one_smul]

lemma mixPostPOVM_measure {Pre Mid Post d : Type} [Fintype Pre] [Fintype Mid] [Fintype Post]
    [Fintype d] [DecidableEq d]
    (μ : ProbDistribution Pre) (Λ : Pre → POVM Mid d) (K : Pre → Mid → ProbDistribution Post)
    (ω : MState d) (p : Pre × Mid × Post) :
    ((mixPostPOVM μ Λ K).measure ω p : ℝ) =
      (μ p.1 : ℝ) * ((Λ p.1).measure ω p.2.1 : ℝ) * (K p.1 p.2.1 p.2.2 : ℝ) := by
  change Complex.re ((((μ p.1 : ℝ) * (K p.1 p.2.1 p.2.2 : ℝ)) • (Λ p.1).mats p.2.1).mat * ω.m).trace = _
  rw [HermitianMat.mat_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul]
  change ((μ p.1 : ℝ) * (K p.1 p.2.1 p.2.2 : ℝ)) * ((Λ p.1).measure ω p.2.1 : ℝ) = _
  ring

lemma mixPostPOVM_tvDist_le {Pre Mid Post d : Type} [Fintype Pre] [Fintype Mid] [Fintype Post]
    [Fintype d] [DecidableEq d]
    (μ : ProbDistribution Pre)
    (Λ₁ Λ₂ : Pre → POVM Mid d)
    (K₁ K₂ : Pre → Mid → ProbDistribution Post)
    (ω : MState d) {ε_Q ε_C : ℝ}
    (hQ : ∀ pre, tvDist ((Λ₁ pre).measure ω) ((Λ₂ pre).measure ω) ≤ ε_Q)
    (hC : ∀ pre mid, tvDist (K₁ pre mid) (K₂ pre mid) ≤ ε_C) :
    tvDist ((mixPostPOVM μ Λ₁ K₁).measure ω) ((mixPostPOVM μ Λ₂ K₂).measure ω) ≤ ε_Q + ε_C := by
  unfold tvDist
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mixPostPOVM_measure]
  have hpt : ∀ pre mid post,
      |(μ pre : ℝ) * ((Λ₁ pre).measure ω mid : ℝ) * (K₁ pre mid post : ℝ) -
       (μ pre : ℝ) * ((Λ₂ pre).measure ω mid : ℝ) * (K₂ pre mid post : ℝ)| ≤
      (μ pre : ℝ) * (|((Λ₁ pre).measure ω mid : ℝ) - ((Λ₂ pre).measure ω mid : ℝ)| * (K₁ pre mid post : ℝ) +
        ((Λ₂ pre).measure ω mid : ℝ) * |(K₁ pre mid post : ℝ) - (K₂ pre mid post : ℝ)|) := fun pre mid post => by
    have hrew :
        (μ pre : ℝ) * ((Λ₁ pre).measure ω mid : ℝ) * (K₁ pre mid post : ℝ) -
        (μ pre : ℝ) * ((Λ₂ pre).measure ω mid : ℝ) * (K₂ pre mid post : ℝ) =
        (μ pre : ℝ) * ((((Λ₁ pre).measure ω mid : ℝ) - ((Λ₂ pre).measure ω mid : ℝ)) * (K₁ pre mid post : ℝ) +
          ((Λ₂ pre).measure ω mid : ℝ) * ((K₁ pre mid post : ℝ) - (K₂ pre mid post : ℝ))) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (prob_nonneg μ pre)]
    refine mul_le_mul_of_nonneg_left ?_ (prob_nonneg μ pre)
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (prob_nonneg (K₁ pre mid) post),
      abs_of_nonneg (prob_nonneg ((Λ₂ pre).measure ω) mid)]
  have hpre : ∀ pre : Pre,
      (1 / 2 : ℝ) * ∑ mid : Mid, ∑ post : Post,
        |(μ pre : ℝ) * ((Λ₁ pre).measure ω mid : ℝ) * (K₁ pre mid post : ℝ) -
         (μ pre : ℝ) * ((Λ₂ pre).measure ω mid : ℝ) * (K₂ pre mid post : ℝ)| ≤
      (μ pre : ℝ) * (ε_Q + ε_C) := fun pre => by
    calc (1 / 2 : ℝ) * ∑ mid : Mid, ∑ post : Post, _
        ≤ (1 / 2 : ℝ) * ∑ mid : Mid, ∑ post : Post,
            (μ pre : ℝ) * (|((Λ₁ pre).measure ω mid : ℝ) - ((Λ₂ pre).measure ω mid : ℝ)| * (K₁ pre mid post : ℝ) +
              ((Λ₂ pre).measure ω mid : ℝ) * |(K₁ pre mid post : ℝ) - (K₂ pre mid post : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun mid _ => Finset.sum_le_sum fun post _ => hpt pre mid post)
            (by norm_num)
      _ = (μ pre : ℝ) * (tvDist ((Λ₁ pre).measure ω) ((Λ₂ pre).measure ω) +
            ∑ mid : Mid, ((Λ₂ pre).measure ω mid : ℝ) * tvDist (K₁ pre mid) (K₂ pre mid)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hnorm1 : ∀ mid : Mid, ∑ post : Post, (K₁ pre mid post : ℝ) = 1 := fun mid => (K₁ pre mid).normalized
          simp_rw [hnorm1, mul_one]
          unfold tvDist
          have hpull2 : ∑ mid : Mid, ((Λ₂ pre).measure ω mid : ℝ) *
                ((1 / 2 : ℝ) * ∑ post : Post, |(K₁ pre mid post : ℝ) - (K₂ pre mid post : ℝ)|) =
              (1 / 2 : ℝ) * ∑ mid : Mid, ((Λ₂ pre).measure ω mid : ℝ) *
                ∑ post : Post, |(K₁ pre mid post : ℝ) - (K₂ pre mid post : ℝ)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mid _ => by ring
          rw [hpull2]; ring
      _ ≤ (μ pre : ℝ) * (ε_Q + ∑ mid : Mid, ((Λ₂ pre).measure ω mid : ℝ) * ε_C) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hQ pre) (Finset.sum_le_sum fun mid _ =>
            mul_le_mul_of_nonneg_left (hC pre mid) (prob_nonneg ((Λ₂ pre).measure ω) mid)))
            (prob_nonneg μ pre)
      _ = (μ pre : ℝ) * (ε_Q + ε_C) := by
          rw [← Finset.sum_mul, ((Λ₂ pre).measure ω).normalized, one_mul]
  calc (1 / 2 : ℝ) * ∑ pre : Pre, ∑ mid : Mid, ∑ post : Post, _
      = ∑ pre : Pre, (1 / 2 : ℝ) * ∑ mid : Mid, ∑ post : Post, _ := by rw [Finset.mul_sum]
    _ ≤ ∑ pre : Pre, (μ pre : ℝ) * (ε_Q + ε_C) := Finset.sum_le_sum fun pre _ => hpre pre
    _ = ε_Q + ε_C := by rw [← Finset.sum_mul, μ.normalized, one_mul]

/-- Exact single-bit extra-coin distribution on `Qubit = Fin 2` for bin `bin` and odd count `J'`. -/
def extraCoinDist1 (k : ℕ) (bin : Fin (4 * k)) (J' : ℕ) : ProbDistribution Qubit :=
  ProbDistribution.mk'
    (fun c => extraCoinProb1 k bin J' c)
    (fun c => extraCoinProb1_nonneg k bin J' c)
    (extraCoinProb1_sum k bin J')

/-- Finite-precision `p`-bit dyadic-rounded extra-coin distribution on `Qubit`. -/
def roundExtraCoinDist1 (k : ℕ) (bin : Fin (4 * k)) (J' p : ℕ) : ProbDistribution Qubit :=
  roundCumProbDist (extraCoinDist1 k bin J') p

lemma roundExtraCoinDist1_tvDist_le (k : ℕ) (bin : Fin (4 * k)) (J' p : ℕ) :
    tvDist (roundExtraCoinDist1 k bin J' p) (extraCoinDist1 k bin J') ≤
      2 * (2 : ℝ) ^ (-(p : ℝ)) := by
  unfold roundExtraCoinDist1
  simpa using roundCumProbDist_tvDist_le (extraCoinDist1 k bin J') p

/-- Exact `L`-slot joint extra-coin distribution given `(b, o)`. -/
def exactExtraCoinDist (M k L : ℕ)
    (b : Fin L → Fin M → Fin (4 * k)) (o : Fin L → QubitVec (4 * k)) :
    ProbDistribution (Fin L → QubitVec M) :=
  probProdPi (fun t => probProdPi (fun i => extraCoinDist1 k (b t i) (oddCountersOfOutcome k (o t))))

/-- Finite-precision `p`-bit `L`-slot joint extra-coin distribution given `(b, o)`. -/
def roundExtraCoinDist (M k L p : ℕ)
    (b : Fin L → Fin M → Fin (4 * k)) (o : Fin L → QubitVec (4 * k)) :
    ProbDistribution (Fin L → QubitVec M) :=
  probProdPi (fun t => probProdPi (fun i => roundExtraCoinDist1 k (b t i) (oddCountersOfOutcome k (o t)) p))

lemma exactExtraCoinDist_apply (M k L : ℕ)
    (b : Fin L → Fin M → Fin (4 * k)) (o : Fin L → QubitVec (4 * k)) (ξ : Fin L → QubitVec M) :
    (exactExtraCoinDist M k L b o ξ : ℝ) =
      ∏ t : Fin L, extraCoinProb k (b t) (o t) (ξ t) := by
  unfold exactExtraCoinDist extraCoinProb
  rw [probProdPi_apply]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [probProdPi_apply]; rfl

lemma roundExtraCoinDist_tvDist_le (M k L p : ℕ)
    (b : Fin L → Fin M → Fin (4 * k)) (o : Fin L → QubitVec (4 * k)) :
    tvDist (roundExtraCoinDist M k L p b o) (exactExtraCoinDist M k L b o) ≤
      2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := by
  refine (tvDist_probProdPi_fin_le _ _).trans ?_
  have hslot : ∀ t : Fin L,
      tvDist (probProdPi fun i : Fin M => roundExtraCoinDist1 k (b t i) (oddCountersOfOutcome k (o t)) p)
             (probProdPi fun i : Fin M => extraCoinDist1 k (b t i) (oddCountersOfOutcome k (o t))) ≤
        2 * (M : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) := fun t => by
    refine (tvDist_probProdPi_fin_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => roundExtraCoinDist1_tvDist_le k (b t i) _ p).trans_eq ?_
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine (Finset.sum_le_sum fun t _ => hslot t).trans_eq ?_
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Uniform hash distribution on `Fin L → (Fin M → Fin (4k)) × QubitVec M` (exact fair coins when
    `k` is a power of 2!). -/
def unifHashDist (M k L : ℕ) (hk : 1 ≤ k) :
    ProbDistribution (Fin L → (Fin M → Fin (4 * k)) × QubitVec M) :=
  ProbDistribution.mk'
    (fun _ => ∏ _t : Fin L, ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹)
    (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    (by
      have h4k : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast (show 0 < 4 * k by omega)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin, show Fintype.card Qubit = 2 from rfl, Finset.prod_const, nsmul_eq_mul]
      push_cast
      rw [← mul_pow, ← mul_pow]
      have h1 : (4 * (k : ℝ) * 2) ^ M * (((4 * (k : ℝ)) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) = 1 := by
        rw [mul_pow]; field_simp [h4k.ne']
      rw [h1, one_pow])

/-- Equivalence decomposing `Fin L → SlotOutcome M k` into `(hash, binOutcomes, extraCoins)`. -/
def slotTrajEquiv (M k L : ℕ) :
    (Fin L → SlotOutcome M k) ≃
      (Fin L → (Fin M → Fin (4 * k)) × QubitVec M) ×
      (Fin L → QubitVec (4 * k)) ×
      (Fin L → QubitVec M) where
  toFun traj := (fun t => ((traj t).1, (traj t).2.1), fun t => (traj t).2.2.1, fun t => (traj t).2.2.2)
  invFun p t := ((p.1 t).1, (p.1 t).2, p.2.1 t, p.2.2 t)
  left_inv traj := funext fun t => rfl
  right_inv p := by rcases p with ⟨bg, o, ξ⟩; rfl

/-- Genuine finite-precision compiled `L`-slot CountSketch POVM on `d` using per-slot clean
    simulation unitaries `V_slot (b, g)` on workspace `W` and `p_coin`-bit extra coins. -/
def compMultiSlotPOVM {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (hk : 1 ≤ k) (p_coin : ℕ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ) :
    POVM (Fin L → SlotOutcome M k) d :=
  CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L)
    (mixPostPOVM
      (unifHashDist M k L hk)
      (fun bg =>
        let S_c : Fin L → Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
          fun t => compSlotIso k (V_slot (bg t).1 (bg t).2)
        isoPullbackPOVM (seqIso L S_c)
          (seqIso_isometry L S_c (fun t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2)))
          (projBinHistPOVM (W := W) (P := QubitVec (4 * k)) (d := d) L))
      (fun bg o => roundExtraCoinDist M k L p_coin (fun t => (bg t).1) o))

/-- **Master multi-slot compiled CountSketch TV bound:**
    If each slot's clean-simulation unitary `V_slot b g` approximates `unitaryEvol (H_shift b g) 1`
    to vector error `≤ ξ_slot` (with arbitrary reference), where `hashedSlotHam F R lam b g =
    H_shift b g + c_glob • 1`, then for EVERY state `ω : MState d`,
    `tvDist (compMultiSlotPOVM.measure ω) ((multiSlotPOVM F R lam hk L).measure ω) ≤ L * ξ_slot + 2 M L 2^(-p_coin)`. -/
theorem compMultiSlotPOVM_tvDist_le {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (F : HermitianMat d ℂ) (R : Fin M → HermitianMat d ℂ) (lam c_glob : ℝ)
    (hk : 1 ≤ k) (p_coin : ℕ)
    (H_shift : (Fin M → Fin (4 * k)) → QubitVec M → HermitianMat (QubitVec (4 * k) × d) ℂ)
    (hH_eq : ∀ b g, hashedSlotHam F R lam b g = H_shift b g + c_glob • 1)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    {ξ_slot : ℝ}
    (herr : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M)
      {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftWorkRef (ref := ref) (V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (H_shift b g) 1)) χ)‖ ≤ ξ_slot)
    (ω : MState d) :
    tvDist ((compMultiSlotPOVM (L := L) hk p_coin V_slot hV_slot).measure ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * ξ_slot + 2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  let Λ_comp_raw := mixPostPOVM
    (unifHashDist M k L hk)
    (fun bg =>
      let S_c : Fin L → Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
        fun t => compSlotIso k (V_slot (bg t).1 (bg t).2)
      isoPullbackPOVM (seqIso L S_c)
        (seqIso_isometry L S_c (fun t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2)))
        (projBinHistPOVM (W := W) (P := QubitVec (4 * k)) (d := d) L))
    (fun bg o => roundExtraCoinDist M k L p_coin (fun t => (bg t).1) o)
  let Λ_id_raw := mixPostPOVM
    (unifHashDist M k L hk)
    (fun bg =>
      let S_i : Fin L → Matrix ((W × QubitVec (4 * k)) × d) d ℂ :=
        fun t => idealSlotIso (W := W) k (unitaryEvol (H_shift (bg t).1 (bg t).2) 1)
      isoPullbackPOVM (seqIso L S_i)
        (seqIso_isometry L S_i (fun t => idealSlotIso_isometry k _ (unitaryEvol_unitary _ 1)))
        (projBinHistPOVM (W := W) (P := QubitVec (4 * k)) (d := d) L))
    (fun bg o => exactExtraCoinDist M k L (fun t => (bg t).1) o)
  have hid_eq : (CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L) Λ_id_raw).measure ω =
      (multiSlotPOVM F R lam hk L).measure ω := by
    ext traj
    rw [CostedBatchProtocol.reindexPOVM_measure, multiSlotPOVM_measure, multiSlotLaw_apply]
    dsimp only [Λ_id_raw]
    rw [mixPostPOVM_measure, exactExtraCoinDist_apply]
    have hbin := isoPullbackPOVM_idealSeq_eq_trajKraus (W := W) F R lam c_glob L
      (fun t => (traj t).1) (fun t => (traj t).2.1)
      (fun t => H_shift (traj t).1 (traj t).2.1) (fun t => hH_eq _ _) ω (fun t => (traj t).2.2.1)
    have htk : trajKraus F R lam L (fun t => ((traj t).1, (traj t).2.1, (traj t).2.2.1, fun _ => 0)) =
        trajKraus F R lam L traj := by
      clear hbin
      induction L with
      | zero => rfl
      | succ L' ih =>
          simp only [trajKraus]
          congr 1
          exact ih (fun t => traj t.castSucc)
    rw [htk] at hbin
    dsimp only [slotTrajEquiv]
    change (unifHashDist M k L hk (fun t => ((traj t).1, (traj t).2.1)) : ℝ) *
        ((isoPullbackPOVM (seqIso L (fun t => idealSlotIso (W := W) k (unitaryEvol (H_shift (traj t).1 (traj t).2.1) 1)))
          _ (projBinHistPOVM L)).measure ω (fun t => (traj t).2.2.1) : ℝ) *
        (∏ t : Fin L, extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2) = _
    rw [hbin]
    have hwt : (unifHashDist M k L hk (fun t => ((traj t).1, (traj t).2.1)) : ℝ) *
        (∏ t : Fin L, extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2) = trajWeight traj := by
      unfold unifHashDist trajWeight
      change (∏ _t : Fin L, ((4 * k : ℝ) ^ M)⁻¹ * ((2 : ℝ) ^ M)⁻¹) *
        (∏ t : Fin L, extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2) = _
      rw [← Finset.prod_mul_distrib]
    calc (unifHashDist M k L hk (fun t => ((traj t).1, (traj t).2.1)) : ℝ) *
          (trajKraus F R lam L traj * ω.m * (trajKraus F R lam L traj)ᴴ).trace.re *
          (∏ t : Fin L, extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2)
        = ((unifHashDist M k L hk (fun t => ((traj t).1, (traj t).2.1)) : ℝ) *
            (∏ t : Fin L, extraCoinProb k (traj t).1 (traj t).2.2.1 (traj t).2.2.2)) *
          (trajKraus F R lam L traj * ω.m * (trajKraus F R lam L traj)ᴴ).trace.re := by ring
      _ = _ := by rw [hwt]
  rw [← hid_eq]
  unfold compMultiSlotPOVM
  have hreidx :
      tvDist ((CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L) Λ_comp_raw).measure ω)
             ((CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L) Λ_id_raw).measure ω) =
      tvDist (Λ_comp_raw.measure ω) (Λ_id_raw.measure ω) := by
    unfold tvDist; congr 1
    exact Equiv.sum_comp (slotTrajEquiv M k L)
      (fun p => |(Λ_comp_raw.measure ω p : ℝ) - (Λ_id_raw.measure ω p : ℝ)|)
  change tvDist ((CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L) Λ_comp_raw).measure ω)
             ((CostedBatchProtocol.reindexPOVM (slotTrajEquiv M k L) Λ_id_raw).measure ω) ≤ _
  rw [hreidx]
  refine mixPostPOVM_tvDist_le _ _ _ _ _ ω (fun bg => ?_)
    (fun bg o => roundExtraCoinDist_tvDist_le M k L p_coin (fun t => (bg t).1) o)
  refine isoPullbackPOVM_tvDist_le _ _ _ _ _ ((L : ℝ) * ξ_slot) (fun ψ => ?_) ω
  have hsum := seqIso_vec_err L
    (fun t => compSlotIso k (V_slot (bg t).1 (bg t).2))
    (fun t => idealSlotIso (W := W) k (unitaryEvol (H_shift (bg t).1 (bg t).2) 1))
    (fun t => compSlotIso_isometry k _ (hV_slot (bg t).1 (bg t).2))
    (fun t => idealSlotIso_isometry k _ (unitaryEvol_unitary _ 1))
    (fun _ => ξ_slot)
    (fun t {ref} _ _ v hv =>
      compSlotIso_sub_idealSlotIso_vec_err k _ _ (herr (bg t).1 (bg t).2) v hv) ψ
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

end StinespringMultiSlot

/-! ## Section 3: Deterministic Parameter, Readout, Scale & Qubit Bounds -/

section SpaceParamBounds

lemma hashedZeta_ge : (2 : ℝ) ^ (-(58 : ℤ)) ≤ hashedZeta := le_rfl

lemma hashedCHash_le : hashedCHash ≤ (2 : ℝ) ^ (180 : ℕ) := by
  have hLam_le : hashedLambda ≤ (2 : ℝ) ^ (100 : ℕ) := le_rfl
  unfold hashedCHash
  refine max_le (by norm_num) ?_
  have h1 : hashedLambda + 1 ≤ (2 : ℝ) ^ (101 : ℕ) := by
    have : (2 : ℝ) ^ (100 : ℕ) + 1 ≤ (2 : ℝ) ^ (101 : ℕ) := by norm_num
    linarith
  have h2 : (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 ≤ (2 : ℝ) ^ (70 : ℕ) := by norm_num
  calc (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2
      ≤ (2 : ℝ) ^ (101 : ℕ) * (2 : ℝ) ^ (70 : ℕ) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ (180 : ℕ) := by norm_num

lemma pow_clog_two_le_two_mul {N : ℕ} (hN : 1 ≤ N) :
    2 ^ Nat.clog 2 N ≤ 2 * N := by
  by_cases h1 : N = 1
  · subst h1; simp
  · have hpos : 1 ≤ Nat.clog 2 N := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (Nat.clog 2 N - 1) < N :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hmul : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

lemma pow_clog_four_le_four_mul {N : ℕ} (hN : 1 ≤ N) :
    4 ^ Nat.clog 4 N ≤ 4 * N := by
  by_cases h1 : N = 1
  · subst h1; simp
  · have hpos : 1 ≤ Nat.clog 4 N := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 4 ^ (Nat.clog 4 N - 1) < N :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hmul : 4 ^ Nat.clog 4 N = 4 * 4 ^ (Nat.clog 4 N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

lemma clog_two_sq_le_two_mul (X : ℕ) : Nat.clog 2 (X ^ 2) ≤ 2 * X := by
  refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
  have hX : X ≤ 2 ^ X := Nat.lt_two_pow_self.le
  calc X ^ 2 ≤ (2 ^ X) ^ 2 := Nat.pow_le_pow_left hX 2
    _ = 2 ^ (2 * X) := by rw [← pow_mul, mul_comm]

lemma clog_two_lt_logb_add_one {N : ℕ} (hN : 1 ≤ N) :
    (Nat.clog 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) + 1 := by
  cases hc : Nat.clog 2 N with
  | zero =>
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hnn : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg one_lt_two hN1
      simp only [Nat.cast_zero]; linarith
  | succ k =>
      have hlt : 2 ^ k < N := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
      have hreal : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hlt.le
      have hk : (k : ℝ) ≤ Real.logb 2 (N : ℝ) := by
        have heq : (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        rw [heq]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hreal
      push_cast; linarith

lemma hashedStepU_le_uStar {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X) (k : ℕ) :
    hashedStepU_nat n K M q X W k ≤ hashedUStar n K M q X W ∧
    hashedUStar n K M q X W ≤ 1 / 32 := by
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ Nat.clog 2 (X ^ 2) := Nat.clog_pos one_lt_two (by nlinarith)
  have hr1 : 1 ≤ (mkHashedParams n K M q X W).r := by
    dsimp only [mkHashedParams]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hu_pos : 0 < hashedUStar n K M q X W := by
    unfold hashedUStar; have : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
    positivity
  have hu_le32 : hashedUStar n K M q X W ≤ 1 / 32 := by
    have hsq : (hashedUStar n K M q X W) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      unfold hashedUStar
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      have hr1r : (1 : ℝ) ≤ ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
      rw [show (1 / 32 : ℝ) ^ 2 = 1 / 1024 by norm_num]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    nlinarith [sq_nonneg (hashedUStar n K M q X W - 1 / 32)]
  refine ⟨?_, hu_le32⟩
  unfold hashedStepU_nat
  dsimp only
  split_ifs with hk
  · unfold hashedStepU
    dsimp only
    split_ifs
    · have h1 : (2 : ℝ) ^ (-((mkHashedParams n K M q X W).g : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
      nlinarith
    · have h1 : (2 : ℝ) ^ (-(((mkHashedParams n K M q X W).g - 1 - (k - 1) / (mkHashedParams n K M q X W).s : ℕ) : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
      nlinarith
  · exact le_rfl

lemma hashedStepSlots_le {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ (M : ℝ)) (k : ℕ) :
    (hashedStepSlots n K M q X W k : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) := by
  have hu := hashedStepU_le_uStar (n := n) (K := K) (W := W) hM hq hX k
  have hu_nn : 0 ≤ hashedStepU_nat n K M q X W k := by
    unfold hashedStepU_nat; dsimp only; split_ifs
    · unfold hashedStepU; dsimp only; split_ifs <;> unfold hashedUStar <;> positivity
    · unfold hashedUStar; positivity
  have hu_le1 : hashedStepU_nat n K M q X W k ≤ 1 := hu.1.trans (hu.2.trans (by norm_num))
  have hu2_le1 : (hashedStepU_nat n K M q X W k) ^ 2 ≤ 1 := by nlinarith
  have hkb1 : (1 : ℝ) ≤ (hashedStepBins n K M q X W k : ℝ) := by
    exact_mod_cast hashedStepBins_pos n K M q X W k
  have harg_le : W * (hashedStepU_nat n K M q X W k) ^ 2 /
      (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ)) ≤ (2 : ℝ) ^ (53 : ℕ) * (M : ℝ) := by
    have hnum : W * (hashedStepU_nat n K M q X W k) ^ 2 ≤ (M : ℝ) := by nlinarith
    have hden : 32 * (2 : ℝ) ^ (-(58 : ℤ)) ≤ 32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ) := by
      have hz := hashedZeta_ge
      have h32z : 32 * (2 : ℝ) ^ (-(58 : ℤ)) ≤ 32 * hashedZeta := by linarith
      have h32p : 0 ≤ 32 * hashedZeta := by have := hashedZeta_pos; positivity
      nlinarith
    calc W * (hashedStepU_nat n K M q X W k) ^ 2 /
          (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ))
        ≤ (M : ℝ) / (32 * (2 : ℝ) ^ (-(58 : ℤ))) :=
          div_le_div₀ (Nat.cast_nonneg M) hnum (by positivity) hden
      _ = (2 : ℝ) ^ (53 : ℕ) * (M : ℝ) := by ring
  unfold hashedStepSlots hashedStepPow4
  set N := ⌈W * (hashedStepU_nat n K M q X W k) ^ 2 /
      (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ))⌉₊
  by_cases hN0 : N = 0
  · rw [hN0]; simp only [Nat.clog_zero_right, pow_zero, Nat.cast_one]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) by norm_num]
  · have hpow : (4 ^ Nat.clog 4 N : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast pow_clog_four_le_four_mul (by omega : 1 ≤ N)
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ (53 : ℕ) * (M : ℝ) + 1 := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ W * (hashedStepU_nat n K M q X W k) ^ 2 /
        (32 * hashedZeta * (hashedStepBins n K M q X W k : ℝ)) by
          have := hashedZeta_pos; positivity)
      linarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h4 : 4 * ((2 : ℝ) ^ (53 : ℕ) * (M : ℝ) + 1) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) := by
      have : (4 : ℝ) * (2 : ℝ) ^ (53 : ℕ) + 4 ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      nlinarith
    push_cast at hpow ⊢; linarith

lemma hashedStepU_inv_le {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1)) :
    (hashedStepU n K M q X W k)⁻¹ ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3 := by
  let hp := mkHashedParams n K M q X W
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hr1 : 1 ≤ hp.r := by
    dsimp only [hp, mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hu_star_pos : 0 < hashedUStar n K M q X W := by
    unfold hashedUStar
    have hrpos : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
    positivity
  have h2g_le : (2 : ℝ) ^ hp.g ≤ 2 * (X : ℝ) ^ 2 := by
    have hnat : 2 ^ hp.g ≤ 2 * X ^ 2 := pow_clog_two_le_two_mul (by nlinarith : 1 ≤ X ^ 2)
    exact_mod_cast hnat
  have hg_le_2X : (hp.g : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast clog_two_sq_le_two_mul X
  have hu_star_inv : (hashedUStar n K M q X W)⁻¹ ≤ (2 : ℝ) ^ (21 : ℕ) * (q : ℝ) * (X : ℝ) := by
    unfold hashedUStar
    rw [one_div, inv_inv]
    have hrad : 32768 * (hp.r : ℝ) ≤ ((2 : ℝ) ^ (21 : ℕ) * (q : ℝ) * (X : ℝ)) ^ 2 := by
      have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
        dsimp only [hp, mkHashedParams]; push_cast; ring
      rw [hr_eq]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hq_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hX_sq : (X : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
      calc 32768 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ))
          ≤ 32768 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (2 * (X : ℝ))) := by gcongr
        _ = (32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2) * (q : ℝ) * (X : ℝ) := by ring
        _ ≤ ((2 : ℝ) ^ (21 : ℕ)) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
            have hc : 32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2 ≤ ((2 : ℝ) ^ (21 : ℕ)) ^ 2 := by norm_num
            have h1 : (q : ℝ) * (X : ℝ) ≤ (q : ℝ) ^ 2 * (X : ℝ) ^ 2 :=
              mul_le_mul hq_sq hX_sq (by positivity) (by positivity)
            calc (32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2) * (q : ℝ) * (X : ℝ)
                = (32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2) * ((q : ℝ) * (X : ℝ)) := by ring
              _ ≤ ((2 : ℝ) ^ (21 : ℕ)) ^ 2 * ((q : ℝ) ^ 2 * (X : ℝ) ^ 2) :=
                  mul_le_mul hc h1 (by positivity) (by positivity)
              _ = _ := by ring
        _ = ((2 : ℝ) ^ (21 : ℕ) * (q : ℝ) * (X : ℝ)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans (by rw [Real.sqrt_sq (by positivity)])
  have hge : (2 : ℝ) ^ (-(hp.g : ℤ)) * hashedUStar n K M q X W ≤ hashedStepU n K M q X W k := by
    unfold hashedStepU
    split_ifs
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_right ?_ hu_star_pos.le
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
      exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hlo_pos : 0 < (2 : ℝ) ^ (-(hp.g : ℤ)) * hashedUStar n K M q X W := by positivity
  calc (hashedStepU n K M q X W k)⁻¹
      ≤ ((2 : ℝ) ^ (-(hp.g : ℤ)) * hashedUStar n K M q X W)⁻¹ := inv_anti₀ hlo_pos hge
    _ = (2 : ℝ) ^ hp.g * (hashedUStar n K M q X W)⁻¹ := by
        rw [mul_inv, zpow_neg, zpow_natCast, inv_inv]
    _ ≤ (2 * (X : ℝ) ^ 2) * ((2 : ℝ) ^ (21 : ℕ) * (q : ℝ) * (X : ℝ)) :=
        mul_le_mul h2g_le hu_star_inv (inv_nonneg.mpr hu_star_pos.le) (by positivity)
    _ = (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3 := by ring

/-- Deterministic upper bound on every readout coordinate `|S.stepReadout k out i| ≤ 2^50 M q X^3`. -/
lemma hashedStepReadout_abs_le {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hW0 : 0 ≤ W) (hWM : W ≤ (M : ℝ))
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hD_ge : ∀ i, R' i ^ 2 ≤ D' i)
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1))
    (out : (hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge).StepOut k.val) (i : Fin M) :
    |(hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge).stepReadout k out i| ≤
      (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3 := by
  let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
  let hp := mkHashedParams n K M q X W
  let Lk := hashedStepSlots n K M q X W k.val
  have hLk_pos : 1 ≤ Lk := hashedStepSlots_pos n K M q X W k.val
  have hLk_posR : (0 : ℝ) < (Lk : ℝ) := by exact_mod_cast hLk_pos
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hr1 : 1 ≤ hp.r := by
    dsimp only [hp, mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hs_pos : 0 < hp.s := (WUP.InfoGain.rotStep_bounds hr1 (by norm_num) (by norm_num)).1
  have hB_pos : 0 < hp.B := Nat.ceil_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hashedLambda_ge1)
    (by exact_mod_cast hs_pos))
  have hBnat_pos : 0 < S.B_nat k.val := by
    unfold StateIndepFeedbackSpec.B_nat; split_ifs
    · exact Nat.mul_pos hs_pos hB_pos
    · exact hB_pos
  have hBnat_posR : (0 : ℝ) < (S.B_nat k.val : ℝ) := Nat.cast_pos.mpr hBnat_pos
  have hu_pos : 0 < S.u k := S.hu_pos k
  have hcard_filt : (Finset.univ.filter (fun q' : Fin (S.S_shot k.val) => S.shotCoord k.val q' = i)).card = Lk := by
    have hbij : (Finset.univ.filter (fun q' : Fin (S.S_shot k.val) => S.shotCoord k.val q' = i)).card =
        (Finset.univ : Finset (Fin Lk)).card := by
      refine Finset.card_bij (fun q' hq' => by
        have h1 : ((S.shotEquiv k.val).symm q').1 = i := (Finset.mem_filter.mp hq').2
        exact ((S.shotEquiv k.val).symm q').2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro q₁ hq₁ q₂ hq₂ heq
        exact (S.shotEquiv k.val).symm.injective
          (Sigma.ext ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) (heq_of_eq heq))
      · intro t _
        refine ⟨(S.shotEquiv k.val) ⟨i, t⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change ((S.shotEquiv k.val).symm ((S.shotEquiv k.val) ⟨i, t⟩)).1 = i; simp⟩
        · dsimp only; rw [Equiv.symm_apply_apply]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hinner : ∀ l : Fin (S.B_nat k.val),
      |(1 / Real.sqrt (S.N_cnt k.val i : ℝ)) *
        ∑ q' ∈ Finset.univ.filter (fun q' : Fin (S.S_shot k.val) => S.shotCoord k.val q' = i),
          (WUP.InfoGain.signVal (out l q').1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2)| ≤
      2 * Real.sqrt (Lk : ℝ) := fun l => by
    have hN : (S.N_cnt k.val i : ℝ) = (Lk : ℝ) := rfl
    rw [hN, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le : |∑ q' ∈ Finset.univ.filter (fun q' : Fin (S.S_shot k.val) => S.shotCoord k.val q' = i),
        (WUP.InfoGain.signVal (out l q').1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2)| ≤
        (Lk : ℝ) * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ q' : Fin (S.S_shot k.val),
          |WUP.InfoGain.signVal (out l q').1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2| ≤ 2 := fun q' => by
        have hs1 : |WUP.InfoGain.signVal (out l q').1| = 1 := by
          cases (out l q').1 <;> simp [WUP.InfoGain.signVal]
        have hc1 : |WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2| ≤ 1 :=
          abs_le.mpr (WUP.InfoGain.cellMidpoint_mem_Icc (S.hM_shot k.val q') (out l q').2)
        linarith [abs_add_le (WUP.InfoGain.signVal (out l q').1)
          (WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2)]
      refine (Finset.sum_le_sum fun q' _ => hterm q').trans_eq ?_
      rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]
    calc (1 / Real.sqrt (Lk : ℝ)) * |∑ q' ∈ _, _|
        ≤ (1 / Real.sqrt (Lk : ℝ)) * ((Lk : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * Real.sqrt (Lk : ℝ) := by
          have hrt : 0 < Real.sqrt (Lk : ℝ) := Real.sqrt_pos.mpr hLk_posR
          have hsq : Real.sqrt (Lk : ℝ) * Real.sqrt (Lk : ℝ) = (Lk : ℝ) := Real.mul_self_sqrt hLk_posR.le
          field_simp [hrt.ne']; linarith
  have hread_le : |S.stepReadout k out i| ≤ Real.sqrt (Lk : ℝ) * (S.u k)⁻¹ := by
    unfold StateIndepFeedbackSpec.stepReadout
    have hd1 : S.d_mult k i = 1 := rfl
    rw [hd1, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_l : |∑ l : Fin (S.B_nat k.val),
        (1 / Real.sqrt (S.N_cnt k.val i : ℝ)) *
          ∑ q' ∈ Finset.univ.filter (fun q' : Fin (S.S_shot k.val) => S.shotCoord k.val q' = i),
            (WUP.InfoGain.signVal (out l q').1 + WUP.InfoGain.cellMidpoint (S.M_shot k.val q') (out l q').2)| ≤
        (S.B_nat k.val : ℝ) * (2 * Real.sqrt (Lk : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun l _ => hinner l).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 1 / (2 * S.u k * (S.B_nat k.val : ℝ)) * |∑ l : Fin (S.B_nat k.val), _|
        ≤ 1 / (2 * S.u k * (S.B_nat k.val : ℝ)) * ((S.B_nat k.val : ℝ) * (2 * Real.sqrt (Lk : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_l (by positivity)
      _ = Real.sqrt (Lk : ℝ) * (S.u k)⁻¹ := by
          field_simp [hu_pos.ne', hBnat_posR.ne']
  have hrtLk : Real.sqrt (Lk : ℝ) ≤ (2 : ℝ) ^ (28 : ℕ) * (M : ℝ) := by
    have hL := hashedStepSlots_le (n := n) (K := K) (W := W) hM hq hX hW0 hWM k.val
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hrad : (Lk : ℝ) ≤ ((2 : ℝ) ^ (28 : ℕ) * (M : ℝ)) ^ 2 := by
      calc (Lk : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) := hL
        _ ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) ^ 2 := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) by positivity]
        _ = ((2 : ℝ) ^ (28 : ℕ) * (M : ℝ)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans (by rw [Real.sqrt_sq (by positivity)])
  have hu_inv : (S.u k)⁻¹ ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3 :=
    hashedStepU_inv_le hM hq hX k
  calc |S.stepReadout k out i|
      ≤ Real.sqrt (Lk : ℝ) * (S.u k)⁻¹ := hread_le
    _ ≤ ((2 : ℝ) ^ (28 : ℕ) * (M : ℝ)) * ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) :=
        mul_le_mul hrtLk hu_inv (inv_nonneg.mpr hu_pos.le) (by positivity)
    _ = (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3 := by ring

/-- Upper bound on the CountSketch slot block-encoding scale `α_slot` whenever past readings
    obey `|yp j i| ≤ 2^50 M q X^3`. -/
lemma hashedAlphaSlot_le {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (k : Fin ((mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1))
    (yp : Fin k.val → Fin M → ℝ)
    (hyp : ∀ j i, |yp j i| ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :
    let hp := mkHashedParams n K M q X W
    let uk := hashedStepU n K M q X W k
    let Lk := hashedStepSlots n K M q X W k.val
    let lam : ℝ := 2 * uk / Real.sqrt (Lk : ℝ)
    let y_ext : Fin (hp.g * hp.s + 1) → Fin M → ℝ :=
      fun j i => if hj : j.val < k.val then yp ⟨j.val, hj⟩ i else 0
    let cHat : Fin M → ℝ := WUP.InfoGain.pathPred (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) y_ext k
    let w : Fin M → ℝ := fun i => if k.val = 0 then 0 else 64 * uk ^ 2 * (cHat i - 1 / 4)
    (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam) ≤
      (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
  intro hp uk Lk lam y_ext cHat w
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hgr : hp.g ≤ hp.r := by dsimp only [hp, mkHashedParams]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr1 : 1 ≤ hp.r := le_trans hg1 hgr
  have hs_le : (hp.s : ℝ) ≤ 1024 * (hp.r : ℝ) := by
    have h1 := (WUP.InfoGain.rotStep_bounds hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2.2
    change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1; linarith
  have h2s_le : 2 * (hp.s : ℝ) ≤ (2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ) := by
    have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
      dsimp only [hp, mkHashedParams]; push_cast; ring
    have hg_le : (hp.g : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast clog_two_sq_le_two_mul X
    calc 2 * (hp.s : ℝ) ≤ 2 * (1024 * (hp.r : ℝ)) := by linarith
      _ = 2048 * 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by rw [hr_eq]; ring
      _ ≤ 2048 * 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (2 * (X : ℝ)) := by gcongr
      _ = (4096 * 18 * (2 : ℝ) ^ (20 : ℕ)) * (q : ℝ) * (X : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ) := by
          have hc : 4096 * 18 * (2 : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ (37 : ℕ) := by norm_num
          gcongr
  have hu_le : uk ≤ 1 / 32 := by
    have h1 := hashedStepU_le_uStar (n := n) (K := K) (W := W) hM hq hX k.val
    have hnat : hashedStepU_nat n K M q X W k.val = uk := by
      unfold hashedStepU_nat; simp only [k.isLt, ↓reduceDIte]; rfl
    rw [hnat] at h1; exact h1.1.trans h1.2
  have hu_nn : 0 ≤ uk := by
    unfold uk hashedStepU; split_ifs <;> unfold hashedUStar <;> positivity
  have hlam_le : lam ≤ 1 := by
    dsimp only [lam]
    have hLk1 : (1 : ℝ) ≤ Real.sqrt (Lk : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hashedStepSlots_pos n K M q X W k.val)
    calc 2 * uk / Real.sqrt (Lk : ℝ) ≤ 2 * uk := div_le_self (by positivity) hLk1
      _ ≤ 1 := by linarith
  have hw_le : ∀ i : Fin M, |w i| + lam ≤ (2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
    intro i
    dsimp only [w]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, abs_zero, zero_add]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have h1 : (1 : ℝ) ≤ (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
        have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
        nlinarith [mul_le_mul hq2 hX4 zero_le_one (by positivity)]
      calc lam ≤ 1 := hlam_le
        _ ≤ (2 : ℝ) ^ (88 : ℕ) * ((M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4) := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) := by norm_num
            nlinarith
        _ = _ := by ring
    · simp only [hk0, ↓reduceIte]
      have hsched := WUP.InfoGain.circular_rotation_schedule hp.r hp.g (1 / 2) hg1 hgr (by norm_num) (by norm_num)
      have hl1 : ∑ j ∈ Finset.univ.filter (· < k), |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| ≤
          2 * (hp.s : ℝ) := (hsched.2.1 k (Nat.pos_of_ne_zero hk0)).2.2.2.2.2.2.2.2
      have hcHat_le : |cHat i| ≤ (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        unfold cHat WUP.InfoGain.pathPred
        calc |∑ j ∈ Finset.univ.filter (· < k), _|
            ≤ ∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| * |y_ext j i| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => abs_mul _ _)
          _ ≤ ∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j| *
                  ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) := by
              refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have hlt : j.val < k.val := (Finset.mem_filter.mp hj).2
              dsimp only [y_ext]; simp only [hlt, ↓reduceDIte]; exact hyp ⟨j.val, hlt⟩ i
          _ = (∑ j ∈ Finset.univ.filter (· < k),
                |WUP.InfoGain.pathCoeff (WUP.InfoGain.rotp hp.r hp.g (1 / 2)) k j|) *
              ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (hp.s : ℝ)) * ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right hl1 (by positivity)
          _ ≤ ((2 : ℝ) ^ (37 : ℕ) * (q : ℝ) * (X : ℝ)) * ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_right h2s_le (by positivity)
          _ = (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by ring
      have h64u2 : 64 * uk ^ 2 ≤ 1 := by nlinarith
      have hwi : |64 * uk ^ 2 * (cHat i - 1 / 4)| ≤ |cHat i| + 1 / 4 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have htri : |cHat i - 1 / 4| ≤ |cHat i| + 1 / 4 := by
          have := abs_sub (cHat i) (1 / 4); rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this
        have hnn : 0 ≤ |cHat i - 1 / 4| := abs_nonneg _
        nlinarith
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have h1 : (1 : ℝ) ≤ (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hq1
        have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
        nlinarith [mul_le_mul hq2 hX4 zero_le_one (by positivity)]
      have hpow87 : (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 + 2 ≤
          (2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by norm_num
        nlinarith
      linarith
  calc (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + lam)
      ≤ (1 / 2 : ℝ) * ∑ _i : Fin M, ((2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hw_le i) (by norm_num)
    _ = (1 / 2 : ℝ) * ((M : ℝ) * ((2 : ℝ) ^ (88 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 4)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by ring

/-- Upper bound on `M_cell` for `hashedFeedbackSpec` when `W = M / (j_t + 1)`. -/
lemma hashedMCell_le {n K M q X : ℕ} (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (j_t : Fin X)
    (k : Fin ((mkHashedParams n K M q X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).g *
      (mkHashedParams n K M q X ((M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ))).s + 1)) :
    let W : ℝ := (M : ℝ) / ((j_t.val + 1 : ℕ) : ℝ)
    (max 1 ⌈Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) /
      ((hashedStepU_nat n K M q X W k.val) ^ 2 * W))⌉₊ : ℝ) ≤
      (2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4 := by
  intro W
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hW0 : 0 < W := by dsimp only [W]; positivity
  have hWM : W ≤ (M : ℝ) := div_le_self (Nat.cast_nonneg M) (by exact_mod_cast (show 1 ≤ j_t.val + 1 by omega))
  have hMW : (M : ℝ) / W = ((j_t.val + 1 : ℕ) : ℝ) := by
    dsimp only [W]; field_simp [hMposR.ne']
  have hjt_le : ((j_t.val + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast j_t.isLt
  have hLk := hashedStepSlots_le (n := n) (K := K) (W := W) hM hq hX hW0.le hWM k.val
  have hnat : hashedStepU_nat n K M q X W k.val = hashedStepU n K M q X W k := by
    have hlt : k.val < (mkHashedParams n K M q X W).g * (mkHashedParams n K M q X W).s + 1 := k.isLt
    unfold hashedStepU_nat; dsimp only; exact dite_eq_left hlt
  have hu_inv := hashedStepU_inv_le (n := n) (K := K) (W := W) hM hq hX k
  have hu_pos : 0 < hashedStepU n K M q X W k := by
    have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
    have hg1 : 1 ≤ Nat.clog 2 (X ^ 2) := Nat.clog_pos one_lt_two (by nlinarith)
    have hr1 : 1 ≤ (mkHashedParams n K M q X W).r := by
      dsimp only [mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
    have hr_pos : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
    have : 0 < hashedUStar n K M q X W := by unfold hashedUStar; positivity
    unfold hashedStepU; dsimp only; split_ifs <;> positivity
  have hrt_le : Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) /
      ((hashedStepU_nat n K M q X W k.val) ^ 2 * W)) ≤
      (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4 := by
    rw [hnat]
    have hrew : (M : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) /
        ((hashedStepU n K M q X W k) ^ 2 * W) =
        ((M : ℝ) / W) * (hashedStepSlots n K M q X W k.val : ℝ) * ((hashedStepU n K M q X W k)⁻¹) ^ 2 := by
      field_simp [hW0.ne', hu_pos.ne']
    rw [hrew, hMW]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega)
    have hrad : ((j_t.val + 1 : ℕ) : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) *
        ((hashedStepU n K M q X W k)⁻¹) ^ 2 ≤
        ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) ^ 2 := by
      calc ((j_t.val + 1 : ℕ) : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) *
            ((hashedStepU n K M q X W k)⁻¹) ^ 2
          ≤ (X : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) ^ 2 := by
            have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv 2
            exact mul_le_mul (mul_le_mul hjt_le hLk (Nat.cast_nonneg _) (by positivity))
              hsq (sq_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (100 : ℕ) * (M : ℝ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 7 := by ring
        _ ≤ (2 : ℝ) ^ (100 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 8 := by
            have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
            have hX8 : (X : ℝ) ^ 7 ≤ (X : ℝ) ^ 8 := by
              rw [pow_succ]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) X) 7]
            gcongr
        _ = ((2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hrad).trans (by rw [Real.sqrt_sq (by positivity)])
  have hceil : (⌈Real.sqrt ((M : ℝ) * (hashedStepSlots n K M q X W k.val : ℝ) /
      ((hashedStepU_nat n K M q X W k.val) ^ 2 * W))⌉₊ : ℝ) ≤
      (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4 + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le.trans (by linarith)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega)
    have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
    have h250 : (1 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
    nlinarith [mul_le_mul hM1 hq1 zero_le_one (by positivity),
      mul_le_mul h250 hX4 zero_le_one (by positivity)]
  refine max_le (by linarith) ?_
  linarith

/-- Key bin-count bound: `4 * hashedStepBins ≤ 8 * k_bins_ub + 8 * g_X` (ZERO `n, K` blowup!). -/
lemma hashedStepBins_four_le_ub {n K M k_q X : ℕ} {W : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X) (k : ℕ) :
    let q : ℕ := 2 ^ k_q
    let g_X : ℕ := Nat.clog 2 (X ^ 2)
    let k_bins_ub : ℕ := 2 ^ Nat.clog 2
      (n * K + Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star *
        (q : ℝ) * ((g_X : ℝ) + 1))))
    (4 * hashedStepBins n K M q X W k : ℝ) ≤ 8 * (k_bins_ub : ℝ) + 8 * (g_X : ℝ) := by
  intro q g_X k_bins_ub
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ g_X := Nat.clog_pos one_lt_two (by nlinarith)
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; simpa [q] using this
  have hr1 : 1 ≤ (mkHashedParams n K M q X W).r := by
    dsimp only [mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hu_star_pos : 0 < hashedUStar n K M q X W := by
    unfold hashedUStar; have : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
    positivity
  have hu_inv_bound : 1 / hashedUStar n K M q X W ≤
      hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1) := by
    unfold hashedUStar hashedFeedbackRateSpec_of_feedbackInfo hashedCStar
    rw [one_div_one_div]
    have hr1r : (1 : ℝ) ≤ ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
    have hsqrt_le : Real.sqrt (32768 * ((mkHashedParams n K M q X W).r : ℝ)) ≤
        32768 * ((mkHashedParams n K M q X W).r : ℝ) := by
      have h1 : (1 : ℝ) ≤ 32768 * ((mkHashedParams n K M q X W).r : ℝ) := by linarith
      calc Real.sqrt (32768 * ((mkHashedParams n K M q X W).r : ℝ))
          ≤ Real.sqrt ((32768 * ((mkHashedParams n K M q X W).r : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 32768 * ((mkHashedParams n K M q X W).r : ℝ) := Real.sqrt_sq (by linarith)
    refine hsqrt_le.trans ?_
    dsimp only [mkHashedParams]; push_cast
    have hg_nn : (0 : ℝ) ≤ (g_X : ℝ) := Nat.cast_nonneg _
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hstep_inv_le : 1 / hashedStepU_nat n K M q X W k ≤
      (2 : ℝ) ^ g_X * (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1)) := by
    have hge : (2 : ℝ) ^ (-(g_X : ℤ)) * hashedUStar n K M q X W ≤ hashedStepU_nat n K M q X W k := by
      unfold hashedStepU_nat; dsimp only
      split_ifs with hk
      · unfold hashedStepU; dsimp only
        split_ifs
        · exact le_rfl
        · refine mul_le_mul_of_nonneg_right ?_ hu_star_pos.le
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
      · have h1 : (2 : ℝ) ^ (-(g_X : ℤ)) ≤ 1 := by
          rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by norm_num)
        nlinarith
    have hlo_pos : 0 < (2 : ℝ) ^ (-(g_X : ℤ)) * hashedUStar n K M q X W := by positivity
    calc 1 / hashedStepU_nat n K M q X W k
        ≤ 1 / ((2 : ℝ) ^ (-(g_X : ℤ)) * hashedUStar n K M q X W) :=
          one_div_le_one_div_of_le hlo_pos hge
      _ = (2 : ℝ) ^ g_X * (1 / hashedUStar n K M q X W) := by
          rw [one_div, mul_inv, zpow_neg, zpow_natCast, inv_inv, one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left hu_inv_bound (by positivity)
  have hu_nat_pos : 0 < hashedStepU_nat n K M q X W k := by
    unfold hashedStepU_nat; dsimp only; split_ifs
    · unfold hashedStepU; dsimp only; split_ifs <;> positivity
    · exact hu_star_pos
  have hlog_le : Real.logb 2 (1 / hashedStepU_nat n K M q X W k) ≤
      (g_X : ℝ) + Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1)) := by
    have hCpos : 0 < hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1) := by
      have := hashedFeedbackRateSpec_of_feedbackInfo.hC_star; positivity
    calc Real.logb 2 (1 / hashedStepU_nat n K M q X W k)
        ≤ Real.logb 2 ((2 : ℝ) ^ g_X * (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1))) :=
          Real.logb_le_logb_of_le one_lt_two (by positivity) hstep_inv_le
      _ = Real.logb 2 ((2 : ℝ) ^ g_X) +
            Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1)) :=
          Real.logb_mul (by positivity) hCpos.ne'
      _ = (g_X : ℝ) + Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hceil_le : Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k)) ≤
      g_X + Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1))) := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact hlog_le.trans (add_le_add le_rfl (Nat.le_ceil _))
  set a := n * K + Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k))
  set b := n * K + Nat.ceil (Real.logb 2 (hashedFeedbackRateSpec_of_feedbackInfo.C_star * (q : ℝ) * ((g_X : ℝ) + 1)))
  have ha1 : 1 ≤ a := by
    have : 1 ≤ n * K := Nat.mul_pos hn hK; omega
  have hab : a ≤ b + g_X := by omega
  have hb_le : b ≤ k_bins_ub := Nat.le_pow_clog one_lt_two b
  have hbins_le : hashedStepBins n K M q X W k ≤ 2 * k_bins_ub + 2 * g_X := by
    have h1 : hashedStepBins n K M q X W k ≤ 2 * a := pow_clog_two_le_two_mul ha1
    omega
  have h4 : 4 * hashedStepBins n K M q X W k ≤ 8 * k_bins_ub + 8 * g_X := by omega
  exact_mod_cast h4

/-- Scaling identity `unitaryEvol (c • H) t = unitaryEvol H (c * t)`. -/
lemma unitaryEvol_smul_eq {d : Type} [Fintype d] [DecidableEq d]
    (H : HermitianMat d ℂ) (c t : ℝ) :
    unitaryEvol (c • H) t = unitaryEvol H (c * t) := by
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := d)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := d)
  let _ : NormedAlgebra ℝ (Matrix d d ℂ) := NormedAlgebra.restrictScalars ℝ ℂ _
  let g : ℝ → Matrix d d ℂ := fun s => unitaryEvol H (c * s)
  have hg0 : g 0 = 1 := by simp [g, mul_zero, unitaryEvol_zero]
  have hgd : ∀ s : ℝ, HasDerivAt g (((-Complex.I) • (c • H).mat) * g s) s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ => c * r) c s := by
      simpa [mul_one] using (hasDerivAt_id s).const_mul c
    have hcomp : HasDerivAt g (c • (((-Complex.I) • H.mat) * unitaryEvol H (c * s))) s :=
      (hasDerivAt_unitaryEvol H (c * s)).scomp s hlin
    refine hcomp.congr_deriv ?_
    ext a b
    simp only [Matrix.smul_apply, Matrix.mul_apply, HermitianMat.mat_smul, smul_eq_mul,
      Complex.real_smul, Finset.mul_sum, g]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact (unitaryEvol_unique_of_hasDerivAt (c • H) hg0 hgd t).symm

/-- If `U_Q ∈ U(A × d)` is an exact zero-block encoding of a Hermitian operator `Q`, then
    `conjHerm Q 1 ≤ 1` (`Q^2 ≤ I`). -/
lemma conjHerm_one_le_of_blockEnc {A d : Type} [Fintype A] [DecidableEq A] [Zero A]
    [Fintype d] [DecidableEq d]
    (U_Q : Matrix (A × d) (A × d) ℂ) (hUQ : U_Q ∈ Matrix.unitaryGroup (A × d) ℂ)
    (Q : HermitianMat d ℂ) (hQ_zb : zeroBlock U_Q = Q.mat) :
    conjHerm Q 1 ≤ 1 := by
  rw [HermitianMat.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨((1 : HermitianMat d ℂ) - conjHerm Q 1).H, fun v => ?_⟩
  have hU'U : U_Qᴴ * U_Q = 1 := (Matrix.mem_unitaryGroup_iff').mp hUQ
  have hQ2 : (conjHerm Q 1).mat = Q.matᴴ * Q.mat := by
    change Q.mat * (1 : Matrix d d ℂ) * Q.mat = Q.matᴴ * Q.mat
    rw [Matrix.mul_one, Q.H.eq]
  have htot : ∑ a : A, ∑ x : d,
      star ((∑ y : d, U_Q (a, x) (0, y) * v y)) * (∑ y : d, U_Q (a, x) (0, y) * v y) =
      star v ⬝ᵥ v := by
    have hpt : ∀ (a : A) (x : d),
        star (∑ y : d, U_Q (a, x) (0, y) * v y) * (∑ y : d, U_Q (a, x) (0, y) * v y) =
        ∑ y₁ : d, ∑ y₂ : d, (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂) := by
      intro a x; rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by rw [star_mul']; ring
    simp_rw [hpt]
    have hreord :
        ∑ a : A, ∑ x : d, ∑ y₁ : d, ∑ y₂ : d,
          (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂) =
        ∑ y₁ : d, ∑ y₂ : d,
          (∑ a : A, ∑ x : d, star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂) := by
      trans ∑ y₁ : d, ∑ a : A, ∑ x : d, ∑ y₂ : d,
          (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂)
      · rw [Finset.sum_comm]
        trans ∑ a : A, ∑ y₁ : d, ∑ x : d, ∑ y₂ : d,
            (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂)
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun y₁ _ => ?_
        trans ∑ y₂ : d, ∑ a : A, ∑ x : d,
            (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂)
        · trans ∑ a : A, ∑ y₂ : d, ∑ x : d,
              (star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) * (star (v y₁) * v y₂)
          · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
    rw [hreord]
    have hunit : ∀ y₁ y₂ : d,
        (∑ a : A, ∑ x : d, star (U_Q (a, x) (0, y₁)) * U_Q (a, x) (0, y₂)) =
        if y₁ = y₂ then 1 else 0 := fun y₁ y₂ => by
      have hv := congrFun₂ hU'U (0, y₁) (0, y₂)
      rw [Matrix.mul_apply, Fintype.sum_prod_type] at hv
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using hv
    simp_rw [hunit]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single y₁]
    · simp
    · intro y₂ _ hne; simp [Ne.symm hne]
    · simp
  have hzero : ∑ x : d,
      star ((∑ y : d, U_Q (0, x) (0, y) * v y)) * (∑ y : d, U_Q (0, x) (0, y) * v y) =
      star v ⬝ᵥ ((conjHerm Q 1).mat *ᵥ v) := by
    rw [hQ2]
    have hpt : ∀ x : d, ∑ y : d, U_Q (0, x) (0, y) * v y = (Q.mat *ᵥ v) x := fun x => by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy := congrFun₂ hQ_zb x y
      simp only [zeroBlock_apply] at hxy; rw [hxy]
    simp_rw [hpt]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hL : ∑ x : d, star (∑ y : d, Q.mat x y * v y) * ∑ y : d, Q.mat x y * v y =
        ∑ y₁ : d, ∑ x : d, ∑ y₂ : d, star (v y₁) * (star (Q.mat x y₁) * Q.mat x y₂ * v y₂) := by
      trans ∑ x : d, ∑ y₁ : d, ∑ y₂ : d, star (v y₁) * (star (Q.mat x y₁) * Q.mat x y₂ * v y₂)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => by rw [star_mul']; ring
      · exact Finset.sum_comm
    rw [hL]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    trans ∑ y₂ : d, ∑ x : d, star (v y₁) * (star (Q.mat x y₁) * Q.mat x y₂ * v y₂)
    · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : star v ⬝ᵥ (((1 : HermitianMat d ℂ) - conjHerm Q 1).mat *ᵥ v) =
      ∑ a ∈ Finset.univ.erase (0 : A), ∑ x : d,
        star (∑ y : d, U_Q (a, x) (0, y) * v y) * (∑ y : d, U_Q (a, x) (0, y) * v y) := by
    have hsub : ((1 : HermitianMat d ℂ) - conjHerm Q 1).mat *ᵥ v = v - (conjHerm Q 1).mat *ᵥ v := by
      rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub, dotProduct_sub, ← htot, ← hzero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : A))]
    ring
  rw [hdiff]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun x _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj]
  exact_mod_cast Complex.normSq_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- Filtered effects `R'_i = filteredEffect Q (E i)`, `D'_i = (1/2) • R'_i` satisfy
    `0 ≤ conjHerm Q (E i) ≤ 1` and `R'_i ^ 2 ≤ D'_i` directly from `filteredEffectBlockEnc`. -/
lemma filteredEffect_bounds_of_blockEnc {M t : ℕ} {A d : Type} [NeZero M]
    [Fintype A] [DecidableEq A] [Zero A] [Fintype d] [DecidableEq d]
    (hM : 1 ≤ M)
    (E : Fin M → HermitianMat d ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (U_E U_Ec : Fin M → Matrix (A × d) (A × d) ℂ)
    (hUE : ∀ i, U_E i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUEc : ∀ i, U_Ec i ∈ Matrix.unitaryGroup (A × d) ℂ)
    (hUE_zb : ∀ i, zeroBlock (U_E i) = (E i).mat)
    (hUEc_zb : ∀ i, zeroBlock (U_Ec i) = (1 - E i).mat) :
    let P : HermitianMat d ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let Q : HermitianMat d ℂ := hermPow (1 - P) t
    let R' : Fin M → HermitianMat d ℂ := fun i => filteredEffect Q (E i)
    let D' : Fin M → HermitianMat d ℂ := fun i => (1 / 2 : ℝ) • R' i
    (∀ i, 0 ≤ conjHerm Q (E i) ∧ conjHerm Q (E i) ≤ 1) ∧
    (∀ i, R' i ^ 2 ≤ D' i) := by
  intro P Q R' D'
  obtain ⟨_, U_Q, _, _, hUQ_be, _⟩ := filteredEffectBlockEnc (t := t) hM E U_E U_Ec hUE hUEc hUE_zb hUEc_zb
  have hUQ_zb : zeroBlock U_Q = Q.mat := by
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hUQ_be.2)
    simpa [Complex.ofReal_one, one_smul] using h0.symm
  have hQ1 : conjHerm Q 1 ≤ 1 := conjHerm_one_le_of_blockEnc U_Q hUQ_be.1 Q hUQ_zb
  have hQEQ : ∀ i, 0 ≤ conjHerm Q (E i) ∧ conjHerm Q (E i) ≤ 1 := fun i => by
    refine ⟨?_, (conj_herm_le Q (E i) 1 (hE1 i)).trans hQ1⟩
    have h0 : conjHerm Q 0 = 0 := by apply Subtype.ext; change Q.mat * (0 : Matrix d d ℂ) * Q.mat = 0; simp
    rw [← h0]; exact conj_herm_le Q 0 (E i) (hE0 i)
  refine ⟨hQEQ, fun i => ?_⟩
  have hop := effect_half_op_bounds (fun j => conjHerm Q (E j)) (fun j => (hQEQ j).1) (fun j => (hQEQ j).2) i
  have hR_eq : (1 / 2 : ℝ) • conjHerm Q (E i) = R' i := by apply Subtype.ext; rfl
  have hD_eq : (1 / 4 : ℝ) • conjHerm Q (E i) = D' i := by
    dsimp only [D']; rw [← hR_eq, smul_smul]; norm_num
  rw [← hR_eq, ← hD_eq]
  exact hop.2.2.2

/-- Total shot-count bounds for `mkHashedParams`:
    `1 ≤ B_total`, `B_total ≤ C_hash * q^2 * (g_X + 1)^3`, and `B_total ≤ 2^185 * q^2 * X^3`. -/
lemma hashedTotalShots_bounds {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X) :
    let hp := mkHashedParams n K M q X W
    let B_total : ℕ := (hp.g + 1) * hp.s * hp.B
    1 ≤ B_total ∧
    (B_total : ℝ) ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 ∧
    (B_total : ℝ) ≤ (2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3 := by
  intro hp B_total
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ hp.g := Nat.clog_pos one_lt_two (by nlinarith)
  have hr1 : 1 ≤ hp.r := by
    dsimp only [hp, mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hs_bds := WUP.InfoGain.rotStep_bounds hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hs1 : 1 ≤ hp.s := hs_bds.1
  have hs_le : (hp.s : ℝ) ≤ 1024 * (hp.r : ℝ) := by
    have h1 := hs_bds.2.2; change (hp.s : ℝ) ≤ 512 * ((hp.r : ℝ) / (1 / 2)) at h1; linarith
  have hB1 : 1 ≤ hp.B := by
    dsimp only [hp, mkHashedParams]
    exact Nat.ceil_pos.mpr (mul_pos (lt_of_lt_of_le zero_lt_one hashedLambda_ge1) (by exact_mod_cast hs1))
  have hBt1 : 1 ≤ B_total := Nat.mul_pos (Nat.mul_pos (by omega) hs1) hB1
  have hB_le : (hp.B : ℝ) ≤ (hashedLambda + 1) * (hp.s : ℝ) := by
    have hceil : (hp.B : ℝ) ≤ hashedLambda * (hp.s : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by have := hashedLambda_ge1; positivity)).le
    have hs1r : (1 : ℝ) ≤ (hp.s : ℝ) := by exact_mod_cast hs1
    linarith
  have hCh_bd : (B_total : ℝ) ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by
    dsimp only [B_total]; push_cast
    have hΛ1 : 0 ≤ hashedLambda + 1 := by linarith [hashedLambda_ge1]
    have hC_ge : (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 ≤ hashedCHash := le_max_right _ _
    have hr_eq : (hp.r : ℝ) = 18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (hp.g : ℝ) := by
      dsimp only [hp, mkHashedParams]; push_cast; ring
    calc ((hp.g : ℝ) + 1) * (hp.s : ℝ) * (hp.B : ℝ)
        ≤ ((hp.g : ℝ) + 1) * (hp.s : ℝ) * ((hashedLambda + 1) * (hp.s : ℝ)) := by gcongr
      _ = (hashedLambda + 1) * ((hp.g : ℝ) + 1) * (hp.s : ℝ) ^ 2 := by ring
      _ ≤ (hashedLambda + 1) * ((hp.g : ℝ) + 1) * (1024 * (hp.r : ℝ)) ^ 2 := by gcongr
      _ = (hashedLambda + 1) * (1024 * 18 * (2 : ℝ) ^ (20 : ℕ)) ^ 2 *
            (q : ℝ) ^ 2 * (((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2) := by rw [hr_eq]; ring
      _ ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by
          have hcub : ((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2 ≤ ((hp.g : ℝ) + 1) ^ 3 := by
            have hgn : 0 ≤ (hp.g : ℝ) := Nat.cast_nonneg _; nlinarith
          calc _ ≤ hashedCHash * (q : ℝ) ^ 2 * (((hp.g : ℝ) + 1) * (hp.g : ℝ) ^ 2) := by gcongr
            _ ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := by have := hashedCHash_ge1; gcongr
  have hpoly_bd : (B_total : ℝ) ≤ (2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3 := by
    have hg_le : (hp.g : ℝ) + 1 ≤ 3 * (X : ℝ) := by
      have h1 : (hp.g : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast clog_two_sq_le_two_mul X
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
    have hcub : ((hp.g : ℝ) + 1) ^ 3 ≤ 27 * (X : ℝ) ^ 3 := by
      calc ((hp.g : ℝ) + 1) ^ 3 ≤ (3 * (X : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hg_le 3
        _ = 27 * (X : ℝ) ^ 3 := by ring
    calc (B_total : ℝ) ≤ hashedCHash * (q : ℝ) ^ 2 * ((hp.g : ℝ) + 1) ^ 3 := hCh_bd
      _ ≤ (2 : ℝ) ^ (180 : ℕ) * (q : ℝ) ^ 2 * (27 * (X : ℝ) ^ 3) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hashedCHash_le (sq_nonneg _)) hcub (by positivity) (by positivity)
      _ = (27 * (2 : ℝ) ^ (180 : ℕ)) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3 := by ring
      _ ≤ (2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3 := by
          have hc : (27 * (2 : ℝ) ^ (180 : ℕ)) ≤ (2 : ℝ) ^ (185 : ℕ) := by norm_num
          gcongr
  exact ⟨hBt1, hCh_bd, hpoly_bd⟩

/-- When `0 < ξ_stage < 1`, `L_stage := paperLog (max 2 (M * X * q / ξ_stage))` satisfies
    `13 ≤ L_stage`, `L_stage = log₂ (M * X * q / ξ_stage)`, and bounds all individual logs. -/
lemma stageLog_bounds {M k_q X : ℕ} {ξ_stage : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let q : ℕ := 2 ^ k_q
    let R : ℝ := (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage
    let L_stage : ℝ := paperLog (max 2 R)
    13 ≤ L_stage ∧
    L_stage = Real.logb 2 R ∧
    Real.logb 2 (M : ℝ) ≤ L_stage ∧
    Real.logb 2 (X : ℝ) ≤ L_stage ∧
    Real.logb 2 (q : ℝ) ≤ L_stage ∧
    Real.logb 2 (1 / ξ_stage) ≤ L_stage ∧
    (Nat.clog 2 (X ^ 2) : ℝ) ≤ 2 * L_stage + 1 := by
  intro q R L_stage
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    exact_mod_cast (show 2 ≤ q by dsimp only [q]; omega)
  have hX4096 : (4096 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    exact_mod_cast (show 4096 ≤ X by omega)
  have hR_ge : (2 : ℝ) ^ (13 : ℕ) ≤ R := by
    dsimp only [R]
    rw [le_div_iff₀ hξ]
    have h1 : (2 : ℝ) ^ (13 : ℕ) ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) := by
      have : (2 : ℝ) ^ (13 : ℕ) = 1 * 4096 * 2 := by norm_num
      nlinarith [mul_le_mul hM1 hX4096 (by norm_num) (by positivity)]
    nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hmax : max 2 R = R := max_eq_right (le_trans (by norm_num) hR_ge)
  have hlogR_ge : (13 : ℝ) ≤ Real.logb 2 R := by
    have h13 : (13 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (13 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
    rw [h13]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hR_ge
  have hL_eq : L_stage = Real.logb 2 R := by
    dsimp only [L_stage]; rw [hmax]; unfold paperLog; exact max_eq_right (by linarith)
  have h13 : 13 ≤ L_stage := by rw [hL_eq]; exact hlogR_ge
  have hM_le : (M : ℝ) ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hξ]
    have : (1 : ℝ) ≤ (X : ℝ) * (q : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (M : ℝ))]
  have hX_le : (X : ℝ) ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hξ]
    have : (1 : ℝ) ≤ (M : ℝ) * (q : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (X : ℝ))]
  have hq_le : (q : ℝ) ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ hξ]
    have : (1 : ℝ) ≤ (M : ℝ) * (X : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (q : ℝ))]
  have hinv_le : 1 / ξ_stage ≤ R := by
    dsimp only [R]; rw [div_le_div_iff_of_pos_right hξ]
    have : (1 : ℝ) ≤ (M : ℝ) * (X : ℝ) := by nlinarith
    nlinarith
  have hlogM : Real.logb 2 (M : ℝ) ≤ L_stage := by
    rw [hL_eq]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hM_le
  have hlogX : Real.logb 2 (X : ℝ) ≤ L_stage := by
    rw [hL_eq]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hX_le
  have hlogq : Real.logb 2 (q : ℝ) ≤ L_stage := by
    rw [hL_eq]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hq_le
  have hloginv : Real.logb 2 (1 / ξ_stage) ≤ L_stage := by
    rw [hL_eq]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) hinv_le
  have hclogX : (Nat.clog 2 (X ^ 2) : ℝ) ≤ 2 * L_stage + 1 := by
    have hX2_pos : 1 ≤ X ^ 2 := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
      nlinarith
    have h1 := clog_two_lt_logb_add_one hX2_pos
    rw [Nat.cast_pow, Real.logb_pow] at h1
    push_cast at h1; linarith
  exact ⟨h13, hL_eq, hlogM, hlogX, hlogq, hloginv, hclogX⟩

/-- Helper natural-number exponential domination: `67 * (k + 1) ≤ 2 ^ k` for all `k ≥ 13`. -/
lemma mul67_succ_le_two_pow : ∀ k : ℕ, 13 ≤ k → 67 * (k + 1) ≤ 2 ^ k := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hrec := ih (by omega)
      have hpow : 2 ^ (13 + (m + 1)) = 2 * 2 ^ (13 + m) := by
        rw [show 13 + (m + 1) = (13 + m) + 1 by omega, pow_succ, mul_comm]
      omega

/-- Total shot count `(g + 1) * s * B` for `mkHashedParams`. -/
def hashedBTotal (n K M q X : ℕ) (W : ℝ) : ℕ :=
  let hp := mkHashedParams n K M q X W
  (hp.g + 1) * hp.s * hp.B

/-- Uniform oblivious-AA step count `r_slot` for CountSketch slot clean simulation. -/
def hashedRSlot (M q X : ℕ) : ℕ :=
  max 1 ⌈2 * ((2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4)⌉₊

/-- Per-slot clean-simulation error tolerance `ξ_slot`. -/
def hashedXiSlot (n K M q X : ℕ) (W ξ_stage : ℝ) : ℝ :=
  ξ_stage / (3 * (hashedBTotal n K M q X W : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)))

/-- Uniform Taylor truncation degree `m_slot` for CountSketch slot clean simulation. -/
def hashedMSlot (n K M q X : ℕ) (W ξ_stage : ℝ) : ℕ :=
  ⌈2 * Real.logb 2 (4 * (hashedRSlot M q X : ℝ) / hashedXiSlot n K M q X W ξ_stage)⌉₊

/-- Dyadic rounding bit precision `p_coin` for extra CountSketch coin flips. -/
def hashedPCoin (n K M q X : ℕ) (W ξ_stage : ℝ) : ℕ :=
  ⌈Real.logb 2 (6 * (hashedBTotal n K M q X W : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage)⌉₊

/-- Dyadic rounding bit precision `p_cell` for uniform offset-cell draws. -/
def hashedPCell (n K M q X : ℕ) (W ξ_stage : ℝ) : ℕ :=
  ⌈Real.logb 2 (3 * (hashedBTotal n K M q X W : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
    ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage)⌉₊

/-- Concrete simulation and rounding parameter bounds for `0 < ξ_stage < 1`:
    gives `0 < ξ_slot < 1`, `r_slot ≤ 2^89 M^2 q^2 X^4`, `m_slot ≤ 66 L_stage`,
    `Nat.clog 2 (m_slot + 2) ≤ L_stage`, `counterBits m_slot ≤ L_stage`,
    `p_coin ≤ 25 L_stage`, `p_cell ≤ 32 L_stage`, and the two dyadic rounding error inequalities. -/
lemma hashedSimParams_bounds {n K M k_q X : ℕ} {W ξ_stage : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    (0 < hashedXiSlot n K M (2 ^ k_q) X W ξ_stage ∧ hashedXiSlot n K M (2 ^ k_q) X W ξ_stage < 1) ∧
    (hashedRSlot M (2 ^ k_q) X : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (M : ℝ) ^ 2 * ((2 ^ k_q : ℕ) : ℝ) ^ 2 * (X : ℝ) ^ 4 ∧
    (hashedMSlot n K M (2 ^ k_q) X W ξ_stage : ℝ) ≤
      66 * paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) ∧
    (Nat.clog 2 (hashedMSlot n K M (2 ^ k_q) X W ξ_stage + 2) : ℝ) ≤
      paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) ∧
    (counterBits (hashedMSlot n K M (2 ^ k_q) X W ξ_stage) : ℝ) ≤
      paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) ∧
    (hashedPCoin n K M (2 ^ k_q) X W ξ_stage : ℝ) ≤
      25 * paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) ∧
    (hashedPCell n K M (2 ^ k_q) X W ξ_stage : ℝ) ≤
      32 * paperLog (max 2 ((M : ℝ) * (X : ℝ) * ((2 ^ k_q : ℕ) : ℝ) / ξ_stage)) ∧
    (2 : ℝ) ^ (-(hashedPCoin n K M (2 ^ k_q) X W ξ_stage : ℝ)) ≤
      ξ_stage / (6 * (hashedBTotal n K M (2 ^ k_q) X W : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ))) ∧
    (2 : ℝ) ^ (-(hashedPCell n K M (2 ^ k_q) X W ξ_stage : ℝ)) ≤
      ξ_stage / (3 * (hashedBTotal n K M (2 ^ k_q) X W : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * ((2 ^ k_q : ℕ) : ℝ) * (X : ℝ) ^ 4)) := by
  let q : ℕ := 2 ^ k_q
  let hp := mkHashedParams n K M q X W
  let B_total : ℕ := hashedBTotal n K M q X W
  let L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
  let α_ub : ℝ := (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4
  let r_slot : ℕ := hashedRSlot M q X
  let ξ_slot : ℝ := hashedXiSlot n K M q X W ξ_stage
  let m_slot : ℕ := hashedMSlot n K M q X W ξ_stage
  let p_coin : ℕ := hashedPCoin n K M q X W ξ_stage
  let p_cell : ℕ := hashedPCell n K M q X W ξ_stage
  change (0 < ξ_slot ∧ ξ_slot < 1) ∧
    (r_slot : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 ∧
    (m_slot : ℝ) ≤ 66 * L_stage ∧
    (Nat.clog 2 (m_slot + 2) : ℝ) ≤ L_stage ∧
    (counterBits m_slot : ℝ) ≤ L_stage ∧
    (p_coin : ℝ) ≤ 25 * L_stage ∧
    (p_cell : ℝ) ≤ 32 * L_stage ∧
    (2 : ℝ) ^ (-(p_coin : ℝ)) ≤ ξ_stage / (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ))) ∧
    (2 : ℝ) ^ (-(p_cell : ℝ)) ≤ ξ_stage / (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
      ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4))
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hBt := hashedTotalShots_bounds (n := n) (K := K) (W := W) hM hq2 hX
  have hL := stageLog_bounds hM hkq hX hξ hξ1
  set R : ℝ := (M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); exact_mod_cast (show 1 ≤ X by omega)
  have hBt1 : (1 : ℝ) ≤ (B_total : ℝ) := by exact_mod_cast hBt.1
  have hinv1 : (1 : ℝ) ≤ 1 / ξ_stage := (one_le_div hξ).mpr hξ1.le
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hξs_pos : 0 < ξ_slot := by dsimp only [ξ_slot, hashedXiSlot]; positivity
  have hξs_lt1 : ξ_slot < 1 := by
    dsimp only [ξ_slot, hashedXiSlot]; rw [div_lt_one (by positivity)]
    have hden : (1 : ℝ) ≤ 3 * (B_total : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) := by
      have h256 : (1 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      nlinarith [mul_le_mul h256 hM1 zero_le_one (by positivity)]
    linarith
  have hα_ge1 : (1 : ℝ) ≤ α_ub := by
    dsimp only [α_ub]
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
      have a := one_le_pow₀ hM1 (n := 2)
      have b := one_le_pow₀ hq1 (n := 2)
      have c := one_le_pow₀ hX1 (n := 4)
      nlinarith [mul_le_mul a b zero_le_one (by positivity)]
    have h287 : (1 : ℝ) ≤ (2 : ℝ) ^ (87 : ℕ) := by norm_num
    nlinarith
  have hr_le : (r_slot : ℝ) ≤ (2 : ℝ) ^ (89 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
    have hceil : (⌈2 * α_ub⌉₊ : ℝ) ≤ 2 * α_ub + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hmax_le : (r_slot : ℝ) ≤ max 1 (2 * α_ub + 1) := by
      dsimp only [r_slot, hashedRSlot]; push_cast; exact max_le (le_max_left _ _) (hceil.trans (le_max_right _ _))
    have h1 : max 1 (2 * α_ub + 1) = 2 * α_ub + 1 := max_eq_right (by linarith)
    rw [h1] at hmax_le
    refine hmax_le.trans ?_
    dsimp only [α_ub]
    have h288 : (2 : ℝ) * (2 : ℝ) ^ (87 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 + 1 ≤
        (2 : ℝ) ^ (89 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
      have hmul : (1 : ℝ) ≤ (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
        have a := one_le_pow₀ hM1 (n := 2)
        have b := one_le_pow₀ hq1 (n := 2)
        have c := one_le_pow₀ hX1 (n := 4)
        nlinarith [mul_le_mul a b zero_le_one (by positivity)]
      have hcoef : (2 : ℝ) ^ (89 : ℕ) - 2 * (2 : ℝ) ^ (87 : ℕ) = (2 : ℝ) ^ (88 : ℕ) := by norm_num
      have h288_1 : (1 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ) := by norm_num
      nlinarith
    linarith
  have hL13 : 13 ≤ L_stage := hL.1
  have hL_eq : L_stage = Real.logb 2 R := hL.2.1
  have hlog_pow_helper : ∀ (A : ℝ) (c d : ℕ), 0 < A → A ≤ (2 : ℝ) ^ c * R ^ d →
      Real.logb 2 A ≤ (c : ℝ) + (d : ℝ) * L_stage := by
    intro A c d hA hle
    calc Real.logb 2 A ≤ Real.logb 2 ((2 : ℝ) ^ c * R ^ d) := Real.logb_le_logb_of_le one_lt_two hA hle
      _ = Real.logb 2 ((2 : ℝ) ^ c) + Real.logb 2 (R ^ d) := Real.logb_mul (by positivity) (by positivity)
      _ = (c : ℝ) + (d : ℝ) * Real.logb 2 R := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow]
      _ = (c : ℝ) + (d : ℝ) * L_stage := by rw [← hL_eq]
  have harg_m : 4 * (r_slot : ℝ) / ξ_slot ≤ (2 : ℝ) ^ (334 : ℕ) * R ^ 7 := by
    have hrew : 4 * (r_slot : ℝ) / ξ_slot =
        12 * (r_slot : ℝ) * (B_total : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * (1 / ξ_stage) := by
      dsimp only [ξ_slot, hashedXiSlot]; field_simp [hξ.ne']; ring
    rw [hrew]
    have hR7 : R ^ 7 = (M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7 := by
      dsimp only [R]; rw [div_eq_mul_inv]; ring
    have hM37 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 7 := pow_le_pow_right₀ hM1 (by omega)
    have hq47 : (q : ℝ) ^ 4 ≤ (q : ℝ) ^ 7 := pow_le_pow_right₀ hq1 (by omega)
    have hinv17 : (1 / ξ_stage) ≤ (1 / ξ_stage) ^ 7 := le_self_pow₀ hinv1 (by omega)
    have hpow330 : (2 : ℝ) ^ (89 : ℕ) * (2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (56 : ℕ) = (2 : ℝ) ^ (330 : ℕ) := by
      rw [← pow_add, ← pow_add]
    calc 12 * (r_slot : ℝ) * (B_total : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * (1 / ξ_stage)
        ≤ 12 * ((2 : ℝ) ^ (89 : ℕ) * (M : ℝ) ^ 2 * (q : ℝ) ^ 2 * (X : ℝ) ^ 4) *
            ((2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3) *
            ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) * (1 / ξ_stage) := by gcongr; exact hBt.2.2
      _ = 12 * ((2 : ℝ) ^ (89 : ℕ) * (2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (56 : ℕ)) *
            ((M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 4 * (1 / ξ_stage)) := by ring
      _ = (12 * (2 : ℝ) ^ (330 : ℕ)) * ((M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 4 * (1 / ξ_stage)) := by rw [hpow330]
      _ ≤ (2 : ℝ) ^ (334 : ℕ) * ((M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7) := by
          have hc : 12 * (2 : ℝ) ^ (330 : ℕ) ≤ (2 : ℝ) ^ (334 : ℕ) := by
            calc 12 * (2 : ℝ) ^ (330 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) * (2 : ℝ) ^ (330 : ℕ) := by
                  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ (334 : ℕ) := by rw [← pow_add]
          have hpow : (M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 4 * (1 / ξ_stage) ≤
              (M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7 := by gcongr
          exact mul_le_mul hc hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (334 : ℕ) * R ^ 7 := by rw [hR7]
  have hr_pos_R : (0 : ℝ) < (r_slot : ℝ) := by
    have : 1 ≤ r_slot := le_max_left _ _; exact_mod_cast this
  have hlog_m : Real.logb 2 (4 * (r_slot : ℝ) / ξ_slot) ≤ 334 + 7 * L_stage := by
    simpa using hlog_pow_helper _ 334 7 (by positivity) harg_m
  have hm_le : (m_slot : ℝ) ≤ 66 * L_stage := by
    have hlog_nn : 0 ≤ 2 * Real.logb 2 (4 * (r_slot : ℝ) / ξ_slot) := by
      have hge1 : 1 ≤ 4 * (r_slot : ℝ) / ξ_slot := by
        rw [one_le_div hξs_pos]
        have : (1 : ℝ) ≤ (r_slot : ℝ) := by exact_mod_cast (le_max_left 1 ⌈2 * α_ub⌉₊)
        linarith
      exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two hge1)
    have hceil : (m_slot : ℝ) ≤ 2 * Real.logb 2 (4 * (r_slot : ℝ) / ξ_slot) + 1 := by
      change (⌈2 * Real.logb 2 (4 * (r_slot : ℝ) / ξ_slot)⌉₊ : ℝ) ≤ _
      exact (Nat.ceil_lt_add_one hlog_nn).le
    linarith [hL13]
  have hclog_m : (Nat.clog 2 (m_slot + 2) : ℝ) ≤ L_stage := by
    set k0 : ℕ := ⌊L_stage⌋₊
    have hk0_ge13 : 13 ≤ k0 := Nat.le_floor (by exact_mod_cast hL13)
    have hL_lt : L_stage < (k0 : ℝ) + 1 := Nat.lt_floor_add_one L_stage
    have hm2_R : ((m_slot + 2 : ℕ) : ℝ) ≤ ((67 * (k0 + 1) : ℕ) : ℝ) := by
      push_cast; linarith [hL13]
    have hm2_N : m_slot + 2 ≤ 67 * (k0 + 1) := by exact_mod_cast hm2_R
    have hle_pow : m_slot + 2 ≤ 2 ^ k0 := hm2_N.trans (mul67_succ_le_two_pow k0 hk0_ge13)
    have hcl : Nat.clog 2 (m_slot + 2) ≤ k0 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle_pow
    exact (Nat.cast_le.mpr hcl).trans (Nat.floor_le (by linarith [hL13]))
  have hcnt_m : (counterBits m_slot : ℝ) ≤ L_stage := by
    have hmono : counterBits m_slot ≤ Nat.clog 2 (m_slot + 2) := Nat.clog_mono_right 2 (by omega)
    exact (Nat.cast_le.mpr hmono).trans hclog_m
  have harg_coin : 6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage ≤
      (2 : ℝ) ^ (244 : ℕ) * R ^ 3 := by
    have hR3 : R ^ 3 = (M : ℝ) ^ 3 * (X : ℝ) ^ 3 * (q : ℝ) ^ 3 * (1 / ξ_stage) ^ 3 := by
      dsimp only [R]; rw [div_eq_mul_inv]; ring
    have hM23 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM1 (by omega)
    have hq23 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := pow_le_pow_right₀ hq1 (by omega)
    have hinv13 : (1 / ξ_stage) ≤ (1 / ξ_stage) ^ 3 := le_self_pow₀ hinv1 (by omega)
    have hpow241 : (2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (56 : ℕ) = (2 : ℝ) ^ (241 : ℕ) := by rw [← pow_add]
    calc 6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage
        = 6 * (B_total : ℝ) * (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) ^ 2 * (1 / ξ_stage) := by ring
      _ ≤ 6 * ((2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3) * (2 : ℝ) ^ (56 : ℕ) *
            (M : ℝ) ^ 2 * (1 / ξ_stage) := by gcongr; exact hBt.2.2
      _ = 6 * ((2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (56 : ℕ)) *
            ((M : ℝ) ^ 2 * (X : ℝ) ^ 3 * (q : ℝ) ^ 2 * (1 / ξ_stage)) := by ring
      _ = (6 * (2 : ℝ) ^ (241 : ℕ)) * ((M : ℝ) ^ 2 * (X : ℝ) ^ 3 * (q : ℝ) ^ 2 * (1 / ξ_stage)) := by rw [hpow241]
      _ ≤ (2 : ℝ) ^ (244 : ℕ) * ((M : ℝ) ^ 3 * (X : ℝ) ^ 3 * (q : ℝ) ^ 3 * (1 / ξ_stage) ^ 3) := by
          have hc : 6 * (2 : ℝ) ^ (241 : ℕ) ≤ (2 : ℝ) ^ (244 : ℕ) := by
            calc 6 * (2 : ℝ) ^ (241 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) * (2 : ℝ) ^ (241 : ℕ) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ (244 : ℕ) := by rw [← pow_add]
          have hpow : (M : ℝ) ^ 2 * (X : ℝ) ^ 3 * (q : ℝ) ^ 2 * (1 / ξ_stage) ≤
              (M : ℝ) ^ 3 * (X : ℝ) ^ 3 * (q : ℝ) ^ 3 * (1 / ξ_stage) ^ 3 := by gcongr
          exact mul_le_mul hc hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (244 : ℕ) * R ^ 3 := by rw [hR3]
  have hp_coin_le : (p_coin : ℝ) ≤ 25 * L_stage := by
    have hpos : 0 < 6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage := by positivity
    have hge1 : 1 ≤ 6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage := by
      rw [one_le_div hξ]
      have h256 : (1 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
      have hM2 : (1 : ℝ) ≤ (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) := by
        nlinarith [mul_le_mul h256 hM1 zero_le_one (by positivity)]
      nlinarith [mul_le_mul hBt1 hM2 zero_le_one (by positivity)]
    have hlog := hlog_pow_helper _ 244 3 hpos harg_coin
    have hceil : (p_coin : ℝ) ≤ Real.logb 2 (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage) + 1 := by
      change (⌈Real.logb 2 (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage)⌉₊ : ℝ) ≤ _
      exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hge1)).le
    push_cast at hlog; linarith [hL13]
  have harg_cell : 3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
      ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage ≤
      (2 : ℝ) ^ (294 : ℕ) * R ^ 7 := by
    have hR7 : R ^ 7 = (M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7 := by
      dsimp only [R]; rw [div_eq_mul_inv]; ring
    have hM37 : (M : ℝ) ^ 3 ≤ (M : ℝ) ^ 7 := pow_le_pow_right₀ hM1 (by omega)
    have hq37 : (q : ℝ) ^ 3 ≤ (q : ℝ) ^ 7 := pow_le_pow_right₀ hq1 (by omega)
    have hinv17 : (1 / ξ_stage) ≤ (1 / ξ_stage) ^ 7 := le_self_pow₀ hinv1 (by omega)
    have hpow292 : (2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (107 : ℕ) = (2 : ℝ) ^ (292 : ℕ) := by rw [← pow_add]
    calc 3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
            ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage
        = 3 * (B_total : ℝ) * (2 : ℝ) ^ (107 : ℕ) * (M : ℝ) ^ 3 * (q : ℝ) * (X : ℝ) ^ 4 * (1 / ξ_stage) := by ring
      _ ≤ 3 * ((2 : ℝ) ^ (185 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 3) * (2 : ℝ) ^ (107 : ℕ) *
            (M : ℝ) ^ 3 * (q : ℝ) * (X : ℝ) ^ 4 * (1 / ξ_stage) := by gcongr; exact hBt.2.2
      _ = 3 * ((2 : ℝ) ^ (185 : ℕ) * (2 : ℝ) ^ (107 : ℕ)) *
            ((M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 3 * (1 / ξ_stage)) := by ring
      _ = (3 * (2 : ℝ) ^ (292 : ℕ)) * ((M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 3 * (1 / ξ_stage)) := by rw [hpow292]
      _ ≤ (2 : ℝ) ^ (294 : ℕ) * ((M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7) := by
          have hc : 3 * (2 : ℝ) ^ (292 : ℕ) ≤ (2 : ℝ) ^ (294 : ℕ) := by
            calc 3 * (2 : ℝ) ^ (292 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (292 : ℕ) :=
                  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
              _ = (2 : ℝ) ^ (294 : ℕ) := by rw [← pow_add]
          have hpow : (M : ℝ) ^ 3 * (X : ℝ) ^ 7 * (q : ℝ) ^ 3 * (1 / ξ_stage) ≤
              (M : ℝ) ^ 7 * (X : ℝ) ^ 7 * (q : ℝ) ^ 7 * (1 / ξ_stage) ^ 7 := by gcongr
          exact mul_le_mul hc hpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (294 : ℕ) * R ^ 7 := by rw [hR7]
  have hp_cell_le : (p_cell : ℝ) ≤ 32 * L_stage := by
    have hpos : 0 < 3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage := by positivity
    have hge1 : 1 ≤ 3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage := by
      rw [one_le_div hξ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) * (M : ℝ) := by
        have h256 : (1 : ℝ) ≤ (2 : ℝ) ^ (56 : ℕ) := by norm_num
        nlinarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4 := by
        have h251 : (1 : ℝ) ≤ (2 : ℝ) ^ (51 : ℕ) := by norm_num
        have hX4 : (1 : ℝ) ≤ (X : ℝ) ^ 4 := one_le_pow₀ hX1
        nlinarith [mul_le_mul h251 hM1 zero_le_one (by positivity),
          mul_le_mul hq1 hX4 zero_le_one (by positivity)]
      have h3 : (1 : ℝ) ≤ (B_total : ℝ) * (M : ℝ) := one_le_mul_of_one_le_of_one_le hBt1 hM1
      have h4 : (1 : ℝ) ≤ ((B_total : ℝ) * (M : ℝ)) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) :=
        one_le_mul_of_one_le_of_one_le h3 h1
      have h5 : (1 : ℝ) ≤ (((B_total : ℝ) * (M : ℝ)) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ))) *
          ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) :=
        one_le_mul_of_one_le_of_one_le h4 h2
      nlinarith
    have hlog := hlog_pow_helper _ 294 7 hpos harg_cell
    have hceil : (p_cell : ℝ) ≤ Real.logb 2 (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage) + 1 := by
      change (⌈Real.logb 2 (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage)⌉₊ : ℝ) ≤ _
      exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two hge1)).le
    push_cast at hlog; linarith [hL13]
  have hdyadic : ∀ (A : ℝ), 0 < A → (2 : ℝ) ^ (-(⌈Real.logb 2 A⌉₊ : ℝ)) ≤ 1 / A := by
    intro A hA
    have hle : A ≤ (2 : ℝ) ^ (⌈Real.logb 2 A⌉₊ : ℝ) := by
      have h1 : A = (2 : ℝ) ^ (Real.logb 2 A) := (Real.rpow_logb (by norm_num) (by norm_num) hA).symm
      conv_lhs => rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    exact inv_anti₀ hA hle
  have hcoin_err : (2 : ℝ) ^ (-(p_coin : ℝ)) ≤
      ξ_stage / (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ))) := by
    have h := hdyadic (6 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) / ξ_stage) (by positivity)
    rwa [one_div_div] at h
  have hcell_err : (2 : ℝ) ^ (-(p_cell : ℝ)) ≤
      ξ_stage / (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4)) := by
    have h := hdyadic (3 * (B_total : ℝ) * (M : ℝ) * ((2 : ℝ) ^ (56 : ℕ) * (M : ℝ)) *
        ((2 : ℝ) ^ (51 : ℕ) * (M : ℝ) * (q : ℝ) * (X : ℝ) ^ 4) / ξ_stage) (by positivity)
    rwa [one_div_div] at h
  exact ⟨⟨hξs_pos, hξs_lt1⟩, hr_le, hm_le, hclog_m, hcnt_m, hp_coin_le, hp_cell_le, hcoin_err, hcell_err⟩

/-- Polynomial upper bound on `hashedStepBins n K M q X W k`: `≤ 16 * P^2`. -/
lemma hashedStepBins_poly_le {n K M k_q X : ℕ} {W ξ_stage : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) (k : ℕ) :
    let q : ℕ := 2 ^ k_q
    let L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage
    (hashedStepBins n K M q X W k : ℝ) ≤ 16 * P ^ 2 := by
  intro q L_stage P
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hL := stageLog_bounds hM hkq hX hξ hξ1
  have hX2 : 2 ≤ X := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); omega
  have hg1 : 1 ≤ (mkHashedParams n K M q X W).g := Nat.clog_pos one_lt_two (by nlinarith)
  have hr1 : 1 ≤ (mkHashedParams n K M q X W).r := by
    dsimp only [mkHashedParams]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hg1
  have hu_inv : (hashedStepU_nat n K M q X W k)⁻¹ ≤ (2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3 := by
    unfold hashedStepU_nat; dsimp only
    split_ifs with hk
    · exact hashedStepU_inv_le (n := n) (K := K) (W := W) hM hq2 hX ⟨k, hk⟩
    · unfold hashedUStar
      rw [one_div, inv_inv]
      have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
      have hg_le : (Nat.clog 2 (X ^ 2) : ℝ) ≤ 2 * (X : ℝ) := by
        exact_mod_cast clog_two_sq_le_two_mul X
      have hrad : 32768 * ((mkHashedParams n K M q X W).r : ℝ) ≤
          ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) ^ 2 := by
        have hr_eq : ((mkHashedParams n K M q X W).r : ℝ) =
            18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (Nat.clog 2 (X ^ 2) : ℝ) := by
          dsimp only [mkHashedParams]; push_cast; ring
        rw [hr_eq]
        have h1' : 32768 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (Nat.clog 2 (X ^ 2) : ℝ)) ≤
            32768 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (2 * (X : ℝ))) := by gcongr
        have hc : 32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2 ≤ (2 : ℝ) ^ (44 : ℕ) := by norm_num
        have hq12 : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_self_pow₀ hq1r (by omega)
        have hX16 : (X : ℝ) ≤ (X : ℝ) ^ 6 := le_self_pow₀ hX1r (by omega)
        calc 32768 * (18 * (2 : ℝ) ^ (20 : ℕ) * (q : ℝ) * (Nat.clog 2 (X ^ 2) : ℝ))
            ≤ (32768 * 18 * (2 : ℝ) ^ (20 : ℕ) * 2) * (q : ℝ) * (X : ℝ) := by linarith
          _ ≤ (2 : ℝ) ^ (44 : ℕ) * (q : ℝ) ^ 2 * (X : ℝ) ^ 6 := by gcongr
          _ = ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt hrad).trans (by rw [Real.sqrt_sq (by positivity)])
  have hL13 : 13 ≤ L_stage := hL.1
  have hLX : Real.logb 2 (X : ℝ) ≤ L_stage := hL.2.2.2.1
  have hLq : Real.logb 2 (q : ℝ) ≤ L_stage := hL.2.2.2.2.1
  have hu_pos : 0 < hashedStepU_nat n K M q X W k := by
    unfold hashedStepU_nat; dsimp only; split_ifs
    · unfold hashedStepU hashedUStar; dsimp only; have : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
      split_ifs <;> positivity
    · unfold hashedUStar; have : (0 : ℝ) < ((mkHashedParams n K M q X W).r : ℝ) := by exact_mod_cast hr1
      positivity
  have hlog_le : Real.logb 2 (1 / hashedStepU_nat n K M q X W k) ≤ 6 * L_stage := by
    rw [one_div]
    have h1 : Real.logb 2 ((hashedStepU_nat n K M q X W k)⁻¹) ≤
        Real.logb 2 ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity) hu_inv
    have h2 : Real.logb 2 ((2 : ℝ) ^ (22 : ℕ) * (q : ℝ) * (X : ℝ) ^ 3) =
        22 + Real.logb 2 (q : ℝ) + 3 * Real.logb 2 (X : ℝ) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow]
      push_cast; ring
    rw [h2] at h1
    linarith [hL13, hLX, hLq]
  have hceil_le : (Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k)) : ℝ) ≤ 7 * L_stage := by
    by_cases hnn : 0 ≤ Real.logb 2 (1 / hashedStepU_nat n K M q X W k)
    · have h1 := (Nat.ceil_lt_add_one hnn).le; linarith [hL13]
    · have h0 : Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k)) = 0 :=
        Nat.ceil_eq_zero.mpr (le_of_not_ge hnn)
      rw [h0, Nat.cast_zero]; linarith [hL13]
  set a := n * K + Nat.ceil (Real.logb 2 (1 / hashedStepU_nat n K M q X W k))
  have ha1 : 1 ≤ a := by have := Nat.mul_pos hn hK; omega
  have hbins : (hashedStepBins n K M q X W k : ℝ) ≤ 2 * (a : ℝ) := by
    exact_mod_cast pow_clog_two_le_two_mul ha1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hL1 : (1 : ℝ) ≤ L_stage := by linarith [hL13]
  have hnK_le_P : (n : ℝ) * (K : ℝ) ≤ P := by
    dsimp only [P]
    have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h2 : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
    have h3 : (1 : ℝ) ≤ (M : ℝ) * (X : ℝ) * (q : ℝ) * L_stage := by
      have a := one_le_mul_of_one_le_of_one_le hM1 hX1
      have b := one_le_mul_of_one_le_of_one_le hq1 hL1
      nlinarith [mul_le_mul a b zero_le_one (by positivity)]
    have h4 : (n : ℝ) * (K : ℝ) ≤ ((n : ℝ) + 1) * ((K : ℝ) + 1) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg K) (by positivity)
    nlinarith [mul_le_mul h4 h3 (by positivity) (by positivity)]
  have hL_le_P : L_stage ≤ P := by
    dsimp only [P]
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) := by
      have a := one_le_mul_of_one_le_of_one_le hn1 hM1
      have b := one_le_mul_of_one_le_of_one_le hX1 hq1
      have c : (1 : ℝ) ≤ ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) := by
        nlinarith [mul_le_mul a b zero_le_one (by positivity)]
      exact one_le_mul_of_one_le_of_one_le c hK1
    nlinarith
  have hP1 : 1 ≤ P := hL1.trans hL_le_P
  have hP_le_P2 : P ≤ P ^ 2 := le_self_pow₀ hP1 (by omega)
  have ha_le : (a : ℝ) ≤ 8 * P := by dsimp only [a]; push_cast; linarith
  linarith

lemma hashed_sum_B_nat_eq {n K M q X : ℕ} {W : ℝ}
    (hM : 1 ≤ M) (hq : 2 ≤ q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (R' D' : Fin M → HermitianMat (Fin K → QubitVec n) ℂ) (hD_ge : ∀ i, R' i ^ 2 ≤ D' i) :
    let hp := mkHashedParams n K M q X W
    let S := hashedFeedbackSpec (W := W) hM hq hX R' D' hD_ge
    ∑ k ∈ Finset.range (hp.g * hp.s + 1), S.B_nat k = (hp.g + 1) * hp.s * hp.B := by
  intro hp S
  rw [Finset.sum_range_succ']
  have h0 : S.B_nat 0 = hp.s * hp.B := rfl
  have hpos : ∀ k, S.B_nat (k + 1) = hp.B := fun _ => rfl
  simp_rw [h0, hpos, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

lemma stagePoly_factor_bounds {n K M k_q X : ℕ} {ξ_stage : ℝ}
    (hM : 1 ≤ M) (hkq : 1 ≤ k_q) (hX : 2 ^ 12 * M ^ 3 ≤ X)
    (hξ : 0 < ξ_stage) (hξ1 : ξ_stage < 1) :
    let q : ℕ := 2 ^ k_q
    let L_stage : ℝ := paperLog (max 2 ((M : ℝ) * (X : ℝ) * (q : ℝ) / ξ_stage))
    let P : ℝ := ((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage
    1 ≤ P ∧ (M : ℝ) ≤ P ∧ (X : ℝ) ≤ P ∧ (q : ℝ) ≤ P ∧ L_stage ≤ P := by
  intro q L_stage P
  have hL13 : 13 ≤ L_stage := (stageLog_bounds hM hkq hX hξ hξ1).1
  have hq2 : 2 ≤ q := by have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq; dsimp only [q]; omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega); exact_mod_cast (show 1 ≤ X by omega)
  have hL1 : (1 : ℝ) ≤ L_stage := by linarith
  have hmul5 : ∀ {a b c d e : ℝ}, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ e → 1 ≤ a * b * c * d * e := by
    intro a b c d e ha hb hc hd he
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd) he
  have hM_P : (M : ℝ) ≤ P := by
    calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ (M : ℝ) * (((n : ℝ) + 1) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage) :=
          mul_le_mul_of_nonneg_left (hmul5 hn1 hX1 hq1 hK1 hL1) (by positivity)
      _ = P := by dsimp only [P]; ring
  have hX_P : (X : ℝ) ≤ P := by
    calc (X : ℝ) = (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X : ℝ) * (((n : ℝ) + 1) * (M : ℝ) * (q : ℝ) * ((K : ℝ) + 1) * L_stage) :=
          mul_le_mul_of_nonneg_left (hmul5 hn1 hM1 hq1 hK1 hL1) (by positivity)
      _ = P := by dsimp only [P]; ring
  have hq_P : (q : ℝ) ≤ P := by
    calc (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) * (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * ((K : ℝ) + 1) * L_stage) :=
          mul_le_mul_of_nonneg_left (hmul5 hn1 hM1 hX1 hK1 hL1) (by positivity)
      _ = P := by dsimp only [P]; ring
  have hL_P : L_stage ≤ P := by
    calc L_stage = L_stage * 1 := (mul_one _).symm
      _ ≤ L_stage * (((n : ℝ) + 1) * (M : ℝ) * (X : ℝ) * (q : ℝ) * ((K : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hmul5 hn1 hM1 hX1 hq1 hK1) (by positivity)
      _ = P := by dsimp only [P]; ring
  exact ⟨hL1.trans hL_P, hM_P, hX_P, hq_P, hL_P⟩


lemma space_add_mul_le_of_coeff {a b c₁ c₂ c₃ X : ℝ}
    (ha : a ≤ c₁ * X) (hb : b ≤ c₂ * X) (hc : c₁ + c₂ ≤ c₃) (hX : 0 ≤ X) :
    a + b ≤ c₃ * X :=
  (add_le_add ha hb).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hc hX)

lemma space_two_pow_nonneg (k : ℕ) : (0 : ℝ) ≤ (2 : ℝ) ^ k :=
  pow_nonneg (by norm_num) k

lemma space_two_pow_le {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

lemma space_two_pow_add_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ b ≤ (2 : ℝ) ^ c := by
  have h1 : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (c - 1) := space_two_pow_le (by omega)
  have h2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (c - 1) := space_two_pow_le (by omega)
  calc (2 : ℝ) ^ a + (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (c - 1) + (2 : ℝ) ^ (c - 1) := add_le_add h1 h2
    _ = (2 : ℝ) * (2 : ℝ) ^ (c - 1) := (two_mul _).symm
    _ = (2 : ℝ) ^ (c - 1 + 1) := by rw [pow_succ']
    _ = (2 : ℝ) ^ c := by congr 1; omega

lemma space_mul_two_pow_le {a : ℝ} {b k c : ℕ} (ha : a ≤ (2 : ℝ) ^ b) (hbc : b + k ≤ c) :
    a * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ c := by
  calc a * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right ha (space_two_pow_nonneg k)
    _ = (2 : ℝ) ^ (b + k) := (pow_add 2 b k).symm
    _ ≤ (2 : ℝ) ^ c := space_two_pow_le hbc


end SpaceParamBounds

end

end WUP.GeneralTomography
