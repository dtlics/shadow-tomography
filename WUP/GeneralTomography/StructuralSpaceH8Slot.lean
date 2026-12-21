import WUP.GeneralTomography.StructuralSpaceH8Core

/-!
# Space-Optimal Theorem H.8 Compiled Hashed-Slot Simulation & Stage Realization (`WUP.GeneralTomography.StructuralSpaceH8Slot`)

Builds directly on `WUP.GeneralTomography.StructuralSpaceH8Core` (`compiledPaddedLCUWord`,
`compiledPilotStepWord`, `compiledFilteredQEQWord`, `slotWrapCliffordTWord`) and
`WUP.GeneralTomography.IndexedCoherentEffect` (`lem_h1_coherent_indexed_effect`) to realize the
complete CountSketch hashed-slot Hamiltonian simulation and stage-level Clifford+T circuit families
for Theorem H.8 (all powers of two `2 ≤ q ≤ max 2 M`) and the fresh branch of Main Theorem 2 (`q = 2`):

1. **Section 1 — Zero-Phase Hashed-Slot Hamiltonian Block Encoding (`compiledSlotHamEncWord`):**
   - `ctrlEmbeddedMat_sub_l2_opNorm_le`, exact Clifford+T `czWord`, `slotPrepVec`, exact
     `slotDiagWord` (0 synthesis error, 0 extra ancillas, reusing `prepAnc`/`prepFlag`), and
     `compiledSlotHamEncWord` (`adjoint w_prep ++ slotDiagWord ++ embed qeqEmb w_qeq ++ w_prep`)
     on `slotHamAncWidth a_qeq q_M + (4 * k + d)` qubits (**ZERO `+ M` qubits!**).
   - Proves `evalCliffordTWord_compiledSlotHamEnc`: exact target unitary `U_A` whose `zeroBlock U_A`
     equals `α_slot⁻¹ • (hashedSlotShiftedHam w lam b g QEQ).mat` with **0 error**, and
     `‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * 2^{q_M + 1} * 2^{-p_sel}` with global phase **0**.
2. **Section 2 — Compiled Hashed-Slot Clean Simulation & Measure-Discard-Reset TV (`compiledSlotCleanSimWord`):**
   - Plugs `compiledCtrlCliffordTWord` on `w_ham` directly into `compiledCleanSimWord` (`evalCliffordTWord_compiledCleanSim`),
     relabels wires with `0` extra gates into `q_work + (4 * k + d)`, and wraps with `slotWrapCliffordTWord`.
   - Proves global-phase invariance `seqResetMultiSlotDist_smul_phase` and direct end-to-end
     `evalCliffordTWord_compiledSlotSeqReset` comparing actual Clifford+T circuits under
     `seqResetMultiSlotDist` against `(multiSlotPOVM F R lam hkk Lk).measure ω`.
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding WUP.WeakMeasurement
open scoped Matrix.Norms.L2Operator

private lemma ite_pos_sl {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg_sl {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma dite_pos_sl {α : Type} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬p → α) :
    (if hp : p then a hp else b hp) = a h := by
  split_ifs; rfl

private lemma dite_neg_sl {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a : p → α) (b : ¬p → α) :
    (if hp : p then a hp else b hp) = b h := by
  split_ifs; rfl

private lemma qbit_cases_sl (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## Section 1: Zero-Phase Hashed-Slot Hamiltonian Block Encoding (`compiledSlotHamEncWord`) -/

section CompiledSlotHamEnc

/-- Controlled-embedding L2 operator-norm Lipschitz bound:
    `‖ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B‖ ≤ ‖A - B‖`. -/
lemma ctrlEmbeddedMat_sub_l2_opNorm_le {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (A B : Matrix (QubitVec d) (QubitVec d) ℂ) :
    ‖ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B‖ ≤ ‖A - B‖ := by
  have h1 : ‖ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B‖ ≤ ‖liftSubsetMat emb (A - B)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let v1 : EuclideanSpace ℂ (QubitVec N) :=
      WithLp.toLp 2 (fun y : QubitVec N => if y ctrl = 1 then v.ofLp y else 0)
    have hv1_le : ‖v1‖ ≤ ‖v‖ := by
      have hsq : ‖v1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun y _ => ?_
        dsimp only [v1]
        split_ifs
        · exact le_rfl
        · simp
      nlinarith [norm_nonneg v1, norm_nonneg v]
    have hdiff_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B) v‖ ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B)) v1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.sub_apply, ctrlEmbeddedMat]
      by_cases hx1 : x ctrl = 1
      · have heq : ∑ y : QubitVec N,
            ((if x ctrl = 1 ∧ y ctrl = 1 then liftSubsetMat emb A x y else if x = y then 1 else 0) -
             (if x ctrl = 1 ∧ y ctrl = 1 then liftSubsetMat emb B x y else if x = y then 1 else 0)) * v.ofLp y =
            ∑ y : QubitVec N, liftSubsetMat emb (A - B) x y * v1.ofLp y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [v1]
          by_cases hy1 : y ctrl = 1
          · rw [ite_pos_sl ⟨hx1, hy1⟩, ite_pos_sl ⟨hx1, hy1⟩, ite_pos_sl hy1,
              ← liftSubsetMat_sub, Matrix.sub_apply]
          · have hnot : ¬ (x ctrl = 1 ∧ y ctrl = 1) := fun h => hy1 h.2
            rw [ite_neg_sl hnot, ite_neg_sl hnot, ite_neg_sl hy1, sub_self, zero_mul, mul_zero]
        rw [heq]
      · have h0 : ∑ y : QubitVec N,
            ((if x ctrl = 1 ∧ y ctrl = 1 then liftSubsetMat emb A x y else if x = y then 1 else 0) -
             (if x ctrl = 1 ∧ y ctrl = 1 then liftSubsetMat emb B x y else if x = y then 1 else 0)) * v.ofLp y = 0 :=
          Finset.sum_eq_zero fun y _ => by
            have hnot : ¬ (x ctrl = 1 ∧ y ctrl = 1) := fun h => hx1 h.1
            rw [ite_neg_sl hnot, ite_neg_sl hnot, sub_self, zero_mul]
        rw [h0, norm_zero, sq, zero_mul]
        exact sq_nonneg _
    have hdiff_le : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B) v‖ ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B)) v1‖ := by
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B) v),
        norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B)) v1)]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (ctrlEmbeddedMat ctrl emb A - ctrlEmbeddedMat ctrl emb B) v‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B)) v1‖ := hdiff_le
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B))‖ * ‖v1‖ :=
          ContinuousLinearMap.le_opNorm _ v1
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (liftSubsetMat emb (A - B))‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left hv1_le (norm_nonneg _)
  exact h1.trans (liftSubsetMat_l2_opNorm_le emb (A - B))

/-- Exact 3-gate Clifford+T controlled-Z gate `CZ(c, t) = H(t) · CNOT(c, t) · H(t)`. -/
def czWord {N : ℕ} (c t : Fin N) (hct : c ≠ t) : List (CliffordTGate N) :=
  [.H t, .CNOT c t hct, .H t]

lemma czWord_length {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    (czWord c t hct).length = 3 := rfl

/-- Exact diagonal matrix evaluation of `czWord c t hct`: multiplies `|x⟩` by
    `if x c = 1 then qubitSign (x t) else 1` with **0 error and global phase 1**. -/
lemma evalCliffordTWord_cz {N : ℕ} (c t : Fin N) (hct : c ≠ t) :
    evalCliffordTWord (czWord c t hct) =
      Matrix.diagonal (fun x : QubitVec N =>
        if x c = 1 then (qubitSign (x t) : ℂ) else (1 : ℂ)) := by
  ext x y
  dsimp only [czWord, evalCliffordTWord]
  have hcn : evalCliffordTGate (.CNOT c t hct) = permMat (cnotEquiv c t hct) := by
    ext a b
    have hcn_eq : cnotEquiv c t hct b = Function.update b t (if b c = 1 then 1 - b t else b t) := by
      funext j
      by_cases hj : j = t
      · subst hj; simp [cnotEquiv]
      · simp [cnotEquiv, hj]
    simp only [evalCliffordTGate, cnotQubitGate, permMat]
    rw [hcn_eq]
    have hiff : ((∀ j, j ≠ t → a j = b j) ∧ a t = if b c = 1 then 1 - b t else b t) ↔
        a = Function.update b t (if b c = 1 then 1 - b t else b t) := by
      constructor
      · rintro ⟨ho, ht⟩; funext j
        by_cases hj : j = t
        · subst hj; simp [ht]
        · simp [hj, ho j hj]
      · intro h; refine ⟨fun j hj => by rw [h]; simp [hj], by rw [h]; simp⟩
    by_cases heq : a = Function.update b t (if b c = 1 then 1 - b t else b t)
    · rw [ite_pos_sl (hiff.mpr heq), ite_pos_sl heq]
    · rw [ite_neg_sl (mt hiff.mp heq), ite_neg_sl heq]
  rw [Matrix.mul_one, ← Matrix.mul_assoc, hcn]
  have hL : ∀ z : QubitVec N,
      (evalCliffordTGate (.H t) * permMat (cnotEquiv c t hct)) x z =
        evalCliffordTGate (.H t) x (cnotEquiv c t hct z) := fun z => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (cnotEquiv c t hct z)]
    · simp [permMat]
    · intro w _ hw; simp [permMat, hw]
    · simp
  rw [Matrix.mul_apply]
  have hterm : ∀ z : QubitVec N,
      evalCliffordTGate (.H t) x (cnotEquiv c t hct z) * evalCliffordTGate (.H t) z y =
        (if ∀ j, j ≠ t → x j = z j then
          hadamard1Mat (x t) (if z c = 1 then 1 - z t else z t) * hadamard1Mat (z t) (y t)
        else 0) * (if ∀ j, j ≠ t → z j = y j then 1 else 0) := fun z => by
    simp only [evalCliffordTGate, liftSingleQubitGate]
    have hcn_out : ∀ j, j ≠ t → cnotEquiv c t hct z j = z j := fun j hj => by
      simp [cnotEquiv, hj]
    have hcn_t : cnotEquiv c t hct z t = if z c = 1 then 1 - z t else z t := by
      simp [cnotEquiv]
    have hiff : (∀ j, j ≠ t → x j = cnotEquiv c t hct z j) ↔ (∀ j, j ≠ t → x j = z j) :=
      ⟨fun h j hj => (h j hj).trans (hcn_out j hj), fun h j hj => (h j hj).trans (hcn_out j hj).symm⟩
    by_cases h1 : ∀ j, j ≠ t → x j = z j
    · by_cases h2 : ∀ j, j ≠ t → z j = y j
      · rw [ite_pos_sl (hiff.mpr h1), ite_pos_sl h2, ite_pos_sl h1, ite_pos_sl h2, hcn_t, mul_one]
      · rw [ite_neg_sl h2, ite_neg_sl h2, mul_zero, mul_zero]
    · rw [ite_neg_sl (mt hiff.mp h1), ite_neg_sl h1, zero_mul, zero_mul]
  have hsum_eq : ∑ z : QubitVec N,
      (evalCliffordTGate (.H t) * permMat (cnotEquiv c t hct)) x z * evalCliffordTGate (.H t) z y =
      Matrix.diagonal (fun x : QubitVec N =>
        if x c = 1 then (qubitSign (x t) : ℂ) else (1 : ℂ)) x y := by
    simp_rw [hL, hterm]
    by_cases hout : ∀ j, j ≠ t → x j = y j
    · let z0 : QubitVec N := Function.update y t 0
      let z1 : QubitVec N := Function.update y t 1
      have hz01 : z0 ≠ z1 := fun h => by
        have ht := congrFun h t; simp [z0, z1] at ht
      have hsub : ∀ z : QubitVec N, z ∉ ({z0, z1} : Finset (QubitVec N)) →
          (if ∀ j, j ≠ t → x j = z j then
            hadamard1Mat (x t) (if z c = 1 then 1 - z t else z t) * hadamard1Mat (z t) (y t)
          else 0) * (if ∀ j, j ≠ t → z j = y j then 1 else 0) = 0 := fun z hz => by
        have hne_out : ¬ ∀ j, j ≠ t → z j = y j := fun h => by
          rcases qbit_cases_sl (z t) with hzt | hzt
          · exact hz (Finset.mem_insert.mpr (Or.inl (funext fun j => by
              by_cases hj : j = t
              · subst hj; simp [z0, hzt]
              · simp [z0, hj, h j hj])))
          · exact hz (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (funext fun j => by
              by_cases hj : j = t
              · subst hj; simp [z1, hzt]
              · simp [z1, hj, h j hj]))))
        rw [ite_neg_sl hne_out, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {z0, z1}) (fun z _ hz => hsub z hz),
        Finset.sum_pair hz01]
      have hz0_c : z0 c = x c := by simp [z0, hct, (hout c hct).symm]
      have hz1_c : z1 c = x c := by simp [z1, hct, (hout c hct).symm]
      have hz0_x : ∀ j, j ≠ t → x j = z0 j := fun j hj => by simp [z0, hj, hout j hj]
      have hz1_x : ∀ j, j ≠ t → x j = z1 j := fun j hj => by simp [z1, hj, hout j hj]
      have hz0_y : ∀ j, j ≠ t → z0 j = y j := fun j hj => by simp [z0, hj]
      have hz1_y : ∀ j, j ≠ t → z1 j = y j := fun j hj => by simp [z1, hj]
      have hz0_t : z0 t = 0 := by simp [z0]
      have hz1_t : z1 t = 1 := by simp [z1]
      rw [ite_pos_sl hz0_x, ite_pos_sl hz0_y, ite_pos_sl hz1_x, ite_pos_sl hz1_y,
        mul_one, mul_one, hz0_c, hz1_c, hz0_t, hz1_t]
      have hsq2 : ((Real.sqrt (2 : ℝ) : ℂ) ^ 2) = (2 : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.diagonal_apply_eq]
        rcases qbit_cases_sl (x c) with hxc | hxc <;> rcases qbit_cases_sl (x t) with hxt | hxt <;>
          simp [hxc, hxt, hadamard1Mat, qubitSign]
        all_goals
          ring_nf; rw [inv_pow, hsq2]; norm_num
      · have hxt_ne : x t ≠ y t := fun ht => hxy (funext fun j => by
          by_cases hj : j = t
          · subst hj; exact ht
          · exact hout j hj)
        simp only [Matrix.diagonal_apply_ne _ hxy]
        rcases qbit_cases_sl (x c) with hxc | hxc <;> rcases qbit_cases_sl (x t) with hxt | hxt <;>
          rcases qbit_cases_sl (y t) with hyt | hyt
        all_goals
          try (rw [hxt, hyt] at hxt_ne; exact absurd rfl hxt_ne)
        all_goals
          simp [hxc, hxt, hyt, hadamard1Mat]
    · have hne : x ≠ y := fun h => hout (fun j _ => congrFun h j)
      rw [Matrix.diagonal_apply_ne _ hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ j, j ≠ t → x j = z j
      · have h2 : ¬ ∀ j, j ≠ t → z j = y j := fun h => hout (fun j hj => (h1 j hj).trans (h j hj))
        rw [ite_neg_sl h2, mul_zero]
      · rw [ite_neg_sl h1, zero_mul]
  exact hsum_eq

/-- Ancilla width of `compiledSlotHamEncWord` (beyond the `4 * k + d` probe+data register):
    `a_qeq + (q_M + 1) + (q_M + 1) + 1 = a_qeq + 2 * q_M + 3` (**ZERO `+ M` qubits!**). -/
def slotHamAncWidth (a_qeq q_M : ℕ) : ℕ :=
  a_qeq + (q_M + 1) + (q_M + 1) + 1

/-- Total qubit count of `compiledSlotHamEncWord`: `slotHamAncWidth a_qeq q_M + (4 * k + d)`. -/
abbrev slotHamTotal (a_qeq q_M k d : ℕ) : ℕ :=
  slotHamAncWidth a_qeq q_M + (4 * k + d)

/-- Register embeddings inside `slotHamTotal a_qeq q_M k d`:
    `[qeqAnc (a_qeq) | sel=(bit:1, addr:q_M) | prepAnc (q_M+1) | prepFlag (1) | probe (4k) | data (d)]`. -/
def slotHamQeqAncEmb (a_qeq q_M k d : ℕ) : Fin a_qeq ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) 0 a_qeq (by unfold slotHamTotal slotHamAncWidth; omega)

def slotHamSelEmb (a_qeq q_M k d : ℕ) : Fin (q_M + 1) ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) a_qeq (q_M + 1) (by unfold slotHamTotal slotHamAncWidth; omega)

def slotHamSelBit (a_qeq q_M k d : ℕ) : Fin (slotHamTotal a_qeq q_M k d) :=
  ⟨a_qeq, by unfold slotHamTotal slotHamAncWidth; omega⟩

def slotHamSelAddrEmb (a_qeq q_M k d : ℕ) : Fin q_M ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) (a_qeq + 1) q_M (by unfold slotHamTotal slotHamAncWidth; omega)

def slotHamPrepAncEmb (a_qeq q_M k d : ℕ) : Fin (q_M + 1) ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) (a_qeq + (q_M + 1)) (q_M + 1)
    (by unfold slotHamTotal slotHamAncWidth; omega)

def slotHamPrepFlag (a_qeq q_M k d : ℕ) : Fin (slotHamTotal a_qeq q_M k d) :=
  ⟨a_qeq + (q_M + 1) + (q_M + 1), by unfold slotHamTotal slotHamAncWidth; omega⟩

def slotHamProbeEmb (a_qeq q_M k d : ℕ) : Fin (4 * k) ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) (slotHamAncWidth a_qeq q_M) (4 * k)
    (by unfold slotHamTotal; omega)

def slotHamDataEmb (a_qeq q_M k d : ℕ) : Fin d ↪ Fin (slotHamTotal a_qeq q_M k d) :=
  offsetEmb (slotHamTotal a_qeq q_M k d) (slotHamAncWidth a_qeq q_M + 4 * k) d
    (by unfold slotHamTotal; omega)

/-- Embedding of `w_qeq` wires `Fin (a_qeq + (q_M + d))` into `slotHamTotal`:
    - `[0 .. a_qeq - 1]` → `slotHamQeqAncEmb`
    - `[a_qeq .. a_qeq + q_M - 1]` → `slotHamSelAddrEmb`
    - `[a_qeq + q_M .. a_qeq + q_M + d - 1]` → `slotHamDataEmb`. -/
def slotHamQeqEmb (a_qeq q_M k d : ℕ) :
    Fin (a_qeq + (q_M + d)) ↪ Fin (slotHamTotal a_qeq q_M k d) where
  toFun r :=
    if h1 : r.val < a_qeq then slotHamQeqAncEmb a_qeq q_M k d ⟨r.val, h1⟩
    else if h2 : r.val < a_qeq + q_M then slotHamSelAddrEmb a_qeq q_M k d ⟨r.val - a_qeq, by omega⟩
    else slotHamDataEmb a_qeq q_M k d ⟨r.val - (a_qeq + q_M), by have := r.isLt; omega⟩
  inj' r₁ r₂ h := by
    have hv := congrArg Fin.val h
    dsimp only at hv
    apply Fin.ext
    by_cases h1 : r₁.val < a_qeq <;> by_cases h1' : r₂.val < a_qeq
    · rw [dite_pos_sl h1, dite_pos_sl h1'] at hv
      simp only [slotHamQeqAncEmb, offsetEmb_apply, zero_add] at hv; exact hv
    · rw [dite_pos_sl h1, dite_neg_sl h1'] at hv
      by_cases h2' : r₂.val < a_qeq + q_M
      · rw [dite_pos_sl h2'] at hv
        simp only [slotHamQeqAncEmb, slotHamSelAddrEmb, offsetEmb_apply, zero_add] at hv; omega
      · rw [dite_neg_sl h2'] at hv
        simp only [slotHamQeqAncEmb, slotHamDataEmb, offsetEmb_apply, zero_add] at hv
        unfold slotHamAncWidth at hv; omega
    · rw [dite_neg_sl h1, dite_pos_sl h1'] at hv
      by_cases h2 : r₁.val < a_qeq + q_M
      · rw [dite_pos_sl h2] at hv
        simp only [slotHamQeqAncEmb, slotHamSelAddrEmb, offsetEmb_apply, zero_add] at hv; omega
      · rw [dite_neg_sl h2] at hv
        simp only [slotHamQeqAncEmb, slotHamDataEmb, offsetEmb_apply, zero_add] at hv
        unfold slotHamAncWidth at hv; omega
    · rw [dite_neg_sl h1, dite_neg_sl h1'] at hv
      by_cases h2 : r₁.val < a_qeq + q_M <;> by_cases h2' : r₂.val < a_qeq + q_M
      · rw [dite_pos_sl h2, dite_pos_sl h2'] at hv
        simp only [slotHamSelAddrEmb, offsetEmb_apply] at hv; omega
      · rw [dite_pos_sl h2, dite_neg_sl h2'] at hv
        simp only [slotHamSelAddrEmb, slotHamDataEmb, offsetEmb_apply] at hv
        unfold slotHamAncWidth at hv; omega
      · rw [dite_neg_sl h2, dite_pos_sl h2'] at hv
        simp only [slotHamSelAddrEmb, slotHamDataEmb, offsetEmb_apply] at hv
        unfold slotHamAncWidth at hv; omega
      · rw [dite_neg_sl h2, dite_neg_sl h2'] at hv
        simp only [slotHamDataEmb, offsetEmb_apply] at hv; omega

lemma slotHamQeqEmb_apply (a_qeq q_M k d : ℕ) (r : Fin (a_qeq + (q_M + d))) :
    slotHamQeqEmb a_qeq q_M k d r =
      if h1 : r.val < a_qeq then slotHamQeqAncEmb a_qeq q_M k d ⟨r.val, h1⟩
      else if h2 : r.val < a_qeq + q_M then slotHamSelAddrEmb a_qeq q_M k d ⟨r.val - a_qeq, by omega⟩
      else slotHamDataEmb a_qeq q_M k d ⟨r.val - (a_qeq + q_M), by have := r.isLt; omega⟩ := rfl

/-- Selector amplitude vector `slotPrepVec M q_M w lam : QubitVec (q_M + 1) → ℝ`:
    - Bit `0` (`s 0 = 0`): `√(|w i| / (2 α_slot))` for `addr = i < M`, `0` for `addr ≥ M`;
    - Bit `1` (`s 0 = 1`): `√(|lam| / (2 α_slot))` for `addr = i < M`, `0` for `addr ≥ M`. -/
def slotPrepVec (M q_M : ℕ) (w : Fin M → ℝ) (lam : ℝ) (s : QubitVec (q_M + 1)) : ℝ :=
  let α : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
  let a : ℕ := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩)).val
  if h : a < M then
    if s 0 = 0 then Real.sqrt (|w ⟨a, h⟩| / (2 * α))
    else Real.sqrt (|lam| / (2 * α))
  else 0

lemma slotPrepVec_nonneg (M q_M : ℕ) (w : Fin M → ℝ) (lam : ℝ) (s : QubitVec (q_M + 1)) :
    0 ≤ slotPrepVec M q_M w lam s := by
  dsimp only [slotPrepVec]
  split_ifs <;> positivity

lemma slotPrepVec_norm_sq {M q_M : ℕ} (hqM : M ≤ 2 ^ q_M) (w : Fin M → ℝ) (lam : ℝ)
    (hα : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) :
    ∑ s : QubitVec (q_M + 1), (slotPrepVec M q_M w lam s) ^ 2 = 1 := by
  set α : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
  let e : Qubit × Fin (2 ^ q_M) ≃ QubitVec (q_M + 1) :=
    { toFun := fun p r =>
        if h : r.val = 0 then p.1
        else (qubitVecEquivFin q_M).symm p.2 ⟨r.val - 1, by have := r.isLt; omega⟩
      invFun := fun s => (s 0, qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩))
      left_inv := fun ⟨b, a⟩ => by
        apply Prod.ext
        · dsimp only; rfl
        · dsimp only
          refine (congrArg (qubitVecEquivFin q_M) (funext fun r => ?_)).trans
            ((qubitVecEquivFin q_M).apply_symm_apply a)
          have hne : ¬ (⟨r.val + 1, by omega⟩ : Fin (q_M + 1)).val = 0 := by dsimp only; omega
          rw [dite_neg_sl hne]
          congr 1
      right_inv := fun s => funext fun r => by
        dsimp only
        by_cases h0 : r.val = 0
        · rw [dite_pos_sl h0]; exact congrArg s (Fin.ext h0.symm)
        · rw [dite_neg_sl h0, (qubitVecEquivFin q_M).symm_apply_apply]
          exact congrArg s (Fin.ext (by dsimp only; omega)) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have he_val : ∀ (b : Qubit) (a : Fin (2 ^ q_M)),
      (slotPrepVec M q_M w lam (e (b, a))) ^ 2 =
        if h : a.val < M then
          if b = 0 then |w ⟨a.val, h⟩| / (2 * α) else |lam| / (2 * α)
        else 0 := fun b a => by
    have h0 : e (b, a) 0 = b := rfl
    have htail : (fun r : Fin q_M => e (b, a) ⟨r.val + 1, by omega⟩) = (qubitVecEquivFin q_M).symm a := by
      funext r
      have hne : ¬ (⟨r.val + 1, by omega⟩ : Fin (q_M + 1)).val = 0 := by dsimp only; omega
      simp only [e, Equiv.coe_fn_mk, dite_neg_sl hne]
      congr 1
    dsimp only [slotPrepVec]
    rw [htail, (qubitVecEquivFin q_M).apply_symm_apply a, h0]
    by_cases hlt : a.val < M
    · rw [dite_pos_sl hlt, dite_pos_sl hlt]
      by_cases hb : b = 0
      · rw [ite_pos_sl hb, ite_pos_sl hb, Real.sq_sqrt (by positivity)]
      · rw [ite_neg_sl hb, ite_neg_sl hb, Real.sq_sqrt (by positivity)]
    · rw [dite_neg_sl hlt, dite_neg_sl hlt]; ring
  simp_rw [he_val]
  rw [Fin.sum_univ_two]
  have h01 : (1 : Qubit) ≠ 0 := by decide
  simp only [↓reduceIte, h01]
  rw [← Finset.sum_add_distrib]
  have hsumM : ∑ a : Fin (2 ^ q_M),
      ((if h : a.val < M then |w ⟨a.val, h⟩| / (2 * α) else 0) +
       (if h : a.val < M then |lam| / (2 * α) else 0)) =
      ∑ i : Fin M, (|w i| + |lam|) / (2 * α) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (2 ^ q_M) => a.val < M)]
    have hrest : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ q_M) => ¬ a.val < M),
        ((if h : a.val < M then |w ⟨a.val, h⟩| / (2 * α) else 0) +
         (if h : a.val < M then |lam| / (2 * α) else 0)) = 0 :=
      Finset.sum_eq_zero fun a ha => by
        have hnl : ¬ a.val < M := (Finset.mem_filter.mp ha).2
        rw [dite_neg_sl hnl, dite_neg_sl hnl, add_zero]
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hqM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun a ha => by
        have hlt : a.val < M := (Finset.mem_filter.mp ha).2
        rw [dite_pos_sl hlt, dite_pos_sl hlt, ← add_div])
  rw [hsumM, ← Finset.sum_div]
  have hα_ne : α ≠ 0 := hα.ne'
  have h2α : 2 * α = ∑ i : Fin M, (|w i| + |lam|) := by dsimp only [α]; ring
  rw [h2α, div_self (by linarith)]

/-- Selector bit-pattern for `(bit, addr = i)` in `QubitVec (q_M + 1)`. -/
def slotSelPat {M q_M : ℕ} (hqM : M ≤ 2 ^ q_M) (bit : Qubit) (i : Fin M) : QubitVec (q_M + 1) :=
  fun r =>
    if h : r.val = 0 then bit
    else (qubitVecEquivFin q_M).symm ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ ⟨r.val - 1, by have := r.isLt; omega⟩

/-- Exact Clifford+T phase-flip on `sel == pat` using `prepAnc` and `prepFlag`. -/
def slotPhaseOnPatWord (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1)) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  let w_m := mcxPatternWord (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    pat
  adjointCliffordTWord w_m ++ pauliZWord (slotHamPrepFlag a_qeq q_M k d) ++ w_m

/-- Exact Clifford+T controlled-Z on `(sel == pat) → probe[b_i]` using `prepAnc` and `prepFlag`. -/
def slotCZOnPatWord (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1)) (b_i : Fin (4 * k)) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  let w_m := mcxPatternWord (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    pat
  have hne : slotHamPrepFlag a_qeq q_M k d ≠ slotHamProbeEmb a_qeq q_M k d b_i :=
    offsetEmb_ne_wire _ _ (Or.inl (by unfold slotHamAncWidth; omega)) b_i
  adjointCliffordTWord w_m ++ czWord (slotHamPrepFlag a_qeq q_M k d) (slotHamProbeEmb a_qeq q_M k d b_i) hne ++ w_m

/-- Exact Clifford+T diagonal sign + probe-Z word for index `i : Fin M`. -/
def slotDiagItemWord {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M) (i : Fin M) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  (if w i < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 0 i) else []) ++
  (if lam * qubitSign (g i) < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) else []) ++
  slotCZOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) (b i)

/-- Full exact Clifford+T diagonal sign + probe-Z operator across all `i : Fin M`
    (0 synthesis error, 0 extra ancillas, `≤ M * (324 * q_M + 367)` gates). -/
def slotDiagWord {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  (List.finRange M).flatMap (slotDiagItemWord a_qeq d hqM w lam b g)

lemma slotPhaseOnPatWord_length_le (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1)) :
    (slotPhaseOnPatWord a_qeq q_M k d pat).length ≤ 108 * (q_M + 1) + 16 := by
  dsimp only [slotPhaseOnPatWord]
  simp only [List.length_append, adjointCliffordTWord_length]
  have hm := mcxPatternWord_length_le (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))) pat
  have hz : (pauliZWord (slotHamPrepFlag a_qeq q_M k d)).length = 4 := by rfl
  omega

lemma slotCZOnPatWord_length_le (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1)) (b_i : Fin (4 * k)) :
    (slotCZOnPatWord a_qeq q_M k d pat b_i).length ≤ 108 * (q_M + 1) + 15 := by
  dsimp only [slotCZOnPatWord]
  simp only [List.length_append, adjointCliffordTWord_length]
  have hm := mcxPatternWord_length_le (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))) pat
  have hcz : (czWord (slotHamPrepFlag a_qeq q_M k d) (slotHamProbeEmb a_qeq q_M k d b_i)
      (offsetEmb_ne_wire _ _ (Or.inl (by unfold slotHamAncWidth; omega)) b_i)).length = 3 := rfl
  omega

lemma slotDiagWord_length_le {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M) :
    (slotDiagWord a_qeq d hqM w lam b g).length ≤ M * (324 * (q_M + 1) + 47) := by
  have hitem : ∀ i ∈ List.finRange M,
      (slotDiagItemWord a_qeq d hqM w lam b g i).length ≤ 324 * (q_M + 1) + 47 := fun i _ => by
    dsimp only [slotDiagItemWord]
    simp only [List.length_append]
    have h1 : (if w i < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 0 i) else []).length ≤
        108 * (q_M + 1) + 16 := by
      split_ifs
      · exact slotPhaseOnPatWord_length_le _ _ _ _ _
      · simp
    have h2 : (if lam * qubitSign (g i) < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) else []).length ≤
        108 * (q_M + 1) + 16 := by
      split_ifs
      · exact slotPhaseOnPatWord_length_le _ _ _ _ _
      · simp
    have h3 := slotCZOnPatWord_length_le a_qeq q_M k d (slotSelPat hqM 1 i) (b i)
    omega
  have hfm : ∀ {α β : Type} (L : List α) (f : α → List β) (B : ℕ),
      (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
    intro α β L f B hB
    induction L with
    | nil => simp
    | cons a rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hB a List.mem_cons_self
        have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        calc (f a).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
          _ = (rest.length + 1) * B := by ring
  simpa [slotDiagWord, List.length_finRange] using hfm (List.finRange M) _ _ hitem

/-- Exact clean-ancilla diagonal action of `slotPhaseOnPatWord`:
    on any `y` with `prepAnc = 0, prepFlag = 0`, `evalCliffordTWord (slotPhaseOnPatWord ... pat) x y`
    equals `if x = y then (if sel(y) = pat then -1 else 1) else 0`. -/
private lemma evalCliffordTWord_slotPhaseOnPat_clean (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1))
    (x y : QubitVec (slotHamTotal a_qeq q_M k d))
    (hpa : ∀ r : Fin (q_M + 1), y (slotHamPrepAncEmb a_qeq q_M k d r) = 0)
    (hpf : y (slotHamPrepFlag a_qeq q_M k d) = 0) :
    evalCliffordTWord (slotPhaseOnPatWord a_qeq q_M k d pat) x y =
      if x = y then
        if (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = pat then (-1 : ℂ) else 1
      else 0 := by
  dsimp only [slotPhaseOnPatWord]
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint,
    evalCliffordTWord_pauliZ]
  obtain ⟨π, hπ_ev, hπ_cl⟩ := evalCliffordTWord_mcxPattern (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    pat
  rw [hπ_ev, permMat_conjTranspose]
  have hmul : ((permMat π.symm * Matrix.diagonal (fun z : QubitVec (slotHamTotal a_qeq q_M k d) =>
      if z (slotHamPrepFlag a_qeq q_M k d) = 1 then (-1 : ℂ) else 1)) * permMat π) x y =
      if x = y then
        if (π y) (slotHamPrepFlag a_qeq q_M k d) = 1 then (-1 : ℂ) else 1
      else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (π y)]
      · simp only [permMat, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, ↓reduceIte, mul_one]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      · intro w _ hw; simp [Matrix.diagonal_apply_ne _ hw]
      · simp
    · intro z _ hz; simp [permMat, hz]
    · simp
  rw [hmul, hπ_cl y hpa, Function.update_self, hpf]
  have h01 : (1 : Qubit) - 0 = 1 := by decide
  have h0ne1 : (0 : Qubit) ≠ 1 := by decide
  by_cases hxy : x = y
  · rw [ite_pos_sl hxy, ite_pos_sl hxy]
    by_cases hpat : (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = pat
    · have hall : ∀ r : Fin (q_M + 1), y (slotHamSelEmb a_qeq q_M k d r) = pat r := congrFun hpat
      rw [ite_pos_sl hall, ite_pos_sl hpat, h01, ite_pos_sl rfl]
    · have hnot : ¬ ∀ r : Fin (q_M + 1), y (slotHamSelEmb a_qeq q_M k d r) = pat r :=
        fun h => hpat (funext h)
      rw [ite_neg_sl hnot, ite_neg_sl hpat, ite_neg_sl h0ne1]
  · rw [ite_neg_sl hxy, ite_neg_sl hxy]

/-- Exact clean-ancilla diagonal action of `slotCZOnPatWord`:
    on any `y` with `prepAnc = 0, prepFlag = 0`, `evalCliffordTWord (slotCZOnPatWord ... pat b_i) x y`
    equals `if x = y then (if sel(y) = pat then qubitSign (y (probe b_i)) else 1) else 0`. -/
private lemma evalCliffordTWord_slotCZOnPat_clean (a_qeq q_M k d : ℕ) (pat : QubitVec (q_M + 1))
    (b_i : Fin (4 * k)) (x y : QubitVec (slotHamTotal a_qeq q_M k d))
    (hpa : ∀ r : Fin (q_M + 1), y (slotHamPrepAncEmb a_qeq q_M k d r) = 0)
    (hpf : y (slotHamPrepFlag a_qeq q_M k d) = 0) :
    evalCliffordTWord (slotCZOnPatWord a_qeq q_M k d pat b_i) x y =
      if x = y then
        if (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = pat then
          (qubitSign (y (slotHamProbeEmb a_qeq q_M k d b_i)) : ℂ)
        else 1
      else 0 := by
  dsimp only [slotCZOnPatWord]
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint]
  have hcz := evalCliffordTWord_cz (slotHamPrepFlag a_qeq q_M k d) (slotHamProbeEmb a_qeq q_M k d b_i)
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold slotHamAncWidth; omega)) b_i)
  rw [hcz]
  obtain ⟨π, hπ_ev, hπ_cl⟩ := evalCliffordTWord_mcxPattern (q_M + 1)
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    pat
  rw [hπ_ev, permMat_conjTranspose]
  have hmul : ((permMat π.symm * Matrix.diagonal (fun z : QubitVec (slotHamTotal a_qeq q_M k d) =>
      if z (slotHamPrepFlag a_qeq q_M k d) = 1 then
        (qubitSign (z (slotHamProbeEmb a_qeq q_M k d b_i)) : ℂ)
      else 1)) * permMat π) x y =
      if x = y then
        if (π y) (slotHamPrepFlag a_qeq q_M k d) = 1 then
          (qubitSign ((π y) (slotHamProbeEmb a_qeq q_M k d b_i)) : ℂ)
        else 1
      else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π y)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (π y)]
      · simp only [permMat, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, ↓reduceIte, mul_one]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      · intro w _ hw; simp [Matrix.diagonal_apply_ne _ hw]
      · simp
    · intro z _ hz; simp [permMat, hz]
    · simp
  have hne_pf_pr : slotHamProbeEmb a_qeq q_M k d b_i ≠ slotHamPrepFlag a_qeq q_M k d :=
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold slotHamAncWidth; omega)) b_i).symm
  rw [hmul, hπ_cl y hpa, Function.update_self, Function.update_of_ne hne_pf_pr, hpf]
  have h01 : (1 : Qubit) - 0 = 1 := by decide
  have h0ne1 : (0 : Qubit) ≠ 1 := by decide
  by_cases hxy : x = y
  · rw [ite_pos_sl hxy, ite_pos_sl hxy]
    by_cases hpat : (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = pat
    · have hall : ∀ r : Fin (q_M + 1), y (slotHamSelEmb a_qeq q_M k d r) = pat r := congrFun hpat
      rw [ite_pos_sl hall, ite_pos_sl hpat, h01, ite_pos_sl rfl]
    · have hnot : ¬ ∀ r : Fin (q_M + 1), y (slotHamSelEmb a_qeq q_M k d r) = pat r :=
        fun h => hpat (funext h)
      rw [ite_neg_sl hnot, ite_neg_sl hpat, ite_neg_sl h0ne1]
  · rw [ite_neg_sl hxy, ite_neg_sl hxy]

/-- Target diagonal eigenvalue of `slotDiagWord` on a clean basis state `y`. -/
def slotDiagSign {M q_M k : ℕ} (a_qeq d : ℕ) (w : Fin M → ℝ) (lam : ℝ)
    (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (y : QubitVec (slotHamTotal a_qeq q_M k d)) : ℂ :=
  let a : ℕ := (qubitVecEquivFin q_M (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r))).val
  if h : a < M then
    if y (slotHamSelBit a_qeq q_M k d) = 0 then
      if w ⟨a, h⟩ < 0 then (-1 : ℂ) else 1
    else
      (if lam * qubitSign (g ⟨a, h⟩) < 0 then (-1 : ℂ) else 1) *
        (qubitSign (y (slotHamProbeEmb a_qeq q_M k d (b ⟨a, h⟩))) : ℂ)
  else 1

/-- Exact clean-ancilla diagonal evaluation of `slotDiagWord` across all `i : Fin M`. -/
lemma evalCliffordTWord_slotDiag_clean {M q_M k : ℕ} (a_qeq d : ℕ) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (x y : QubitVec (slotHamTotal a_qeq q_M k d))
    (hpa : ∀ r : Fin (q_M + 1), y (slotHamPrepAncEmb a_qeq q_M k d r) = 0)
    (hpf : y (slotHamPrepFlag a_qeq q_M k d) = 0) :
    evalCliffordTWord (slotDiagWord a_qeq d hqM w lam b g) x y =
      if x = y then slotDiagSign a_qeq d w lam b g y else 0 := by
  have hmul_diag : ∀ (w₁ w₂ : List (CliffordTGate (slotHamTotal a_qeq q_M k d)))
      (c₁ c₂ : ℂ),
      (∀ z, evalCliffordTWord w₁ z y = if z = y then c₁ else 0) →
      (∀ z, evalCliffordTWord w₂ z y = if z = y then c₂ else 0) →
      ∀ z, evalCliffordTWord (w₁ ++ w₂) z y = if z = y then c₁ * c₂ else 0 := by
    intro w₁ w₂ c₁ c₂ h₁ h₂ z
    rw [evalCliffordTWord_append, Matrix.mul_apply, Finset.sum_eq_single y]
    · rw [h₁ z, h₂ y, ite_pos_sl rfl]
      by_cases hzy : z = y <;> simp [hzy]
    · intro u _ hu; rw [h₂ u, ite_neg_sl hu, mul_zero]
    · simp
  have hpat_iff : ∀ (bit : Qubit) (i : Fin M),
      ((fun r : Fin (q_M + 1) => y (slotHamSelEmb a_qeq q_M k d r)) = slotSelPat hqM bit i) ↔
      (y (slotHamSelBit a_qeq q_M k d) = bit ∧
        (qubitVecEquivFin q_M (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val) := by
    intro bit i
    constructor
    · intro h
      have h0 := congrFun h ⟨0, Nat.zero_lt_succ _⟩
      have hsel0 : slotHamSelEmb a_qeq q_M k d ⟨0, Nat.zero_lt_succ _⟩ = slotHamSelBit a_qeq q_M k d :=
        Fin.ext (by simp [slotHamSelEmb, slotHamSelBit, offsetEmb_apply])
      rw [hsel0] at h0
      refine ⟨h0, ?_⟩
      have htail : (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r)) =
          (qubitVecEquivFin q_M).symm ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ := funext fun r => by
        have hr := congrFun h ⟨r.val + 1, by omega⟩
        have hselr : slotHamSelEmb a_qeq q_M k d ⟨r.val + 1, by omega⟩ =
            slotHamSelAddrEmb a_qeq q_M k d r :=
          Fin.ext (by simp [slotHamSelEmb, slotHamSelAddrEmb, offsetEmb_apply]; omega)
        rw [hselr] at hr
        dsimp only [slotSelPat] at hr
        rw [dite_neg_sl (by omega)] at hr
        exact hr
      rw [htail, (qubitVecEquivFin q_M).apply_symm_apply]
    · rintro ⟨hb, ha⟩
      funext r
      dsimp only [slotSelPat]
      by_cases hr0 : r.val = 0
      · rw [dite_pos_sl hr0]
        have hsel0 : slotHamSelEmb a_qeq q_M k d r = slotHamSelBit a_qeq q_M k d :=
          Fin.ext (by simp [slotHamSelEmb, slotHamSelBit, offsetEmb_apply, hr0])
        rw [hsel0]; exact hb
      · rw [dite_neg_sl hr0]
        have hselr : slotHamSelEmb a_qeq q_M k d r =
            slotHamSelAddrEmb a_qeq q_M k d ⟨r.val - 1, by have := r.isLt; omega⟩ :=
          Fin.ext (by simp [slotHamSelEmb, slotHamSelAddrEmb, offsetEmb_apply]; omega)
        rw [hselr]
        have heq_fin : qubitVecEquivFin q_M (fun s : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d s)) =
            ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ := Fin.ext ha
        have hsym := congrArg (qubitVecEquivFin q_M).symm heq_fin
        rw [(qubitVecEquivFin q_M).symm_apply_apply] at hsym
        exact congrFun hsym _
  have hitem_eval : ∀ (i : Fin M) (z : QubitVec (slotHamTotal a_qeq q_M k d)),
      evalCliffordTWord (slotDiagItemWord a_qeq d hqM w lam b g i) z y =
        if z = y then
          if (qubitVecEquivFin q_M (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val then
            if y (slotHamSelBit a_qeq q_M k d) = 0 then
              if w i < 0 then (-1 : ℂ) else 1
            else
              (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) *
                (qubitSign (y (slotHamProbeEmb a_qeq q_M k d (b i))) : ℂ)
          else 1
        else 0 := fun i z => by
    dsimp only [slotDiagItemWord]
    have h1 : ∀ u, evalCliffordTWord
        (if w i < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 0 i) else []) u y =
        if u = y then
          if w i < 0 ∧ y (slotHamSelBit a_qeq q_M k d) = 0 ∧
              (qubitVecEquivFin q_M (fun r => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val
          then (-1 : ℂ) else 1
        else 0 := fun u => by
      by_cases hwi : w i < 0
      · rw [ite_pos_sl hwi, evalCliffordTWord_slotPhaseOnPat_clean a_qeq q_M k d _ u y hpa hpf]
        by_cases huy : u = y
        · rw [ite_pos_sl huy, ite_pos_sl huy]
          by_cases hp : (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = slotSelPat hqM 0 i
          · rw [ite_pos_sl hp, ite_pos_sl ⟨hwi, (hpat_iff 0 i).mp hp⟩]
          · rw [ite_neg_sl hp, ite_neg_sl (fun h => hp ((hpat_iff 0 i).mpr h.2))]
        · rw [ite_neg_sl huy, ite_neg_sl huy]
      · rw [ite_neg_sl hwi]; simp only [evalCliffordTWord, Matrix.one_apply]
        by_cases huy : u = y
        · rw [ite_pos_sl huy, ite_pos_sl huy, ite_neg_sl (fun h => hwi h.1)]
        · rw [ite_neg_sl huy, ite_neg_sl huy]
    have h2 : ∀ u, evalCliffordTWord
        (if lam * qubitSign (g i) < 0 then slotPhaseOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) else []) u y =
        if u = y then
          if lam * qubitSign (g i) < 0 ∧ y (slotHamSelBit a_qeq q_M k d) = 1 ∧
              (qubitVecEquivFin q_M (fun r => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val
          then (-1 : ℂ) else 1
        else 0 := fun u => by
      by_cases hli : lam * qubitSign (g i) < 0
      · rw [ite_pos_sl hli, evalCliffordTWord_slotPhaseOnPat_clean a_qeq q_M k d _ u y hpa hpf]
        by_cases huy : u = y
        · rw [ite_pos_sl huy, ite_pos_sl huy]
          by_cases hp : (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = slotSelPat hqM 1 i
          · rw [ite_pos_sl hp, ite_pos_sl ⟨hli, (hpat_iff 1 i).mp hp⟩]
          · rw [ite_neg_sl hp, ite_neg_sl (fun h => hp ((hpat_iff 1 i).mpr h.2))]
        · rw [ite_neg_sl huy, ite_neg_sl huy]
      · rw [ite_neg_sl hli]; simp only [evalCliffordTWord, Matrix.one_apply]
        by_cases huy : u = y
        · rw [ite_pos_sl huy, ite_pos_sl huy, ite_neg_sl (fun h => hli h.1)]
        · rw [ite_neg_sl huy, ite_neg_sl huy]
    have h3 : ∀ u, evalCliffordTWord (slotCZOnPatWord a_qeq q_M k d (slotSelPat hqM 1 i) (b i)) u y =
        if u = y then
          if y (slotHamSelBit a_qeq q_M k d) = 1 ∧
              (qubitVecEquivFin q_M (fun r => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val
          then (qubitSign (y (slotHamProbeEmb a_qeq q_M k d (b i))) : ℂ) else 1
        else 0 := fun u => by
      rw [evalCliffordTWord_slotCZOnPat_clean a_qeq q_M k d _ _ u y hpa hpf]
      by_cases huy : u = y
      · rw [ite_pos_sl huy, ite_pos_sl huy]
        by_cases hp : (fun r => y (slotHamSelEmb a_qeq q_M k d r)) = slotSelPat hqM 1 i
        · rw [ite_pos_sl hp, ite_pos_sl ((hpat_iff 1 i).mp hp)]
        · rw [ite_neg_sl hp, ite_neg_sl (fun h => hp ((hpat_iff 1 i).mpr h))]
      · rw [ite_neg_sl huy, ite_neg_sl huy]
    have h12 := hmul_diag _ _ _ _ h1 h2
    have h123 := hmul_diag _ _ _ _ h12 h3 z
    rw [h123]
    by_cases hzy : z = y
    · rw [ite_pos_sl hzy, ite_pos_sl hzy]
      by_cases ha : (qubitVecEquivFin q_M (fun r => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val
      · rw [ite_pos_sl ha]
        rcases qbit_cases_sl (y (slotHamSelBit a_qeq q_M k d)) with hb | hb
        · have h0ne1 : (0 : Qubit) ≠ 1 := by decide
          simp [hb, ha, h0ne1]
        · have h1ne0 : (1 : Qubit) ≠ 0 := by decide
          simp [hb, ha, h1ne0]
      · simp [ha]
    · rw [ite_neg_sl hzy, ite_neg_sl hzy]
  have hlist : ∀ (L : List (Fin M)), L.Nodup →
      ∀ z, evalCliffordTWord (L.flatMap (slotDiagItemWord a_qeq d hqM w lam b g)) z y =
        if z = y then
          ∏ i ∈ L.toFinset,
            if (qubitVecEquivFin q_M (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r))).val = i.val then
              if y (slotHamSelBit a_qeq q_M k d) = 0 then
                if w i < 0 then (-1 : ℂ) else 1
              else
                (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) *
                  (qubitSign (y (slotHamProbeEmb a_qeq q_M k d (b i))) : ℂ)
            else 1
        else 0 := by
    intro L hnd
    induction L with
    | nil =>
        intro z
        simp only [List.flatMap_nil, evalCliffordTWord, Matrix.one_apply, List.toFinset_nil,
          Finset.prod_empty]
    | cons i₀ rest ih =>
        obtain ⟨hi0, hnd_r⟩ := List.nodup_cons.mp hnd
        intro z
        rw [List.flatMap_cons]
        have hcomb := hmul_diag _ _ _ _ (hitem_eval i₀) (ih hnd_r) z
        rw [hcomb]
        by_cases hzy : z = y
        · rw [ite_pos_sl hzy, ite_pos_sl hzy, List.toFinset_cons,
            Finset.prod_insert (by simpa using hi0)]
        · rw [ite_neg_sl hzy, ite_neg_sl hzy]
  dsimp only [slotDiagWord]
  rw [hlist (List.finRange M) (List.nodup_finRange M) x]
  by_cases hxy : x = y
  · rw [ite_pos_sl hxy, ite_pos_sl hxy]
    have hfin : (List.finRange M).toFinset = Finset.univ := by ext i; simp
    rw [hfin]
    dsimp only [slotDiagSign]
    set a := (qubitVecEquivFin q_M (fun r : Fin q_M => y (slotHamSelAddrEmb a_qeq q_M k d r))).val
    by_cases hlt : a < M
    · rw [dite_pos_sl hlt]
      rw [Finset.prod_eq_single (⟨a, hlt⟩ : Fin M)]
      · simp
      · intro i _ hi
        have hne : a ≠ i.val := fun h => hi (Fin.ext h.symm)
        rw [ite_neg_sl hne]
      · simp
    · rw [dite_neg_sl hlt]
      refine Finset.prod_eq_one fun i _ => ?_
      have hne : a ≠ i.val := fun h => hlt (h ▸ i.isLt)
      rw [ite_neg_sl hne]
  · rw [ite_neg_sl hxy, ite_neg_sl hxy]

/-- **Compiled Zero-Phase Hashed-Slot Hamiltonian Block-Encoding Word (`compiledSlotHamEncWord`):**
    Combines ONE call to coherent filtered effects `w_qeq`, exact Clifford+T `slotDiagWord`, and
    `binaryTreePrepWord` on `(q_M + 1)` selector qubits (**ZERO `+ M` qubits**!). -/
def compiledSlotHamEncWord {M a_qeq q_M k d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel : ℕ) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (slotHamTotal a_qeq q_M k d)) :=
  let w_prep := binaryTreePrepWord fsk p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
  adjointCliffordTWord w_prep ++
    slotDiagWord a_qeq d hqM w lam b g ++
    embedCliffordTWord (slotHamQeqEmb a_qeq q_M k d) w_qeq ++
    w_prep

/-- **Compiled Hashed-Slot Hamiltonian Block-Encoding Theorem (`evalCliffordTWord_compiledSlotHamEnc`):**
    Produces an EXACT target unitary `U_A ∈ U(QubitVec (slotHamAncWidth a_qeq q_M + (4 * k + d)))`
    such that:
    1. Gate length `≤ w_qeq.length + M * (324 * (q_M + 1) + 47) + 2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))`,
    2. `zeroBlock (reindexMat (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d)) U_A)` equals
       `reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat`
       **EXACTLY (0 error!)**,
    3. `‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * (2 ^ (q_M + 1) * 2 ^ (-(p_sel : ℝ)))` (global phase **0**!). -/
theorem evalCliffordTWord_compiledSlotHamEnc {M a_qeq q_M k d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel : ℕ) (hp_sel : 1 ≤ p_sel) (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (hα : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|))
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d))))
    (QEQ : Fin M → HermitianMat (QubitVec d) ℂ)
    (hQEQ_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0) :
    let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
    let w_ham := compiledSlotHamEncWord fsk p_sel hqM w lam b g w_qeq
    let H_flat : HermitianMat (QubitVec (4 * k + d)) ℂ :=
      ⟨reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat, by
        show (reindexMat (splitAddEquiv (4 * k) d).symm _ )ᴴ = _
        ext u v
        simp only [Matrix.conjTranspose_apply, reindexMat]
        have hH := congrFun₂ (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).H.eq
          ((splitAddEquiv (4 * k) d).symm u) ((splitAddEquiv (4 * k) d).symm v)
        exact hH⟩
    w_ham.length ≤
      w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12)) ∧
    ∃ U_A : Matrix (QubitVec (slotHamTotal a_qeq q_M k d)) (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ,
      U_A ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ ∧
      zeroBlock (fun p q : QubitVec (slotHamAncWidth a_qeq q_M) × QubitVec (4 * k + d) =>
        U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) p)
            (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) q)) = H_flat.mat ∧
      ‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
  intro α_slot w_ham H_flat
  let w_prep := binaryTreePrepWord fsk p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
  have hlen : w_ham.length ≤
      w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12)) := by
    dsimp only [w_ham, compiledSlotHamEncWord]
    simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
    have hd := slotDiagWord_length_le a_qeq d hqM w lam b g
    have hp := binaryTreePrepWord_length_le fsk p_sel hp_sel
      (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
      (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
      (offsetEmb_disj _ _ (Or.inl (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (slotPrepVec M q_M w lam)
    omega
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_sel hp_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
    (slotPrepVec_nonneg M q_M w lam)
    (slotPrepVec_norm_sq hqM w lam hα)
  let U_prep_t := binaryTreePrepTarget fsk p_sel
    (slotHamSelEmb a_qeq q_M k d) (slotHamPrepAncEmb a_qeq q_M k d) (slotHamPrepFlag a_qeq q_M k d)
    (slotHamSelEmb a_qeq q_M k d).injective (slotHamPrepAncEmb a_qeq q_M k d).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (slotPrepVec M q_M w lam)
  let D_mat := evalCliffordTWord (slotDiagWord a_qeq d hqM w lam b g)
  let Q_mat := evalCliffordTWord (embedCliffordTWord (slotHamQeqEmb a_qeq q_M k d) w_qeq)
  let M_mid := D_mat * Q_mat
  let U_A := U_prep_tᴴ * M_mid * U_prep_t
  have hM_u : M_mid ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ :=
    mul_mem (evalCliffordTWord_mem_unitary _) (evalCliffordTWord_mem_unitary _)
  have hUp_u : U_prep_t ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := hprep_spec.1
  have hUpH_u : U_prep_tᴴ ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h1 := (Matrix.mem_unitaryGroup_iff').mp hUp_u
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hUA_u : U_A ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ :=
    mul_mem (mul_mem hUpH_u hM_u) hUp_u
  -- (A) Global-phase-free operator norm bound `‖evalCliffordTWord w_ham - U_A‖ ≤ 2 * 2^{q_M+1} * 2^{-p_sel}`
  obtain ⟨φ_p, hφ_p⟩ := hprep_spec.2.1
  have herr : ‖evalCliffordTWord w_ham - U_A‖ ≤
      2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
    let Wp := Complex.exp (Complex.I * (φ_p : ℂ)) • evalCliffordTWord w_prep
    have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hWp_u : Wp ∈ Matrix.unitaryGroup (QubitVec (slotHamTotal a_qeq q_M k d)) ℂ := by
      have hu := evalCliffordTWord_mem_unitary w_prep
      rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hphase, one_smul]
      exact hu
    have hwham_eq : evalCliffordTWord w_ham = Wpᴴ * M_mid * Wp := by
      dsimp only [w_ham, compiledSlotHamEncWord, Wp, M_mid, D_mat, Q_mat, w_prep]
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
        evalCliffordTWord_adjoint, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hphase, one_smul]
      simp only [Matrix.mul_assoc]
    have hsplit : Wpᴴ * M_mid * Wp - U_prep_tᴴ * M_mid * U_prep_t =
        (Wp - U_prep_t)ᴴ * M_mid * Wp + U_prep_tᴴ * M_mid * (Wp - U_prep_t) := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    have hM1 : ‖M_mid‖ ≤ 1 := unitary_l2_opNorm_le_one hM_u
    have hWp1 : ‖Wp‖ ≤ 1 := unitary_l2_opNorm_le_one hWp_u
    have hUt1 : ‖U_prep_t‖ ≤ 1 := unitary_l2_opNorm_le_one hUp_u
    have ht1 : ‖(Wp - U_prep_t)ᴴ * M_mid * Wp‖ ≤ (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by
      calc ‖(Wp - U_prep_t)ᴴ * M_mid * Wp‖
          ≤ ‖(Wp - U_prep_t)ᴴ * M_mid‖ * ‖Wp‖ := norm_mul_le _ _
        _ ≤ (‖(Wp - U_prep_t)ᴴ‖ * ‖M_mid‖) * ‖Wp‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hφ_p hM1 (norm_nonneg _) (by positivity))
              hWp1 (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by ring
    have ht2 : ‖U_prep_tᴴ * M_mid * (Wp - U_prep_t)‖ ≤ (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by
      calc ‖U_prep_tᴴ * M_mid * (Wp - U_prep_t)‖
          ≤ ‖U_prep_tᴴ * M_mid‖ * ‖Wp - U_prep_t‖ := norm_mul_le _ _
        _ ≤ (‖U_prep_tᴴ‖ * ‖M_mid‖) * ‖Wp - U_prep_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hUt1 hM1 (norm_nonneg _) zero_le_one)
              hφ_p (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)) := by ring
    rw [hwham_eq]
    change ‖Wpᴴ * M_mid * Wp - U_prep_tᴴ * M_mid * U_prep_t‖ ≤ _
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  -- (B) Exact zeroBlock of `U_A` equals `H_flat.mat`
  have hzb : zeroBlock (fun p q : QubitVec (slotHamAncWidth a_qeq q_M) × QubitVec (4 * k + d) =>
      U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) p)
          (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) q)) = H_flat.mat := by
    let mkState : QubitVec (q_M + 1) → QubitVec (4 * k) → QubitVec d →
        QubitVec (slotHamTotal a_qeq q_M k d) := fun s z x u =>
      if h1 : u.val < a_qeq then 0
      else if h2 : u.val < a_qeq + (q_M + 1) then s ⟨u.val - a_qeq, by omega⟩
      else if h3 : u.val < slotHamAncWidth a_qeq q_M then 0
      else if h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k then
        z ⟨u.val - slotHamAncWidth a_qeq q_M, by omega⟩
      else x ⟨u.val - (slotHamAncWidth a_qeq q_M + 4 * k), by have := u.isLt; unfold slotHamTotal at this; omega⟩
    have hmk_init : ∀ (z : QubitVec (4 * k)) (x : QubitVec d),
        splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, splitAddEquiv (4 * k) d (z, x)) =
          mkState 0 z x := fun z x => funext fun u => by
      dsimp only [splitAddEquiv, Equiv.coe_fn_mk, mkState]
      by_cases h1 : u.val < a_qeq
      · have hanc : u.val < slotHamAncWidth a_qeq q_M := by unfold slotHamAncWidth; omega
        rw [dite_pos_sl hanc, dite_pos_sl h1]; rfl
      · rw [dite_neg_sl h1]
        by_cases h2 : u.val < a_qeq + (q_M + 1)
        · have hanc : u.val < slotHamAncWidth a_qeq q_M := by unfold slotHamAncWidth; omega
          rw [dite_pos_sl hanc, dite_pos_sl h2]; rfl
        · rw [dite_neg_sl h2]
          by_cases h3 : u.val < slotHamAncWidth a_qeq q_M
          · rw [dite_pos_sl h3, dite_pos_sl h3]; rfl
          · rw [dite_neg_sl h3, dite_neg_sl h3]
            by_cases h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k
            · rw [dite_pos_sl h4, dite_pos_sl (show (⟨u.val - slotHamAncWidth a_qeq q_M, _⟩ : Fin (4 * k + d)).val < 4 * k by dsimp only; omega)]
            · rw [dite_neg_sl h4, dite_neg_sl (show ¬ (⟨u.val - slotHamAncWidth a_qeq q_M, _⟩ : Fin (4 * k + d)).val < 4 * k by dsimp only; omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_sel : ∀ s z x r, mkState s z x (slotHamSelEmb a_qeq q_M k d r) = s r := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamSelEmb a_qeq q_M k d r).val = a_qeq + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by omega), dite_pos_sl (by have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_bit : ∀ s z x, mkState s z x (slotHamSelBit a_qeq q_M k d) = s 0 := fun s z x => by
      have h0 : slotHamSelBit a_qeq q_M k d = slotHamSelEmb a_qeq q_M k d 0 :=
        Fin.ext (by simp [slotHamSelBit, slotHamSelEmb, offsetEmb_apply])
      rw [h0, hmk_sel]
    have hmk_addr : ∀ s z x (r : Fin q_M),
        mkState s z x (slotHamSelAddrEmb a_qeq q_M k d r) = s ⟨r.val + 1, by omega⟩ := fun s z x r => by
      have hr : slotHamSelAddrEmb a_qeq q_M k d r = slotHamSelEmb a_qeq q_M k d ⟨r.val + 1, by omega⟩ :=
        Fin.ext (by simp [slotHamSelAddrEmb, slotHamSelEmb, offsetEmb_apply]; omega)
      rw [hr, hmk_sel]
    have hmk_pa : ∀ s z x r, mkState s z x (slotHamPrepAncEmb a_qeq q_M k d r) = 0 := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamPrepAncEmb a_qeq q_M k d r).val = a_qeq + (q_M + 1) + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by omega), dite_neg_sl (by omega),
        dite_pos_sl (by unfold slotHamAncWidth; have := r.isLt; omega)]
    have hmk_pf : ∀ s z x, mkState s z x (slotHamPrepFlag a_qeq q_M k d) = 0 := fun s z x => by
      dsimp only [mkState]
      have hv : (slotHamPrepFlag a_qeq q_M k d).val = a_qeq + (q_M + 1) + (q_M + 1) := rfl
      rw [dite_neg_sl (by omega), dite_neg_sl (by omega),
        dite_pos_sl (by unfold slotHamAncWidth; omega)]
    have hmk_pr : ∀ s z x r, mkState s z x (slotHamProbeEmb a_qeq q_M k d r) = z r := fun s z x r => by
      dsimp only [mkState]
      have hv : (slotHamProbeEmb a_qeq q_M k d r).val = slotHamAncWidth a_qeq q_M + r.val := offsetEmb_apply _ _ _ _ r
      rw [dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
        dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
        dite_neg_sl (by omega), dite_pos_sl (by have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)
    have hmk_col0 : ∀ (z : QubitVec (4 * k)) (x : QubitVec d) (v : QubitVec (slotHamTotal a_qeq q_M k d)),
        U_prep_t v (mkState 0 z x) =
          if v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x then
            (slotPrepVec M q_M w lam (fun r => v (slotHamSelEmb a_qeq q_M k d r)) : ℂ)
          else 0 := fun z x v => by
      dsimp only [U_prep_t]
      rw [hprep_spec.2.2 (mkState 0 z x) v
        (fun r => hmk_sel 0 z x r) (fun r => hmk_pa 0 z x r) (hmk_pf 0 z x)]
      have hiff : (∀ u, u ∉ Set.range (slotHamSelEmb a_qeq q_M k d) → v u = mkState 0 z x u) ↔
          v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x := by
        constructor
        · intro h; funext u
          by_cases hu : u ∈ Set.range (slotHamSelEmb a_qeq q_M k d)
          · obtain ⟨r, rfl⟩ := hu
            exact (hmk_sel (fun r' => v (slotHamSelEmb a_qeq q_M k d r')) z x r).symm
          · rw [h u hu]; dsimp only [mkState]
            by_cases h1 : u.val < a_qeq
            · rw [dite_pos_sl h1, dite_pos_sl h1]
            · rw [dite_neg_sl h1, dite_neg_sl h1]
              have h2 : ¬ u.val < a_qeq + (q_M + 1) := fun hlt =>
                hu ⟨⟨u.val - a_qeq, by omega⟩, Fin.ext (by simp [slotHamSelEmb, offsetEmb_apply]; omega)⟩
              rw [dite_neg_sl h2, dite_neg_sl h2]
        · intro h u hu; rw [h]; dsimp only [mkState]
          by_cases h1 : u.val < a_qeq
          · rw [dite_pos_sl h1, dite_pos_sl h1]
          · rw [dite_neg_sl h1, dite_neg_sl h1]
            have h2 : ¬ u.val < a_qeq + (q_M + 1) := fun hlt =>
              hu ⟨⟨u.val - a_qeq, by omega⟩, Fin.ext (by simp [slotHamSelEmb, offsetEmb_apply]; omega)⟩
            rw [dite_neg_sl h2, dite_neg_sl h2]
      by_cases hc : v = mkState (fun r => v (slotHamSelEmb a_qeq q_M k d r)) z x
      · rw [ite_pos_sl (hiff.mpr hc), ite_pos_sl hc]
      · rw [ite_neg_sl (mt hiff.mp hc), ite_neg_sl hc]
    have hQ_mk : ∀ (s₁ s₂ : QubitVec (q_M + 1)) (z₁ z₂ : QubitVec (4 * k)) (x₁ x₂ : QubitVec d),
        Q_mat (mkState s₁ z₁ x₁) (mkState s₂ z₂ x₂) =
          if s₁ = s₂ ∧ z₁ = z₂ then
            let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s₁ ⟨r.val + 1, by omega⟩)).val
            if h : a < M then (QEQ ⟨a, h⟩).mat x₁ x₂ else 0
          else 0 := fun s₁ s₂ z₁ z₂ x₁ x₂ => by
      dsimp only [Q_mat]
      rw [evalCliffordTWord_embed, liftSubsetMat]
      have hout_iff : (∀ u, u ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) →
            mkState s₁ z₁ x₁ u = mkState s₂ z₂ x₂ u) ↔ (s₁ 0 = s₂ 0 ∧ z₁ = z₂) := by
        constructor
        · intro h
          refine ⟨?_, funext fun r => ?_⟩
          · have hnot : slotHamSelBit a_qeq q_M k d ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) := by
              rintro ⟨t, ht⟩; rw [slotHamQeqEmb_apply] at ht; have hv := congrArg Fin.val ht
              by_cases h1 : t.val < a_qeq
              · rw [dite_pos_sl h1] at hv; simp [slotHamQeqAncEmb, slotHamSelBit, offsetEmb_apply] at hv; omega
              · rw [dite_neg_sl h1] at hv
                by_cases h2 : t.val < a_qeq + q_M
                · rw [dite_pos_sl h2] at hv; simp [slotHamSelAddrEmb, slotHamSelBit, offsetEmb_apply] at hv; omega
                · rw [dite_neg_sl h2] at hv; simp [slotHamDataEmb, slotHamSelBit, offsetEmb_apply] at hv
                  unfold slotHamAncWidth at hv; omega
            have heq := h _ hnot; rwa [hmk_bit, hmk_bit] at heq
          · have hnot : slotHamProbeEmb a_qeq q_M k d r ∉ Set.range (slotHamQeqEmb a_qeq q_M k d) := by
              rintro ⟨t, ht⟩; rw [slotHamQeqEmb_apply] at ht; have hv := congrArg Fin.val ht
              by_cases h1 : t.val < a_qeq
              · rw [dite_pos_sl h1] at hv; simp [slotHamQeqAncEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                unfold slotHamAncWidth at hv; omega
              · rw [dite_neg_sl h1] at hv
                by_cases h2 : t.val < a_qeq + q_M
                · rw [dite_pos_sl h2] at hv; simp [slotHamSelAddrEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                  unfold slotHamAncWidth at hv; omega
                · rw [dite_neg_sl h2] at hv; simp [slotHamDataEmb, slotHamProbeEmb, offsetEmb_apply] at hv
                  have := r.isLt; omega
            have heq := h _ hnot; rwa [hmk_pr, hmk_pr] at heq
        · rintro ⟨hb, rfl⟩ u hu
          dsimp only [mkState]
          by_cases h1 : u.val < a_qeq
          · rw [dite_pos_sl h1, dite_pos_sl h1]
          · rw [dite_neg_sl h1, dite_neg_sl h1]
            by_cases h2 : u.val < a_qeq + (q_M + 1)
            · rw [dite_pos_sl h2, dite_pos_sl h2]
              have h0 : u.val = a_qeq := by
                by_contra hne
                refine hu ⟨⟨a_qeq + (u.val - (a_qeq + 1)), by omega⟩, Fin.ext ?_⟩
                rw [slotHamQeqEmb_apply, dite_neg_sl (by dsimp only; omega), dite_pos_sl (by dsimp only; omega)]
                simp [slotHamSelAddrEmb, offsetEmb_apply]; omega
              have hfin : (⟨u.val - a_qeq, by omega⟩ : Fin (q_M + 1)) = 0 :=
                Fin.ext (by change u.val - a_qeq = 0; omega)
              rw [hfin]; exact hb
            · rw [dite_neg_sl h2, dite_neg_sl h2]
              by_cases h3 : u.val < slotHamAncWidth a_qeq q_M
              · rw [dite_pos_sl h3, dite_pos_sl h3]
              · rw [dite_neg_sl h3, dite_neg_sl h3]
                by_cases h4 : u.val < slotHamAncWidth a_qeq q_M + 4 * k
                · rw [dite_pos_sl h4, dite_pos_sl h4]
                · exfalso
                  have hu_lt : u.val < slotHamAncWidth a_qeq q_M + (4 * k + d) := u.isLt
                  refine hu ⟨⟨a_qeq + q_M + (u.val - (slotHamAncWidth a_qeq q_M + 4 * k)), by omega⟩, Fin.ext ?_⟩
                  rw [slotHamQeqEmb_apply, dite_neg_sl (by dsimp only; omega), dite_neg_sl (by dsimp only; omega)]
                  simp [slotHamDataEmb, offsetEmb_apply]; omega
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      have hproj : ∀ (s : QubitVec (q_M + 1)) (z : QubitVec (4 * k)) (x : QubitVec d),
          (fun r => mkState s z x (slotHamQeqEmb a_qeq q_M k d r)) =
            splitAddEquiv a_qeq (q_M + d) (0, eAD (qubitVecEquivFin q_M (fun t : Fin q_M => s ⟨t.val + 1, by omega⟩), x)) := by
        intro s z x; funext r
        rw [slotHamQeqEmb_apply]
        dsimp only [eAD, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
          splitAddEquiv, Equiv.coe_fn_mk]
        by_cases h1 : r.val < a_qeq
        · rw [dite_pos_sl h1, dite_pos_sl h1]
          dsimp only [mkState]
          have hv : (slotHamQeqAncEmb a_qeq q_M k d ⟨r.val, h1⟩).val = 0 + r.val := offsetEmb_apply _ _ _ _ _
          rw [dite_pos_sl (by omega)]; rfl
        · rw [dite_neg_sl h1, dite_neg_sl h1]
          by_cases h2 : r.val < a_qeq + q_M
          · rw [dite_pos_sl h2,
              dite_pos_sl (show (⟨r.val - a_qeq, by have := r.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega),
              hmk_addr]
            change s ⟨r.val - a_qeq + 1, _⟩ = ((qubitVecEquivFin q_M).symm (qubitVecEquivFin q_M (fun t : Fin q_M => s ⟨t.val + 1, by omega⟩))) _
            rw [(qubitVecEquivFin q_M).symm_apply_apply]
          · rw [dite_neg_sl h2,
              dite_neg_sl (show ¬ (⟨r.val - a_qeq, by have := r.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega)]
            dsimp only [mkState]
            have hv : (slotHamDataEmb a_qeq q_M k d ⟨r.val - (a_qeq + q_M), by have := r.isLt; omega⟩).val =
                slotHamAncWidth a_qeq q_M + 4 * k + (r.val - (a_qeq + q_M)) := offsetEmb_apply _ _ _ _ _
            rw [dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
              dite_neg_sl (by unfold slotHamAncWidth at hv; omega),
              dite_neg_sl (by omega), dite_neg_sl (by omega)]
            change x _ = x _; congr 1; apply Fin.ext; dsimp only; omega
      by_cases hout : s₁ 0 = s₂ 0 ∧ z₁ = z₂
      · rw [ite_pos_sl (hout_iff.mpr hout), hproj, hproj]
        set a₁ := qubitVecEquivFin q_M (fun t : Fin q_M => s₁ ⟨t.val + 1, by omega⟩)
        set a₂ := qubitVecEquivFin q_M (fun t : Fin q_M => s₂ ⟨t.val + 1, by omega⟩)
        have hentry := congrFun₂ hQEQ_zb (a₁, x₁) (a₂, x₂)
        change evalCliffordTWord w_qeq (splitAddEquiv a_qeq (q_M + d) (0, eAD (a₁, x₁)))
            (splitAddEquiv a_qeq (q_M + d) (0, eAD (a₂, x₂))) =
          paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0 (a₁, x₁) (a₂, x₂) at hentry
        rw [hentry]
        dsimp only [paddedIndexedBlockDiag]
        by_cases ha : a₁ = a₂
        · have hs : s₁ = s₂ := funext fun r => by
            by_cases hr0 : r.val = 0
            · have : r = 0 := Fin.ext hr0; subst this; exact hout.1
            · have htail := congrArg (qubitVecEquivFin q_M).symm ha
              rw [(qubitVecEquivFin q_M).symm_apply_apply, (qubitVecEquivFin q_M).symm_apply_apply] at htail
              have hval := congrFun htail ⟨r.val - 1, by have := r.isLt; omega⟩
              exact (congrArg s₁ (Fin.ext (by dsimp only; omega))).symm.trans
                (hval.trans (congrArg s₂ (Fin.ext (by dsimp only; omega))))
          rw [ite_pos_sl ha, ite_pos_sl ⟨hs, hout.2⟩]; rfl
        · have hsne : s₁ ≠ s₂ := fun h => ha (by subst h; rfl)
          rw [ite_neg_sl ha, ite_neg_sl (fun h => hsne h.1)]
      · rw [ite_neg_sl (mt hout_iff.mp hout), ite_neg_sl (fun h => hout ⟨congrFun h.1 0, h.2⟩)]
    have hDrow_mk : ∀ (z₁ : QubitVec (4 * k)) (x₁ : QubitVec d) (s : QubitVec (q_M + 1))
        (v : QubitVec (slotHamTotal a_qeq q_M k d)),
        D_mat (mkState s z₁ x₁) v =
          if v = mkState s z₁ x₁ then
            slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)
          else 0 := by
      intro z₁ x₁ s v
      have hDu' : D_matᴴ * D_mat = 1 := by
        have hu := (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary (slotDiagWord a_qeq d hqM w lam b g))
        rwa [Matrix.star_eq_conjTranspose] at hu
      have hcol_diag : ∀ u, D_mat u (mkState s z₁ x₁) =
          if u = mkState s z₁ x₁ then slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁) else 0 :=
        fun u => evalCliffordTWord_slotDiag_clean a_qeq d hqM w lam b g u (mkState s z₁ x₁)
          (hmk_pa s z₁ x₁) (hmk_pf s z₁ x₁)
      have hq_sq : ∀ q : Qubit, star (qubitSign q : ℂ) * (qubitSign q : ℂ) = 1 := fun q => by
        rcases qbit_cases_sl q with rfl | rfl <;> simp [qubitSign]
      have hsign_real : star (slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)) *
          slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁) = 1 := by
        dsimp only [slotDiagSign]
        by_cases ha : (qubitVecEquivFin q_M (fun r : Fin q_M => mkState s z₁ x₁ (slotHamSelAddrEmb a_qeq q_M k d r))).val < M
        · rw [dite_pos_sl ha]
          by_cases hb0 : mkState s z₁ x₁ (slotHamSelBit a_qeq q_M k d) = 0
          · rw [ite_pos_sl hb0]
            by_cases hw : w ⟨_, ha⟩ < 0
            · rw [ite_pos_sl hw]; simp
            · rw [ite_neg_sl hw]; simp
          · rw [ite_neg_sl hb0]
            by_cases hlg : lam * qubitSign (g ⟨_, ha⟩) < 0
            · rw [ite_pos_sl hlg, star_mul']
              have hst : star (qubitSign (mkState s z₁ x₁ (slotHamProbeEmb a_qeq q_M k d (b ⟨_, ha⟩))) : ℂ) =
                  (qubitSign (mkState s z₁ x₁ (slotHamProbeEmb a_qeq q_M k d (b ⟨_, ha⟩))) : ℂ) := by
                rw [Complex.star_def, Complex.conj_ofReal]
              have hq_sq' : ∀ q : Qubit, (qubitSign q : ℂ) * (qubitSign q : ℂ) = 1 := fun q => by
                rcases qbit_cases_sl q with rfl | rfl <;> simp [qubitSign]
              have hneg : star (-1 : ℂ) = -1 := by simp
              rw [hneg, hst]
              calc (-1 : ℂ) * (qubitSign _ : ℂ) * ((-1 : ℂ) * (qubitSign _ : ℂ))
                  = (qubitSign _ : ℂ) * (qubitSign _ : ℂ) := by ring
                _ = 1 := hq_sq' _
            · rw [ite_neg_sl hlg, one_mul, hq_sq]
        · rw [dite_neg_sl ha]; simp
      by_cases hv : v = mkState s z₁ x₁
      · subst hv; rw [ite_pos_sl rfl, hcol_diag, ite_pos_sl rfl]
      · rw [ite_neg_sl hv]
        have hzero := congrFun₂ hDu' (mkState s z₁ x₁) v
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
          ite_neg_sl (Ne.symm hv)] at hzero
        rw [Finset.sum_eq_single (mkState s z₁ x₁)] at hzero
        · rw [hcol_diag, ite_pos_sl rfl] at hzero
          have hne0 : star (slotDiagSign a_qeq d w lam b g (mkState s z₁ x₁)) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hsign_real; exact zero_ne_one hsign_real
          exact (mul_eq_zero.mp hzero).resolve_left hne0
        · intro u _ hu; rw [hcol_diag u, ite_neg_sl hu, star_zero, zero_mul]
        · simp
    ext u₁ u₂
    let p₁ := (splitAddEquiv (4 * k) d).symm u₁
    let p₂ := (splitAddEquiv (4 * k) d).symm u₂
    have hu₁ : u₁ = splitAddEquiv (4 * k) d (p₁.1, p₁.2) := ((splitAddEquiv (4 * k) d).apply_symm_apply u₁).symm
    have hu₂ : u₂ = splitAddEquiv (4 * k) d (p₂.1, p₂.2) := ((splitAddEquiv (4 * k) d).apply_symm_apply u₂).symm
    change U_A (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, u₁))
      (splitAddEquiv (slotHamAncWidth a_qeq q_M) (4 * k + d) (0, u₂)) =
      (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat p₁ p₂
    rw [hu₁, hu₂, hmk_init, hmk_init]
    dsimp only [U_A, M_mid]
    rw [Matrix.mul_apply]
    have hsum_v₂ : ∑ v₂ : QubitVec (slotHamTotal a_qeq q_M k d),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) v₂ * U_prep_t v₂ (mkState 0 p₂.1 p₂.2) =
        ∑ s : QubitVec (q_M + 1),
          (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) *
            (slotPrepVec M q_M w lam s : ℂ) := by
      let S : Finset (QubitVec (slotHamTotal a_qeq q_M k d)) :=
        Finset.univ.image (fun s : QubitVec (q_M + 1) => mkState s p₂.1 p₂.2)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun s _ => ?_
          rw [hmk_col0, show (fun r => mkState s p₂.1 p₂.2 (slotHamSelEmb a_qeq q_M k d r)) = s from
            funext (hmk_sel s p₂.1 p₂.2), ite_pos_sl rfl]
        · intro s₁ _ s₂ _ h; dsimp only at h; funext r; have := congrFun h (slotHamSelEmb a_qeq q_M k d r)
          rwa [hmk_sel, hmk_sel] at this
      · intro v₂ _ hv₂
        rw [hmk_col0]
        have hne : v₂ ≠ mkState (fun r => v₂ (slotHamSelEmb a_qeq q_M k d r)) p₂.1 p₂.2 := fun h =>
          hv₂ (Finset.mem_image.mpr ⟨fun r => v₂ (slotHamSelEmb a_qeq q_M k d r), Finset.mem_univ _, h.symm⟩)
        rw [ite_neg_sl hne, mul_zero]
    rw [hsum_v₂]
    have hinner : ∀ s : QubitVec (q_M + 1),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) =
          (slotPrepVec M q_M w lam s : ℂ) * slotDiagSign a_qeq d w lam b g (mkState s p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩)).val
              if h : a < M then (QEQ ⟨a, h⟩).mat p₁.2 p₂.2 else 0
            else 0) := by
      intro s
      rw [Matrix.mul_apply]
      let S₁ : Finset (QubitVec (slotHamTotal a_qeq q_M k d)) :=
        Finset.univ.image (fun t : QubitVec (q_M + 1) => mkState t p₁.1 p₁.2)
      rw [← Finset.sum_subset (Finset.subset_univ S₁)]
      · rw [Finset.sum_image]
        · rw [Finset.sum_eq_single s]
          · rw [Matrix.conjTranspose_apply, hmk_col0,
              show (fun r => mkState s p₁.1 p₁.2 (slotHamSelEmb a_qeq q_M k d r)) = s from
                funext (hmk_sel s p₁.1 p₁.2),
              ite_pos_sl rfl, Complex.star_def, Complex.conj_ofReal]
            rw [Matrix.mul_apply]
            rw [Finset.sum_eq_single (mkState s p₁.1 p₁.2)]
            · rw [hDrow_mk p₁.1 p₁.2 s, ite_pos_sl rfl, hQ_mk]
              by_cases hp12 : p₁.1 = p₂.1
              · rw [ite_pos_sl ⟨rfl, hp12⟩, ite_pos_sl hp12]; ring
              · rw [ite_neg_sl (fun h => hp12 h.2), ite_neg_sl hp12, mul_zero, mul_zero, mul_zero]
            · intro v _ hv; rw [hDrow_mk p₁.1 p₁.2 s v, ite_neg_sl hv, zero_mul]
            · simp
          · intro t _ hts
            rw [Matrix.mul_apply, Finset.sum_eq_single (mkState t p₁.1 p₁.2)]
            · rw [hDrow_mk p₁.1 p₁.2 t, ite_pos_sl rfl, hQ_mk, ite_neg_sl (fun h => hts h.1), mul_zero, mul_zero]
            · intro v _ hv; rw [hDrow_mk p₁.1 p₁.2 t v, ite_neg_sl hv, zero_mul]
            · simp
          · simp
        · intro t₁ _ t₂ _ h; dsimp only at h; funext r; have := congrFun h (slotHamSelEmb a_qeq q_M k d r)
          rwa [hmk_sel, hmk_sel] at this
      · intro v₁ _ hv₁
        rw [Matrix.conjTranspose_apply, hmk_col0]
        have hne : v₁ ≠ mkState (fun r => v₁ (slotHamSelEmb a_qeq q_M k d r)) p₁.1 p₁.2 := fun h =>
          hv₁ (Finset.mem_image.mpr ⟨fun r => v₁ (slotHamSelEmb a_qeq q_M k d r), Finset.mem_univ _, h.symm⟩)
        rw [ite_neg_sl hne, star_zero, zero_mul]
    have hsum_inner : ∑ s : QubitVec (q_M + 1),
        (U_prep_tᴴ * (D_mat * Q_mat)) (mkState 0 p₁.1 p₁.2) (mkState s p₂.1 p₂.2) *
          (slotPrepVec M q_M w lam s : ℂ) =
        ∑ s : QubitVec (q_M + 1),
          ((slotPrepVec M q_M w lam s : ℂ) * slotDiagSign a_qeq d w lam b g (mkState s p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let a := (qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩)).val
              if h : a < M then (QEQ ⟨a, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam s : ℂ) :=
      Finset.sum_congr rfl fun s _ => by rw [hinner s]
    rw [hsum_inner]
    -- Re-index sum over `s : QubitVec (q_M + 1)` as `Qubit × Fin (2 ^ q_M)` and match `α_slot⁻¹ • hashedSlotShiftedHam`
    let eS : Qubit × Fin (2 ^ q_M) ≃ QubitVec (q_M + 1) :=
      { toFun := fun p r =>
          if h : r.val = 0 then p.1
          else (qubitVecEquivFin q_M).symm p.2 ⟨r.val - 1, by have := r.isLt; omega⟩
        invFun := fun s => (s 0, qubitVecEquivFin q_M (fun r : Fin q_M => s ⟨r.val + 1, by omega⟩))
        left_inv := fun ⟨bt, a⟩ => by
          apply Prod.ext
          · rfl
          · dsimp only
            refine (congrArg (qubitVecEquivFin q_M) (funext fun r => ?_)).trans
              ((qubitVecEquivFin q_M).apply_symm_apply a)
            rw [dite_neg_sl (by omega)]
            congr 1
        right_inv := fun s => funext fun r => by
          dsimp only
          by_cases h0 : r.val = 0
          · rw [dite_pos_sl h0]; exact congrArg s (Fin.ext h0.symm)
          · rw [dite_neg_sl h0, (qubitVecEquivFin q_M).symm_apply_apply]
            exact congrArg s (Fin.ext (by dsimp only; omega)) }
    rw [← Equiv.sum_comp eS, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib]
    have hRHS : (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat p₁ p₂ =
        ∑ i : Fin M,
          (((((w i / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0)) +
            (((lam * qubitSign (g i) / (2 * α_slot) : ℝ) : ℂ) *
              (probeZ (4 * k) (b i) p₁.1 p₂.1 * (QEQ i).mat p₁.2 p₂.2)))) := by
      rw [HermitianMat.mat_smul, Matrix.smul_apply]
      change ((α_slot⁻¹ : ℝ) : ℂ) * (∑ i : Fin M, _ : Matrix _ _ ℂ) p₁ p₂ = _
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      push_cast; ring
    rw [hRHS]
    have hterm_a : ∀ a : Fin (2 ^ q_M),
        ((slotPrepVec M q_M w lam (eS (0, a)) : ℂ) *
            slotDiagSign a_qeq d w lam b g (mkState (eS (0, a)) p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let av := (qubitVecEquivFin q_M (fun r : Fin q_M => eS (0, a) ⟨r.val + 1, by omega⟩)).val
              if h : av < M then (QEQ ⟨av, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam (eS (0, a)) : ℂ) +
        ((slotPrepVec M q_M w lam (eS (1, a)) : ℂ) *
            slotDiagSign a_qeq d w lam b g (mkState (eS (1, a)) p₁.1 p₁.2) *
            (if p₁.1 = p₂.1 then
              let av := (qubitVecEquivFin q_M (fun r : Fin q_M => eS (1, a) ⟨r.val + 1, by omega⟩)).val
              if h : av < M then (QEQ ⟨av, h⟩).mat p₁.2 p₂.2 else 0
            else 0)) * (slotPrepVec M q_M w lam (eS (1, a)) : ℂ) =
        if h : a.val < M then
          ((w ⟨a.val, h⟩ / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2 else 0) +
          ((lam * qubitSign (g ⟨a.val, h⟩) / (2 * α_slot) : ℝ) : ℂ) *
            (probeZ (4 * k) (b ⟨a.val, h⟩) p₁.1 p₂.1 * (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2)
        else 0 := fun a => by
      have he_tail : ∀ bt : Qubit,
          (fun r : Fin q_M => eS (bt, a) ⟨r.val + 1, by omega⟩) = (qubitVecEquivFin q_M).symm a := fun bt => by
        funext r
        have hne : ¬ (⟨r.val + 1, by omega⟩ : Fin (q_M + 1)).val = 0 := by dsimp only; omega
        simp only [eS, Equiv.coe_fn_mk, dite_neg_sl hne]
        congr 1
      have hmk_addr_a : ∀ bt : Qubit,
          (fun r : Fin q_M => mkState (eS (bt, a)) p₁.1 p₁.2 (slotHamSelAddrEmb a_qeq q_M k d r)) =
            (qubitVecEquivFin q_M).symm a := fun bt => funext fun r => by
        rw [hmk_addr]; exact congrFun (he_tail bt) r
      by_cases hlt : a.val < M
      · rw [dite_pos_sl hlt]
        set i : Fin M := ⟨a.val, hlt⟩
        have h1ne0 : (1 : Qubit) ≠ 0 := by decide
        have hsp0 : slotPrepVec M q_M w lam (eS (0, a)) = Real.sqrt (|w i| / (2 * α_slot)) := by
          dsimp only [slotPrepVec]; rw [he_tail 0, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt]; rfl
        have hsp1 : slotPrepVec M q_M w lam (eS (1, a)) = Real.sqrt (|lam| / (2 * α_slot)) := by
          dsimp only [slotPrepVec]; rw [he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt]
          change (if (1 : Qubit) = 0 then _ else _) = _; rw [ite_neg_sl h1ne0]
        have hdg0 : slotDiagSign a_qeq d w lam b g (mkState (eS (0, a)) p₁.1 p₁.2) =
            if w i < 0 then (-1 : ℂ) else 1 := by
          dsimp only [slotDiagSign]; rw [hmk_addr_a 0, (qubitVecEquivFin q_M).apply_symm_apply a,
            dite_pos_sl hlt, hmk_bit]; rfl
        have hdg1 : slotDiagSign a_qeq d w lam b g (mkState (eS (1, a)) p₁.1 p₁.2) =
            (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) * (qubitSign (p₁.1 (b i)) : ℂ) := by
          dsimp only [slotDiagSign]; rw [hmk_addr_a 1, (qubitVecEquivFin q_M).apply_symm_apply a,
            dite_pos_sl hlt, hmk_bit, hmk_pr]
          change (if (1 : Qubit) = 0 then _ else _) = _; rw [ite_neg_sl h1ne0]
        rw [he_tail 0, he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_pos_sl hlt,
          hsp0, hsp1, hdg0, hdg1]
        have hsq_w : ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) *
            (if w i < 0 then (-1 : ℂ) else 1) = ((w i / (2 * α_slot) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          by_cases hwn : w i < 0
          · rw [ite_pos_sl hwn, abs_of_neg hwn]; push_cast; ring
          · rw [ite_neg_sl hwn, abs_of_nonneg (not_lt.mp hwn), mul_one]
        have hgsign : |qubitSign (g i)| = 1 := by
          rcases qbit_cases_sl (g i) with hg | hg <;> simp [hg, qubitSign]
        have hsq_l : ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
            (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) =
            ((lam * qubitSign (g i) / (2 * α_slot) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          have habs : |lam| = |lam * qubitSign (g i)| := by rw [abs_mul, hgsign, mul_one]
          rw [habs]
          by_cases hln : lam * qubitSign (g i) < 0
          · rw [ite_pos_sl hln, abs_of_neg hln]; push_cast; ring
          · rw [ite_neg_sl hln, abs_of_nonneg (not_lt.mp hln), mul_one]
        congr 1
        · calc ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * (if w i < 0 then (-1 : ℂ) else 1) *
                (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ)
              = (((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|w i| / (2 * α_slot)) : ℝ) : ℂ) *
                  (if w i < 0 then (-1 : ℂ) else 1)) * (if p₁.1 = p₂.1 then (QEQ i).mat p₁.2 p₂.2 else 0) := by ring
            _ = _ := by rw [hsq_w]
        · by_cases hp12 : p₁.1 = p₂.1
          · rw [ite_pos_sl hp12, probeZ_apply, ite_pos_sl hp12]
            calc ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
                  ((if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1) * (qubitSign (p₁.1 (b i)) : ℂ)) *
                  (QEQ i).mat p₁.2 p₂.2 * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ)
                = (((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) * ((Real.sqrt (|lam| / (2 * α_slot)) : ℝ) : ℂ) *
                    (if lam * qubitSign (g i) < 0 then (-1 : ℂ) else 1)) *
                    ((qubitSign (p₁.1 (b i)) : ℂ) * (QEQ i).mat p₁.2 p₂.2) := by ring
              _ = _ := by rw [hsq_l]
          · rw [ite_neg_sl hp12, probeZ_apply, ite_neg_sl hp12]; ring
      · rw [dite_neg_sl hlt]
        have hsp0 : slotPrepVec M q_M w lam (eS (0, a)) = 0 := by
          dsimp only [slotPrepVec]; rw [he_tail 0, (qubitVecEquivFin q_M).apply_symm_apply a, dite_neg_sl hlt]
        have hsp1 : slotPrepVec M q_M w lam (eS (1, a)) = 0 := by
          dsimp only [slotPrepVec]; rw [he_tail 1, (qubitVecEquivFin q_M).apply_symm_apply a, dite_neg_sl hlt]
        rw [hsp0, hsp1]; simp
    simp_rw [hterm_a]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (2 ^ q_M) => a.val < M)]
    have hrest : ∑ a ∈ Finset.univ.filter (fun a : Fin (2 ^ q_M) => ¬ a.val < M),
        (if h : a.val < M then
          ((w ⟨a.val, h⟩ / (2 * α_slot) : ℝ) : ℂ) * (if p₁.1 = p₂.1 then (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2 else 0) +
          ((lam * qubitSign (g ⟨a.val, h⟩) / (2 * α_slot) : ℝ) : ℂ) *
            (probeZ (4 * k) (b ⟨a.val, h⟩) p₁.1 p₂.1 * (QEQ ⟨a.val, h⟩).mat p₁.2 p₂.2)
        else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => dite_neg_sl (Finset.mem_filter.mp ha).2 _ _
    rw [hrest, add_zero]
    refine Finset.sum_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin M))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hqM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun a ha => dite_pos_sl (Finset.mem_filter.mp ha).2 _ _)
  exact ⟨hlen, U_A, hUA_u, hzb, herr⟩

end CompiledSlotHamEnc

/-! ## Section 2: Compiled Hashed-Slot Clean Simulation & Measure-Discard-Reset TV -/

section CompiledSlotCleanSim

/-- Wire bijection converting `Fin (h7AncCount m a + d)` into `Fin (h7Total m a d)` so that
    `wireRelabelEquiv (h7CanonWireEquiv m a d) (splitAddEquiv (h7AncCount m a) d (w, x)) =
     h7FullVecEquiv m a d (w, x)`. -/
def h7CanonWireEquiv (m a d : ℕ) :
    Fin (h7AncCount m a + d) ≃ Fin (h7Total m a d) where
  toFun r :=
    if h : r.val < h7AncCount m a then h7FullWireEquiv m a d (.inl ⟨r.val, h⟩)
    else h7FullWireEquiv m a d (.inr ⟨r.val - h7AncCount m a, by have := r.isLt; omega⟩)
  invFun u :=
    match (h7FullWireEquiv m a d).symm u with
    | .inl r => ⟨r.val, by have := r.isLt; omega⟩
    | .inr s => ⟨h7AncCount m a + s.val, by have := s.isLt; omega⟩
  left_inv r := by
    let inv : Fin (h7Total m a d) → Fin (h7AncCount m a + d) := fun u =>
      match (h7FullWireEquiv m a d).symm u with
      | .inl p => ⟨p.val, by have := p.isLt; omega⟩
      | .inr s => ⟨h7AncCount m a + s.val, by have := s.isLt; omega⟩
    change inv (if h : r.val < h7AncCount m a then h7FullWireEquiv m a d (.inl ⟨r.val, h⟩)
      else h7FullWireEquiv m a d (.inr ⟨r.val - h7AncCount m a, by have := r.isLt; omega⟩)) = r
    apply Fin.ext
    by_cases h : r.val < h7AncCount m a
    · rw [dite_pos_sl h]; dsimp only [inv]; rw [(h7FullWireEquiv m a d).symm_apply_apply]
    · rw [dite_neg_sl h]; dsimp only [inv]; rw [(h7FullWireEquiv m a d).symm_apply_apply]; dsimp only; omega
  right_inv u := by
    let fwd : Fin (h7AncCount m a + d) → Fin (h7Total m a d) := fun r =>
      if h : r.val < h7AncCount m a then h7FullWireEquiv m a d (.inl ⟨r.val, h⟩)
      else h7FullWireEquiv m a d (.inr ⟨r.val - h7AncCount m a, by have := r.isLt; omega⟩)
    change fwd (match (h7FullWireEquiv m a d).symm u with
      | .inl p => ⟨p.val, by have := p.isLt; omega⟩
      | .inr s => ⟨h7AncCount m a + s.val, by have := s.isLt; omega⟩) = u
    cases hm : (h7FullWireEquiv m a d).symm u with
    | inl p =>
        dsimp only [fwd]
        rw [dite_pos_sl p.isLt]
        exact ((Equiv.symm_apply_eq _).mp hm).symm
    | inr s =>
        dsimp only [fwd]
        rw [dite_neg_sl (by omega)]
        have hfin : (⟨h7AncCount m a + s.val - h7AncCount m a, by have := s.isLt; omega⟩ : Fin d) = s :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact ((Equiv.symm_apply_eq _).mp hm).symm

lemma wireRelabelEquiv_h7Canon (m a d : ℕ) (w : QubitVec (h7AncCount m a)) (x : QubitVec d) :
    wireRelabelEquiv (h7CanonWireEquiv m a d) (splitAddEquiv (h7AncCount m a) d (w, x)) =
      h7FullVecEquiv m a d (w, x) := by
  funext u
  change splitAddEquiv (h7AncCount m a) d (w, x) ((h7CanonWireEquiv m a d).symm u) =
    match (h7FullWireEquiv m a d).symm u with | .inl r => w r | .inr s => x s
  dsimp only [h7CanonWireEquiv, Equiv.coe_fn_symm_mk, splitAddEquiv, Equiv.coe_fn_mk]
  cases hm : (h7FullWireEquiv m a d).symm u with
  | inl r =>
      rw [dite_pos_sl r.isLt]
  | inr s =>
      rw [dite_neg_sl (by dsimp only; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- **Compiled Hashed-Slot Clean-Workspace Unitary Word (before `slotWrap`)** on
    `h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d)` qubits (**ZERO `+ M` qubits**). -/
def compiledSlotCleanSimWord {M a_qeq q_M k d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d))) :=
  let a_ham := slotHamAncWidth a_qeq q_M
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
  let w_ham := compiledSlotHamEncWord fsk p_sel hqM w lam b g w_qeq
  let w_ctrl := compiledCtrlCliffordTWord fsk p_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  let w_raw := compiledCleanSimWord (m := m_sim) (a := a_ham) (d := 4 * k + d) fsk p_g α_slot r_sim w_ctrl
  embedCliffordTWord (h7CanonWireEquiv m_sim a_ham (4 * k + d)).symm.toEmbedding w_raw

/-- **Full Slot-Wrapped Hashed-Slot Clifford+T Circuit** on
    `h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d)` qubits:
    applies `H^{⊗ 4k}`, `compiledSlotCleanSimWord`, and `binBasisCliffordTWord k`! -/
def compiledSlotWrappedWord {M a_qeq q_M k d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d)))) :
    List (CliffordTGate (h7AncCount m_sim (slotHamAncWidth a_qeq q_M) + (4 * k + d))) :=
  slotWrapCliffordTWord (compiledSlotCleanSimWord fsk p_sel p_ctrl p_g r_sim m_sim hqM w lam b g w_qeq)

/-- **Compiled Hashed-Slot Clean-Workspace Simulation Theorem (`evalCliffordTWord_compiledSlotCleanSim`):**
    Combines `evalCliffordTWord_compiledSlotHamEnc` + `evalCliffordTWord_compiledCtrlCliffordTWord` +
    `ctrlEmbeddedMat_sub_l2_opNorm_le` + `evalCliffordTWord_compiledCleanSim`! -/
theorem evalCliffordTWord_compiledSlotCleanSim {M a_qeq q_M k d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel p_ctrl p_g r_sim m_sim : ℕ)
    (hp_sel : 1 ≤ p_sel) (hp_ctrl : 1 ≤ p_ctrl) (hp_g : 1 ≤ p_g) (hr_sim : 1 ≤ r_sim)
    (hqM : M ≤ 2 ^ q_M)
    (w : Fin M → ℝ) (lam : ℝ) (b : Fin M → Fin (4 * k)) (g : QubitVec M)
    (hα_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|))
    (hα_step : ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) / (r_sim : ℝ) ≤ 1 / 2)
    (w_qeq : List (CliffordTGate (a_qeq + (q_M + d))))
    (QEQ : Fin M → HermitianMat (QubitVec d) ℂ)
    (hQEQ_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ i).mat) 0) :
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_ham := w_qeq.length + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let w_sim := compiledSlotCleanSimWord fsk p_sel p_ctrl p_g r_sim m_sim hqM w lam b g w_qeq
    let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
    let V_sim := reindexMat e_sim (evalCliffordTWord w_sim)
    w_sim.length ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) ∧
    V_sim ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ ∧
    ∃ φ : ℝ,
      ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
        (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × QubitVec d) × ref)), ‖χ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ ≤
          3 * (r_sim : ℝ) *
            ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
                2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
              2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ))) := by
  intro a_ham q_work G_ham w_sim e_sim V_sim
  let α_slot : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)
  let w_ham := compiledSlotHamEncWord fsk p_sel hqM w lam b g w_qeq
  let w_ctrl := compiledCtrlCliffordTWord fsk p_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  let w_raw := compiledCleanSimWord (m := m_sim) (a := a_ham) (d := 4 * k + d) fsk p_g α_slot r_sim w_ctrl
  have hham := evalCliffordTWord_compiledSlotHamEnc fsk p_sel hp_sel hqM w lam b g hα_pos w_qeq QEQ hQEQ_zb
  obtain ⟨hlen_ham, U_A, hUA_u, hUA_zb, hUA_err⟩ := hham
  have hctrl := evalCliffordTWord_compiledCtrlCliffordTWord fsk p_ctrl hp_ctrl
    (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d))
    (h6En_ne_shData (h7QLen m_sim) m_sim a_ham (4 * k + d))
    w_ham
  obtain ⟨hlen_ctrl, φ_c, hφ_c⟩ := hctrl
  have hG_ctrl : w_ctrl.length ≤ G_ham * ctrlCTGateMaxLen fsk p_ctrl :=
    hlen_ctrl.trans (Nat.mul_le_mul_right _ hlen_ham)
  let δ_u : ℝ := (G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
    2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))
  have hδ_u_nn : 0 ≤ δ_u := by positivity
  have herr_u : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A‖ ≤ δ_u := by
    refine ⟨φ_c, ?_⟩
    have hsplit : Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A =
        (Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
          ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
            (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham)) +
        (ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham) -
         ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A) := by abel
    rw [hsplit]
    have h1 : ‖Complex.exp (Complex.I * (φ_c : ℂ)) • evalCliffordTWord w_ctrl -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham)‖ ≤
        (G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) :=
      hφ_c.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_ham) (by positivity))
    have h2 : ‖ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) (evalCliffordTWord w_ham) -
        ctrlEmbeddedMat (h6En (h7QLen m_sim) m_sim a_ham (4 * k + d))
          (h6ShDataEmb (h7QLen m_sim) m_sim a_ham (4 * k + d)) U_A‖ ≤
        2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ))) :=
      (ctrlEmbeddedMat_sub_l2_opNorm_le _ _ _ _).trans hUA_err
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  let H_flat : HermitianMat (QubitVec (4 * k + d)) ℂ :=
    ⟨reindexMat (splitAddEquiv (4 * k) d).symm (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat, by
      show (reindexMat (splitAddEquiv (4 * k) d).symm _ )ᴴ = _
      ext u v
      simp only [Matrix.conjTranspose_apply, reindexMat]
      exact congrFun₂ (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).H.eq _ _⟩
  have hx_abs : |α_slot / (r_sim : ℝ)| ≤ 1 / 2 := by
    rw [abs_of_pos (div_pos hα_pos (Nat.cast_pos.mpr (by omega)))]
    exact hα_step
  have hcs := evalCliffordTWord_compiledCleanSim (m := m_sim) (a := a_ham) (d := 4 * k + d)
    fsk p_g hp_g α_slot r_sim hr_sim hx_abs w_ctrl U_A hUA_u H_flat hUA_zb
    (G_ham * ctrlCTGateMaxLen fsk p_ctrl) hG_ctrl δ_u hδ_u_nn herr_u
  have hV_u : V_sim ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  obtain ⟨φ, hφ⟩ := hcs.2.2
  refine ⟨by dsimp only [w_sim, compiledSlotCleanSimWord]; rw [embedCliffordTWord_length]; exact hcs.1, hV_u, φ, ?_⟩
  intro ref _ _ χ hχ
  -- Transport `χ` along `eD := splitAddEquiv (4 * k) d` to match `hφ`!
  let eD : QubitVec (4 * k) × QubitVec d ≃ QubitVec (4 * k + d) := splitAddEquiv (4 * k) d
  let ψ : EuclideanSpace ℂ (QubitVec (4 * k + d) × ref) :=
    WithLp.toLp 2 (fun p => χ.ofLp (eD.symm p.1, p.2))
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = ‖χ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp eD]
      refine Finset.sum_congr rfl fun sd _ => Finset.sum_congr rfl fun r _ => ?_
      simp [ψ]
    rw [hχ] at hsq
    nlinarith [norm_nonneg ψ]
  -- Exact unitary transport: `unitaryEvol H_flat α_slot = reindexMat eD.symm (unitaryEvol (hashedSlotShiftedHam ...) 1)`
  have hev_re : unitaryEvol H_flat α_slot =
      reindexMat eD.symm (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1) := by
    have h1 : unitaryEvol (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ) α_slot =
        unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1 := by
      rw [unitaryEvol_smul_eq, inv_mul_cancel₀ hα_pos.ne']
    rw [← h1]
    unfold unitaryEvol
    -- `H_flat.mat = permMat eD * H_s.mat * (permMat eD)ᴴ`!
    let P_e : Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k) × QubitVec d) ℂ :=
      Matrix.of fun u p => if eD.symm u = p then 1 else 0
    have hPe_inv : P_e * P_eᴴ = 1 := by
      ext u₁ u₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eD.symm u₁)]
      · by_cases h : u₁ = u₂
        · subst h; simp
        · have hne : eD.symm u₂ ≠ eD.symm u₁ := fun heq => h (eD.symm.injective heq.symm)
          simp [h, hne]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    have hPe_inv' : P_eᴴ * P_e = 1 := by
      ext p₁ p₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (eD p₁)]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, star_one, one_mul]
      · intro u _ hu
        have hne : eD.symm u ≠ p₁ := fun heq => hu (eD.symm.injective (heq.trans (eD.symm_apply_apply p₁).symm))
        simp [hne]
      · simp
    have hH_conj : ∀ (M : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ),
        reindexMat eD.symm M = P_e * M * P_eᴴ := fun M => by
      ext u₁ u₂
      simp only [reindexMat, Matrix.mul_apply, Matrix.conjTranspose_apply, P_e, Matrix.of_apply]
      rw [Finset.sum_eq_single (eD.symm u₂)]
      · rw [Finset.sum_eq_single (eD.symm u₁)]
        · simp
        · intro p _ hp; simp [Ne.symm hp]
        · simp
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    have hpow_conj : ∀ (M : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ) (j : ℕ),
        (reindexMat eD.symm M) ^ j = reindexMat eD.symm (M ^ j) := fun M j => by
      induction j with
      | zero =>
          ext u₁ u₂; simp only [pow_zero, reindexMat, Matrix.one_apply]
          by_cases h : u₁ = u₂
          · subst h; simp
          · simp [h, eD.symm.injective.ne h]
      | succ j ih =>
          rw [pow_succ, pow_succ, ih, hH_conj, hH_conj, hH_conj]
          calc P_e * M ^ j * P_eᴴ * (P_e * M * P_eᴴ)
              = P_e * M ^ j * (P_eᴴ * P_e) * M * P_eᴴ := by simp only [Matrix.mul_assoc]
            _ = P_e * (M ^ j * M) * P_eᴴ := by rw [hPe_inv', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hmat_eq : ((-Complex.I * (α_slot : ℂ)) • H_flat.mat) =
        reindexMat eD.symm ((-Complex.I * (α_slot : ℂ)) • (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat) := by
      ext u₁ u₂; rfl
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k + d))
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k + d))
    let _ : NormedAlgebra ℚ (Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k + d)) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec d)
    let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (4 * k) × QubitVec d)
    let _ : NormedAlgebra ℚ (Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    let M0 : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ :=
      (-Complex.I * (α_slot : ℂ)) • (α_slot⁻¹ • hashedSlotShiftedHam w lam b g QEQ).mat
    rw [hmat_eq, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    let L : Matrix (QubitVec (4 * k) × QubitVec d) (QubitVec (4 * k) × QubitVec d) ℂ →ₗ[ℂ]
        Matrix (QubitVec (4 * k + d)) (QubitVec (4 * k + d)) ℂ :=
      { toFun := reindexMat eD.symm
        map_add' := fun A B => by ext u v; rfl
        map_smul' := fun c A => by ext u v; rfl }
    have hpow_le : ∀ j : ℕ, ‖M0 ^ j‖ ≤ ‖M0‖ ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
          rw [pow_succ, pow_succ]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hsumm : Summable (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • M0 ^ j) :=
      Summable.of_norm_bounded (g := fun j => ‖M0‖ ^ j / (j.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖M0‖) fun j => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hpow_le j) (by positivity)
    have hcont : Continuous L := L.continuous_of_finiteDimensional
    have hmap : HasSum (fun j : ℕ => ((j.factorial : ℂ)⁻¹) • (reindexMat eD.symm M0) ^ j)
        (reindexMat eD.symm (∑' j : ℕ, ((j.factorial : ℂ)⁻¹) • M0 ^ j)) := by
      have hm := hsumm.hasSum.map L.toAddMonoidHom hcont
      refine hm.congr_fun fun j => ?_
      change ((j.factorial : ℂ)⁻¹) • (reindexMat eD.symm M0) ^ j = L (((j.factorial : ℂ)⁻¹) • M0 ^ j)
      rw [hpow_conj]; ext u v; rfl
    exact hmap.tsum_eq
  -- Match `V_sim` with `reindexMat (h7FullVecEquiv ...) (evalCliffordTWord w_raw)`!
  have hV_match : ∀ (w₁ w₂ : QubitVec q_work) (p₁ p₂ : QubitVec (4 * k) × QubitVec d),
      V_sim (w₁, p₁) (w₂, p₂) =
        reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d)) (evalCliffordTWord w_raw)
          (w₁, eD p₁) (w₂, eD p₂) := fun w₁ w₂ p₁ p₂ => by
    dsimp only [V_sim, e_sim, w_sim, compiledSlotCleanSimWord, reindexMat]
    rw [evalCliffordTWord_relabelEquiv]
    simp only [reindexMat, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    change evalCliffordTWord w_raw
        (wireRelabelEquiv (h7CanonWireEquiv m_sim a_ham (4 * k + d))
          (splitAddEquiv (h7AncCount m_sim a_ham) (4 * k + d) (w₁, eD p₁)))
        (wireRelabelEquiv (h7CanonWireEquiv m_sim a_ham (4 * k + d))
          (splitAddEquiv (h7AncCount m_sim a_ham) (4 * k + d) (w₂, eD p₂))) =
      evalCliffordTWord w_raw
        (h7FullVecEquiv m_sim a_ham (4 * k + d) (w₁, eD p₁))
        (h7FullVecEquiv m_sim a_ham (4 * k + d) (w₂, eD p₂))
    rw [wireRelabelEquiv_h7Canon, wireRelabelEquiv_h7Canon]
  -- Exact norm equality between our goal vector and `hφ ref ψ hψ_norm`!
  have hnorm_eq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d))
            (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_raw))) (embedClean ψ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol H_flat α_slot)) ψ)‖ := by
    have hsq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ : ℂ)) • V_sim)) (embedClean χ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ) 1)) χ)‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftWorkRef (ref := ref) (reindexMat (h7FullVecEquiv m_sim a_ham (4 * k + d))
              (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_raw))) (embedClean ψ) -
          embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (liftRef (ref := ref) (unitaryEvol H_flat α_slot)) ψ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w₀ _ => ?_
      rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
      refine Finset.sum_congr rfl fun ⟨p, r⟩ _ => ?_
      simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
      congr 2
      simp only [PiLp.sub_apply]
      congr 1
      · simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftWorkRef, Matrix.of_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
        refine Finset.sum_congr rfl fun ⟨p', r'⟩ _ => ?_
        simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
        have hemb : (embedClean (w := QubitVec q_work) ψ).ofLp (w', (eD p', r')) =
            (embedClean (w := QubitVec q_work) χ).ofLp (w', (p', r')) := by
          simp [embedClean, ψ]
        rw [hemb]
        by_cases hrr : r = r'
        · rw [ite_pos_sl hrr, ite_pos_sl hrr]
          congr 1
          simp only [Matrix.smul_apply, reindexMat, smul_eq_mul]
          rw [hV_match]; rfl
        · rw [ite_neg_sl hrr, ite_neg_sl hrr]
      · simp only [embedClean]
        by_cases hw0 : w₀ = 0
        · rw [ite_pos_sl hw0, ite_pos_sl hw0]
          simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, liftRef, Matrix.of_apply]
          rw [← Equiv.sum_comp (Equiv.prodCongr eD (Equiv.refl ref))]
          refine Finset.sum_congr rfl fun ⟨p', r'⟩ _ => ?_
          simp only [Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, ψ, Equiv.symm_apply_apply,
            hev_re, reindexMat]
        · rw [ite_neg_sl hw0, ite_neg_sl hw0]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hnorm_eq]
  exact hφ ref ψ hψ_norm

/-- **Global-Phase Invariance of `seqResetMultiSlotDist`:**
    Multiplying each slot unitary `V_slot b g` by an arbitrary `(b, g)`-dependent global phase
    `e^{i φ(b, g)}` leaves `seqResetMultiSlotDist` **IDENTICALLY UNCHANGED**! -/
theorem seqResetMultiSlotDist_smul_phase {M k L : ℕ} {W d : Type}
    [Fintype W] [DecidableEq W] [Zero W] [Fintype d] [DecidableEq d]
    (hk : 1 ≤ k) (p_coin : ℕ)
    (V_slot : (Fin M → Fin (4 * k)) → QubitVec M →
      Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ)
    (hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ)
    (φ : (Fin M → Fin (4 * k)) → QubitVec M → ℝ)
    (ω : MState d) :
    let V_ph := fun b g => Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g
    have hV_ph : ∀ b g, V_ph b g ∈ Matrix.unitaryGroup (W × (QubitVec (4 * k) × d)) ℂ := fun b g => by
      have hu := (Matrix.mem_unitaryGroup_iff').mp (hV_slot b g)
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hp : star (Complex.exp (Complex.I * (φ b g : ℂ))) * Complex.exp (Complex.I * (φ b g : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hp, one_smul]; exact hu
    seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω =
      seqResetMultiSlotDist (L := L) hk p_coin V_ph hV_ph ω := by
  intro V_ph hV_ph
  have hcomp_smul : ∀ (c : ℂ) (V : Matrix (W × (QubitVec (4 * k) × d)) (W × (QubitVec (4 * k) × d)) ℂ),
      compSlotIso k (c • V) = c • compSlotIso k V := fun c V => by
    ext ⟨⟨w, z⟩, x⟩ y
    simp only [compSlotIso, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hstep_eq : ∀ (c : ℂ) (hc : star c * c = 1)
      (S : Matrix ((W × QubitVec (4 * k)) × d) d ℂ) (z : QubitVec (4 * k)) (ρ : Matrix d d ℂ),
      slotDiscardResetMap (c • S) z ρ = slotDiscardResetMap S z ρ := fun c hc S z ρ => by
    unfold slotDiscardResetMap
    refine Finset.sum_congr rfl fun w _ => ?_
    have hK : slotKrausOfIso (c • S) w z = c • slotKrausOfIso S w z := by
      ext x y; simp [slotKrausOfIso]
    rw [hK, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      hc, one_smul]
  have hstate_eq : ∀ (bg : Fin L → (Fin M → Fin (4 * k)) × QubitVec M)
      (o : Fin L → QubitVec (4 * k)),
      seqDiscardResetState L (fun t => compSlotIso k (V_ph (bg t).1 (bg t).2)) o ω.m =
        seqDiscardResetState L (fun t => compSlotIso k (V_slot (bg t).1 (bg t).2)) o ω.m := by
    intro bg o
    have hfold : ∀ (m : ℕ) (S₁ S₂ : Fin m → Matrix ((W × QubitVec (4 * k)) × d) d ℂ)
        (hS : ∀ t, ∃ c : ℂ, star c * c = 1 ∧ S₁ t = c • S₂ t)
        (om : Fin m → QubitVec (4 * k)) (ρ : Matrix d d ℂ),
        seqDiscardResetState m S₁ om ρ = seqDiscardResetState m S₂ om ρ := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _; rfl
      | succ m ih =>
          intro S₁ S₂ hS om ρ
          dsimp only [seqDiscardResetState]
          have hpre := ih (fun t => S₁ t.castSucc) (fun t => S₂ t.castSucc)
            (fun t => hS t.castSucc) (Fin.init om) ρ
          rw [hpre]
          obtain ⟨c, hc, hEq⟩ := hS (Fin.last m)
          rw [hEq]
          exact hstep_eq c hc (S₂ (Fin.last m)) (om (Fin.last m)) _
    refine hfold L _ _ (fun t => ⟨Complex.exp (Complex.I * (φ (bg t).1 (bg t).2 : ℂ)), ?_, ?_⟩) o ω.m
    · rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    · exact hcomp_smul _ _
  unfold seqResetMultiSlotDist
  congr 1
  ext ⟨bg, o, ξ⟩
  rw [probBind_apply, probBind_apply]
  congr 1
  dsimp only
  rw [probBind_apply]
  congr 1
  change (seqDiscardResetState L (fun t => compSlotIso k (V_slot (bg t).1 (bg t).2)) o ω.m).trace.re =
    (seqDiscardResetState L (fun t => compSlotIso k (V_ph (bg t).1 (bg t).2)) o ω.m).trace.re
  rw [hstate_eq]

/-- **End-to-End Compiled Hashed-Slot Sequential Measure-Discard-Reset TV Theorem (`evalCliffordTWord_compiledSlotSeqReset`):**
    Takes ACTUAL Clifford+T words `w_C` (`U_C`) and `w_E` (`E_i`), builds the ACTUAL slot circuits
    `compiledSlotCleanSimWord` / `compiledSlotWrappedWord` reusing THAT EXACT SAME `w_C` and `w_E`,
    and proves that their sequential measure-discard-reset distribution `seqResetMultiSlotDist`
    (with ZERO external global phase!) approximates `(multiSlotPOVM F R lam hk L).measure ω` with
    explicit error accounting for BOTH sides of `Q E_i Q`, selector prep `p_sel`, controlled
    compilation `p_ctrl`, Taylor LCU `p_g, m_sim`, and `p_coin`-bit extra coins! -/
theorem evalCliffordTWord_compiledSlotSeqReset {M j_t a_C a_E q_M k L d : ℕ}
    (fsk : FiniteSynthSpec) (p_sel p_ctrl p_g r_sim m_sim p_coin : ℕ)
    (hp_sel : 1 ≤ p_sel) (hp_ctrl : 1 ≤ p_ctrl) (hp_g : 1 ≤ p_g) (hr_sim : 1 ≤ r_sim)
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C) (hk : 1 ≤ k)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d))))
    (C_id : HermitianMat (QubitVec d) ℂ) (hC0 : 0 ≤ C_id) (hC1 : C_id ≤ 1)
    (E : Fin M → HermitianMat (QubitVec d) ℂ) (hE0 : ∀ i, 0 ≤ E i) (hE1 : ∀ i, E i ≤ 1)
    (hUC_herm : (zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C))).IsHermitian)
    {δ_C : ℝ}
    (hUC_err : ‖zeroBlock (reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)) - C_id.mat‖ ≤ δ_C)
    (hUE_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + d)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0)
    (F : HermitianMat (QubitVec d) ℂ) (R : Fin M → HermitianMat (QubitVec d) ℂ)
    (w : Fin M → ℝ) (lam c_glob : ℝ)
    (hα_pos : 0 < (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|))
    (hα_step : ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) / (r_sim : ℝ) ≤ 1 / 2)
    (hH_ideal : ∀ (b : Fin M → Fin (4 * k)) (g : QubitVec M),
      let Q_id := hermPow C_id j_t
      let QEQ_id : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
        ⟨Q_id.mat * (E i).mat * Q_id.mat, by
          show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq, Matrix.mul_assoc]⟩
      hashedSlotHam F R lam b g = hashedSlotShiftedHam w lam b g QEQ_id + c_glob • 1)
    (ω : MState (QubitVec d)) :
    let a_qeq := fixProdAncWidth (2 * j_t + 1) a_C
    let w_qeq : List (CliffordTGate (a_qeq + (q_M + d))) :=
      embedCliffordTWord (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm.toEmbedding
        (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)
    let a_ham := slotHamAncWidth a_qeq q_M
    let q_work := h7AncCount m_sim a_ham
    let G_qeq := 2 * j_t * w_C.length + w_E.length +
      (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)
    let G_ham := G_qeq + M * (324 * (q_M + 1) + 47) +
      2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))
    let w_slot := fun b g => compiledSlotCleanSimWord fsk p_sel p_ctrl p_g r_sim m_sim hqM w lam b g w_qeq
    let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
    let V_slot := fun b g => reindexMat e_sim (evalCliffordTWord (w_slot b g))
    have hV_slot : ∀ b g, V_slot b g ∈ Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ :=
      fun b g => reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
    let ξ_sim : ℝ :=
      3 * (r_sim : ℝ) *
        ((m_sim : ℝ) * ((G_ham : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) +
            2 * ((2 : ℝ) ^ (q_M + 1) * (2 : ℝ) ^ (-(p_sel : ℝ)))) +
          2 * ((2 : ℝ) ^ h7QLen m_sim * (2 : ℝ) ^ (-(p_g : ℝ)))) +
      (r_sim : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_sim : ℤ)))
    (∀ b g, (slotWrapCliffordTWord (w_slot b g)).length ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) + 16 * k) ∧
    tvDist (seqResetMultiSlotDist (L := L) hk p_coin V_slot hV_slot ω)
           ((multiSlotPOVM F R lam hk L).measure ω) ≤
      (L : ℝ) * (ξ_sim + ((1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|)) * (2 * (j_t : ℝ) * δ_C)) +
        2 * (M : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(p_coin : ℝ)) := by
  intro a_qeq w_qeq a_ham q_work G_qeq G_ham w_slot e_sim V_slot hV_slot ξ_sim
  let U_C := reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)
  have hUC_u : U_C ∈ Matrix.unitaryGroup (QubitVec a_C × QubitVec d) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hpowH_all : ∀ t : ℕ, ((zeroBlock U_C) ^ t)ᴴ = (zeroBlock U_C) ^ t := fun t => by
    induction t with
    | zero => simp
    | succ m ih => rw [pow_succ', Matrix.conjTranspose_mul, ih, hUC_herm.eq, ← pow_succ, ← pow_succ']
  have hpowH : ((zeroBlock U_C) ^ j_t)ᴴ = (zeroBlock U_C) ^ j_t := hpowH_all j_t
  let QEQ_ap : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
    ⟨(zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t, by
      show ((zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hpowH, (E i).H.eq, Matrix.mul_assoc]⟩
  let Q_id := hermPow C_id j_t
  let QEQ_id : Fin M → HermitianMat (QubitVec d) ℂ := fun i =>
    ⟨Q_id.mat * (E i).mat * Q_id.mat, by
      show (Q_id.mat * (E i).mat * Q_id.mat)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Q_id.H.eq, (E i).H.eq, Matrix.mul_assoc]⟩
  have hqeq := evalCliffordTWord_compiledFilteredQEQ (j_t := j_t) hqM haEC w_C w_E E hUE_zb
  have hqeq_len : w_qeq.length ≤ G_qeq := by
    dsimp only [w_qeq]; rw [embedCliffordTWord_length]; exact hqeq.1
  have hqeq_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_qeq (q_M + d)) (evalCliffordTWord w_qeq))) =
        paddedIndexedBlockDiag M hqM (fun i => (QEQ_ap i).mat) 0 := by
    dsimp only [w_qeq]
    rw [evalCliffordTWord_relabelEquiv]
    have hre : reindexMat (splitAddEquiv a_qeq (q_M + d))
        (reindexMat (wireRelabelEquiv (fixProdAncFirstWireEquiv (2 * j_t + 1) a_C (q_M + d)).symm).symm
          (evalCliffordTWord (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E))) =
        reindexMat (fixProdSplitEquiv (2 * j_t + 1) a_C (q_M + d))
          (evalCliffordTWord (compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E)) := by
      ext p q; rfl
    rw [hre]; exact hqeq.2.2
  have hsim_all := fun (b : Fin M → Fin (4 * k)) (g : QubitVec M) =>
    evalCliffordTWord_compiledSlotCleanSim fsk p_sel p_ctrl p_g r_sim m_sim
      hp_sel hp_ctrl hp_g hr_sim hqM w lam b g hα_pos hα_step w_qeq QEQ_ap hqeq_zb
  refine ⟨fun b g => ?_, ?_⟩
  · have h1 := slotWrapCliffordTWord_length_le (w_slot b g)
    have h2 := (hsim_all b g).1
    have hG_le : w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12)) ≤ G_ham := by
      dsimp only [G_ham]; omega
    have hmono : r_sim * (3 * (m_sim * ((w_qeq.length + M * (324 * (q_M + 1) + 47) +
          2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12))) *
            ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) ≤
      r_sim * (3 * (m_sim * (G_ham * ctrlCTGateMaxLen fsk p_ctrl + 120 * h7QLen m_sim +
          108 * a_ham + 31 * counterBits m_sim + 28) +
        2 * (2 ^ h7QLen m_sim * (fsk.gateCount 2 p_g + 108 * h7QLen m_sim + 12)) +
        54 * h7QLen m_sim + 8) + 2 * (108 * h7CoreAncCount m_sim a_ham + 16)) := by
      gcongr
    exact h1.trans (Nat.add_le_add_right (h2.trans hmono) (16 * k))
  -- Pick the per-(b, g) global phase `φ b g` and eliminate it via `seqResetMultiSlotDist_smul_phase`!
  let φ : (Fin M → Fin (4 * k)) → QubitVec M → ℝ := fun b g => (hsim_all b g).2.2.choose
  have hφ : ∀ b g, ∀ {ref : Type} [Fintype ref] [DecidableEq ref]
      (χ : EuclideanSpace ℂ ((QubitVec (4 * k) × QubitVec d) × ref)), ‖χ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := ref) (Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g)) (embedClean χ) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := ref) (unitaryEvol (hashedSlotShiftedHam w lam b g QEQ_ap) 1)) χ)‖ ≤ ξ_sim := by
    intro b g ref _ _ χ hχ
    have hbd := (hsim_all b g).2.2.choose_spec χ hχ
    have hG_leR : ((w_qeq.length + M * (324 * (q_M + 1) + 47) +
        2 * (2 ^ (q_M + 1) * (fsk.gateCount 2 p_sel + 108 * (q_M + 1) + 12)) : ℕ) : ℝ) ≤ (G_ham : ℝ) := by
      exact_mod_cast (show _ ≤ G_ham by dsimp only [G_ham]; omega)
    refine hbd.trans ?_
    dsimp only [ξ_sim]
    gcongr
  rw [seqResetMultiSlotDist_smul_phase hk p_coin V_slot hV_slot φ ω]
  -- Filtered effect perturbation bound on BOTH sides: `‖QEQ_ap i - QEQ_id i‖ ≤ 2 * j_t * δ_C`
  have hQEQ_err : ∀ i : Fin M, ‖(QEQ_ap i).mat - (QEQ_id i).mat‖ ≤ 2 * (j_t : ℝ) * δ_C := by
    intro i
    have hAc1 : ‖zeroBlock U_C‖ ≤ 1 := zeroBlock_norm_le_one hUC_u
    have hCnorm : ‖C_id.mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds C_id hC0 hC1
    have hEnorm : ‖(E i).mat‖ ≤ 1 := herm_opNorm_le_one_of_bounds (E i) (hE0 i) (hE1 i)
    have hδC_nn : 0 ≤ δ_C := le_trans (norm_nonneg _) hUC_err
    have hpow_le_one : ∀ (Y : Matrix (QubitVec d) (QubitVec d) ℂ), ‖Y‖ ≤ 1 → ∀ t : ℕ, ‖Y ^ t‖ ≤ 1 := by
      intro Y hY t
      induction t with
      | zero =>
          rw [pow_zero, show (1 : Matrix (QubitVec d) (QubitVec d) ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
            Matrix.diagonal_one.symm, Matrix.l2_opNorm_diagonal]
          simp
      | succ m ih =>
          rw [pow_succ']
          exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg Y, norm_nonneg (Y ^ m), ih])
    have hAct1 : ‖(zeroBlock U_C) ^ j_t‖ ≤ 1 := hpow_le_one _ hAc1 j_t
    have hCt1 : ‖C_id.mat ^ j_t‖ ≤ 1 := hpow_le_one _ hCnorm j_t
    have hpow_err : ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ ≤ (j_t : ℝ) * δ_C :=
      mat_pow_sub_norm_le (zeroBlock U_C) C_id.mat hAc1 hCnorm hUC_err j_t
    have hQid_mat : Q_id.mat = C_id.mat ^ j_t := rfl
    change ‖(zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t - Q_id.mat * (E i).mat * Q_id.mat‖ ≤ _
    rw [hQid_mat]
    have hsplit : (zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t - C_id.mat ^ j_t * (E i).mat * C_id.mat ^ j_t =
        ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t +
        C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) := by
      noncomm_ring
    rw [hsplit]
    have ht1 : ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t‖ ≤ (j_t : ℝ) * δ_C := by
      calc ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat * (zeroBlock U_C) ^ j_t‖
          ≤ ‖((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t) * (E i).mat‖ * ‖(zeroBlock U_C) ^ j_t‖ := norm_mul_le _ _
        _ ≤ (‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ * ‖(E i).mat‖) * ‖(zeroBlock U_C) ^ j_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((j_t : ℝ) * δ_C) * 1) * 1 :=
            mul_le_mul (mul_le_mul hpow_err hEnorm (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδC_nn))
              hAct1 (norm_nonneg _) (by positivity)
        _ = (j_t : ℝ) * δ_C := by ring
    have ht2 : ‖C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t)‖ ≤ (j_t : ℝ) * δ_C := by
      calc ‖C_id.mat ^ j_t * (E i).mat * ((zeroBlock U_C) ^ j_t - C_id.mat ^ j_t)‖
          ≤ ‖C_id.mat ^ j_t * (E i).mat‖ * ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ := norm_mul_le _ _
        _ ≤ (‖C_id.mat ^ j_t‖ * ‖(E i).mat‖) * ‖(zeroBlock U_C) ^ j_t - C_id.mat ^ j_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((j_t : ℝ) * δ_C) :=
            mul_le_mul (mul_le_mul hCt1 hEnorm (norm_nonneg _) zero_le_one)
              hpow_err (norm_nonneg _) (by positivity)
        _ = (j_t : ℝ) * δ_C := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_eq : (∑ i : Fin M, (|w i| + |lam|) / 2) = (1 / 2 : ℝ) * ∑ i : Fin M, (|w i| + |lam|) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hV_ph : ∀ b g, Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g ∈
      Matrix.unitaryGroup (QubitVec q_work × (QubitVec (4 * k) × QubitVec d)) ℂ := fun b g => by
    have hu := (Matrix.mem_unitaryGroup_iff').mp (hV_slot b g)
    rw [Matrix.mem_unitaryGroup_iff', star_smul, smul_mul_smul_comm]
    have hph : star (Complex.exp (Complex.I * (φ b g : ℂ))) * Complex.exp (Complex.I * (φ b g : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hph, one_smul, hu]
  have htv := seqResetMultiSlotDist_approx_tvDist_le (L := L) F R w lam c_glob hk p_coin
    QEQ_id QEQ_ap hH_ideal hQEQ_err
    (fun b g => Complex.exp (Complex.I * (φ b g : ℂ)) • V_slot b g) hV_ph
    (fun b g {ref} _ _ χ hχ => hφ b g χ hχ) ω
  rw [hsum_eq] at htv
  exact htv

end CompiledSlotCleanSim

end WUP.GeneralTomography

end
