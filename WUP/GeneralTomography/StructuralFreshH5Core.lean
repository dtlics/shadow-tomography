/-
Copyright (c) 2026 WUP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import WUP.Foundations.StructuralCostModel
import WUP.GeneralTomography.IndexedCoherentEffect
import WUP.GeneralTomography.SharpFreshH5
import WUP.GeneralTomography.FeedbackControllerR4

/-! # Controlled coherent effects and shared bit-plane block encoding for Lemma H.5 -/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

private lemma sf_qbit_cases (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma sf_ite_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma sf_ite_neg {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma sf_mem_unitaryGroup_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

/-! ## Section 1: Dirty-Ancilla `C³X`, `CZ`/`CCZ`, & Exact 1-Controlled Coherent Indexed Effects -/

section CtrlCoherentEffects

/-- **4-Toffoli Barenco dirty-ancilla `C³X` word (`60` Clifford+T gates, 0 clean-scratch assumptions):**
    Flips `tgt` iff `c1 = 1 ∧ c2 = 1 ∧ c3 = 1` on EVERY basis state `x : QubitVec N` regardless
    of the value of `scratch` (`0` or `1`), restoring `scratch` identically! -/
def dirtyC3XWord {N : ℕ} (c1 c2 c3 tgt scratch : Fin N)
    (h12 : c1 ≠ c2) (h1s : c1 ≠ scratch) (h2s : c2 ≠ scratch)
    (hs3 : scratch ≠ c3) (hst : scratch ≠ tgt) (h3t : c3 ≠ tgt) :
    List (CliffordTGate N) :=
  toffoliWord c1 c2 scratch h12 h1s h2s ++
  toffoliWord scratch c3 tgt hs3 hst h3t ++
  toffoliWord c1 c2 scratch h12 h1s h2s ++
  toffoliWord scratch c3 tgt hs3 hst h3t

lemma dirtyC3XWord_length {N : ℕ} (c1 c2 c3 tgt scratch : Fin N)
    (h12 : c1 ≠ c2) (h1s : c1 ≠ scratch) (h2s : c2 ≠ scratch)
    (hs3 : scratch ≠ c3) (hst : scratch ≠ tgt) (h3t : c3 ≠ tgt) :
    (dirtyC3XWord c1 c2 c3 tgt scratch h12 h1s h2s hs3 hst h3t).length = 60 := by
  simp [dirtyC3XWord, toffoliWord_length]

/-- Exact permutation equivalence for `C³X(c1, c2, c3 → tgt)`. -/
def c3xEquiv {N : ℕ} (c1 c2 c3 tgt : Fin N)
    (h1t : c1 ≠ tgt) (h2t : c2 ≠ tgt) (h3t : c3 ≠ tgt) :
    QubitVec N ≃ QubitVec N where
  toFun x := Function.update x tgt
    (if x c1 = 1 ∧ x c2 = 1 ∧ x c3 = 1 then 1 - x tgt else x tgt)
  invFun x := Function.update x tgt
    (if x c1 = 1 ∧ x c2 = 1 ∧ x c3 = 1 then 1 - x tgt else x tgt)
  left_inv x := by
    funext u
    by_cases hu : u = tgt
    · subst hu
      simp only [Function.update_self, Function.update_of_ne h1t,
        Function.update_of_ne h2t, Function.update_of_ne h3t]
      split_ifs
      · rcases sf_qbit_cases (x u) with h | h <;> simp [h]
      · rfl
    · simp [Function.update_of_ne hu]
  right_inv x := by
    funext u
    by_cases hu : u = tgt
    · subst hu
      simp only [Function.update_self, Function.update_of_ne h1t,
        Function.update_of_ne h2t, Function.update_of_ne h3t]
      split_ifs
      · rcases sf_qbit_cases (x u) with h | h <;> simp [h]
      · rfl
    · simp [Function.update_of_ne hu]

/-- Exact operator identity for `dirtyC3XWord` across ALL `2^N` basis states (no clean-scratch assumption). -/
theorem evalCliffordTWord_dirtyC3X {N : ℕ} (c1 c2 c3 tgt scratch : Fin N)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h1t : c1 ≠ tgt) (h1s : c1 ≠ scratch)
    (h23 : c2 ≠ c3) (h2t : c2 ≠ tgt) (h2s : c2 ≠ scratch)
    (hs3 : scratch ≠ c3) (hst : scratch ≠ tgt) (h3t : c3 ≠ tgt) :
    evalCliffordTWord (dirtyC3XWord c1 c2 c3 tgt scratch h12 h1s h2s hs3 hst h3t) =
      permMat (c3xEquiv c1 c2 c3 tgt h1t h2t h3t) := by
  unfold dirtyC3XWord
  simp only [evalCliffordTWord_append, evalCliffordTWord_toffoli, permMat_mul]
  congr 1
  ext x u
  simp only [Equiv.trans_apply, c3xEquiv, toffoliEquiv, Equiv.coe_fn_mk]
  by_cases hut : u = tgt
  · subst hut
    simp only [Function.update_self, hst, hst.symm, h1t, h2t, h3t, h1s, h2s, hs3, hs3.symm,
      ↓reduceIte]
    rcases sf_qbit_cases (x c1) with hc1 | hc1 <;>
    rcases sf_qbit_cases (x c2) with hc2 | hc2 <;>
    rcases sf_qbit_cases (x c3) with hc3 | hc3 <;>
    rcases sf_qbit_cases (x scratch) with hs | hs <;>
    rcases sf_qbit_cases (x u) with ht | ht <;>
      simp [hc1, hc2, hc3, hs, ht, h1t, h2t, h3t, h1s, h2s, hs3, hs3.symm, hst, hst.symm]
  · by_cases hus : u = scratch
    · subst hus
      simp only [Function.update_of_ne hut, hut, h1t, h2t, h3t, h1s, h2s, hs3, hs3.symm, hst,
        ↓reduceIte]
      rcases sf_qbit_cases (x c1) with hc1 | hc1 <;>
      rcases sf_qbit_cases (x c2) with hc2 | hc2 <;>
      rcases sf_qbit_cases (x u) with hs | hs <;>
        simp [hc1, hc2, hs, hut, h1t, h2t, h3t, h1s, h2s, hs3, hs3.symm, hst]
    · simp [Function.update_of_ne hut, hut, hus]

/-- Exact 3-gate Clifford+T `CZ` word (`H b · CNOT a b · H b`). -/
def freshCZWord {N : ℕ} (a b : Fin N) (hab : a ≠ b) : List (CliffordTGate N) :=
  [.H b, .CNOT a b hab, .H b]

lemma freshCZWord_length {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    (freshCZWord a b hab).length = 3 := rfl

lemma evalCliffordTWord_freshCZ {N : ℕ} (a b : Fin N) (hab : a ≠ b) :
    evalCliffordTWord (freshCZWord a b hab) =
      Matrix.diagonal (fun x : QubitVec N => if x a = 1 ∧ x b = 1 then (-1 : ℂ) else 1) := by
  have h1 : evalCliffordTWord (freshCZWord a b hab) =
      liftSingleQubitGate b hadamard1Mat * cnotQubitGate a b * liftSingleQubitGate b hadamard1Mat := by
    simp [freshCZWord, evalCliffordTWord, evalCliffordTGate, Matrix.mul_assoc]
  rw [h1]
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2c : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, h2]; norm_num
  ext x y
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  -- Evaluate `cnotQubitGate a b * liftSingleQubitGate b hadamard1Mat` cleanly via single-wire sum
  have hright : ∀ z : QubitVec N,
      (cnotQubitGate a b * liftSingleQubitGate b hadamard1Mat) z y =
        if ∀ j : Fin N, j ≠ b → z j = y j then
          hadamard1Mat (if y a = 1 then 1 - z b else z b) (y b)
        else 0 := fun z => by
    rw [cnotQubitGate_eq_permMat a b hab, Matrix.mul_apply]
    let z' := cnotEquiv a b hab z
    have hinv : ∀ w : QubitVec N, permMat (cnotEquiv a b hab) z w = if w = z' then 1 else 0 := fun w => by
      simp only [permMat]
      have hiff : z = cnotEquiv a b hab w ↔ w = z' := by
        constructor
        · intro h; dsimp only [z']; rw [h]; exact (cnotEquiv a b hab).left_inv w |>.symm
        · intro h; rw [h]; exact ((cnotEquiv a b hab).apply_symm_apply z).symm
      by_cases h : w = z'
      · rw [sf_ite_pos (hiff.mpr h), sf_ite_pos h]
      · rw [sf_ite_neg (mt hiff.mp h), sf_ite_neg h]
    simp_rw [hinv]
    rw [Finset.sum_eq_single z']
    · simp only [↓reduceIte, one_mul, liftSingleQubitGate]
      have hother_iff : (∀ j : Fin N, j ≠ b → z' j = y j) ↔ (∀ j : Fin N, j ≠ b → z j = y j) := by
        refine forall_congr' fun j => imp_congr_right fun hjb => ?_
        simp [z', cnotEquiv, hjb]
      by_cases ho : ∀ j : Fin N, j ≠ b → z j = y j
      · rw [sf_ite_pos (hother_iff.mpr ho), sf_ite_pos ho]
        have hza : z a = y a := ho a hab
        simp [z', cnotEquiv, hza]
      · rw [sf_ite_neg (mt hother_iff.mp ho), sf_ite_neg ho]
    · intro w _ hw; simp [hw]
    · simp
  simp_rw [hright]
  let x0 := Function.update x b 0
  let x1 := Function.update x b 1
  have hsum_two : ∀ g : QubitVec N → ℂ,
      (∀ z, (¬ ∀ j, j ≠ b → x j = z j) → g z = 0) →
      ∑ z : QubitVec N, g z = g x0 + g x1 := fun g hg => by
    have hsub : ∀ z ∈ Finset.univ, z ∉ ({x0, x1} : Finset (QubitVec N)) → g z = 0 := by
      intro z _ hz; apply hg; intro ho; apply hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases sf_qbit_cases (z b) with h0 | h1
      · left; funext j; by_cases hjb : j = b
        · subst hjb; simp [x0, h0]
        · simp [x0, hjb, (ho j hjb).symm]
      · right; funext j; by_cases hjb : j = b
        · subst hjb; simp [x1, h1]
        · simp [x1, hjb, (ho j hjb).symm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x0, x1} : Finset (QubitVec N))) hsub]
    have hne : x0 ≠ x1 := fun h => by have := congrFun h b; simp [x0, x1] at this
    rw [Finset.sum_pair hne]
  rw [hsum_two _ (fun z hz => by simp [liftSingleQubitGate, hz])]
  by_cases ho : ∀ j : Fin N, j ≠ b → x j = y j
  · have hx0 : ∀ j : Fin N, j ≠ b → x0 j = y j := fun j hj => by simp [x0, hj, ho j hj]
    have hx1 : ∀ j : Fin N, j ≠ b → x1 j = y j := fun j hj => by simp [x1, hj, ho j hj]
    have hx0' : ∀ j : Fin N, j ≠ b → x j = x0 j := fun j hj => by simp [x0, hj]
    have hx1' : ∀ j : Fin N, j ≠ b → x j = x1 j := fun j hj => by simp [x1, hj]
    simp only [liftSingleQubitGate]
    rw [sf_ite_pos hx0', sf_ite_pos hx1', sf_ite_pos hx0, sf_ite_pos hx1]
    simp only [x0, x1, Function.update_self]
    simp only [Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.ofReal_inv] at h2c
    have hxa : x a = y a := ho a hab
    by_cases hxb : x b = y b
    · have hxy : x = y := funext fun j => if h : j = b then h ▸ hxb else ho j h
      rw [sf_ite_pos hxy, hxa, hxb]
      rcases sf_qbit_cases (y a) with ha | ha <;> rcases sf_qbit_cases (y b) with hb | hb <;>
        simp [ha, hb, hadamard1Mat]
      all_goals first | linear_combination 2 * h2c | linear_combination -2 * h2c
    · have hxy : x ≠ y := fun h => hxb (congrFun h b)
      rw [sf_ite_neg hxy]
      rcases sf_qbit_cases (y a) with ha | ha <;>
      rcases sf_qbit_cases (x b) with hb1 | hb1 <;>
      rcases sf_qbit_cases (y b) with hb2 | hb2 <;>
        simp_all [hadamard1Mat] <;> ring
  · have hxy : x ≠ y := fun h => ho (fun j _ => congrFun h j)
    have hnot0 : ¬ ∀ j : Fin N, j ≠ b → x0 j = y j := fun h =>
      ho (fun j hj => by simpa [x0, hj] using h j hj)
    have hnot1 : ¬ ∀ j : Fin N, j ≠ b → x1 j = y j := fun h =>
      ho (fun j hj => by simpa [x1, hj] using h j hj)
    simp [hxy, hnot0, hnot1]

/-- Exact 17-gate Clifford+T `CCZ` word (`H c · Toffoli(a, b, c) · H c`). -/
def cczWord {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    List (CliffordTGate N) :=
  [.H c] ++ toffoliWord a b c hab hac hbc ++ [.H c]

lemma cczWord_length {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (cczWord a b c hab hac hbc).length = 17 := by
  simp [cczWord, toffoliWord_length]

lemma evalCliffordTWord_ccz {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    evalCliffordTWord (cczWord a b c hab hac hbc) =
      Matrix.diagonal (fun x : QubitVec N => if x a = 1 ∧ x b = 1 ∧ x c = 1 then (-1 : ℂ) else 1) := by
  have h1 : evalCliffordTWord (cczWord a b c hab hac hbc) =
      liftSingleQubitGate c hadamard1Mat * permMat (toffoliEquiv a b c hac hbc) *
        liftSingleQubitGate c hadamard1Mat := by
    simp [cczWord, evalCliffordTWord_append, evalCliffordTWord_toffoli, evalCliffordTWord,
      evalCliffordTGate, Matrix.mul_assoc]
  rw [h1]
  have h2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have h2c : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, h2]; norm_num
  ext x y
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  have hright : ∀ z : QubitVec N,
      (permMat (toffoliEquiv a b c hac hbc) * liftSingleQubitGate c hadamard1Mat) z y =
        if ∀ j : Fin N, j ≠ c → z j = y j then
          hadamard1Mat (if y a = 1 ∧ y b = 1 then 1 - z c else z c) (y c)
        else 0 := fun z => by
    rw [Matrix.mul_apply]
    let z' := toffoliEquiv a b c hac hbc z
    have hinv : ∀ w : QubitVec N, permMat (toffoliEquiv a b c hac hbc) z w = if w = z' then 1 else 0 := fun w => by
      simp only [permMat]
      have hiff : z = toffoliEquiv a b c hac hbc w ↔ w = z' := by
        constructor
        · intro h; dsimp only [z']; rw [h]; exact (toffoliEquiv a b c hac hbc).left_inv w |>.symm
        · intro h; rw [h]; exact ((toffoliEquiv a b c hac hbc).apply_symm_apply z).symm
      by_cases h : w = z'
      · rw [sf_ite_pos (hiff.mpr h), sf_ite_pos h]
      · rw [sf_ite_neg (mt hiff.mp h), sf_ite_neg h]
    simp_rw [hinv]
    rw [Finset.sum_eq_single z']
    · simp only [↓reduceIte, one_mul, liftSingleQubitGate]
      have hother_iff : (∀ j : Fin N, j ≠ c → z' j = y j) ↔ (∀ j : Fin N, j ≠ c → z j = y j) := by
        refine forall_congr' fun j => imp_congr_right fun hjc => ?_
        simp [z', toffoliEquiv, hjc]
      by_cases ho : ∀ j : Fin N, j ≠ c → z j = y j
      · rw [sf_ite_pos (hother_iff.mpr ho), sf_ite_pos ho]
        have hza : z a = y a := ho a hac
        have hzb : z b = y b := ho b hbc
        simp [z', toffoliEquiv, hza, hzb]
      · rw [sf_ite_neg (mt hother_iff.mp ho), sf_ite_neg ho]
    · intro w _ hw; simp [hw]
    · simp
  simp_rw [hright]
  let x0 := Function.update x c 0
  let x1 := Function.update x c 1
  have hsum_two : ∀ g : QubitVec N → ℂ,
      (∀ z, (¬ ∀ j, j ≠ c → x j = z j) → g z = 0) →
      ∑ z : QubitVec N, g z = g x0 + g x1 := fun g hg => by
    have hsub : ∀ z ∈ Finset.univ, z ∉ ({x0, x1} : Finset (QubitVec N)) → g z = 0 := by
      intro z _ hz; apply hg; intro ho; apply hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases sf_qbit_cases (z c) with h0 | h1
      · left; funext j; by_cases hjc : j = c
        · subst hjc; simp [x0, h0]
        · simp [x0, hjc, (ho j hjc).symm]
      · right; funext j; by_cases hjc : j = c
        · subst hjc; simp [x1, h1]
        · simp [x1, hjc, (ho j hjc).symm]
    rw [← Finset.sum_subset (Finset.subset_univ ({x0, x1} : Finset (QubitVec N))) hsub]
    have hne : x0 ≠ x1 := fun h => by have := congrFun h c; simp [x0, x1] at this
    rw [Finset.sum_pair hne]
  rw [hsum_two _ (fun z hz => by simp [liftSingleQubitGate, hz])]
  by_cases ho : ∀ j : Fin N, j ≠ c → x j = y j
  · have hx0 : ∀ j : Fin N, j ≠ c → x0 j = y j := fun j hj => by simp [x0, hj, ho j hj]
    have hx1 : ∀ j : Fin N, j ≠ c → x1 j = y j := fun j hj => by simp [x1, hj, ho j hj]
    have hx0' : ∀ j : Fin N, j ≠ c → x j = x0 j := fun j hj => by simp [x0, hj]
    have hx1' : ∀ j : Fin N, j ≠ c → x j = x1 j := fun j hj => by simp [x1, hj]
    simp only [liftSingleQubitGate]
    rw [sf_ite_pos hx0', sf_ite_pos hx1', sf_ite_pos hx0, sf_ite_pos hx1]
    simp only [x0, x1, Function.update_self]
    simp only [Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.ofReal_inv] at h2c
    have hxa : x a = y a := ho a hac
    have hxb : x b = y b := ho b hbc
    by_cases hxc : x c = y c
    · have hxy : x = y := funext fun j => if h : j = c then h ▸ hxc else ho j h
      rw [sf_ite_pos hxy, hxa, hxb, hxc]
      rcases sf_qbit_cases (y a) with ha | ha <;>
      rcases sf_qbit_cases (y b) with hb | hb <;>
      rcases sf_qbit_cases (y c) with hc | hc <;>
        simp [ha, hb, hc, hadamard1Mat]
      all_goals first | linear_combination 2 * h2c | linear_combination -2 * h2c
    · have hxy : x ≠ y := fun h => hxc (congrFun h c)
      rw [sf_ite_neg hxy]
      rcases sf_qbit_cases (y a) with ha | ha <;>
      rcases sf_qbit_cases (y b) with hb | hb <;>
      rcases sf_qbit_cases (x c) with hc1 | hc1 <;>
      rcases sf_qbit_cases (y c) with hc2 | hc2 <;>
        simp_all [hadamard1Mat] <;> ring
  · have hxy : x ≠ y := fun h => ho (fun j _ => congrFun h j)
    have hnot0 : ¬ ∀ j : Fin N, j ≠ c → x0 j = y j := fun h =>
      ho (fun j hj => by simpa [x0, hj] using h j hj)
    have hnot1 : ¬ ∀ j : Fin N, j ≠ c → x1 j = y j := fun h =>
      ho (fun j hj => by simpa [x1, hj] using h j hj)
    simp [hxy, hnot0, hnot1]

/-- Conjugating a controlled-embedded matrix by a disjoint unitary `liftSubsetMat emb U`
    pushes directly inside `ctrlEmbeddedMat` (because `U† * 1 * U = 1` on `ctrl = 0`!). -/
lemma ctrlEmbeddedMat_conj_liftSubset {d N : ℕ} (ctrl : Fin N) (emb : Fin d ↪ Fin N)
    (hctrl : ∀ r, ctrl ≠ emb r)
    {U : Matrix (QubitVec d) (QubitVec d) ℂ} (hU : U ∈ Matrix.unitaryGroup (QubitVec d) ℂ)
    (M : Matrix (QubitVec d) (QubitVec d) ℂ) :
    (liftSubsetMat emb U)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb U =
      ctrlEmbeddedMat ctrl emb (Uᴴ * M * U) := by
  have hctrl_not : ctrl ∉ Set.range emb := fun ⟨r, hr⟩ => hctrl r hr.symm
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_lift : (liftSubsetMat emb U)ᴴ * liftSubsetMat emb U = 1 := by
    rw [liftSubsetMat_conjTranspose, liftSubsetMat_mul, hUhU, liftSubsetMat_one]
  have hlift_ctrl : ∀ (A : Matrix (QubitVec d) (QubitVec d) ℂ) (x y : QubitVec N),
      x ctrl ≠ y ctrl → liftSubsetMat emb A x y = 0 := fun A x y hne => by
    simp only [liftSubsetMat]
    exact sf_ite_neg (fun h => hne (h ctrl hctrl_not)) _ _
  ext x y
  rw [Matrix.mul_apply]
  by_cases hx1 : x ctrl = 1
  · by_cases hy1 : y ctrl = 1
    · rw [ctrlEmbeddedMat, sf_ite_pos ⟨hx1, hy1⟩, ← liftSubsetMat_mul, ← liftSubsetMat_mul,
        ← liftSubsetMat_conjTranspose, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz1 : z ctrl = 1
      · congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw1 : w ctrl = 1
        · simp [ctrlEmbeddedMat, hw1, hz1]
        · have hxw : x ctrl ≠ w ctrl := fun h => hw1 (h ▸ hx1)
          rw [liftSubsetMat_conjTranspose, hlift_ctrl Uᴴ x w hxw, zero_mul, zero_mul]
      · have hzy : z ctrl ≠ y ctrl := fun h => hz1 (h ▸ hy1)
        rw [hlift_ctrl U z y hzy, mul_zero, mul_zero]
    · rw [ctrlEmbeddedMat, sf_ite_neg (fun h => hy1 h.2)]
      have hxy : x ≠ y := fun h => hy1 (h ▸ hx1)
      rw [sf_ite_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz1 : z ctrl = 1
      · have hzy : z ctrl ≠ y ctrl := fun h => hy1 (h ▸ hz1)
        rw [hlift_ctrl U z y hzy, mul_zero]
      · have hL : ((liftSubsetMat emb U)ᴴ * ctrlEmbeddedMat ctrl emb M) x z = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun w _ => ?_
          by_cases hw1 : w ctrl = 1
          · have hcm : ctrlEmbeddedMat ctrl emb M w z = 0 := by
              have hwz : w ≠ z := fun h => hz1 (h ▸ hw1)
              simp [ctrlEmbeddedMat, hw1, hz1, hwz]
            rw [hcm, mul_zero]
          · have hxw : x ctrl ≠ w ctrl := fun h => hw1 (h ▸ hx1)
            rw [liftSubsetMat_conjTranspose, hlift_ctrl Uᴴ x w hxw, zero_mul]
        rw [hL, zero_mul]
  · rw [ctrlEmbeddedMat, sf_ite_neg (fun h => hx1 h.1)]
    have hL : ∀ z : QubitVec N,
        ((liftSubsetMat emb U)ᴴ * ctrlEmbeddedMat ctrl emb M) x z = (liftSubsetMat emb U)ᴴ x z := fun z => by
      rw [Matrix.mul_apply, liftSubsetMat_conjTranspose]
      by_cases hz1 : z ctrl = 1
      · have hxz : x ctrl ≠ z ctrl := fun h => hx1 (h.trans hz1)
        rw [hlift_ctrl Uᴴ x z hxz]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw1 : w ctrl = 1
        · have hxw : x ctrl ≠ w ctrl := fun h => hx1 (h.trans hw1)
          rw [hlift_ctrl Uᴴ x w hxw, zero_mul]
        · have hwz : w ≠ z := fun h => hw1 (h ▸ hz1)
          simp [ctrlEmbeddedMat, hw1, hz1, hwz]
      · rw [Finset.sum_eq_single z]
        · simp [ctrlEmbeddedMat, hz1]
        · intro w _ hwz
          by_cases hw1 : w ctrl = 1
          · have hxw : x ctrl ≠ w ctrl := fun h => hx1 (h.trans hw1)
            rw [hlift_ctrl Uᴴ x w hxw, zero_mul]
          · simp [ctrlEmbeddedMat, hw1, hz1, hwz]
        · simp
    simp_rw [hL]
    have hprod := congrFun (congrFun hU_lift x) y
    simpa [Matrix.mul_apply, Matrix.one_apply] using hprod

/-- Exact 1-controlled single-outcome flip word inside `compiledEffectWord`:
    replaces ONLY the inner `toffoliWord yMatch cmpOut effFlag` with `dirtyC3XWord en yMatch cmpOut effFlag effS1`! -/
def ctrlEffFlipYWord {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool)
    (y : Fin (2 ^ q_D)) : List (CliffordTGate N_tot) :=
  let yReg : Fin q_D ↪ Fin (effTotal N_s q_D b_acc) := yEmb.trans (effSampEmb N_s q_D b_acc)
  let w_y_raw := mcxPatternWord q_D yReg (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply, yReg] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    ((qubitVecEquivFin q_D).symm y)
  let w_u_raw : List (CliffordTGate (effTotal N_s q_D b_acc)) :=
    if acc y < 2 ^ b_acc then
      let w_k := xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
      w_k ++ ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
        (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
        (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
        (effBorEmb N_s q_D b_acc).injective
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_disj _ _ (Or.inl (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++ w_k
    else
      pauliXWord (effCmpOut N_s q_D b_acc)
  let w_y := embedCliffordTWord emb w_y_raw
  let w_u := embedCliffordTWord emb w_u_raw
  let w_c3 := dirtyC3XWord en
    (emb (effYMatch N_s q_D b_acc))
    (emb (effCmpOut N_s q_D b_acc))
    (emb (effFlag N_s q_D b_acc))
    (emb (effS1 N_s q_D b_acc))
    (hdisj _) (hdisj _)
    (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
  let w_t : List (CliffordTGate N_tot) :=
    if flipOnReject then
      pauliXWord (emb (effCmpOut N_s q_D b_acc)) ++ w_c3 ++ pauliXWord (emb (effCmpOut N_s q_D b_acc))
    else w_c3
  adjointCliffordTWord w_y ++ adjointCliffordTWord w_u ++ w_t ++ w_u ++ w_y

lemma ctrlEffFlipYWord_length_le {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool)
    (y : Fin (2 ^ q_D)) :
    (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject y).length ≤
      108 * q_D + 120 * b_acc + 96 := by
  dsimp only [ctrlEffFlipYWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have hy := mcxPatternWord_length_le q_D (yEmb.trans (effSampEmb N_s q_D b_acc))
    (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc)
    (fun r s h => by
      have hv := congrArg Fin.val h
      simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
      have hr := (yEmb r).isLt; omega)
    (effYAncEmb N_s q_D b_acc).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    ((qubitVecEquivFin q_D).symm y)
  have hu : (if acc y < 2 ^ b_acc then
      xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y)) ++
        ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
          (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
          (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc)
          (effBorEmb N_s q_D b_acc).injective
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_disj _ _ (Or.inl (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
          (offsetEmb_ne_wire _ _ (Or.inl (by omega))) ++
        xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
    else pauliXWord (effCmpOut N_s q_D b_acc)).length ≤ 60 * b_acc + 6 := by
    split_ifs
    · simp only [List.length_append, ltCmpWord_length]
      have hk := xorPatternWord_length_le (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
      omega
    · simp [pauliXWord_length]
  have ht : (if flipOnReject then
      pauliXWord (emb (effCmpOut N_s q_D b_acc)) ++
        dirtyC3XWord en (emb (effYMatch N_s q_D b_acc)) (emb (effCmpOut N_s q_D b_acc))
          (emb (effFlag N_s q_D b_acc)) (emb (effS1 N_s q_D b_acc))
          (hdisj _) (hdisj _)
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) ++
        pauliXWord (emb (effCmpOut N_s q_D b_acc))
    else
      dirtyC3XWord en (emb (effYMatch N_s q_D b_acc)) (emb (effCmpOut N_s q_D b_acc))
        (emb (effFlag N_s q_D b_acc)) (emb (effS1 N_s q_D b_acc))
        (hdisj _) (hdisj _)
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))).length ≤ 72 := by
    split_ifs <;> simp [List.length_append, pauliXWord_length, dirtyC3XWord_length]
  omega

private lemma evalCliffordTWord_ctrlEffFlipY {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool)
    (y : Fin (2 ^ q_D)) :
    evalCliffordTWord (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject y) =
      ctrlEmbeddedMat en emb (evalCliffordTWord (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject y)) := by
  have hc3 : evalCliffordTWord (dirtyC3XWord en
      (emb (effYMatch N_s q_D b_acc)) (emb (effCmpOut N_s q_D b_acc))
      (emb (effFlag N_s q_D b_acc)) (emb (effS1 N_s q_D b_acc))
      (hdisj _) (hdisj _)
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))) =
      ctrlEmbeddedMat en emb (evalCliffordTWord (toffoliWord
        (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))) := by
    rw [evalCliffordTWord_dirtyC3X _ _ _ _ _ (hdisj _) (hdisj _) (hdisj _) (hdisj _)
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)),
      evalCliffordTWord_toffoli]
    ext a b
    simp only [permMat, ctrlEmbeddedMat, liftSubsetMat]
    by_cases h1 : a en = 1 ∧ b en = 1
    · rw [sf_ite_pos h1]
      have hiff : a = c3xEquiv en (emb (effYMatch N_s q_D b_acc))
          (emb (effCmpOut N_s q_D b_acc)) (emb (effFlag N_s q_D b_acc))
          (hdisj _)
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b ↔
          (∀ j : Fin N_tot, j ∉ Set.range emb → a j = b j) ∧
          (fun i => a (emb i)) = toffoliEquiv (effYMatch N_s q_D b_acc)
            (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) (fun i => b (emb i)) := by
        constructor
        · intro heq
          refine ⟨fun j hj => ?_, funext fun i => ?_⟩
          · have hne : j ≠ emb (effFlag N_s q_D b_acc) := fun h => hj ⟨_, h.symm⟩
            simpa [c3xEquiv, Function.update_of_ne hne] using congrFun heq j
          · have hi := congrFun heq (emb i)
            by_cases hfl : i = effFlag N_s q_D b_acc
            · subst hfl
              simpa [c3xEquiv, toffoliEquiv, h1.2] using hi
            · have hne : emb i ≠ emb (effFlag N_s q_D b_acc) := emb.injective.ne hfl
              simpa [c3xEquiv, toffoliEquiv, hfl, hne] using hi
        · rintro ⟨ho, hin⟩
          funext j
          by_cases hj : j ∈ Set.range emb
          · obtain ⟨i, rfl⟩ := hj
            have hi := congrFun hin i
            by_cases hfl : i = effFlag N_s q_D b_acc
            · subst hfl; simpa [c3xEquiv, toffoliEquiv, h1.2] using hi
            · have hne : emb i ≠ emb (effFlag N_s q_D b_acc) := emb.injective.ne hfl
              simpa [c3xEquiv, toffoliEquiv, hfl, hne] using hi
          · have hne : j ≠ emb (effFlag N_s q_D b_acc) := fun h => hj ⟨_, h.symm⟩
            simpa [c3xEquiv, hne] using ho j hj
      by_cases h : a = c3xEquiv en (emb (effYMatch N_s q_D b_acc))
          (emb (effCmpOut N_s q_D b_acc)) (emb (effFlag N_s q_D b_acc))
          (hdisj _)
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b
      · rw [sf_ite_pos h, sf_ite_pos (hiff.mp h).1, sf_ite_pos (hiff.mp h).2]
      · rw [sf_ite_neg h]
        by_cases ho : ∀ j : Fin N_tot, j ∉ Set.range emb → a j = b j
        · rw [sf_ite_pos ho, sf_ite_neg (fun hin => h (hiff.mpr ⟨ho, hin⟩))]
        · rw [sf_ite_neg ho]
    · rw [sf_ite_neg h1]
      by_cases hb1 : b en = 1
      · have ha1 : a en ≠ 1 := fun h => h1 ⟨h, hb1⟩
        have hab : a ≠ b := fun h => ha1 (h ▸ hb1)
        have hne_c : a ≠ c3xEquiv en (emb (effYMatch N_s q_D b_acc))
            (emb (effCmpOut N_s q_D b_acc)) (emb (effFlag N_s q_D b_acc))
            (hdisj _)
            (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
            (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b := by
          intro heq
          have hen := congrFun heq en
          simp only [c3xEquiv, Equiv.coe_fn_mk, Function.update_of_ne (hdisj _)] at hen
          exact ha1 (hen.trans hb1)
        rw [sf_ite_neg hne_c, sf_ite_neg hab]
      · have hfix : c3xEquiv en (emb (effYMatch N_s q_D b_acc))
            (emb (effCmpOut N_s q_D b_acc)) (emb (effFlag N_s q_D b_acc))
            (hdisj _)
            (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
            (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b = b := by
          funext j
          by_cases hj : j = emb (effFlag N_s q_D b_acc)
          · subst hj; simp [c3xEquiv, hb1]
          · simp [c3xEquiv, hj]
        rw [hfix]
  have hwt : evalCliffordTWord (if flipOnReject then
      pauliXWord (emb (effCmpOut N_s q_D b_acc)) ++
        dirtyC3XWord en (emb (effYMatch N_s q_D b_acc)) (emb (effCmpOut N_s q_D b_acc))
          (emb (effFlag N_s q_D b_acc)) (emb (effS1 N_s q_D b_acc))
          (hdisj _) (hdisj _)
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
          (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) ++
        pauliXWord (emb (effCmpOut N_s q_D b_acc))
      else dirtyC3XWord en (emb (effYMatch N_s q_D b_acc)) (emb (effCmpOut N_s q_D b_acc))
        (emb (effFlag N_s q_D b_acc)) (emb (effS1 N_s q_D b_acc))
        (hdisj _) (hdisj _)
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
        (emb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))) =
      ctrlEmbeddedMat en emb (evalCliffordTWord (if flipOnReject then
        pauliXWord (effCmpOut N_s q_D b_acc) ++
          toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
            (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) ++
          pauliXWord (effCmpOut N_s q_D b_acc)
      else toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))) := by
    cases flipOnReject
    · exact hc3
    · simp only [↓reduceIte, evalCliffordTWord_append, hc3]
      have hx_emb : evalCliffordTWord (pauliXWord (emb (effCmpOut N_s q_D b_acc))) =
          liftSubsetMat emb (evalCliffordTWord (pauliXWord (effCmpOut N_s q_D b_acc))) := by
        rw [← evalCliffordTWord_embed]; rfl
      have hx_herm : (evalCliffordTWord (pauliXWord (effCmpOut N_s q_D b_acc)))ᴴ =
          evalCliffordTWord (pauliXWord (effCmpOut N_s q_D b_acc)) := by
        rw [evalCliffordTWord_pauliX, permMat_conjTranspose]
        congr 1
      have h1 : liftSubsetMat emb (evalCliffordTWord (pauliXWord (effCmpOut N_s q_D b_acc))) =
          (liftSubsetMat emb (evalCliffordTWord (pauliXWord (effCmpOut N_s q_D b_acc))))ᴴ := by
        rw [liftSubsetMat_conjTranspose, hx_herm]
      rw [hx_emb]
      conv_lhs => lhs; lhs; rw [h1]
      rw [ctrlEmbeddedMat_conj_liftSubset en emb hdisj (evalCliffordTWord_mem_unitary _), hx_herm]
  dsimp only [ctrlEffFlipYWord, effFlipYWord]
  simp only [evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_embed, hwt]
  set Uy := evalCliffordTWord (mcxPatternWord q_D (yEmb.trans (effSampEmb N_s q_D b_acc))
    (effYAncEmb N_s q_D b_acc) (effYMatch N_s q_D b_acc) _ _ _ ((qubitVecEquivFin q_D).symm y))
  set Uu := evalCliffordTWord (if acc y < 2 ^ b_acc then
    xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y)) ++
      ltCmpWord b_acc (effURegEmb N_s q_D b_acc) (effKRegEmb N_s q_D b_acc)
        (effCmpOut N_s q_D b_acc) (effBorEmb N_s q_D b_acc)
        (effS1 N_s q_D b_acc) (effS2 N_s q_D b_acc) _ _ _ _ _ _ _ _ _ _ _ ++
      xorPatternWord (effKRegEmb N_s q_D b_acc) (natToQubitVec b_acc (acc y))
    else pauliXWord (effCmpOut N_s q_D b_acc))
  set Ut := evalCliffordTWord (if flipOnReject then
    pauliXWord (effCmpOut N_s q_D b_acc) ++
      toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc) _ _ _ ++
      pauliXWord (effCmpOut N_s q_D b_acc)
    else toffoliWord (effYMatch N_s q_D b_acc) (effCmpOut N_s q_D b_acc) (effFlag N_s q_D b_acc) _ _ _)
  calc (liftSubsetMat emb Uy)ᴴ * (liftSubsetMat emb Uu)ᴴ * ctrlEmbeddedMat en emb Ut *
          liftSubsetMat emb Uu * liftSubsetMat emb Uy
      = (liftSubsetMat emb Uy)ᴴ * ((liftSubsetMat emb Uu)ᴴ * ctrlEmbeddedMat en emb Ut * liftSubsetMat emb Uu) *
          liftSubsetMat emb Uy := by simp only [Matrix.mul_assoc]
    _ = (liftSubsetMat emb Uy)ᴴ * ctrlEmbeddedMat en emb (Uuᴴ * Ut * Uu) * liftSubsetMat emb Uy := by
          rw [ctrlEmbeddedMat_conj_liftSubset en emb hdisj (evalCliffordTWord_mem_unitary _)]
    _ = ctrlEmbeddedMat en emb (Uyᴴ * (Uuᴴ * Ut * Uu) * Uy) :=
          ctrlEmbeddedMat_conj_liftSubset en emb hdisj (evalCliffordTWord_mem_unitary _) _
    _ = ctrlEmbeddedMat en emb (Uyᴴ * Uuᴴ * Ut * Uu * Uy) := by simp only [Matrix.mul_assoc]

/-- **Exact 1-Controlled Compiled-Effect Word (`ctrlCompiledEffectWord`):**
    Controls ONLY the inner flag toggle inside `compiledEffectWord` on `en`, leaving the entire
    sampler `w_F` UNCONTROLLED (0 extra synthesis, 0 extra ancillas, 0 error)! -/
def ctrlCompiledEffectWord {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    List (CliffordTGate N_tot) :=
  let w_F_raw := embedCliffordTWord (effSampEmb N_s q_D b_acc) w_samp ++
    hadamardLayerWord (effURegEmb N_s q_D b_acc)
  let w_F := embedCliffordTWord emb w_F_raw
  let w_flip := (List.finRange (2 ^ q_D)).flatMap
    (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject)
  adjointCliffordTWord w_F ++ w_flip ++ w_F

lemma ctrlCompiledEffectWord_length_le {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    (ctrlCompiledEffectWord en emb hdisj yEmb w_samp acc flipOnReject).length ≤
      2 * w_samp.length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 96) := by
  dsimp only [ctrlCompiledEffectWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length,
    hadamardLayerWord_length]
  have hflip : ((List.finRange (2 ^ q_D)).flatMap
      (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject)).length ≤
      2 ^ q_D * (108 * q_D + 120 * b_acc + 96) := by
    have hgen : ∀ L : List (Fin (2 ^ q_D)),
        (L.flatMap (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject)).length ≤
          L.length * (108 * q_D + 120 * b_acc + 96) := by
      intro L; induction L with
      | nil => simp
      | cons y rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := ctrlEffFlipYWord_length_le en emb hdisj yEmb acc flipOnReject y
          calc _ ≤ (108 * q_D + 120 * b_acc + 96) + rest.length * (108 * q_D + 120 * b_acc + 96) :=
                Nat.add_le_add h1 ih
            _ = (rest.length + 1) * (108 * q_D + 120 * b_acc + 96) := by ring
    simpa using hgen (List.finRange (2 ^ q_D))
  omega

theorem evalCliffordTWord_ctrlCompiledEffect {N_tot N_s q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (effTotal N_s q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (yEmb : Fin q_D ↪ Fin N_s) (w_samp : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    evalCliffordTWord (ctrlCompiledEffectWord en emb hdisj yEmb w_samp acc flipOnReject) =
      ctrlEmbeddedMat en emb
        (evalCliffordTWord (compiledEffectWord (b_acc := b_acc) yEmb w_samp acc flipOnReject)) := by
  have hflat : ∀ L : List (Fin (2 ^ q_D)),
      evalCliffordTWord (L.flatMap (ctrlEffFlipYWord en emb hdisj yEmb acc flipOnReject)) =
        ctrlEmbeddedMat en emb
          (evalCliffordTWord (L.flatMap (effFlipYWord (b_acc := b_acc) yEmb acc flipOnReject))) := by
    intro L; induction L with
    | nil => simp [evalCliffordTWord, ctrlEmbeddedMat_one]
    | cons y rest ih =>
        simp only [List.flatMap_cons, evalCliffordTWord_append, ih,
          evalCliffordTWord_ctrlEffFlipY, ← ctrlEmbeddedMat_mul en emb hdisj]
  dsimp only [ctrlCompiledEffectWord, compiledEffectWord]
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
    evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_adjoint,
    evalCliffordTWord_embed, hflat,
    ctrlEmbeddedMat_conj_liftSubset en emb hdisj (evalCliffordTWord_mem_unitary _)]

/-- **Exact 1-Controlled Coherent Address-Indexed Effect Word (`ctrlCoherentIndexedEffectWord`):**
    Controls `coherentIndexedEffectWord` on wire `en` with ZERO extra synthesis, ZERO extra
    ancillas, ZERO approximation error, and ONE shared `w_idx`! -/
def ctrlCoherentIndexedEffectWord {N_tot N_s q_M q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (cohEffTotal N_s q_M q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    List (CliffordTGate N_tot) :=
  let w_copy : List (CliffordTGate (N_s + q_M)) :=
    cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M))
      (fun r s h => by
        have hv := congrArg Fin.val h
        simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
        have := (addrEmb s).isLt; omega)
  let w_samp_joint : List (CliffordTGate (N_s + q_M)) :=
    embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++ w_copy
  let acc_joint : Fin (2 ^ (q_M + q_D)) → ℕ :=
    fun ay => acc ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2
  ctrlCompiledEffectWord en emb hdisj (cohJointYEmb yEmb) w_samp_joint acc_joint flipOnReject

lemma ctrlCoherentIndexedEffectWord_length_le {N_tot N_s q_M q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (cohEffTotal N_s q_M q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    (ctrlCoherentIndexedEffectWord en emb hdisj addrEmb yEmb w_idx acc flipOnReject).length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 96) := by
  dsimp only [ctrlCoherentIndexedEffectWord]
  have h1 := ctrlCompiledEffectWord_length_le en emb hdisj (cohJointYEmb yEmb)
    (embedCliffordTWord (cohSampEmb N_s q_M) w_idx ++
      cnotLayerWord (cohIdxInEmb N_s q_M) (addrEmb.trans (cohSampEmb N_s q_M))
        (fun r s h => by
          have hv := congrArg Fin.val h
          simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
          have := (addrEmb s).isLt; omega))
    (fun ay => acc ((jointIdxEquiv q_M q_D).symm ay).1 ((jointIdxEquiv q_M q_D).symm ay).2)
    flipOnReject
  simp only [List.length_append, embedCliffordTWord_length, cnotLayerWord_length, pow_add] at h1
  omega

theorem evalCliffordTWord_ctrlCoherentIndexedEffect {N_tot N_s q_M q_D b_acc : ℕ}
    (en : Fin N_tot) (emb : Fin (cohEffTotal N_s q_M q_D b_acc) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ emb r)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ) (flipOnReject : Bool) :
    evalCliffordTWord (ctrlCoherentIndexedEffectWord en emb hdisj addrEmb yEmb w_idx acc flipOnReject) =
      ctrlEmbeddedMat en emb
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx acc flipOnReject)) :=
  evalCliffordTWord_ctrlCompiledEffect en emb hdisj _ _ _ _

end CtrlCoherentEffects

/-! ## Section 2: Bit-Plane LCU `ctrlSharedQSVTBlockEncWord`, Duhamel Perturbation & Realized Shot Circuit -/

section RealizedFreshShotCircuit

/-- Unsigned integer weight of bit-plane branch `r : QubitVec q_bit`:
    - `r < B_bits`: weight `2 ^ r`,
    - `r = B_bits`: weight `2 ^ b_v` (probe `Z_i` branch),
    - `r > B_bits`: weight `0` (unused padding). -/
def bitWeightNat (b_v B_bits q_bit : ℕ) (r : QubitVec q_bit) : ℕ :=
  let k := qubitVecToNat r
  if k < B_bits then 2 ^ k
  else if k = B_bits then 2 ^ b_v
  else 0

/-- Total positive integer bit-plane LCU weight `2^{b_v} + (2^{B_bits} - 1)`. -/
def bitWeightTotal (b_v B_bits : ℕ) : ℕ :=
  2 ^ b_v + (2 ^ B_bits - 1)

lemma bitWeightTotal_pos (b_v B_bits : ℕ) : 0 < bitWeightTotal b_v B_bits := by
  unfold bitWeightTotal
  have h1 : 0 < 2 ^ b_v := Nat.two_pow_pos b_v
  omega

/-- Normalized bit-plane state-preparation amplitudes `α_r = √(bitWeightNat r / bitWeightTotal)`. -/
def bitPrepAmp (b_v B_bits q_bit : ℕ) (r : QubitVec q_bit) : ℝ :=
  Real.sqrt ((bitWeightNat b_v B_bits q_bit r : ℝ) / (bitWeightTotal b_v B_bits : ℝ))

lemma bitPrepAmp_nonneg (b_v B_bits q_bit : ℕ) (r : QubitVec q_bit) :
    0 ≤ bitPrepAmp b_v B_bits q_bit r := Real.sqrt_nonneg _

private lemma sum_two_pow_range (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

lemma bitPrepAmp_sq_sum_eq_one (b_v B_bits q_bit : ℕ) (hq : B_bits + 1 ≤ 2 ^ q_bit) :
    ∑ r : QubitVec q_bit, (bitPrepAmp b_v B_bits q_bit r) ^ 2 = 1 := by
  have hpos : (0 : ℝ) < (bitWeightTotal b_v B_bits : ℝ) := Nat.cast_pos.mpr (bitWeightTotal_pos b_v B_bits)
  have hsq : ∀ r : QubitVec q_bit, (bitPrepAmp b_v B_bits q_bit r) ^ 2 =
      (bitWeightNat b_v B_bits q_bit r : ℝ) / (bitWeightTotal b_v B_bits : ℝ) := fun r =>
    Real.sq_sqrt (by positivity)
  simp_rw [hsq, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos.ne']
  rw [← Nat.cast_sum]
  congr 1
  rw [← Equiv.sum_comp (qubitVecEquivFin q_bit).symm]
  have hval : ∀ j : Fin (2 ^ q_bit),
      bitWeightNat b_v B_bits q_bit ((qubitVecEquivFin q_bit).symm j) =
        if j.val < B_bits then 2 ^ j.val else if j.val = B_bits then 2 ^ b_v else 0 := fun j => by
    unfold bitWeightNat
    have hv : qubitVecToNat ((qubitVecEquivFin q_bit).symm j) = j.val :=
      congrArg Fin.val ((qubitVecEquivFin q_bit).apply_symm_apply j)
    rw [hv]
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < B_bits then 2 ^ k else if k = B_bits then 2 ^ b_v else 0)]
  rw [← Finset.sum_subset (Finset.range_mono hq) (fun k _ hk => by
    have : B_bits + 1 ≤ k := by simp only [Finset.mem_range] at hk; omega
    have h1 : ¬ k < B_bits := by omega
    have h2 : k ≠ B_bits := by omega
    simp [h1, h2])]
  rw [Finset.sum_range_succ]
  simp only [lt_irrefl, ↓reduceIte]
  have hlt : ∑ x ∈ Finset.range B_bits, (if x < B_bits then 2 ^ x else if x = B_bits then 2 ^ b_v else 0) =
      ∑ x ∈ Finset.range B_bits, 2 ^ x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
  rw [hlt, sum_two_pow_range, add_comm]
  rfl

/-- Exact real value encoded by signed `B_bits`-bit fixed-point coordinate `(v_sgn, v_mag)` at scale `2^{-b_v}`. -/
def bitPlaneReal {M : ℕ} (b_v : ℕ) (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) (i : Fin M) : ℝ :=
  (if v_sgn i then -((v_mag i : ℕ) : ℝ) else ((v_mag i : ℕ) : ℝ)) * (2 : ℝ) ^ (-(b_v : ℝ))

/-- Exact binary reconstruction `m = ∑_{r < B} (if m.testBit r then 2^r else 0)` for `m < 2^B`. -/
lemma nat_eq_sum_testBit_two_pow : ∀ (B m : ℕ), m < 2 ^ B →
    m = ∑ r : Fin B, if m.testBit r.val then 2 ^ r.val else 0
  | 0, m, hm => by simp at hm; simp [hm]
  | B + 1, m, hm => by
      rw [Fin.sum_univ_succ]
      have hdiv : m / 2 < 2 ^ B := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        simpa [pow_succ] using hm
      have ih := nat_eq_sum_testBit_two_pow B (m / 2) hdiv
      have h0 : (if m.testBit 0 then 2 ^ 0 else 0) = m % 2 := by
        simp only [Nat.testBit_zero, pow_zero]
        by_cases hmod : m % 2 = 1
        · simp [hmod]
        · have h0' : m % 2 = 0 := by omega
          simp [h0']
      have hrest : (∑ r : Fin B, if m.testBit r.succ.val then 2 ^ r.succ.val else 0) =
          2 * (∑ r : Fin B, if (m / 2).testBit r.val then 2 ^ r.val else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have htb : m.testBit (r.val + 1) = (m / 2).testBit r.val := Nat.testBit_succ m r.val
        simp only [Fin.val_succ, htb, pow_succ']
        split_ifs <;> ring
      rw [Fin.val_zero, h0, hrest, ← ih]
      omega

/-- Exact static LCU normalization factor `α_static = (u / 2) * 2^{q_M} * (W_int / 2^{b_v})`. -/
def sharedStaticScale (q_M b_v B_bits : ℕ) (u : ℝ) : ℝ :=
  (u / 2) * ((2 ^ q_M : ℕ) : ℝ) * ((bitWeightTotal b_v B_bits : ℝ) / (2 : ℝ) ^ b_v)

lemma sharedStaticScale_pos (q_M b_v B_bits : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < sharedStaticScale q_M b_v B_bits u := by
  unfold sharedStaticScale
  have h1 : (0 : ℝ) < ((2 ^ q_M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos q_M)
  have h2 : (0 : ℝ) < (bitWeightTotal b_v B_bits : ℝ) := Nat.cast_pos.mpr (bitWeightTotal_pos b_v B_bits)
  positivity

lemma sharedStaticScale_le (q_M b_v B_bits : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    sharedStaticScale q_M b_v B_bits u ≤
      (u / 2) * ((2 ^ q_M : ℕ) : ℝ) * (1 + (2 : ℝ) ^ B_bits / (2 : ℝ) ^ b_v) := by
  unfold sharedStaticScale bitWeightTotal
  have h1 : (0 : ℝ) ≤ (u / 2) * ((2 ^ q_M : ℕ) : ℝ) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ h1
  have hsub : ((2 ^ B_bits - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ B_bits := by
    have : 2 ^ B_bits - 1 ≤ 2 ^ B_bits := Nat.sub_le _ _
    exact_mod_cast this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ b_v := by positivity
  rw [Nat.cast_add, add_div, Nat.cast_pow, Nat.cast_ofNat, div_self h2pos.ne']
  push_cast
  have hdiv : ((2 ^ B_bits - 1 : ℕ) : ℝ) / (2 : ℝ) ^ b_v ≤ (2 : ℝ) ^ B_bits / (2 : ℝ) ^ b_v :=
    div_le_div_of_nonneg_right hsub h2pos.le
  linarith

/-! ### Wire Layout for `ctrlSharedQSVTBlockEncWord` (ZERO `M` term in `sharedAncWidth`!) -/

/-- Exact ancilla width for `sharedQSVTBlockEncWord`:
    `q_bit` (`rReg`) + `q_M` (`idxReg`) + `1` (`killFlag`) + `q_bit` (`prepAnc`) + `1` (`prepFlag`)
    + `(q_bit + q_M)` (`selAnc`) + `1` (`selFlag`) + `a_coh` (`cohAnc`).
    Notice: ZERO `M` term (`3 q_bit + 2 q_M + 3 + a_coh = O(S + log(M / ε))`)! -/
abbrev sharedAncWidth (a_coh q_M q_bit : ℕ) : ℕ :=
  q_bit + q_M + 1 + q_bit + 1 + (q_bit + q_M) + 1 + a_coh

lemma sharedAncWidth_formula (a_coh q_M q_bit : ℕ) :
    sharedAncWidth a_coh q_M q_bit = 3 * q_bit + 2 * q_M + 3 + a_coh := by
  unfold sharedAncWidth; omega

/-- Total width of `sharedQSVTBlockEnc` (`a_H + (M + d_batch)`). -/
abbrev sharedTotal (a_coh q_M q_bit M d_batch : ℕ) : ℕ :=
  sharedAncWidth a_coh q_M q_bit + (M + d_batch)

abbrev shRRegEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin q_bit ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ 0 q_bit (by unfold sharedTotal sharedAncWidth; omega)

abbrev shIdxRegEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin q_M ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ q_bit q_M (by unfold sharedTotal sharedAncWidth; omega)

abbrev shKillFlag (a_coh q_M q_bit M d_batch : ℕ) :
    Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  ⟨q_bit + q_M, by unfold sharedTotal sharedAncWidth; omega⟩

abbrev shPrepAncEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin q_bit ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ (q_bit + q_M + 1) q_bit (by unfold sharedTotal sharedAncWidth; omega)

abbrev shPrepFlag (a_coh q_M q_bit M d_batch : ℕ) :
    Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  ⟨q_bit + q_M + 1 + q_bit, by unfold sharedTotal sharedAncWidth; omega⟩

abbrev shSelAncEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin (q_bit + q_M) ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ (q_bit + q_M + 1 + q_bit + 1) (q_bit + q_M) (by unfold sharedTotal sharedAncWidth; omega)

abbrev shSelFlag (a_coh q_M q_bit M d_batch : ℕ) :
    Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  ⟨q_bit + q_M + 1 + q_bit + 1 + (q_bit + q_M), by unfold sharedTotal sharedAncWidth; omega⟩

abbrev shCohAncEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin a_coh ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ (q_bit + q_M + 1 + q_bit + 1 + (q_bit + q_M) + 1) a_coh
    (by unfold sharedTotal sharedAncWidth; omega)

abbrev shProbeEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin M ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ (sharedAncWidth a_coh q_M q_bit) M (by unfold sharedTotal; omega)

abbrev shBatchEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin d_batch ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ (sharedAncWidth a_coh q_M q_bit + M) d_batch (by unfold sharedTotal; omega)

/-- Combined `(rReg, idxReg)` embedding of width `q_bit + q_M` inside `sharedTotal`. -/
abbrev shRIdxEmb (a_coh q_M q_bit M d_batch : ℕ) :
    Fin (q_bit + q_M) ↪ Fin (sharedTotal a_coh q_M q_bit M d_batch) :=
  offsetEmb _ 0 (q_bit + q_M) (by unfold sharedTotal sharedAncWidth; omega)

/-- Exact pattern vector on `q_bit + q_M` wires matching `(rReg = r, idxReg = i)`. -/
def shRIdxPat (q_bit q_M : ℕ) (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) : QubitVec (q_bit + q_M) :=
  fun k =>
    if h : k.val < q_bit then (qubitVecEquivFin q_bit).symm r ⟨k.val, h⟩
    else (qubitVecEquivFin q_M).symm i ⟨k.val - q_bit, by omega⟩

/-- Exact wire embedding mapping `cohEffTotal N_idx q_M q_D 0` onto `(shCohAncEmb, shIdxRegEmb, shBatchEmb)`
    inside `sharedTotal a_coh q_M q_bit M d_batch`, aligned with `cohEffSplitEquiv e_s`! -/
def shCohWireEmb {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0)) :
    Fin (cohEffTotal N_idx q_M q_D 0) ↪
      Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) where
  toFun u :=
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    match e_coh_wire.symm u with
    | .inl a => shCohAncEmb a_coh q_M q_bit M (K * n) a
    | .inr (.inl idx) => shIdxRegEmb a_coh q_M q_bit M (K * n) idx
    | .inr (.inr d) => shBatchEmb a_coh q_M q_bit M (K * n) d
  inj' u₁ u₂ h := by
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    apply e_coh_wire.symm.injective
    cases hu1 : e_coh_wire.symm u₁ with
    | inl a1 =>
        cases hu2 : e_coh_wire.symm u₂ with
        | inl a2 =>
            simp only [hu1, hu2] at h
            exact congrArg Sum.inl ((shCohAncEmb a_coh q_M q_bit M (K * n)).injective h)
        | inr b2 =>
            cases b2 with
            | inl i2 =>
                simp only [hu1, hu2] at h
                have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; omega
            | inr d2 =>
                simp only [hu1, hu2] at h
                have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv
                have ha1 := a1.isLt; unfold sharedAncWidth at hv; omega
    | inr b1 =>
        cases b1 with
        | inl i1 =>
            cases hu2 : e_coh_wire.symm u₂ with
            | inl a2 =>
                simp only [hu1, hu2] at h
                have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; omega
            | inr b2 =>
                cases b2 with
                | inl i2 =>
                    simp only [hu1, hu2] at h
                    exact congrArg (Sum.inr ∘ Sum.inl) ((shIdxRegEmb a_coh q_M q_bit M (K * n)).injective h)
                | inr d2 =>
                    simp only [hu1, hu2] at h
                    have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv
                    have hi1 := i1.isLt; unfold sharedAncWidth at hv; omega
        | inr d1 =>
            cases hu2 : e_coh_wire.symm u₂ with
            | inl a2 =>
                simp only [hu1, hu2] at h
                have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv
                have ha2 := a2.isLt; unfold sharedAncWidth at hv; omega
            | inr b2 =>
                cases b2 with
                | inl i2 =>
                    simp only [hu1, hu2] at h
                    have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv
                    have hi2 := i2.isLt; unfold sharedAncWidth at hv; omega
                | inr d2 =>
                    simp only [hu1, hu2] at h
                    exact congrArg (Sum.inr ∘ Sum.inr) ((shBatchEmb a_coh q_M q_bit M (K * n)).injective h)

/-- Helper: single controlled-`mcx` pattern gadget on `(rReg, idxReg)` inside `N_tot` targeting
    `killFlag` (when `isKill = true`) or applying `-1` phase (when `isKill = false`), strictly
    controlled on `en` with EXACT `= 1` on ALL `2^N_tot` basis states when `en = 0`! -/
def shCtrlPatternGadget {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) (isKill : Bool) : List (CliffordTGate N_tot) :=
  let w_mcx_raw := mcxPatternWord (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M r i)
  let w_mcx := embedCliffordTWord shEmb w_mcx_raw
  let w_mid : List (CliffordTGate N_tot) :=
    if isKill then
      toffoliWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
        (shEmb (shKillFlag a_coh q_M q_bit M d_batch))
        (hdisj _) (hdisj _)
        (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    else
      freshCZWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch)) (hdisj _)
  adjointCliffordTWord w_mcx ++ w_mid ++ w_mcx

lemma shCtrlPatternGadget_length_le {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) (isKill : Bool) :
    (shCtrlPatternGadget en shEmb hdisj r i isKill).length ≤ 108 * (q_bit + q_M) + 27 := by
  dsimp only [shCtrlPatternGadget]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have hm := mcxPatternWord_length_le (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M r i)
  have hmid : (if isKill then
      toffoliWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
        (shEmb (shKillFlag a_coh q_M q_bit M d_batch))
        (hdisj _) (hdisj _)
        (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    else freshCZWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch)) (hdisj _)).length ≤ 15 := by
    cases isKill <;> simp [toffoliWord_length, freshCZWord_length]
  omega

/-- Uncontrolled (`en = 1`) counterpart of `shCtrlPatternGadget` on `sharedTotal`. -/
def shRawPatternGadget (a_coh q_M q_bit M d_batch : ℕ)
    (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) (isKill : Bool) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  let w_mcx := mcxPatternWord (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M r i)
  let w_mid : List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
    if isKill then
      [.CNOT (shSelFlag a_coh q_M q_bit M d_batch) (shKillFlag a_coh q_M q_bit M d_batch)
        (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
    else
      pauliZWord (shSelFlag a_coh q_M q_bit M d_batch)
  adjointCliffordTWord w_mcx ++ w_mid ++ w_mcx

lemma evalCliffordTWord_shCtrlPatternGadget {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) (isKill : Bool) :
    evalCliffordTWord (shCtrlPatternGadget en shEmb hdisj r i isKill) =
      ctrlEmbeddedMat en shEmb
        (evalCliffordTWord (shRawPatternGadget a_coh q_M q_bit M d_batch r i isKill)) := by
  dsimp only [shCtrlPatternGadget, shRawPatternGadget]
  simp only [evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_embed]
  have hmid : evalCliffordTWord (if isKill then
      toffoliWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
        (shEmb (shKillFlag a_coh q_M q_bit M d_batch))
        (hdisj _) (hdisj _)
        (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
    else freshCZWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch)) (hdisj _)) =
      ctrlEmbeddedMat en shEmb (evalCliffordTWord (if isKill then
        [.CNOT (shSelFlag a_coh q_M q_bit M d_batch) (shKillFlag a_coh q_M q_bit M d_batch)
          (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
      else pauliZWord (shSelFlag a_coh q_M q_bit M d_batch))) := by
    cases isKill
    · simp only [Bool.false_eq_true, ↓reduceIte, evalCliffordTWord_freshCZ, evalCliffordTWord_pauliZ]
      ext a b
      simp only [Matrix.diagonal_apply, ctrlEmbeddedMat, liftSubsetMat]
      by_cases h1 : a en = 1 ∧ b en = 1
      · rw [sf_ite_pos h1]
        by_cases hab : a = b
        · subst hab
          have ho : ∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = a j := fun _ _ => rfl
          rw [sf_ite_pos rfl, sf_ite_pos ho, sf_ite_pos rfl]
          simp [h1.1]
        · rw [sf_ite_neg hab]
          by_cases ho : ∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = b j
          · rw [sf_ite_pos ho]
            have hne : (fun u => a (shEmb u)) ≠ (fun u => b (shEmb u)) := by
              intro heq; apply hab; funext j
              by_cases hj : j ∈ Set.range shEmb
              · obtain ⟨u, rfl⟩ := hj; exact congrFun heq u
              · exact ho j hj
            rw [sf_ite_neg hne]
          · rw [sf_ite_neg ho]
      · rw [sf_ite_neg h1]
        by_cases hab : a = b
        · subst hab
          have ha0 : a en ≠ 1 := fun h => h1 ⟨h, h⟩
          simp [ha0]
        · simp [hab]
    · simp only [↓reduceIte, evalCliffordTWord_toffoli, evalCliffordTWord, evalCliffordTGate,
        Matrix.mul_one, cnotQubitGate_eq_permMat (shSelFlag a_coh q_M q_bit M d_batch) (shKillFlag a_coh q_M q_bit M d_batch) (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
      ext a b
      simp only [permMat, ctrlEmbeddedMat, liftSubsetMat, Matrix.of_apply]
      by_cases h1 : a en = 1 ∧ b en = 1
      · rw [sf_ite_pos h1]
        have hiff : a = toffoliEquiv en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
            (shEmb (shKillFlag a_coh q_M q_bit M d_batch)) (hdisj _)
            (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b ↔
            (∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = b j) ∧
            (fun u => a (shEmb u)) = cnotEquiv (shSelFlag a_coh q_M q_bit M d_batch)
              (shKillFlag a_coh q_M q_bit M d_batch)
              (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega) (fun u => b (shEmb u)) := by
          constructor
          · intro heq
            refine ⟨fun j hj => ?_, funext fun u => ?_⟩
            · have hne : j ≠ shEmb (shKillFlag a_coh q_M q_bit M d_batch) := fun h => hj ⟨_, h.symm⟩
              simpa [toffoliEquiv, hne] using congrFun heq j
            · have hu := congrFun heq (shEmb u)
              by_cases hkf : u = shKillFlag a_coh q_M q_bit M d_batch
              · subst hkf; simpa [toffoliEquiv, cnotEquiv, h1.2] using hu
              · have hne : shEmb u ≠ shEmb (shKillFlag a_coh q_M q_bit M d_batch) := shEmb.injective.ne hkf
                simpa [toffoliEquiv, cnotEquiv, hkf, hne] using hu
          · rintro ⟨ho, hin⟩
            funext j
            by_cases hj : j ∈ Set.range shEmb
            · obtain ⟨u, rfl⟩ := hj
              have hu := congrFun hin u
              by_cases hkf : u = shKillFlag a_coh q_M q_bit M d_batch
              · subst hkf; simpa [toffoliEquiv, cnotEquiv, h1.2] using hu
              · have hne : shEmb u ≠ shEmb (shKillFlag a_coh q_M q_bit M d_batch) := shEmb.injective.ne hkf
                simpa [toffoliEquiv, cnotEquiv, hkf, hne] using hu
            · have hne : j ≠ shEmb (shKillFlag a_coh q_M q_bit M d_batch) := fun h => hj ⟨_, h.symm⟩
              simpa [toffoliEquiv, hne] using ho j hj
        by_cases h : a = toffoliEquiv en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
            (shEmb (shKillFlag a_coh q_M q_bit M d_batch)) (hdisj _)
            (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b
        · rw [sf_ite_pos h, sf_ite_pos (hiff.mp h).1, sf_ite_pos (hiff.mp h).2]
        · rw [sf_ite_neg h]
          by_cases ho : ∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = b j
          · rw [sf_ite_pos ho, sf_ite_neg (fun hin => h (hiff.mpr ⟨ho, hin⟩))]
          · rw [sf_ite_neg ho]
      · rw [sf_ite_neg h1]
        by_cases hb1 : b en = 1
        · have ha1 : a en ≠ 1 := fun h => h1 ⟨h, hb1⟩
          have hab : a ≠ b := fun h => ha1 (h ▸ hb1)
          have hne_t : a ≠ toffoliEquiv en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
              (shEmb (shKillFlag a_coh q_M q_bit M d_batch)) (hdisj _)
              (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b := by
            intro heq
            have hen := congrFun heq en
            simp only [toffoliEquiv, Equiv.coe_fn_mk, hdisj _, ↓reduceIte] at hen
            exact ha1 (hen.trans hb1)
          rw [sf_ite_neg hne_t, sf_ite_neg hab]
        · have hfix : toffoliEquiv en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
              (shEmb (shKillFlag a_coh q_M q_bit M d_batch)) (hdisj _)
              (shEmb.injective.ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)) b = b := by
            funext j
            by_cases hj : j = shEmb (shKillFlag a_coh q_M q_bit M d_batch)
            · subst hj; simp [toffoliEquiv, hb1]
            · simp [toffoliEquiv, hj]
          rw [hfix]
  rw [hmid, ctrlEmbeddedMat_conj_liftSubset en shEmb hdisj (evalCliffordTWord_mem_unitary _)]

/-- Controlled `Z_i` selector gadget for branch `(r = B_bits, idx = i)` on probe wire `probe_i`:
    `mcx† · CCZ(en, selFlag, probe_i) · mcx` (exact `= 1` on ALL basis states when `en = 0`!). -/
def shCtrlZGadget {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) (i : Fin M) :
    List (CliffordTGate N_tot) :=
  let w_mcx_raw := mcxPatternWord (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M ⟨B_bits, hB⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩)
  let w_mcx := embedCliffordTWord shEmb w_mcx_raw
  let w_mid := cczWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
    (shEmb (shProbeEmb a_coh q_M q_bit M d_batch i))
    (hdisj _) (hdisj _)
    (shEmb.injective.ne (by
      intro h; have hv := congrArg Fin.val h
      simp only [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega))
  adjointCliffordTWord w_mcx ++ w_mid ++ w_mcx

lemma shCtrlZGadget_length_le {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) (i : Fin M) :
    (shCtrlZGadget en shEmb hdisj B_bits hB hqM i).length ≤ 108 * (q_bit + q_M) + 29 := by
  dsimp only [shCtrlZGadget]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length, cczWord_length]
  have hm := mcxPatternWord_length_le (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M ⟨B_bits, hB⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩)
  omega

/-- Uncontrolled (`en = 1`) counterpart of `shCtrlZGadget` on `sharedTotal`. -/
def shRawZGadget (a_coh q_M q_bit M d_batch : ℕ)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) (i : Fin M) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  let w_mcx := mcxPatternWord (q_bit + q_M)
    (shRIdxEmb a_coh q_M q_bit M d_batch)
    (shSelAncEmb a_coh q_M q_bit M d_batch)
    (shSelFlag a_coh q_M q_bit M d_batch)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (shSelAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (shRIdxPat q_bit q_M ⟨B_bits, hB⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩)
  let w_mid := freshCZWord (shSelFlag a_coh q_M q_bit M d_batch)
    (shProbeEmb a_coh q_M q_bit M d_batch i)
    (by intro h; have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega)
  adjointCliffordTWord w_mcx ++ w_mid ++ w_mcx

lemma evalCliffordTWord_shCtrlZGadget {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) (i : Fin M) :
    evalCliffordTWord (shCtrlZGadget en shEmb hdisj B_bits hB hqM i) =
      ctrlEmbeddedMat en shEmb
        (evalCliffordTWord (shRawZGadget a_coh q_M q_bit M d_batch B_bits hB hqM i)) := by
  dsimp only [shCtrlZGadget, shRawZGadget]
  simp only [evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_embed]
  have hmid : evalCliffordTWord (cczWord en (shEmb (shSelFlag a_coh q_M q_bit M d_batch))
      (shEmb (shProbeEmb a_coh q_M q_bit M d_batch i)) (hdisj _) (hdisj _)
      (shEmb.injective.ne (by
        intro h; have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega))) =
      ctrlEmbeddedMat en shEmb (evalCliffordTWord (freshCZWord (shSelFlag a_coh q_M q_bit M d_batch)
        (shProbeEmb a_coh q_M q_bit M d_batch i)
        (by intro h; have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega))) := by
    rw [evalCliffordTWord_ccz, evalCliffordTWord_freshCZ]
    ext a b
    simp only [Matrix.diagonal_apply, ctrlEmbeddedMat, liftSubsetMat]
    by_cases h1 : a en = 1 ∧ b en = 1
    · rw [sf_ite_pos h1]
      by_cases hab : a = b
      · subst hab
        have ho : ∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = a j := fun _ _ => rfl
        rw [sf_ite_pos rfl, sf_ite_pos ho, sf_ite_pos rfl]
        simp [h1.1]
      · rw [sf_ite_neg hab]
        by_cases ho : ∀ j : Fin N_tot, j ∉ Set.range shEmb → a j = b j
        · rw [sf_ite_pos ho]
          have hne : (fun u => a (shEmb u)) ≠ (fun u => b (shEmb u)) := by
            intro heq; apply hab; funext j
            by_cases hj : j ∈ Set.range shEmb
            · obtain ⟨u, rfl⟩ := hj; exact congrFun heq u
            · exact ho j hj
          rw [sf_ite_neg hne]
        · rw [sf_ite_neg ho]
    · rw [sf_ite_neg h1]
      by_cases hab : a = b
      · subst hab
        have ha0 : a en ≠ 1 := fun h => h1 ⟨h, h⟩
        simp [ha0]
      · simp [hab]
  rw [hmid, ctrlEmbeddedMat_conj_liftSubset en shEmb hdisj (evalCliffordTWord_mem_unitary _)]

/-- **Adaptive Bit-Sign Select Word (`shCtrlBitSignWord`):**
    100% pure Clifford+T (ZERO `R_y` rotations, ZERO runtime Solovay–Kitaev!), depending ONLY on
    the `M * B_bits` binary bits `(v_mag i).testBit r` and `M` sign bits `v_sgn i`! -/
def shCtrlBitSignWord {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) : List (CliffordTGate N_tot) :=
  (List.finRange M).flatMap fun i =>
    (List.finRange B_bits).flatMap fun r =>
      if (v_mag i).testBit r.val then
        if v_sgn i then
          shCtrlPatternGadget en shEmb hdisj ⟨r.val, by omega⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ false
        else []
      else
        shCtrlPatternGadget en shEmb hdisj ⟨r.val, by omega⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ true

def shRawBitSignWord (a_coh q_M q_bit M d_batch : ℕ)
    (B_bits : ℕ) (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  (List.finRange M).flatMap fun i =>
    (List.finRange B_bits).flatMap fun r =>
      if (v_mag i).testBit r.val then
        if v_sgn i then
          shRawPatternGadget a_coh q_M q_bit M d_batch ⟨r.val, by omega⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ false
        else []
      else
        shRawPatternGadget a_coh q_M q_bit M d_batch ⟨r.val, by omega⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ true

lemma shCtrlBitSignWord_length_le {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    (shCtrlBitSignWord en shEmb hdisj B_bits hB hqM v_sgn v_mag).length ≤
      M * B_bits * (108 * (q_bit + q_M) + 27) := by
  have hflat : ∀ {α : Type} (L : List α) (f : α → List (CliffordTGate N_tot)) (C : ℕ),
      (∀ x ∈ L, (f x).length ≤ C) → (L.flatMap f).length ≤ L.length * C := by
    intro α L f C hC
    induction L with
    | nil => simp
    | cons a rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hC a List.mem_cons_self
        have h2 := ih (fun x hx => hC x (List.mem_cons_of_mem _ hx))
        calc (f a).length + (rest.flatMap f).length ≤ C + rest.length * C := Nat.add_le_add h1 h2
          _ = (rest.length + 1) * C := by ring
  dsimp only [shCtrlBitSignWord]
  refine (hflat (List.finRange M) _ (B_bits * (108 * (q_bit + q_M) + 27)) fun i _ => ?_).trans (by
    simp [Nat.mul_assoc])
  refine (hflat (List.finRange B_bits) _ (108 * (q_bit + q_M) + 27) fun r _ => ?_).trans (by simp)
  split_ifs
  · exact shCtrlPatternGadget_length_le en shEmb hdisj _ _ false
  · exact Nat.zero_le _
  · exact shCtrlPatternGadget_length_le en shEmb hdisj _ _ true

lemma evalCliffordTWord_shCtrlBitSign {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    evalCliffordTWord (shCtrlBitSignWord en shEmb hdisj B_bits hB hqM v_sgn v_mag) =
      ctrlEmbeddedMat en shEmb
        (evalCliffordTWord (shRawBitSignWord a_coh q_M q_bit M d_batch B_bits hB hqM v_sgn v_mag)) := by
  have hflat : ∀ {α : Type} (L : List α)
      (fc : α → List (CliffordTGate N_tot))
      (fr : α → List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch))),
      (∀ x ∈ L, evalCliffordTWord (fc x) = ctrlEmbeddedMat en shEmb (evalCliffordTWord (fr x))) →
      evalCliffordTWord (L.flatMap fc) = ctrlEmbeddedMat en shEmb (evalCliffordTWord (L.flatMap fr)) := by
    intro α L fc fr h
    induction L with
    | nil => simp [evalCliffordTWord, ctrlEmbeddedMat_one]
    | cons a rest ih =>
        simp only [List.flatMap_cons, evalCliffordTWord_append,
          h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),
          ← ctrlEmbeddedMat_mul en shEmb hdisj]
  dsimp only [shCtrlBitSignWord, shRawBitSignWord]
  refine hflat (List.finRange M) _ _ fun i _ => hflat (List.finRange B_bits) _ _ fun r _ => ?_
  split_ifs
  · exact evalCliffordTWord_shCtrlPatternGadget en shEmb hdisj _ _ false
  · simp [evalCliffordTWord, ctrlEmbeddedMat_one]
  · exact evalCliffordTWord_shCtrlPatternGadget en shEmb hdisj _ _ true

/-- Static `C-SELECT_Z` word over all `i : Fin M`. -/
def shCtrlZSelectWord {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) : List (CliffordTGate N_tot) :=
  (List.finRange M).flatMap fun i => shCtrlZGadget en shEmb hdisj B_bits hB hqM i

def shRawZSelectWord (a_coh q_M q_bit M d_batch : ℕ)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  (List.finRange M).flatMap fun i => shRawZGadget a_coh q_M q_bit M d_batch B_bits hB hqM i

lemma shCtrlZSelectWord_length_le {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) :
    (shCtrlZSelectWord en shEmb hdisj B_bits hB hqM).length ≤ M * (108 * (q_bit + q_M) + 29) := by
  have hgen : ∀ L : List (Fin M),
      (L.flatMap fun i => shCtrlZGadget en shEmb hdisj B_bits hB hqM i).length ≤
        L.length * (108 * (q_bit + q_M) + 29) := by
    intro L; induction L with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := shCtrlZGadget_length_le en shEmb hdisj B_bits hB hqM i
        calc _ ≤ (108 * (q_bit + q_M) + 29) + rest.length * (108 * (q_bit + q_M) + 29) :=
              Nat.add_le_add h1 ih
          _ = (rest.length + 1) * (108 * (q_bit + q_M) + 29) := by ring
  simpa [shCtrlZSelectWord] using hgen (List.finRange M)

lemma evalCliffordTWord_shCtrlZSelect {N_tot a_coh q_M q_bit M d_batch : ℕ}
    (en : Fin N_tot) (shEmb : Fin (sharedTotal a_coh q_M q_bit M d_batch) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M) :
    evalCliffordTWord (shCtrlZSelectWord en shEmb hdisj B_bits hB hqM) =
      ctrlEmbeddedMat en shEmb
        (evalCliffordTWord (shRawZSelectWord a_coh q_M q_bit M d_batch B_bits hB hqM)) := by
  have hgen : ∀ L : List (Fin M),
      evalCliffordTWord (L.flatMap fun i => shCtrlZGadget en shEmb hdisj B_bits hB hqM i) =
        ctrlEmbeddedMat en shEmb
          (evalCliffordTWord (L.flatMap fun i => shRawZGadget a_coh q_M q_bit M d_batch B_bits hB hqM i)) := by
    intro L; induction L with
    | nil => simp [evalCliffordTWord, ctrlEmbeddedMat_one]
    | cons i rest ih =>
        simp only [List.flatMap_cons, evalCliffordTWord_append, ih,
          evalCliffordTWord_shCtrlZGadget, ← ctrlEmbeddedMat_mul en shEmb hdisj]
  exact hgen (List.finRange M)

/-- Static `PREP` word on `sharedTotal` preparing `bitPrepAmp` on `rReg` and uniform `|+^{q_M}⟩` on `idxReg`. -/
def shPrepWord (fsk : FiniteSynthSpec) (p_g a_coh q_M q_bit M d_batch b_v B_bits : ℕ) :
    List (CliffordTGate (sharedTotal a_coh q_M q_bit M d_batch)) :=
  hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch) ++
  binaryTreePrepWord fsk p_g
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitPrepAmp b_v B_bits q_bit)

/-- Exact unitary target of `shPrepWord`. -/
def shPrepTarget (fsk : FiniteSynthSpec) (p_g a_coh q_M q_bit M d_batch b_v B_bits : ℕ) :
    Matrix (QubitVec (sharedTotal a_coh q_M q_bit M d_batch))
      (QubitVec (sharedTotal a_coh q_M q_bit M d_batch)) ℂ :=
  evalCliffordTWord (hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch)) *
  binaryTreePrepTarget fsk p_g
    (shRRegEmb a_coh q_M q_bit M d_batch)
    (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitPrepAmp b_v B_bits q_bit)

lemma shPrepWord_length_le (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (a_coh q_M q_bit M d_batch b_v B_bits : ℕ) :
    (shPrepWord fsk p_g a_coh q_M q_bit M d_batch b_v B_bits).length ≤
      q_M + 2 ^ q_bit * (fsk.gateCount 2 p_g + 108 * q_bit + 12) := by
  dsimp only [shPrepWord]
  rw [List.length_append, hadamardLayerWord_length]
  have hb := binaryTreePrepWord_length_le fsk p_g hp_g
    (shRRegEmb a_coh q_M q_bit M d_batch) (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitPrepAmp b_v B_bits q_bit)
  omega

lemma evalCliffordTWord_shPrep (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (a_coh q_M q_bit M d_batch b_v B_bits : ℕ) (hq : B_bits + 1 ≤ 2 ^ q_bit) :
    shPrepTarget fsk p_g a_coh q_M q_bit M d_batch b_v B_bits ∈
      Matrix.unitaryGroup (QubitVec (sharedTotal a_coh q_M q_bit M d_batch)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (shPrepWord fsk p_g a_coh q_M q_bit M d_batch b_v B_bits) -
        shPrepTarget fsk p_g a_coh q_M q_bit M d_batch b_v B_bits‖ ≤
        (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    (∀ (dv : QubitVec (M + d_batch)) (y : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)),
      shPrepTarget fsk p_g a_coh q_M q_bit M d_batch b_v B_bits y
        (splitAddEquiv (sharedAncWidth a_coh q_M q_bit) (M + d_batch) (0, dv)) =
        if (∀ u : Fin (sharedTotal a_coh q_M q_bit M d_batch),
            u ∉ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) →
            u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) →
            y u = splitAddEquiv (sharedAncWidth a_coh q_M q_bit) (M + d_batch) (0, dv) u) then
          (((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
            ((bitPrepAmp b_v B_bits q_bit (fun k => y (shRRegEmb a_coh q_M q_bit M d_batch k)) : ℝ) : ℂ)
        else 0) := by
  have hbt := evalCliffordTWord_binaryTreePrep fsk p_g hp_g
    (shRRegEmb a_coh q_M q_bit M d_batch) (shPrepAncEmb a_coh q_M q_bit M d_batch)
    (shPrepFlag a_coh q_M q_bit M d_batch)
    (shRRegEmb a_coh q_M q_bit M d_batch).injective
    (shPrepAncEmb a_coh q_M q_bit M d_batch).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (bitPrepAmp b_v B_bits q_bit)
    (bitPrepAmp_nonneg b_v B_bits q_bit)
    (bitPrepAmp_sq_sum_eq_one b_v B_bits q_bit hq)
  have hH_u : evalCliffordTWord (hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch)) ∈
      Matrix.unitaryGroup _ ℂ := evalCliffordTWord_mem_unitary _
  refine ⟨Submonoid.mul_mem _ hH_u hbt.1, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := hbt.2.1
    refine ⟨φ, ?_⟩
    dsimp only [shPrepWord, shPrepTarget]
    rw [evalCliffordTWord_append, ← Matrix.mul_smul, ← Matrix.mul_sub]
    calc ‖evalCliffordTWord (hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch)) * _‖
        ≤ ‖evalCliffordTWord (hadamardLayerWord (shIdxRegEmb a_coh q_M q_bit M d_batch))‖ * _ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ((2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ))) :=
          mul_le_mul (unitary_l2_opNorm_le_one hH_u) hφ (norm_nonneg _) zero_le_one
      _ = (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ)) := one_mul _
  · intro dv y
    set x₀ := splitAddEquiv (sharedAncWidth a_coh q_M q_bit) (M + d_batch) (0, dv)
    have hx₀_anc : ∀ u : Fin (sharedTotal a_coh q_M q_bit M d_batch),
        u.val < sharedAncWidth a_coh q_M q_bit → x₀ u = 0 := fun u hu => by
      simp [x₀, splitAddEquiv, hu]
    have hx₀_r : ∀ k : Fin q_bit, x₀ (shRRegEmb a_coh q_M q_bit M d_batch k) = 0 := fun k =>
      hx₀_anc _ (by simp [offsetEmb_apply]; unfold sharedAncWidth; omega)
    have hx₀_i : ∀ k : Fin q_M, x₀ (shIdxRegEmb a_coh q_M q_bit M d_batch k) = 0 := fun k =>
      hx₀_anc _ (by simp [offsetEmb_apply]; unfold sharedAncWidth; omega)
    have hx₀_pa : ∀ k : Fin q_bit, x₀ (shPrepAncEmb a_coh q_M q_bit M d_batch k) = 0 := fun k =>
      hx₀_anc _ (by simp [offsetEmb_apply]; unfold sharedAncWidth; omega)
    have hx₀_pf : x₀ (shPrepFlag a_coh q_M q_bit M d_batch) = 0 :=
      hx₀_anc _ (by dsimp only; unfold sharedAncWidth; omega)
    dsimp only [shPrepTarget]
    rw [Matrix.mul_apply]
    simp_rw [hbt.2.2 x₀ _ hx₀_r hx₀_pa hx₀_pf,
      evalCliffordTWord_hadamardLayer _ (shIdxRegEmb a_coh q_M q_bit M d_batch).injective]
    let z₀ : QubitVec (sharedTotal a_coh q_M q_bit M d_batch) := fun u =>
      if u ∈ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) then y u else x₀ u
    rw [Finset.sum_eq_single z₀]
    · have hz₀_notR : ∀ u, u ∉ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) → z₀ u = x₀ u := fun u hu => by
        dsimp only [z₀]; exact if_neg hu
      have hz₀_R : ∀ k : Fin q_bit, z₀ (shRRegEmb a_coh q_M q_bit M d_batch k) =
          y (shRRegEmb a_coh q_M q_bit M d_batch k) := fun k =>
        if_pos ⟨k, rfl⟩
      have hz₀_I : ∀ k : Fin q_M, z₀ (shIdxRegEmb a_coh q_M q_bit M d_batch k) = 0 := fun k => by
        rw [hz₀_notR _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s k hs), hx₀_i k]
      have hcond_iff : (∀ u, u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) → y u = z₀ u) ↔
          (∀ u, u ∉ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) →
            u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) → y u = x₀ u) := by
        constructor
        · intro h u huR huI; rw [h u huI, hz₀_notR u huR]
        · intro h u huI
          by_cases huR : u ∈ Set.range (shRRegEmb a_coh q_M q_bit M d_batch)
          · exact (if_pos huR).symm
          · rw [hz₀_notR u huR]; exact h u huR huI
      rw [sf_ite_pos hz₀_notR]
      simp_rw [hz₀_R, hz₀_I, Fin.val_zero, mul_zero, Finset.sum_const_zero, pow_zero, mul_one]
      by_cases h : ∀ u, u ∉ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) →
          u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) → y u = x₀ u
      · rw [sf_ite_pos (hcond_iff.mpr h), sf_ite_pos h]
      · rw [sf_ite_neg (mt hcond_iff.mp h), sf_ite_neg h, zero_mul]
    · intro z _ hz
      by_cases h1 : ∀ u, u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) → y u = z u
      · by_cases h2 : ∀ u, u ∉ Set.range (shRRegEmb a_coh q_M q_bit M d_batch) → z u = x₀ u
        · exfalso; apply hz; funext u
          dsimp only [z₀]
          by_cases huR : u ∈ Set.range (shRRegEmb a_coh q_M q_bit M d_batch)
          · obtain ⟨s, rfl⟩ := huR
            have hnotI : shRRegEmb a_coh q_M q_bit M d_batch s ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M d_batch) :=
              fun ⟨k, hk⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s k hk.symm
            rw [if_pos ⟨s, rfl⟩]; exact (h1 _ hnotI).symm
          · rw [if_neg huR]; exact h2 u huR
        · rw [sf_ite_neg h2, mul_zero]
      · rw [sf_ite_neg h1, zero_mul]
    · simp

/-- Exact action of `shRawBitSignWord` on clean `(selAnc = 0, selFlag = 0, killFlag = 0)` states. -/
private lemma evalCliffordTWord_shRawBitSign_clean (a_coh q_M q_bit M d_batch : ℕ)
    (B_bits : ℕ) (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ)
    (x : QubitVec (sharedTotal a_coh q_M q_bit M d_batch))
    (hsa : ∀ k, x (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0)
    (hsf : x (shSelFlag a_coh q_M q_bit M d_batch) = 0)
    (hkf : x (shKillFlag a_coh q_M q_bit M d_batch) = 0)
    (y : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)) :
    let r_val := qubitVecToNat (fun k => x (shRRegEmb a_coh q_M q_bit M d_batch k))
    let i_val := qubitVecToNat (fun k => x (shIdxRegEmb a_coh q_M q_bit M d_batch k))
    evalCliffordTWord (shRawBitSignWord a_coh q_M q_bit M d_batch B_bits hB hqM v_sgn v_mag) y x =
      if hi : i_val < M then
        if hr : r_val < B_bits then
          if (v_mag ⟨i_val, hi⟩).testBit r_val then
            if y = x then (if v_sgn ⟨i_val, hi⟩ then (-1 : ℂ) else 1) else 0
          else
            if y = Function.update x (shKillFlag a_coh q_M q_bit M d_batch) 1 then 1 else 0
        else if y = x then 1 else 0
      else if y = x then 1 else 0 := by
  intro r_val i_val
  -- Helper: action of a single `shRawPatternGadget` on any state with `selAnc = 0, selFlag = 0`.
  have hgad : ∀ (r : Fin (2 ^ q_bit)) (i : Fin (2 ^ q_M)) (isKill : Bool)
      (z : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)),
      (∀ k, z (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0) →
      z (shSelFlag a_coh q_M q_bit M d_batch) = 0 →
      ∀ w : QubitVec (sharedTotal a_coh q_M q_bit M d_batch),
        evalCliffordTWord (shRawPatternGadget a_coh q_M q_bit M d_batch r i isKill) w z =
          let match_ri : Prop :=
            qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
            qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
          if isKill then
            if w = Function.update z (shKillFlag a_coh q_M q_bit M d_batch)
                (if match_ri then 1 - z (shKillFlag a_coh q_M q_bit M d_batch)
                 else z (shKillFlag a_coh q_M q_bit M d_batch)) then 1 else 0
          else
            if w = z then (if match_ri then (-1 : ℂ) else 1) else 0 := by
    intro r i isKill z hzsa hzsf w
    obtain ⟨π, hπ_eval, hπ_clean⟩ := evalCliffordTWord_mcxPattern (q_bit + q_M)
      (shRIdxEmb a_coh q_M q_bit M d_batch)
      (shSelAncEmb a_coh q_M q_bit M d_batch)
      (shSelFlag a_coh q_M q_bit M d_batch)
      (offsetEmb_disj _ _ (Or.inl (by omega)))
      (shSelAncEmb a_coh q_M q_bit M d_batch).injective
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (shRIdxPat q_bit q_M r i)
    have hR_emb : ∀ k : Fin q_bit,
        shRIdxEmb a_coh q_M q_bit M d_batch ⟨k.val, by omega⟩ = shRRegEmb a_coh q_M q_bit M d_batch k :=
      fun k => Fin.ext (by simp [offsetEmb_apply])
    have hI_emb : ∀ k : Fin q_M,
        shRIdxEmb a_coh q_M q_bit M d_batch ⟨q_bit + k.val, by omega⟩ = shIdxRegEmb a_coh q_M q_bit M d_batch k :=
      fun k => Fin.ext (by simp [offsetEmb_apply])
    have hmatch_iff : (∀ k : Fin (q_bit + q_M),
          z (shRIdxEmb a_coh q_M q_bit M d_batch k) = shRIdxPat q_bit q_M r i k) ↔
        (qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
         qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val) := by
      constructor
      · intro hall
        have hr_v : (fun k : Fin q_bit => z (shRRegEmb a_coh q_M q_bit M d_batch k)) =
            (qubitVecEquivFin q_bit).symm r := by
          funext k
          have h1 := hall ⟨k.val, by omega⟩
          rw [hR_emb k] at h1
          simpa [shRIdxPat, k.isLt] using h1
        have hi_v : (fun k : Fin q_M => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) =
            (qubitVecEquivFin q_M).symm i := by
          funext k
          have h1 := hall ⟨q_bit + k.val, by omega⟩
          rw [hI_emb k] at h1
          have hnot : ¬ (q_bit + k.val < q_bit) := by omega
          simpa [shRIdxPat, hnot] using h1
        exact ⟨by rw [hr_v]; exact congrArg Fin.val ((qubitVecEquivFin q_bit).apply_symm_apply r),
               by rw [hi_v]; exact congrArg Fin.val ((qubitVecEquivFin q_M).apply_symm_apply i)⟩
      · rintro ⟨hr_eq, hi_eq⟩ k
        have hr_v : (fun j : Fin q_bit => z (shRRegEmb a_coh q_M q_bit M d_batch j)) =
            (qubitVecEquivFin q_bit).symm r := by
          apply (qubitVecEquivFin q_bit).injective
          rw [(qubitVecEquivFin q_bit).apply_symm_apply]
          exact Fin.ext hr_eq
        have hi_v : (fun j : Fin q_M => z (shIdxRegEmb a_coh q_M q_bit M d_batch j)) =
            (qubitVecEquivFin q_M).symm i := by
          apply (qubitVecEquivFin q_M).injective
          rw [(qubitVecEquivFin q_M).apply_symm_apply]
          exact Fin.ext hi_eq
        dsimp only [shRIdxPat]
        split_ifs with hk
        · have heq : shRIdxEmb a_coh q_M q_bit M d_batch k = shRRegEmb a_coh q_M q_bit M d_batch ⟨k.val, hk⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [heq]; exact congrFun hr_v ⟨k.val, hk⟩
        · have heq : shRIdxEmb a_coh q_M q_bit M d_batch k = shIdxRegEmb a_coh q_M q_bit M d_batch ⟨k.val - q_bit, by omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply]; omega)
          rw [heq]; exact congrFun hi_v ⟨k.val - q_bit, by omega⟩
    have hπz : π z = Function.update z (shSelFlag a_coh q_M q_bit M d_batch)
        (if qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
            qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
         then 1 else 0) := by
      rw [hπ_clean z hzsa, hzsf]
      congr 1
      by_cases hm : qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
          qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
      · simp [hmatch_iff.mpr hm, hm]
      · simp [mt hmatch_iff.mp hm, hm]
    dsimp only [shRawPatternGadget]
    simp only [evalCliffordTWord_append, evalCliffordTWord_adjoint, hπ_eval]
    rw [permMat_conj_apply]
    cases isKill
    · simp only [Bool.false_eq_true, ↓reduceIte, evalCliffordTWord_pauliZ, Matrix.diagonal_apply]
      by_cases hwz : w = z
      · subst hwz
        rw [sf_ite_pos rfl, sf_ite_pos rfl, hπz, Function.update_self]
        split_ifs <;> norm_num <;> contradiction
      · rw [sf_ite_neg (π.injective.ne hwz), sf_ite_neg hwz]
    · have hkf_ne_sf : shKillFlag a_coh q_M q_bit M d_batch ≠ shSelFlag a_coh q_M q_bit M d_batch := by
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [↓reduceIte, evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
      rw [cnotQubitGate_eq_permMat _ _ hkf_ne_sf.symm]
      simp only [permMat, Matrix.of_apply]
      let target_w := Function.update z (shKillFlag a_coh q_M q_bit M d_batch)
        (if qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
            qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
         then 1 - z (shKillFlag a_coh q_M q_bit M d_batch)
         else z (shKillFlag a_coh q_M q_bit M d_batch))
      have hπ_target : π target_w = cnotEquiv (shSelFlag a_coh q_M q_bit M d_batch)
          (shKillFlag a_coh q_M q_bit M d_batch) hkf_ne_sf.symm (π z) := by
        have ht_sa : ∀ k, target_w (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0 := fun k => by
          have hne : shSelAncEmb a_coh q_M q_bit M d_batch k ≠ shKillFlag a_coh q_M q_bit M d_batch :=
            (offsetEmb_ne_wire _ _ (Or.inl (by omega)) k).symm
          dsimp only [target_w]; rw [Function.update_of_ne hne, hzsa k]
        have ht_sf : target_w (shSelFlag a_coh q_M q_bit M d_batch) = 0 := by
          dsimp only [target_w]; rw [Function.update_of_ne hkf_ne_sf.symm, hzsf]
        have ht_ri : ∀ k : Fin (q_bit + q_M),
            target_w (shRIdxEmb a_coh q_M q_bit M d_batch k) = z (shRIdxEmb a_coh q_M q_bit M d_batch k) := fun k =>
          Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) k).symm _ _
        rw [hπ_clean target_w ht_sa, ht_sf]
        simp_rw [ht_ri]
        rw [hπz]
        funext u
        by_cases hu1 : u = shSelFlag a_coh q_M q_bit M d_batch
        · subst hu1
          simp only [cnotEquiv, Equiv.coe_fn_mk, hkf_ne_sf.symm, ↓reduceIte,
            Function.update_of_ne hkf_ne_sf.symm, Function.update_self]
          by_cases hm : qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
              qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
          · simp [hmatch_iff.mpr hm, hm]
          · simp [mt hmatch_iff.mp hm, hm]
        · by_cases hu2 : u = shKillFlag a_coh q_M q_bit M d_batch
          · subst hu2
            simp only [cnotEquiv, Equiv.coe_fn_mk, hu1, ↓reduceIte, Function.update_of_ne hu1,
              Function.update_self, target_w]
            by_cases hm : qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = r.val ∧
                qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = i.val
            · simp [hm]
            · simp [hm]
          · simp [cnotEquiv, hu1, hu2, Function.update_of_ne hu1, Function.update_of_ne hu2, target_w]
      have hiff : π w = cnotEquiv (shSelFlag a_coh q_M q_bit M d_batch)
          (shKillFlag a_coh q_M q_bit M d_batch) hkf_ne_sf.symm (π z) ↔ w = target_w := by
        rw [← hπ_target]; exact π.injective.eq_iff
      by_cases h : w = target_w
      · rw [sf_ite_pos (hiff.mpr h), sf_ite_pos h]
      · rw [sf_ite_neg (mt hiff.mp h), sf_ite_neg h]
  -- Now fold over the disjoint list of `(i, r)` pairs (`List.finRange M × List.finRange B_bits`)!
  let pairs : List (Fin M × Fin B_bits) :=
    (List.finRange M).flatMap fun i => (List.finRange B_bits).map fun r => (i, r)
  have hword_eq : shRawBitSignWord a_coh q_M q_bit M d_batch B_bits hB hqM v_sgn v_mag =
      pairs.flatMap fun ir =>
        if (v_mag ir.1).testBit ir.2.val then
          if v_sgn ir.1 then
            shRawPatternGadget a_coh q_M q_bit M d_batch ⟨ir.2.val, by omega⟩ ⟨ir.1.val, lt_of_lt_of_le ir.1.isLt hqM⟩ false
          else []
        else
          shRawPatternGadget a_coh q_M q_bit M d_batch ⟨ir.2.val, by omega⟩ ⟨ir.1.val, lt_of_lt_of_le ir.1.isLt hqM⟩ true := by
    dsimp only [shRawBitSignWord, pairs]
    rw [List.flatMap_assoc]
    congr 1; funext i
    rw [List.flatMap_map]
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange B_bits).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange M).imp fun {i₁ i₂} hne x hx₁ hx₂ => by
      rcases List.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hfold : ∀ (L : List (Fin M × Fin B_bits)), L.Nodup →
      ∀ (w : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)),
        evalCliffordTWord (L.flatMap fun ir =>
          if (v_mag ir.1).testBit ir.2.val then
            if v_sgn ir.1 then
              shRawPatternGadget a_coh q_M q_bit M d_batch ⟨ir.2.val, by omega⟩ ⟨ir.1.val, lt_of_lt_of_le ir.1.isLt hqM⟩ false
            else []
          else
            shRawPatternGadget a_coh q_M q_bit M d_batch ⟨ir.2.val, by omega⟩ ⟨ir.1.val, lt_of_lt_of_le ir.1.isLt hqM⟩ true) w x =
        if hmem : ∃ ir ∈ L, ir.1.val = i_val ∧ ir.2.val = r_val then
          let ir0 := Classical.choose hmem
          if (v_mag ir0.1).testBit ir0.2.val then
            if w = x then (if v_sgn ir0.1 then (-1 : ℂ) else 1) else 0
          else
            if w = Function.update x (shKillFlag a_coh q_M q_bit M d_batch) 1 then 1 else 0
        else if w = x then 1 else 0 := by
    intro L hnd
    induction L with
    | nil =>
        intro w
        simp [evalCliffordTWord, Matrix.one_apply]
    | cons p rest ih =>
        rw [List.nodup_cons] at hnd
        intro w
        simp only [List.flatMap_cons, evalCliffordTWord_append, Matrix.mul_apply]
        have hih := ih hnd.2
        simp_rw [hih]
        by_cases hp_hit : p.1.val = i_val ∧ p.2.val = r_val
        · have hnot_rest : ¬ ∃ ir ∈ rest, ir.1.val = i_val ∧ ir.2.val = r_val := by
            rintro ⟨ir, hir, h1, h2⟩
            have heq : ir = p := Prod.ext (Fin.ext (h1.trans hp_hit.1.symm)) (Fin.ext (h2.trans hp_hit.2.symm))
            exact hnd.1 (heq ▸ hir)
          have hmem_cons : ∃ ir ∈ p :: rest, ir.1.val = i_val ∧ ir.2.val = r_val :=
            ⟨p, List.mem_cons_self, hp_hit⟩
          have hch : Classical.choose hmem_cons = p := by
            have hsp := Classical.choose_spec hmem_cons
            exact Prod.ext (Fin.ext (hsp.2.1.trans hp_hit.1.symm)) (Fin.ext (hsp.2.2.trans hp_hit.2.symm))
          simp only [hnot_rest, ↓reduceDIte, hmem_cons, hch]
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte, mul_one]
            by_cases htb : (v_mag p.1).testBit p.2.val
            · simp only [htb, ↓reduceIte]
              by_cases hsgn : v_sgn p.1
              · simp only [hsgn, ↓reduceIte]
                rw [hgad ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ false x hsa hsf w]
                simp [r_val, i_val, hp_hit.1, hp_hit.2]
              · simp [hsgn, evalCliffordTWord, Matrix.one_apply]
            · simp only [htb, Bool.false_eq_true, ↓reduceIte]
              rw [hgad ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ true x hsa hsf w]
              simp [r_val, i_val, hp_hit.1, hp_hit.2, hkf]
          · intro z _ hz; simp [hz]
          · simp
        · have hiff_mem : (∃ ir ∈ p :: rest, ir.1.val = i_val ∧ ir.2.val = r_val) ↔
              (∃ ir ∈ rest, ir.1.val = i_val ∧ ir.2.val = r_val) := by
            constructor
            · rintro ⟨ir, hir, h1, h2⟩
              rcases List.mem_cons.mp hir with rfl | hir'
              · exact False.elim (hp_hit ⟨h1, h2⟩)
              · exact ⟨ir, hir', h1, h2⟩
            · rintro ⟨ir, hir, h1, h2⟩
              exact ⟨ir, List.mem_cons_of_mem _ hir, h1, h2⟩
          have hp_id : ∀ z : QubitVec (sharedTotal a_coh q_M q_bit M d_batch),
              (∀ k, z (shRRegEmb a_coh q_M q_bit M d_batch k) = x (shRRegEmb a_coh q_M q_bit M d_batch k)) →
              (∀ k, z (shIdxRegEmb a_coh q_M q_bit M d_batch k) = x (shIdxRegEmb a_coh q_M q_bit M d_batch k)) →
              (∀ k, z (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0) →
              z (shSelFlag a_coh q_M q_bit M d_batch) = 0 →
              evalCliffordTWord (if (v_mag p.1).testBit p.2.val then
                if v_sgn p.1 then
                  shRawPatternGadget a_coh q_M q_bit M d_batch ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ false
                else []
              else
                shRawPatternGadget a_coh q_M q_bit M d_batch ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ true) w z =
              if w = z then 1 else 0 := fun z hzr hzi hzsa hzsf => by
            have hnot_m : ¬ (qubitVecToNat (fun k => z (shRRegEmb a_coh q_M q_bit M d_batch k)) = p.2.val ∧
                qubitVecToNat (fun k => z (shIdxRegEmb a_coh q_M q_bit M d_batch k)) = p.1.val) := by
              rintro ⟨h1, h2⟩
              simp_rw [hzr] at h1; simp_rw [hzi] at h2
              exact hp_hit ⟨h2.symm, h1.symm⟩
            by_cases htb : (v_mag p.1).testBit p.2.val
            · simp only [htb, ↓reduceIte]
              by_cases hsgn : v_sgn p.1
              · simp only [hsgn, ↓reduceIte]
                rw [hgad ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ false z hzsa hzsf w]
                simp [hnot_m]
              · simp [hsgn, evalCliffordTWord, Matrix.one_apply]
            · simp only [htb, Bool.false_eq_true, ↓reduceIte]
              rw [hgad ⟨p.2.val, by omega⟩ ⟨p.1.val, lt_of_lt_of_le p.1.isLt hqM⟩ true z hzsa hzsf w]
              simp [hnot_m]
          by_cases hrest : ∃ ir ∈ rest, ir.1.val = i_val ∧ ir.2.val = r_val
          · have hcons : ∃ ir ∈ p :: rest, ir.1.val = i_val ∧ ir.2.val = r_val := hiff_mem.mpr hrest
            have hch_eq : Classical.choose hcons = Classical.choose hrest := by
              have h1 := Classical.choose_spec hcons
              have h2 := Classical.choose_spec hrest
              exact Prod.ext (Fin.ext (h1.2.1.trans h2.2.1.symm)) (Fin.ext (h1.2.2.trans h2.2.2.symm))
            simp only [hrest, ↓reduceDIte, hcons, hch_eq]
            set ir0 := Classical.choose hrest
            by_cases htb0 : (v_mag ir0.1).testBit ir0.2.val
            · simp only [htb0, ↓reduceIte]
              rw [Finset.sum_eq_single x]
              · simp only [↓reduceIte, hp_id x (fun _ => rfl) (fun _ => rfl) hsa hsf]
                split_ifs <;> simp
              · intro z _ hz; simp [hz]
              · simp
            · simp only [htb0, Bool.false_eq_true, ↓reduceIte]
              let xk := Function.update x (shKillFlag a_coh q_M q_bit M d_batch) 1
              rw [Finset.sum_eq_single xk]
              · have hxk_r : ∀ k, xk (shRRegEmb a_coh q_M q_bit M d_batch k) = x (shRRegEmb a_coh q_M q_bit M d_batch k) :=
                  fun k => Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) k).symm _ _
                have hxk_i : ∀ k, xk (shIdxRegEmb a_coh q_M q_bit M d_batch k) = x (shIdxRegEmb a_coh q_M q_bit M d_batch k) :=
                  fun k => Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) k).symm _ _
                have hxk_sa : ∀ k, xk (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0 := fun k => by
                  dsimp only [xk]
                  rw [Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inl (by omega)) k).symm, hsa k]
                have hxk_sf : xk (shSelFlag a_coh q_M q_bit M d_batch) = 0 := by
                  dsimp only [xk]
                  rw [Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega), hsf]
                simp only [xk, ↓reduceIte, mul_one, hp_id xk hxk_r hxk_i hxk_sa hxk_sf]
              · intro z _ hz; unfold xk at hz; simp [hz]
              · simp
          · have hnotc : ¬ ∃ ir ∈ p :: rest, ir.1.val = i_val ∧ ir.2.val = r_val := mt hiff_mem.mp hrest
            simp only [hrest, hnotc, ↓reduceDIte]
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, mul_one, hp_id x (fun _ => rfl) (fun _ => rfl) hsa hsf]
            · intro z _ hz; simp [hz]
            · simp
  rw [hword_eq, hfold pairs hpairs_nodup y]
  by_cases hi : i_val < M
  · by_cases hr : r_val < B_bits
    · have hmem : ∃ ir ∈ pairs, ir.1.val = i_val ∧ ir.2.val = r_val := by
        refine ⟨(⟨i_val, hi⟩, ⟨r_val, hr⟩), ?_, rfl, rfl⟩
        dsimp only [pairs]
        rw [List.mem_flatMap]
        exact ⟨⟨i_val, hi⟩, List.mem_finRange _, List.mem_map.mpr ⟨⟨r_val, hr⟩, List.mem_finRange _, rfl⟩⟩
      have hch : Classical.choose hmem = (⟨i_val, hi⟩, ⟨r_val, hr⟩) := by
        have hsp := Classical.choose_spec hmem
        exact Prod.ext (Fin.ext hsp.2.1) (Fin.ext hsp.2.2)
      simp only [hi, hr, hmem, ↓reduceDIte, hch]
    · have hnot : ¬ ∃ ir ∈ pairs, ir.1.val = i_val ∧ ir.2.val = r_val := by
        rintro ⟨ir, _, _, h2⟩; exact hr (h2 ▸ ir.2.isLt)
      simp only [hi, hr, hnot, ↓reduceDIte]
  · have hnot : ¬ ∃ ir ∈ pairs, ir.1.val = i_val ∧ ir.2.val = r_val := by
      rintro ⟨ir, _, h1, _⟩; exact hi (h1 ▸ ir.1.isLt)
    simp only [hi, hnot, ↓reduceDIte]

/-- Exact action of `shRawZSelectWord` on clean `(selAnc = 0, selFlag = 0)` states. -/
private lemma evalCliffordTWord_shRawZSelect_clean (a_coh q_M q_bit M d_batch : ℕ)
    (B_bits : ℕ) (hB : B_bits < 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (x : QubitVec (sharedTotal a_coh q_M q_bit M d_batch))
    (hsa : ∀ k, x (shSelAncEmb a_coh q_M q_bit M d_batch k) = 0)
    (hsf : x (shSelFlag a_coh q_M q_bit M d_batch) = 0)
    (y : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)) :
    let r_val := qubitVecToNat (fun k => x (shRRegEmb a_coh q_M q_bit M d_batch k))
    let i_val := qubitVecToNat (fun k => x (shIdxRegEmb a_coh q_M q_bit M d_batch k))
    evalCliffordTWord (shRawZSelectWord a_coh q_M q_bit M d_batch B_bits hB hqM) y x =
      if y = x then
        if hi : i_val < M then
          if r_val = B_bits then (qubitSign (x (shProbeEmb a_coh q_M q_bit M d_batch ⟨i_val, hi⟩)) : ℂ) else 1
        else 1
      else 0 := by
  intro r_val i_val
  have hgad : ∀ (i : Fin M) (w : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)),
      evalCliffordTWord (shRawZGadget a_coh q_M q_bit M d_batch B_bits hB hqM i) w x =
        if w = x then
          if r_val = B_bits ∧ i_val = i.val then
            (qubitSign (x (shProbeEmb a_coh q_M q_bit M d_batch i)) : ℂ)
          else 1
        else 0 := by
    intro i w
    obtain ⟨π, hπ_eval, hπ_clean⟩ := evalCliffordTWord_mcxPattern (q_bit + q_M)
      (shRIdxEmb a_coh q_M q_bit M d_batch)
      (shSelAncEmb a_coh q_M q_bit M d_batch)
      (shSelFlag a_coh q_M q_bit M d_batch)
      (offsetEmb_disj _ _ (Or.inl (by omega)))
      (shSelAncEmb a_coh q_M q_bit M d_batch).injective
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
      (shRIdxPat q_bit q_M ⟨B_bits, hB⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩)
    have hR_emb : ∀ k : Fin q_bit,
        shRIdxEmb a_coh q_M q_bit M d_batch ⟨k.val, by omega⟩ = shRRegEmb a_coh q_M q_bit M d_batch k :=
      fun k => Fin.ext (by simp [offsetEmb_apply])
    have hI_emb : ∀ k : Fin q_M,
        shRIdxEmb a_coh q_M q_bit M d_batch ⟨q_bit + k.val, by omega⟩ = shIdxRegEmb a_coh q_M q_bit M d_batch k :=
      fun k => Fin.ext (by simp [offsetEmb_apply])
    have hmatch_iff : (∀ k : Fin (q_bit + q_M),
          x (shRIdxEmb a_coh q_M q_bit M d_batch k) =
            shRIdxPat q_bit q_M ⟨B_bits, hB⟩ ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ k) ↔
        (r_val = B_bits ∧ i_val = i.val) := by
      constructor
      · intro hall
        have hr_v : (fun k : Fin q_bit => x (shRRegEmb a_coh q_M q_bit M d_batch k)) =
            (qubitVecEquivFin q_bit).symm ⟨B_bits, hB⟩ := by
          funext k
          have h1 := hall ⟨k.val, by omega⟩
          rw [hR_emb k] at h1
          simpa [shRIdxPat, k.isLt] using h1
        have hi_v : (fun k : Fin q_M => x (shIdxRegEmb a_coh q_M q_bit M d_batch k)) =
            (qubitVecEquivFin q_M).symm ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ := by
          funext k
          have h1 := hall ⟨q_bit + k.val, by omega⟩
          rw [hI_emb k] at h1
          have hnot : ¬ (q_bit + k.val < q_bit) := by omega
          simpa [shRIdxPat, hnot] using h1
        exact ⟨by dsimp only [r_val]; rw [hr_v]; exact congrArg Fin.val ((qubitVecEquivFin q_bit).apply_symm_apply _),
               by dsimp only [i_val]; rw [hi_v]; exact congrArg Fin.val ((qubitVecEquivFin q_M).apply_symm_apply _)⟩
      · rintro ⟨hr_eq, hi_eq⟩ k
        have hr_v : (fun j : Fin q_bit => x (shRRegEmb a_coh q_M q_bit M d_batch j)) =
            (qubitVecEquivFin q_bit).symm ⟨B_bits, hB⟩ := by
          apply (qubitVecEquivFin q_bit).injective
          rw [(qubitVecEquivFin q_bit).apply_symm_apply]; exact Fin.ext hr_eq
        have hi_v : (fun j : Fin q_M => x (shIdxRegEmb a_coh q_M q_bit M d_batch j)) =
            (qubitVecEquivFin q_M).symm ⟨i.val, lt_of_lt_of_le i.isLt hqM⟩ := by
          apply (qubitVecEquivFin q_M).injective
          rw [(qubitVecEquivFin q_M).apply_symm_apply]; exact Fin.ext hi_eq
        dsimp only [shRIdxPat]
        split_ifs with hk
        · have heq : shRIdxEmb a_coh q_M q_bit M d_batch k = shRRegEmb a_coh q_M q_bit M d_batch ⟨k.val, hk⟩ :=
            Fin.ext (by simp [offsetEmb_apply])
          rw [heq]; exact congrFun hr_v ⟨k.val, hk⟩
        · have heq : shRIdxEmb a_coh q_M q_bit M d_batch k = shIdxRegEmb a_coh q_M q_bit M d_batch ⟨k.val - q_bit, by omega⟩ :=
            Fin.ext (by simp [offsetEmb_apply]; omega)
          rw [heq]; exact congrFun hi_v ⟨k.val - q_bit, by omega⟩
    dsimp only [shRawZGadget]
    simp only [evalCliffordTWord_append, evalCliffordTWord_adjoint, hπ_eval, evalCliffordTWord_freshCZ]
    rw [permMat_conj_apply, Matrix.diagonal_apply]
    by_cases hwx : w = x
    · subst hwx
      rw [sf_ite_pos rfl, sf_ite_pos rfl, hπ_clean w hsa, hsf]
      have hp_ne : shProbeEmb a_coh q_M q_bit M d_batch i ≠ shSelFlag a_coh q_M q_bit M d_batch := by
        intro h; have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega
      rw [Function.update_self, Function.update_of_ne hp_ne]
      by_cases hm : r_val = B_bits ∧ i_val = i.val
      · rw [sf_ite_pos (hmatch_iff.mpr hm), sf_ite_pos hm]
        rcases sf_qbit_cases (w (shProbeEmb a_coh q_M q_bit M d_batch i)) with hb | hb <;>
          simp [hb, qubitSign]
      · rw [sf_ite_neg (mt hmatch_iff.mp hm), sf_ite_neg hm]; simp
    · rw [sf_ite_neg hwx, sf_ite_neg (π.injective.ne hwx)]
  have hfold : ∀ (L : List (Fin M)), L.Nodup →
      ∀ (w : QubitVec (sharedTotal a_coh q_M q_bit M d_batch)),
        evalCliffordTWord (L.flatMap fun i => shRawZGadget a_coh q_M q_bit M d_batch B_bits hB hqM i) w x =
          if w = x then
            if hmem : ∃ i ∈ L, r_val = B_bits ∧ i_val = i.val then
              (qubitSign (x (shProbeEmb a_coh q_M q_bit M d_batch (Classical.choose hmem))) : ℂ)
            else 1
          else 0 := by
    intro L hnd; induction L with
    | nil => intro w; simp [evalCliffordTWord, Matrix.one_apply]
    | cons i0 rest ih =>
        rw [List.nodup_cons] at hnd
        intro w
        simp only [List.flatMap_cons, evalCliffordTWord_append, Matrix.mul_apply, ih hnd.2]
        rw [Finset.sum_eq_single x]
        · rw [sf_ite_pos rfl, hgad i0 w]
          by_cases hwx : w = x
          · subst hwx; simp only [↓reduceIte]
            by_cases hm0 : r_val = B_bits ∧ i_val = i0.val
            · have hnot_r : ¬ ∃ i ∈ rest, r_val = B_bits ∧ i_val = i.val := by
                rintro ⟨i, hi, _, h2⟩; exact hnd.1 ((Fin.ext (h2.symm.trans hm0.2) : i = i0) ▸ hi)
              have hmem_c : ∃ i ∈ i0 :: rest, r_val = B_bits ∧ i_val = i.val :=
                ⟨i0, List.mem_cons_self, hm0⟩
              have hch : Classical.choose hmem_c = i0 :=
                Fin.ext ((Classical.choose_spec hmem_c).2.2.symm.trans hm0.2)
              rw [sf_ite_pos hm0, dif_neg hnot_r, dif_pos hmem_c, hch, mul_one]
            · have hiff : (∃ i ∈ i0 :: rest, r_val = B_bits ∧ i_val = i.val) ↔
                  (∃ i ∈ rest, r_val = B_bits ∧ i_val = i.val) := by
                constructor
                · rintro ⟨i, hi, h1, h2⟩
                  rcases List.mem_cons.mp hi with rfl | hi'
                  · exact False.elim (hm0 ⟨h1, h2⟩)
                  · exact ⟨i, hi', h1, h2⟩
                · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, List.mem_cons_of_mem _ hi, h1, h2⟩
              by_cases hr : ∃ i ∈ rest, r_val = B_bits ∧ i_val = i.val
              · have hc := hiff.mpr hr
                have hch : Classical.choose hc = Classical.choose hr :=
                  Fin.ext ((Classical.choose_spec hc).2.2.symm.trans (Classical.choose_spec hr).2.2)
                simp only [hm0, hr, hc, ↓reduceIte, ↓reduceDIte, hch, one_mul]
              · simp only [hm0, hr, mt hiff.mp hr, ↓reduceIte, ↓reduceDIte, one_mul]
          · simp [hwx]
        · intro z _ hz; simp [hz]
        · simp
  rw [shRawZSelectWord, hfold (List.finRange M) (List.nodup_finRange M) y]
  by_cases hyx : y = x
  · subst hyx; simp only [↓reduceIte]
    by_cases hi : i_val < M
    · by_cases hr : r_val = B_bits
      · have hmem : ∃ i ∈ List.finRange M, r_val = B_bits ∧ i_val = i.val :=
          ⟨⟨i_val, hi⟩, List.mem_finRange _, hr, rfl⟩
        have hch : Classical.choose hmem = ⟨i_val, hi⟩ :=
          Fin.ext (Classical.choose_spec hmem).2.2.symm
        rw [dif_pos hmem, hch]; simp [hi, hr]
      · have hnot : ¬ ∃ i ∈ List.finRange M, r_val = B_bits ∧ i_val = i.val := by
          rintro ⟨_, _, h1, _⟩; exact hr h1
        rw [dif_neg hnot]; simp [hi, hr]
    · have hnot : ¬ ∃ i ∈ List.finRange M, r_val = B_bits ∧ i_val = i.val := by
        rintro ⟨i, _, _, h2⟩; exact hi (h2 ▸ i.isLt)
      simp only [hi, hnot, ↓reduceIte, ↓reduceDIte]
  · simp [hyx]

/-- **Complete 1-Controlled Shared-QSVT Bit-Plane LCU Block-Encoding Word (`ctrlSharedQSVTBlockEncWord`):**
    Combines ONE `ctrlCoherentIndexedEffectWord` + `shCtrlZSelectWord` + `shCtrlBitSignWord`
    sandwiched by UNCONTROLLED `shPrepWord` (`PREP† · C-SELECT_E · C-SELECT_Z · C-SELECT_BIT_SIGN · PREP`)! -/
def ctrlSharedQSVTBlockEncWord {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) : List (CliffordTGate N_tot) :=
  let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
  let w_prep := embedCliffordTWord shEmb (shPrepWord fsk p_g a_coh q_M q_bit M (K * n) b_v B_bits)
  let cohEmb : Fin (cohEffTotal N_idx q_M q_D 0) ↪ Fin N_tot :=
    (shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb
  let w_selE := ctrlCoherentIndexedEffectWord (b_acc := 0) en cohEmb
    (fun r => hdisj _) addrEmb yEmb w_idx acc true
  let w_selZ := shCtrlZSelectWord en shEmb hdisj B_bits (by omega) hqM
  let w_selBS := shCtrlBitSignWord en shEmb hdisj B_bits hB hqM v_sgn v_mag
  adjointCliffordTWord w_prep ++ w_selE ++ w_selZ ++ w_selBS ++ w_prep

/-- Exact target unitary `U_shared` on `sharedTotal a_coh q_M q_bit M (K * n)`. -/
def sharedQSVTBlockEncTarget {N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    Matrix (QubitVec (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)))
      (QubitVec (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n))) ℂ :=
  let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
  let U_prep := shPrepTarget fsk p_g a_coh q_M q_bit M (K * n) b_v B_bits
  let U_selE := liftSubsetMat (shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire)
    (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true))
  let U_selZ := evalCliffordTWord (shRawZSelectWord a_coh q_M q_bit M (K * n) B_bits (by omega) hqM)
  let U_selBS := evalCliffordTWord (shRawBitSignWord a_coh q_M q_bit M (K * n) B_bits hB hqM v_sgn v_mag)
  U_prepᴴ * U_selE * U_selZ * U_selBS * U_prep

/-- Canonical batch-register flattening `Fin K → QubitVec n ≃ QubitVec (K * n)`. -/
def batchFlatEquiv (K n : ℕ) : (Fin K → QubitVec n) ≃ QubitVec (K * n) :=
  ((Equiv.prodPUnit (Fin K → QubitVec n)).symm.trans
    (Equiv.prodCongr (Equiv.refl _)
      ({ toFun := fun _ => Fin.elim0
         invFun := fun _ => Unit.unit
         left_inv := fun _ => rfl
         right_inv := fun v => funext fun i => Fin.elim0 i } : Unit ≃ QubitVec 0))).trans
    ((batchAncEquiv K n 0).trans (Equiv.piCongrLeft' (fun _ => Qubit) (finCongr (Nat.add_zero (K * n)))))

/-- Shot data-register equivalence `QubitVec M × (Fin K → QubitVec n) ≃ QubitVec (M + K * n)`. -/
def shotDataEquiv (M K n : ℕ) :
    QubitVec M × (Fin K → QubitVec n) ≃ QubitVec (M + K * n) :=
  (Equiv.prodCongr (Equiv.refl (QubitVec M)) (batchFlatEquiv K n)).trans (splitAddEquiv M (K * n))

/-- Wire-compatibility predicate asserting `e_coh_wire` matches `cohEffSplitEquiv e_s` on all wires. -/
def CohWireAligned {N_idx w_anc q_M q_D K n : ℕ}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0)) : Prop :=
  ∃ e_anc : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) 0) ≃
      QubitVec (w_anc + q_D + effExtraWidth (q_M + q_D) 0),
    e_anc 0 = 0 ∧
    ∀ (a : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) 0))
      (idx : Fin (2 ^ q_M)) (xs : Fin K → QubitVec n) (u : Fin (cohEffTotal N_idx q_M q_D 0)),
      cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s (a, (idx, xs)) u =
        match e_coh_wire.symm u with
        | .inl r => e_anc a r
        | .inr (.inl j) => (qubitVecEquivFin q_M).symm idx j
        | .inr (.inr d) => batchFlatEquiv K n xs d

/-- Exact gate-length bound for `ctrlSharedQSVTBlockEncWord`. -/
lemma ctrlSharedQSVTBlockEncWord_length_le {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) :
    (ctrlSharedQSVTBlockEncWord fsk p_g b_v B_bits hB hqM en shEmb hdisj e_s e_coh_wire
      addrEmb yEmb w_idx acc v_sgn v_mag).length ≤
      (2 * w_idx.length + 2 * q_M + 2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 96)) +
      2 * (q_M + 2 ^ q_bit * (fsk.gateCount 2 p_g + 108 * q_bit + 12)) +
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by
  dsimp only [ctrlSharedQSVTBlockEncWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have hp := shPrepWord_length_le fsk p_g hp_g (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n) b_v B_bits
  have he := ctrlCoherentIndexedEffectWord_length_le (b_acc := 0) en
    ((shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb) (fun r => hdisj _) addrEmb yEmb w_idx acc true
  have hz := shCtrlZSelectWord_length_le en shEmb hdisj B_bits (by omega) hqM
  have hbs := shCtrlBitSignWord_length_le en shEmb hdisj B_bits hB hqM v_sgn v_mag
  have hcomb : M * (108 * (q_bit + q_M) + 29) + M * B_bits * (108 * (q_bit + q_M) + 27) ≤
      M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by
    have h1 : M * B_bits * (108 * (q_bit + q_M) + 27) ≤ M * B_bits * (108 * (q_bit + q_M) + 29) :=
      Nat.mul_le_mul_left _ (by omega)
    calc _ ≤ M * (108 * (q_bit + q_M) + 29) + M * B_bits * (108 * (q_bit + q_M) + 29) :=
          Nat.add_le_add_left h1 _
      _ = M * (B_bits + 1) * (108 * (q_bit + q_M) + 29) := by ring
  simp only [Nat.mul_zero, Nat.add_zero] at he
  omega

private lemma sf_lift_trans : ∀ {d1 d2 d3 : ℕ} (f : Fin d1 ↪ Fin d2) (h : Fin d2 ↪ Fin d3)
    (A : Matrix (QubitVec d1) (QubitVec d1) ℂ),
    liftSubsetMat (f.trans h) A = liftSubsetMat h (liftSubsetMat f A) := by
  intro d1 d2 d3 f h A; ext y x; simp only [liftSubsetMat]
  have hiff : (∀ j, j ∉ Set.range (f.trans h) → y j = x j) ↔
      ((∀ j, j ∉ Set.range h → y j = x j) ∧ ∀ i, i ∉ Set.range f → y (h i) = x (h i)) := by
    constructor
    · intro hh; refine ⟨fun j hj => hh j (fun ⟨r, hr⟩ => hj ⟨f r, hr⟩),
        fun i hi => hh (h i) (fun ⟨r, hr⟩ => hi ⟨r, h.injective hr⟩)⟩
    · rintro ⟨ho, hi⟩ j hj
      by_cases hje : j ∈ Set.range h
      · obtain ⟨i, rfl⟩ := hje; exact hi i (fun ⟨r, hr⟩ => hj ⟨r, congrArg h hr⟩)
      · exact ho j hje
  by_cases hc : ∀ j, j ∉ Set.range (f.trans h) → y j = x j
  · have hp := hiff.mp hc; rw [sf_ite_pos hc, sf_ite_pos hp.1, sf_ite_pos hp.2]; rfl
  · rw [sf_ite_neg hc]
    by_cases ho : ∀ j, j ∉ Set.range h → y j = x j
    · rw [sf_ite_pos ho, sf_ite_neg (fun hi => hc (hiff.mpr ⟨ho, hi⟩))]
    · rw [sf_ite_neg ho]

set_option maxHeartbeats 12000000 in
/-- **Master Block-Encoding Theorem for `ctrlSharedQSVTBlockEncWord`:**
    1. `sharedQSVTBlockEncTarget` is unitary,
    2. `evalCliffordTWord (ctrlSharedQSVTBlockEncWord ...)` approximates
       `ctrlEmbeddedMat en shEmb (sharedQSVTBlockEncTarget ...)` to operator norm `≤ 2 * 2^{q_bit} * 2^{-p_g}`
       (with ZERO error on `en = 0` and ZERO error from `SELECT_E / SELECT_Z / SELECT_BIT_SIGN`!),
    3. Exact zero block:
       `zeroBlock (reindexMat (splitAddEquiv ...) sharedQSVTBlockEncTarget)`
       equals `reindexMat (shotDataEquiv M K n) ((sharedStaticScale q_M b_v B_bits u)⁻¹ • sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).mat`! -/
theorem evalCliffordTWord_ctrlSharedQSVTBlockEnc {N_tot N_idx w_anc q_M q_D K n q_bit M : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g) (b_v B_bits : ℕ)
    (hB : B_bits + 1 ≤ 2 ^ q_bit) (hqM : M ≤ 2 ^ q_M)
    (en : Fin N_tot)
    (shEmb : Fin (sharedTotal (w_anc + q_D + effExtraWidth (q_M + q_D) 0) q_M q_bit M (K * n)) ↪ Fin N_tot)
    (hdisj : ∀ r, en ≠ shEmb r)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K → QubitVec n) ≃ QubitVec N_idx)
    (e_coh_wire : Fin (w_anc + q_D + effExtraWidth (q_M + q_D) 0) ⊕ (Fin q_M ⊕ Fin (K * n)) ≃
      Fin (cohEffTotal N_idx q_M q_D 0))
    (hAlign : CohWireAligned e_s e_coh_wire)
    (addrEmb : Fin q_M ↪ Fin N_idx) (yEmb : Fin q_D ↪ Fin N_idx)
    (w_idx : List (CliffordTGate N_idx))
    (acc : Fin (2 ^ q_M) → Fin (2 ^ q_D) → ℕ)
    (E : Fin M → HermitianMat (Fin K → QubitVec n) ℂ)
    (hBE_coh : IsBlockEncoding
      (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true)))
      (paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0) 1 0)
    (u : ℝ) (hu : 0 < u)
    (v_sgn : Fin M → Bool) (v_mag : Fin M → ℕ) (hvmag : ∀ i, v_mag i < 2 ^ B_bits) :
    let a_coh := w_anc + q_D + effExtraWidth (q_M + q_D) 0
    let a_H := sharedAncWidth a_coh q_M q_bit
    let U_A := sharedQSVTBlockEncTarget fsk p_g b_v B_bits hB hqM e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag
    let H_norm : HermitianMat (QubitVec (M + K * n)) ℂ :=
      ⟨reindexMat (shotDataEquiv M K n).symm
        (((sharedStaticScale q_M b_v B_bits u)⁻¹ •
          sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).mat), by
        show (reindexMat (shotDataEquiv M K n).symm _ )ᴴ = _
        rw [← reindexMat_conjTranspose]
        exact congrArg (reindexMat (shotDataEquiv M K n).symm)
          (((sharedStaticScale q_M b_v B_bits u)⁻¹ • sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).H)⟩
    U_A ∈ Matrix.unitaryGroup (QubitVec (a_H + (M + K * n))) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (ctrlSharedQSVTBlockEncWord fsk p_g b_v B_bits hB hqM en shEmb hdisj
            e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag) -
        ctrlEmbeddedMat en shEmb U_A‖ ≤ 2 * (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec a_H × QubitVec (M + K * n) =>
      U_A (splitAddEquiv a_H (M + K * n) p) (splitAddEquiv a_H (M + K * n) q)) = H_norm.mat := by
  intro a_coh a_H U_A H_norm
  have hem : ∀ u, shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire u =
      match e_coh_wire.symm u with
      | .inl a => shCohAncEmb a_coh q_M q_bit M (K * n) a
      | .inr (.inl idx) => shIdxRegEmb a_coh q_M q_bit M (K * n) idx
      | .inr (.inr d) => shBatchEmb a_coh q_M q_bit M (K * n) d := by
    intro u
    rfl

  have hprep := evalCliffordTWord_shPrep fsk p_g hp_g a_coh q_M q_bit M (K * n) b_v B_bits hB
  set U_prep := shPrepTarget fsk p_g a_coh q_M q_bit M (K * n) b_v B_bits
  set U_selE := liftSubsetMat (shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire)
    (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true))
  set U_selZ := evalCliffordTWord (shRawZSelectWord a_coh q_M q_bit M (K * n) B_bits (by omega) hqM)
  set U_selBS := evalCliffordTWord (shRawBitSignWord a_coh q_M q_bit M (K * n) B_bits hB hqM v_sgn v_mag)
  have hUp_u : U_prep ∈ Matrix.unitaryGroup _ ℂ := hprep.1
  have hUpH_u : U_prepᴴ ∈ Matrix.unitaryGroup _ ℂ := sf_mem_unitaryGroup_conjTranspose hUp_u
  have hUe_u : U_selE ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hUz_u : U_selZ ∈ Matrix.unitaryGroup _ ℂ := evalCliffordTWord_mem_unitary _
  have hUbs_u : U_selBS ∈ Matrix.unitaryGroup _ ℂ := evalCliffordTWord_mem_unitary _
  have hUA_u : U_A ∈ Matrix.unitaryGroup _ ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hUpH_u hUe_u) hUz_u) hUbs_u) hUp_u
  refine ⟨hUA_u, ?_, ?_⟩
  · -- Operator-norm approximation error `≤ 2 * 2^{q_bit} * 2^{-p_g}` (phase cancels on `PREP† · ... · PREP`!)
    obtain ⟨φ_p, hφ_p⟩ := hprep.2.1
    set W_p := evalCliffordTWord (shPrepWord fsk p_g a_coh q_M q_bit M (K * n) b_v B_bits)
    set U_sel := U_selE * U_selZ * U_selBS
    have hUsel_u : U_sel ∈ Matrix.unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hUe_u hUz_u) hUbs_u
    have hselE_eq :
        evalCliffordTWord (ctrlCoherentIndexedEffectWord (b_acc := 0) en
          ((shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb) (fun r => hdisj _)
          addrEmb yEmb w_idx acc true) =
        ctrlEmbeddedMat en shEmb U_selE := by
      rw [evalCliffordTWord_ctrlCoherentIndexedEffect en ((shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire).trans shEmb) (fun r => hdisj _) addrEmb yEmb w_idx acc true]
      ext a b
      simp only [ctrlEmbeddedMat, U_selE]
      split_ifs with h1
      · rw [sf_lift_trans]

      · rfl
      · rfl
    have hword_eval : evalCliffordTWord (ctrlSharedQSVTBlockEncWord fsk p_g b_v B_bits hB hqM en shEmb hdisj
        e_s e_coh_wire addrEmb yEmb w_idx acc v_sgn v_mag) =
        (liftSubsetMat shEmb W_p)ᴴ * ctrlEmbeddedMat en shEmb U_sel * liftSubsetMat shEmb W_p := by
      dsimp only [ctrlSharedQSVTBlockEncWord]
      rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_append,
        evalCliffordTWord_append, evalCliffordTWord_adjoint, evalCliffordTWord_embed,
        hselE_eq, evalCliffordTWord_shCtrlZSelect, evalCliffordTWord_shCtrlBitSign]
      calc (liftSubsetMat shEmb W_p)ᴴ * ctrlEmbeddedMat en shEmb U_selE *
              ctrlEmbeddedMat en shEmb U_selZ * ctrlEmbeddedMat en shEmb U_selBS *
              liftSubsetMat shEmb W_p
          = (liftSubsetMat shEmb W_p)ᴴ *
              ((ctrlEmbeddedMat en shEmb U_selE * ctrlEmbeddedMat en shEmb U_selZ) *
                ctrlEmbeddedMat en shEmb U_selBS) * liftSubsetMat shEmb W_p := by
              simp only [Matrix.mul_assoc]
        _ = (liftSubsetMat shEmb W_p)ᴴ * ctrlEmbeddedMat en shEmb U_sel * liftSubsetMat shEmb W_p := by
              rw [← ctrlEmbeddedMat_mul en shEmb hdisj, ← ctrlEmbeddedMat_mul en shEmb hdisj]
    have htarg_eq : ctrlEmbeddedMat en shEmb U_A =
        (liftSubsetMat shEmb U_prep)ᴴ * ctrlEmbeddedMat en shEmb U_sel * liftSubsetMat shEmb U_prep := by
      rw [ctrlEmbeddedMat_conj_liftSubset en shEmb hdisj hUp_u U_sel]
      have hUA_eq : U_A = U_prepᴴ * U_sel * U_prep := by
        dsimp only [U_A, sharedQSVTBlockEncTarget, U_sel]
        simp only [Matrix.mul_assoc]
        rfl
      rw [hUA_eq]
    refine ⟨0, ?_⟩
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hword_eval, htarg_eq]
    set A1 := Complex.exp (Complex.I * (φ_p : ℂ)) • liftSubsetMat shEmb W_p
    set B1 := liftSubsetMat shEmb U_prep
    set M0 := ctrlEmbeddedMat en shEmb U_sel
    have hphase_cancel : (liftSubsetMat shEmb W_p)ᴴ * M0 * liftSubsetMat shEmb W_p = A1ᴴ * M0 * A1 := by
      dsimp only [A1]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
      rw [mul_comm _ (star _), h1, one_smul]
    rw [hphase_cancel]
    have hdiff : A1ᴴ * M0 * A1 - B1ᴴ * M0 * B1 = (A1 - B1)ᴴ * M0 * A1 + B1ᴴ * M0 * (A1 - B1) := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hdiff]
    have hAB_err : ‖A1 - B1‖ ≤ (2 : ℝ) ^ q_bit * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      dsimp only [A1, B1]
      rw [liftSubsetMat_smul, liftSubsetMat_sub]
      exact (liftSubsetMat_l2_opNorm_le shEmb _).trans hφ_p
    have hA1_u : A1 ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [A1]
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_I_mul_ofReal, one_pow, Complex.ofReal_one]
      rw [h1, one_smul]
      exact (Matrix.mem_unitaryGroup_iff').mp (liftSubsetMat_mem_unitary shEmb (evalCliffordTWord_mem_unitary _))
    have hB1_u : B1 ∈ Matrix.unitaryGroup _ ℂ := liftSubsetMat_mem_unitary shEmb hUp_u
    have hM0_u : M0 ∈ Matrix.unitaryGroup _ ℂ := ctrlEmbeddedMat_mem_unitary en shEmb hdisj hUsel_u
    have hnorm1 : ‖(A1 - B1)ᴴ * M0 * A1‖ ≤ ‖A1 - B1‖ := by
      calc ‖(A1 - B1)ᴴ * M0 * A1‖
          ≤ ‖(A1 - B1)ᴴ * M0‖ * ‖A1‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(A1 - B1)ᴴ‖ * ‖M0‖) * ‖A1‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (‖A1 - B1‖ * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (unitary_l2_opNorm_le_one hM0_u) (norm_nonneg _))
              (unitary_l2_opNorm_le_one hA1_u) (norm_nonneg _) (by positivity)
        _ = ‖A1 - B1‖ := by ring
    have hnorm2 : ‖B1ᴴ * M0 * (A1 - B1)‖ ≤ ‖A1 - B1‖ := by
      calc ‖B1ᴴ * M0 * (A1 - B1)‖
          ≤ ‖B1ᴴ * M0‖ * ‖A1 - B1‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖B1ᴴ‖ * ‖M0‖) * ‖A1 - B1‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ‖A1 - B1‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul (unitary_l2_opNorm_le_one (sf_mem_unitaryGroup_conjTranspose hB1_u))
                (unitary_l2_opNorm_le_one hM0_u) (norm_nonneg _) zero_le_one) (norm_nonneg _)
        _ = ‖A1 - B1‖ := by ring
    exact (norm_add_le _ _).trans (by linarith only [hnorm1, hnorm2, hAB_err])
  · -- Exact zero-block calculation: `⟨0| U_A |0⟩ = (α_static)⁻¹ • sharedQSVTHam u v_real E`!
    obtain ⟨e_anc, he_anc0, hAlign_eq⟩ := hAlign
    have hcoh_zb : zeroBlock (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
        (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0 := by
      have h0 := hBE_coh.2
      rw [Complex.ofReal_one, one_smul, norm_le_zero_iff, sub_eq_zero] at h0
      exact h0.symm
    -- Basis state with `rReg = r`, `idxReg = i`, all other ancillas `0`, and data `dv`:
    let stOf : QubitVec q_bit → QubitVec q_M → QubitVec (M + K * n) → QubitVec (a_H + (M + K * n)) :=
      fun rv iv dv u =>
        if h1 : u.val < q_bit then rv ⟨u.val, h1⟩
        else if h2 : u.val < q_bit + q_M then iv ⟨u.val - q_bit, by omega⟩
        else if h3 : u.val < a_H then 0
        else dv ⟨u.val - a_H, by omega⟩
    have hstOf_r : ∀ rv iv dv k, stOf rv iv dv (shRRegEmb a_coh q_M q_bit M (K * n) k) = rv k := fun rv iv dv k => by
      simp [stOf, offsetEmb_apply, k.isLt]
    have hstOf_i : ∀ rv iv dv k, stOf rv iv dv (shIdxRegEmb a_coh q_M q_bit M (K * n) k) = iv k := fun rv iv dv k => by
      have h1 : ¬ (q_bit + k.val < q_bit) := by omega
      have h2 : q_bit + k.val < q_bit + q_M := by omega
      simp only [stOf, offsetEmb_apply, h1, h2, ↓reduceDIte]
      exact congrArg iv (Fin.ext (by dsimp only; omega))
    have hstOf_anc0 : ∀ rv iv dv u, q_bit + q_M ≤ u.val → u.val < a_H → stOf rv iv dv u = 0 := fun rv iv dv u h1 h2 => by
      have h1' : ¬ u.val < q_bit := by omega
      have h2' : ¬ u.val < q_bit + q_M := by omega
      simp [stOf, h1', h2', h2]
    have hstOf_data : ∀ rv iv dv s,
        stOf rv iv dv ⟨a_H + s.val, by omega⟩ = dv s := fun rv iv dv s => by
      have h1 : ¬ (a_H + s.val < q_bit) := by dsimp only [a_H, sharedAncWidth]; omega
      have h2 : ¬ (a_H + s.val < q_bit + q_M) := by dsimp only [a_H, sharedAncWidth]; omega
      have h3 : ¬ (a_H + s.val < a_H) := by omega
      simp only [stOf, h1, h2, h3, ↓reduceDIte]
      exact congrArg dv (Fin.ext (by dsimp only; omega))
    have hstOf_probe : ∀ rv iv dv (i : Fin M),
        stOf rv iv dv (shProbeEmb a_coh q_M q_bit M (K * n) i) = dv ⟨i.val, by omega⟩ := fun rv iv dv i => by
      have h := hstOf_data rv iv dv ⟨i.val, by omega⟩
      exact h
    have hstOf_batch : ∀ rv iv dv (d : Fin (K * n)),
        stOf rv iv dv (shBatchEmb a_coh q_M q_bit M (K * n) d) = dv ⟨M + d.val, by omega⟩ := fun rv iv dv d => by
      have h := hstOf_data rv iv dv ⟨M + d.val, by omega⟩
      refine Eq.trans (congrArg (stOf rv iv dv) (Fin.ext ?_)) h
      simp [offsetEmb_apply, a_H, Nat.add_assoc]
    have hprep_col : ∀ (dv : QubitVec (M + K * n)) (z : QubitVec (a_H + (M + K * n))),
        U_prep z (splitAddEquiv a_H (M + K * n) (0, dv)) =
          if z = stOf (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k))
              (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k)) dv then
            (((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
              ((bitPrepAmp b_v B_bits q_bit (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k)) : ℝ) : ℂ)
          else 0 := fun dv z => by
      rw [hprep.2.2 dv z]
      have hiff : (∀ u, u ∉ Set.range (shRRegEmb a_coh q_M q_bit M (K * n)) →
            u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M (K * n)) →
            z u = splitAddEquiv a_H (M + K * n) (0, dv) u) ↔
          z = stOf (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k))
            (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k)) dv := by
        constructor
        · intro h; funext u
          by_cases h1 : u.val < q_bit
          · simp [stOf, h1, offsetEmb_apply]
            exact congrArg z (Fin.ext (by simp [offsetEmb_apply]))
          · by_cases h2 : u.val < q_bit + q_M
            · have h2' : q_bit + (u.val - q_bit) = u.val := by omega
              simp [stOf, h1, h2, offsetEmb_apply, h2']
              exact congrArg z (Fin.ext (by simp [offsetEmb_apply]; omega))
            · have huR : u ∉ Set.range (shRRegEmb a_coh q_M q_bit M (K * n)) := by
                rintro ⟨k, hk⟩; have hv := congrArg Fin.val hk; simp [offsetEmb_apply] at hv; omega
              have huI : u ∉ Set.range (shIdxRegEmb a_coh q_M q_bit M (K * n)) := by
                rintro ⟨k, hk⟩; have hv := congrArg Fin.val hk; simp [offsetEmb_apply] at hv; omega
              rw [h u huR huI]
              by_cases h3 : u.val < a_H
              · simp [splitAddEquiv, stOf, h1, h2, h3]
              · simp [splitAddEquiv, stOf, h1, h2, h3]
        · rintro heq u huR huI
          have h1 : ¬ u.val < q_bit := fun h => huR ⟨⟨u.val, h⟩, Fin.ext (by simp [offsetEmb_apply])⟩
          have h2 : ¬ u.val < q_bit + q_M := fun h =>
            huI ⟨⟨u.val - q_bit, by omega⟩, Fin.ext (by simp [offsetEmb_apply]; omega)⟩
          rw [heq]
          by_cases h3 : u.val < a_H
          · simp [splitAddEquiv, stOf, h1, h2, h3]
          · simp [splitAddEquiv, stOf, h1, h2, h3]
      by_cases h : z = stOf (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k))
          (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k)) dv
      · rw [sf_ite_pos (hiff.mpr h), sf_ite_pos h]
      · rw [sf_ite_neg (mt hiff.mp h), sf_ite_neg h]
    -- Exact matrix element of `U_selE` between `stOf rv₁ iv₁ dv₁` and `stOf rv₂ iv₂ dv₂` (all `cohAnc = 0`!):
    have hselE_stOf : ∀ rv₁ rv₂ iv₁ iv₂ dv₁ dv₂,
        U_selE (stOf rv₁ iv₁ dv₁) (stOf rv₂ iv₂ dv₂) =
          if rv₁ = rv₂ ∧ iv₁ = iv₂ ∧
              (fun j : Fin M => dv₁ ⟨j.val, by omega⟩) = (fun j : Fin M => dv₂ ⟨j.val, by omega⟩) then
            if hi : (qubitVecEquivFin q_M iv₁).val < M then
              (E ⟨(qubitVecEquivFin q_M iv₁).val, hi⟩).mat
                ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
            else 0
          else 0 := by
      intro rv₁ rv₂ iv₁ iv₂ dv₁ dv₂
      set embC := shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire
      dsimp only [U_selE, liftSubsetMat]
      have hout_iff : (∀ j : Fin (a_H + (M + K * n)), j ∉ Set.range embC →
            stOf rv₁ iv₁ dv₁ j = stOf rv₂ iv₂ dv₂ j) ↔
          (rv₁ = rv₂ ∧ (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)) := by
        constructor
        · intro ho
          refine ⟨funext fun k => ?_, funext fun k => ?_⟩
          · have hnot : shRRegEmb a_coh q_M q_bit M (K * n) k ∉ Set.range embC := by
              rintro ⟨u, hu⟩; simp only [embC, hem] at hu
              cases hsu : e_coh_wire.symm u with
              | inl a => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; omega
              | inr b => cases b with
                | inl idx => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; omega
                | inr d => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega
            simpa [hstOf_r] using ho _ hnot
          · have hnot : shProbeEmb a_coh q_M q_bit M (K * n) k ∉ Set.range embC := by
              rintro ⟨u, hu⟩; simp only [embC, hem] at hu
              cases hsu : e_coh_wire.symm u with
              | inl a =>
                  simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv
                  have ha := a.isLt; unfold sharedAncWidth at hv; omega
              | inr b => cases b with
                | inl idx =>
                    simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv
                    have hi := idx.isLt; unfold sharedAncWidth at hv; omega
                | inr d =>
                    simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv
                    have hk := k.isLt; omega
            simpa [hstOf_probe] using ho _ hnot
        · rintro ⟨hr, hp⟩ j hj
          by_cases h1 : j.val < q_bit
          · simp [stOf, h1, hr]
          · by_cases h2 : j.val < q_bit + q_M
            · exfalso; apply hj
              refine ⟨e_coh_wire (.inr (.inl ⟨j.val - q_bit, by omega⟩)), ?_⟩
              simp only [embC, hem]
              rw [e_coh_wire.symm_apply_apply]; apply Fin.ext; simp [offsetEmb_apply]; omega
            · by_cases h3 : j.val < a_H
              · simp [stOf, h1, h2, h3]
              · by_cases h4 : j.val < a_H + M
                · have h4' : j.val - a_H < M := by omega
                  have hpk := congrFun hp ⟨j.val - a_H, h4'⟩
                  simp only [stOf, h1, h2, h3, ↓reduceDIte]
                  exact hpk
                · exfalso; apply hj
                  refine ⟨e_coh_wire (.inr (.inr ⟨j.val - (a_H + M), by omega⟩)), ?_⟩
                  simp only [embC, hem]
                  rw [e_coh_wire.symm_apply_apply]; apply Fin.ext; simp [offsetEmb_apply]; omega
      have hvec_align : ∀ rv iv dv,
          (fun u => stOf rv iv dv (embC u)) =
            cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s
              (0, (qubitVecEquivFin q_M iv, ((shotDataEquiv M K n).symm dv).2)) := fun rv iv dv => by
        funext u
        rw [hAlign_eq 0 (qubitVecEquivFin q_M iv) ((shotDataEquiv M K n).symm dv).2 u, he_anc0]
        simp only [embC, hem]
        cases hsu : e_coh_wire.symm u with
        | inl a =>
            exact hstOf_anc0 rv iv dv _ (by simp [offsetEmb_apply]; omega)
              (by simp [offsetEmb_apply]; unfold a_H sharedAncWidth; have := a.isLt; omega)
        | inr b => cases b with
          | inl idx =>
              rw [hstOf_i, (qubitVecEquivFin q_M).symm_apply_apply]
          | inr d =>
              rw [hstOf_batch]
              have hsd : dv = shotDataEquiv M K n ((shotDataEquiv M K n).symm dv) :=
                ((shotDataEquiv M K n).apply_symm_apply dv).symm
              conv_lhs => rw [hsd]
              simp [shotDataEquiv, splitAddEquiv]
      by_cases hcond : rv₁ = rv₂ ∧ (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)
      · rw [sf_ite_pos (hout_iff.mpr hcond), hvec_align rv₁ iv₁ dv₁, hvec_align rv₂ iv₂ dv₂]
        have hzb := congrFun (congrFun hcoh_zb
          (qubitVecEquivFin q_M iv₁, ((shotDataEquiv M K n).symm dv₁).2))
          (qubitVecEquivFin q_M iv₂, ((shotDataEquiv M K n).symm dv₂).2)
        change reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
          (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true))
          (0, (qubitVecEquivFin q_M iv₁, ((shotDataEquiv M K n).symm dv₁).2))
          (0, (qubitVecEquivFin q_M iv₂, ((shotDataEquiv M K n).symm dv₂).2)) = _
        rw [show reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := 0) e_s)
            (evalCliffordTWord (coherentIndexedEffectWord (b_acc := 0) addrEmb yEmb w_idx acc true))
            (0, (qubitVecEquivFin q_M iv₁, ((shotDataEquiv M K n).symm dv₁).2))
            (0, (qubitVecEquivFin q_M iv₂, ((shotDataEquiv M K n).symm dv₂).2)) =
            paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0
              (qubitVecEquivFin q_M iv₁, ((shotDataEquiv M K n).symm dv₁).2)
              (qubitVecEquivFin q_M iv₂, ((shotDataEquiv M K n).symm dv₂).2) from hzb]
        unfold paddedIndexedBlockDiag
        by_cases hi_eq : iv₁ = iv₂
        · subst hi_eq
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Matrix.of_apply]
          split_ifs <;> simp
        · have hne : qubitVecEquivFin q_M iv₁ ≠ qubitVecEquivFin q_M iv₂ :=
            (qubitVecEquivFin q_M).injective.ne hi_eq
          simp [hi_eq, hne]
      · rw [sf_ite_neg (mt hout_iff.mp hcond)]
        have hnot : ¬ (rv₁ = rv₂ ∧ iv₁ = iv₂ ∧
            (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)) :=
          fun h => hcond ⟨h.1, h.2.2⟩
        rw [sf_ite_neg hnot]
    -- Also show `U_selE` maps `killFlag = 1` outside the `killFlag = 0` subspace (since `killFlag ∉ Set.range embC`)!
    have hselE_kill : ∀ rv₁ iv₁ dv₁ rv₂ iv₂ dv₂,
        U_selE (stOf rv₁ iv₁ dv₁) (Function.update (stOf rv₂ iv₂ dv₂) (shKillFlag a_coh q_M q_bit M (K * n)) 1) = 0 := by
      intro rv₁ iv₁ dv₁ rv₂ iv₂ dv₂
      dsimp only [U_selE, liftSubsetMat]
      refine sf_ite_neg (fun h => ?_) _ _
      have hnot : shKillFlag a_coh q_M q_bit M (K * n) ∉ Set.range (shCohWireEmb (q_bit := q_bit) (M := M) e_s e_coh_wire) := by
        rintro ⟨u, hu⟩; rw [hem] at hu
        cases hsu : e_coh_wire.symm u with
        | inl a => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; omega
        | inr b => cases b with
          | inl idx => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; omega
          | inr d => simp only [hsu] at hu; have hv := congrArg Fin.val hu; simp [offsetEmb_apply] at hv; unfold sharedAncWidth at hv; omega
      have hkf := h _ hnot
      have h0 : stOf rv₁ iv₁ dv₁ (shKillFlag a_coh q_M q_bit M (K * n)) = 0 :=
        hstOf_anc0 rv₁ iv₁ dv₁ _ (by dsimp only; omega) (by dsimp only [a_H, sharedAncWidth]; omega)
      rw [h0, Function.update_self] at hkf
      exact absurd hkf (by decide)
    -- Now compute `zeroBlock U_A dv₁ dv₂` directly!
    ext dv₁ dv₂
    change (U_prepᴴ * U_selE * U_selZ * U_selBS * U_prep)
      (splitAddEquiv a_H (M + K * n) (0, dv₁)) (splitAddEquiv a_H (M + K * n) (0, dv₂)) = H_norm.mat dv₁ dv₂
    have hquad : (U_prepᴴ * U_selE * U_selZ * U_selBS * U_prep)
        (splitAddEquiv a_H (M + K * n) (0, dv₁)) (splitAddEquiv a_H (M + K * n) (0, dv₂)) =
        ∑ rv₁ : QubitVec q_bit, ∑ iv₁ : QubitVec q_M, ∑ rv₂ : QubitVec q_bit, ∑ iv₂ : QubitVec q_M,
          star ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₁ : ℝ) : ℂ)) *
          ((U_selE * U_selZ * U_selBS) (stOf rv₁ iv₁ dv₁) (stOf rv₂ iv₂ dv₂)) *
          ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₂ : ℝ) : ℂ)) := by
      rw [Matrix.mul_assoc U_prepᴴ, Matrix.mul_assoc U_prepᴴ, Matrix.mul_assoc U_prepᴴ,

        Matrix.mul_apply]
      simp_rw [Matrix.conjTranspose_apply, hprep_col dv₁]
      let f1 : QubitVec q_bit × QubitVec q_M ↪ QubitVec (a_H + (M + K * n)) :=
        ⟨fun p => stOf p.1 p.2 dv₁, fun p q hpq => Prod.ext
          (funext fun k => by have := congrFun hpq (shRRegEmb a_coh q_M q_bit M (K * n) k); simpa [hstOf_r] using this)
          (funext fun k => by have := congrFun hpq (shIdxRegEmb a_coh q_M q_bit M (K * n) k); simpa [hstOf_i] using this)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f1)) (fun z _ hz => by
        have hne : z ≠ stOf (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k))
            (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k)) dv₁ := fun h =>
          hz (Finset.mem_map.mpr ⟨((fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k)), (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k))), Finset.mem_univ _, h.symm⟩)
        simp [hne])]
      rw [Finset.sum_map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rv₁ _ => Finset.sum_congr rfl fun iv₁ _ => ?_
      simp only [show ∀ p, f1 p = stOf p.1 p.2 dv₁ from fun p => rfl, hstOf_r, hstOf_i, ↓reduceIte]
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp_rw [hprep_col dv₂]
      let f2 : QubitVec q_bit × QubitVec q_M ↪ QubitVec (a_H + (M + K * n)) :=
        ⟨fun p => stOf p.1 p.2 dv₂, fun p q hpq => Prod.ext
          (funext fun k => by have := congrFun hpq (shRRegEmb a_coh q_M q_bit M (K * n) k); simpa [hstOf_r] using this)
          (funext fun k => by have := congrFun hpq (shIdxRegEmb a_coh q_M q_bit M (K * n) k); simpa [hstOf_i] using this)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f2)) (fun z _ hz => by
        have hne : z ≠ stOf (fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k))
            (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k)) dv₂ := fun h =>
          hz (Finset.mem_map.mpr ⟨((fun k => z (shRRegEmb a_coh q_M q_bit M (K * n) k)), (fun k => z (shIdxRegEmb a_coh q_M q_bit M (K * n) k))), Finset.mem_univ _, h.symm⟩)
        simp [hne])]
      rw [Finset.sum_map, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun rv₂ _ => Finset.sum_congr rfl fun iv₂ _ => ?_
      simp only [show ∀ p, f2 p = stOf p.1 p.2 dv₂ from fun p => rfl, hstOf_r, hstOf_i, ↓reduceIte, Matrix.mul_assoc]
      ring
    rw [hquad]
    -- Evaluate `(U_selE * U_selZ * U_selBS) (stOf rv₁ iv₁ dv₁) (stOf rv₂ iv₂ dv₂)`!
    have hmid_val : ∀ rv₁ iv₁ rv₂ iv₂,
        (U_selE * U_selZ * U_selBS) (stOf rv₁ iv₁ dv₁) (stOf rv₂ iv₂ dv₂) =
          if rv₁ = rv₂ ∧ iv₁ = iv₂ ∧
              (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) then
            if hi : (qubitVecEquivFin q_M iv₁).val < M then
              let i : Fin M := ⟨(qubitVecEquivFin q_M iv₁).val, hi⟩
              let r_val := qubitVecToNat rv₁
              let c_br : ℂ :=
                if hr : r_val < B_bits then
                  if (v_mag i).testBit r_val then (if v_sgn i then -1 else 1) else 0
                else if r_val = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                else 1
              c_br * (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
            else 0
          else 0 := by
      intro rv₁ iv₁ rv₂ iv₂
      have hsa2 : ∀ k, stOf rv₂ iv₂ dv₂ (shSelAncEmb a_coh q_M q_bit M (K * n) k) = 0 := fun k =>
        hstOf_anc0 rv₂ iv₂ dv₂ _ (by simp [offsetEmb_apply]; omega)
          (by simp [offsetEmb_apply]; unfold a_H sharedAncWidth; have := k.isLt; omega)
      have hsf2 : stOf rv₂ iv₂ dv₂ (shSelFlag a_coh q_M q_bit M (K * n)) = 0 :=
        hstOf_anc0 rv₂ iv₂ dv₂ _ (by dsimp only; omega) (by dsimp only [a_H, sharedAncWidth]; omega)
      have hkf2 : stOf rv₂ iv₂ dv₂ (shKillFlag a_coh q_M q_bit M (K * n)) = 0 :=
        hstOf_anc0 rv₂ iv₂ dv₂ _ (by dsimp only; omega) (by dsimp only [a_H, sharedAncWidth]; omega)
      rw [Matrix.mul_apply]
      have hbs := fun z => evalCliffordTWord_shRawBitSign_clean a_coh q_M q_bit M (K * n) B_bits hB hqM
        v_sgn v_mag (stOf rv₂ iv₂ dv₂) hsa2 hsf2 hkf2 z
      simp only [hstOf_r, hstOf_i, show (fun k => iv₂ k) = iv₂ from rfl, show (fun k => rv₂ k) = rv₂ from rfl] at hbs
      simp_rw [U_selBS, hbs]
      have hval : ∀ iv, (qubitVecEquivFin q_M iv).val = qubitVecToNat iv := fun iv => rfl
      simp only [hval]
      by_cases hi2 : (qubitVecToNat iv₂) < M
      · by_cases hr2 : (qubitVecToNat rv₂) < B_bits
        · by_cases htb : (v_mag ⟨(qubitVecToNat iv₂), hi2⟩).testBit (qubitVecToNat rv₂)
          · simp only [hi2, hr2, htb, ↓reduceDIte, ↓reduceIte]
            rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
            · simp only [↓reduceIte, Matrix.mul_apply]
              have hz := fun z => evalCliffordTWord_shRawZSelect_clean a_coh q_M q_bit M (K * n) B_bits (by omega) hqM
                (stOf rv₂ iv₂ dv₂) hsa2 hsf2 z
              simp only [hstOf_r, hstOf_i, show (fun k => iv₂ k) = iv₂ from rfl, show (fun k => rv₂ k) = rv₂ from rfl] at hz
              simp_rw [U_selZ, hz]
              rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
              · simp only [↓reduceIte, show ¬ (qubitVecToNat rv₂) = B_bits by omega, mul_one, hselE_stOf, hval, hi2, ↓reduceDIte]
                split
                · next h =>
                    obtain ⟨hr, hi, hp⟩ := h
                    subst rv₁; subst iv₁
                    simp [hi2, hr2, htb] <;> ring
                · simp
              · intro z _ hz; simp [hz]
              · simp
            · intro z _ hz; simp [hz]
            · simp
          · simp only [hi2, hr2, htb, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
            let xk := Function.update (stOf rv₂ iv₂ dv₂) (shKillFlag a_coh q_M q_bit M (K * n)) 1
            rw [Finset.sum_eq_single xk]
            · simp only [↓reduceIte, mul_one, Matrix.mul_apply]
              have hxk_sa : ∀ k, xk (shSelAncEmb a_coh q_M q_bit M (K * n) k) = 0 := fun k => by
                dsimp only [xk]
                rw [Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inl (by omega)) k).symm, hsa2 k]
              have hxk_sf : xk (shSelFlag a_coh q_M q_bit M (K * n)) = 0 := by
                dsimp only [xk]
                rw [Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega), hsf2]
              have hz := fun z => evalCliffordTWord_shRawZSelect_clean a_coh q_M q_bit M (K * n) B_bits (by omega) hqM
                xk hxk_sa hxk_sf z
              simp_rw [U_selZ, hz]
              rw [Finset.sum_eq_single xk]
              · simp only [xk, ↓reduceIte, hselE_kill, zero_mul]
                split
                · next h =>
                    obtain ⟨hr, hi, hp⟩ := h
                    subst rv₁; subst iv₁
                    simp [hi2, hr2, htb]
                · simp
              · intro z _ hz; simp [hz]
              · simp
            · intro z _ hz; unfold xk at hz; simp [hz]
            · simp
        · simp only [hi2, hr2, ↓reduceDIte]
          rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
          · simp only [↓reduceIte, mul_one, Matrix.mul_apply]
            have hz := fun z => evalCliffordTWord_shRawZSelect_clean a_coh q_M q_bit M (K * n) B_bits (by omega) hqM
              (stOf rv₂ iv₂ dv₂) hsa2 hsf2 z
            simp only [hstOf_r, hstOf_i, show (fun k => iv₂ k) = iv₂ from rfl, show (fun k => rv₂ k) = rv₂ from rfl] at hz
            simp_rw [U_selZ, hz]
            rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
            · simp only [↓reduceIte, hi2, ↓reduceDIte, hselE_stOf, hval, hstOf_probe]
              split
              · next h =>
                  obtain ⟨hr, hi, hp⟩ := h
                  subst rv₁; subst iv₁
                  have he := congrFun hp ⟨_, hi2⟩; dsimp only at he; simp only [hi2, hr2, ↓reduceDIte, he]; ring
              · simp
            · intro z _ hz; simp [hz]
            · simp
          · intro z _ hz; simp [hz]
          · simp
      · simp only [hi2, ↓reduceDIte]
        rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
        · simp only [↓reduceIte, mul_one, Matrix.mul_apply]
          have hz := fun z => evalCliffordTWord_shRawZSelect_clean a_coh q_M q_bit M (K * n) B_bits (by omega) hqM
            (stOf rv₂ iv₂ dv₂) hsa2 hsf2 z
          simp only [hstOf_r, hstOf_i, show (fun k => iv₂ k) = iv₂ from rfl, show (fun k => rv₂ k) = rv₂ from rfl] at hz
          simp_rw [U_selZ, hz]
          rw [Finset.sum_eq_single (stOf rv₂ iv₂ dv₂)]
          · simp only [↓reduceIte, hi2, ↓reduceDIte, mul_one, hselE_stOf, hval]
            split
            · next h =>
                obtain ⟨hr, hi, hp⟩ := h
                subst rv₁; subst iv₁
                simp [hi2]
            · simp
          · intro z _ hz; simp [hz]
          · simp
        · intro z _ hz; simp [hz]
        · simp
    simp_rw [hmid_val]
    -- Collapse `rv₂ = rv₁`, `iv₂ = iv₁` and evaluate the finite sum over `(r, i)`!
    have hdiag_sum :
        (∑ rv₁ : QubitVec q_bit, ∑ iv₁ : QubitVec q_M, ∑ rv₂ : QubitVec q_bit, ∑ iv₂ : QubitVec q_M,
          star ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₁ : ℝ) : ℂ)) *
          (if rv₁ = rv₂ ∧ iv₁ = iv₂ ∧
              (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) then
            if hi : (qubitVecEquivFin q_M iv₁).val < M then
              let i : Fin M := ⟨(qubitVecEquivFin q_M iv₁).val, hi⟩
              let r_val := qubitVecToNat rv₁
              let c_br : ℂ :=
                if hr : r_val < B_bits then
                  if (v_mag i).testBit r_val then (if v_sgn i then -1 else 1) else 0
                else if r_val = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                else 1
              c_br * (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
            else 0
          else 0) *
          ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₂ : ℝ) : ℂ))) =
        if (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) then
          (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
            ∑ i : Fin M,
              (((if v_sgn i then -((v_mag i : ℕ) : ℝ) else ((v_mag i : ℕ) : ℝ)) : ℂ) +
                ((2 ^ b_v : ℕ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) *
                (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
        else 0 := by
      have hsq2 : (star ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ))) = (((2 ^ q_M : ℕ) : ℂ)⁻¹) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv, Complex.ofReal_natCast]
      have hamp_sq : ∀ rv : QubitVec q_bit,
          star ((bitPrepAmp b_v B_bits q_bit rv : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv : ℝ) : ℂ) =
            ((bitWeightNat b_v B_bits q_bit rv : ℕ) : ℂ) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) := fun rv => by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
          show (bitPrepAmp b_v B_bits q_bit rv) ^ 2 =
            (bitWeightNat b_v B_bits q_bit rv : ℝ) / (bitWeightTotal b_v B_bits : ℝ) from Real.sq_sqrt (by positivity),
          div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_natCast]
      by_cases hp : (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)
      · rw [sf_ite_pos hp]
        have hcol : ∀ rv₁ iv₁,
            (∑ rv₂ : QubitVec q_bit, ∑ iv₂ : QubitVec q_M,
              star ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₁ : ℝ) : ℂ)) *
              (if rv₁ = rv₂ ∧ iv₁ = iv₂ ∧
                  (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) then
                if hi : (qubitVecEquivFin q_M iv₁).val < M then
                  let i : Fin M := ⟨(qubitVecEquivFin q_M iv₁).val, hi⟩
                  let r_val := qubitVecToNat rv₁
                  let c_br : ℂ :=
                    if hr : r_val < B_bits then
                      if (v_mag i).testBit r_val then (if v_sgn i then -1 else 1) else 0
                    else if r_val = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                    else 1
                  c_br * (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
                else 0
              else 0) *
              ((((Real.sqrt ((2 ^ q_M : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ((bitPrepAmp b_v B_bits q_bit rv₂ : ℝ) : ℂ))) =
            if hi : (qubitVecEquivFin q_M iv₁).val < M then
              let i : Fin M := ⟨(qubitVecEquivFin q_M iv₁).val, hi⟩
              (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
                (((bitWeightNat b_v B_bits q_bit rv₁ : ℕ) : ℂ) *
                  (if hr : qubitVecToNat rv₁ < B_bits then
                    if (v_mag i).testBit (qubitVecToNat rv₁) then (if v_sgn i then -1 else 1) else 0
                  else if qubitVecToNat rv₁ = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                  else 1)) *
                (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
            else 0 := fun rv₁ iv₁ => by
          rw [Finset.sum_eq_single rv₁]
          · rw [Finset.sum_eq_single iv₁]
            · simp only [hp, and_self, ↓reduceIte]
              by_cases hi : (qubitVecEquivFin q_M iv₁).val < M
              · simp only [hi, ↓reduceDIte]
                have rearr : ∀ x y z : ℂ, star (x * y) * z * (x * y) =
                    (star x * x) * (star y * y) * z := by
                  intro x y z; rw [star_mul]; ring
                rw [rearr, hsq2, hamp_sq]
                ring
              · simp [hi]
            · intro iv₂ _ hiv₂; simp [Ne.symm hiv₂]
            · simp
          · intro rv₂ _ hrv₂; refine Finset.sum_eq_zero fun iv₂ _ => by simp [Ne.symm hrv₂]
          · simp
        simp_rw [hcol]
        rw [Finset.sum_comm]
        rw [← Equiv.sum_comp (qubitVecEquivFin q_M).symm]
        have hidx_sum : ∀ j : Fin (2 ^ q_M),
            (∑ rv₁ : QubitVec q_bit,
              if hi : (qubitVecEquivFin q_M ((qubitVecEquivFin q_M).symm j)).val < M then
                let i : Fin M := ⟨(qubitVecEquivFin q_M ((qubitVecEquivFin q_M).symm j)).val, hi⟩
                (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
                  (((bitWeightNat b_v B_bits q_bit rv₁ : ℕ) : ℂ) *
                    (if hr : qubitVecToNat rv₁ < B_bits then
                      if (v_mag i).testBit (qubitVecToNat rv₁) then (if v_sgn i then -1 else 1) else 0
                    else if qubitVecToNat rv₁ = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                    else 1)) *
                  (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
              else 0) =
            if hi : j.val < M then
              let i : Fin M := ⟨j.val, hi⟩
              (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
                (((if v_sgn i then -((v_mag i : ℕ) : ℝ) else ((v_mag i : ℕ) : ℝ)) : ℂ) +
                  ((2 ^ b_v : ℕ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) *
                (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
            else 0 := by
          intro j
          simp only [(qubitVecEquivFin q_M).apply_symm_apply]
          by_cases hj : j.val < M
          · simp only [hj, ↓reduceDIte]
            set i : Fin M := ⟨j.val, hj⟩
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            congr 1; congr 1
            rw [← Equiv.sum_comp (qubitVecEquivFin q_bit).symm]
            have hrv_val : ∀ k : Fin (2 ^ q_bit),
                qubitVecToNat ((qubitVecEquivFin q_bit).symm k) = k.val := fun k =>
              congrArg Fin.val ((qubitVecEquivFin q_bit).apply_symm_apply k)
            simp_rw [bitWeightNat, hrv_val]
            rw [Fin.sum_univ_eq_sum_range (fun k =>
              ((if k < B_bits then 2 ^ k else if k = B_bits then 2 ^ b_v else 0 : ℕ) : ℂ) *
                (if _h : k < B_bits then
                  if (v_mag i).testBit k then (if v_sgn i then (-1 : ℂ) else 1) else 0
                else if k = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                else 1))]
            rw [← Finset.sum_subset (Finset.range_mono hB) (fun k _ hk => by
              have : B_bits + 1 ≤ k := by simp only [Finset.mem_range] at hk; omega
              have h1 : ¬ k < B_bits := by omega
              have h2 : k ≠ B_bits := by omega
              simp [h1, h2])]
            rw [Finset.sum_range_succ]
            simp only [lt_irrefl, ↓reduceIte]
            congr 1
            have hlt_sum : ∑ x ∈ Finset.range B_bits,
                ((if x < B_bits then 2 ^ x else if x = B_bits then 2 ^ b_v else 0 : ℕ) : ℂ) *
                  (if _h : x < B_bits then
                    if (v_mag i).testBit x then (if v_sgn i then (-1 : ℂ) else 1) else 0
                  else if x = B_bits then (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)
                  else 1) =
                (if v_sgn i then (-1 : ℂ) else 1) *
                  ((∑ x : Fin B_bits, if (v_mag i).testBit x.val then 2 ^ x.val else 0 : ℕ) : ℂ) := by
              rw [Nat.cast_sum, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun x => (if v_sgn i then (-1 : ℂ) else 1) * ((if (v_mag i).testBit x then 2 ^ x else 0 : ℕ) : ℂ))]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxlt : x < B_bits := Finset.mem_range.mp hx
              simp only [hxlt, ↓reduceIte, ↓reduceDIte]
              split_ifs <;> simp [mul_comm]
            rw [hlt_sum, ← nat_eq_sum_testBit_two_pow B_bits (v_mag i) (hvmag i)]
            cases v_sgn i <;> simp [i]
          · simp [hj]
        simp_rw [hidx_sum]
        rw [Fin.sum_univ_eq_sum_range (fun j =>
          if hi : j < M then
            let i : Fin M := ⟨j, hi⟩
            (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
              (((if v_sgn i then -((v_mag i : ℕ) : ℝ) else ((v_mag i : ℕ) : ℝ)) : ℂ) +
                ((2 ^ b_v : ℕ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) *
              (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
          else 0)]
        rw [← Finset.sum_subset (Finset.range_mono hqM) (fun k _ hk => by
          have : M ≤ k := by simp only [Finset.mem_range] at hk; omega
          have hnot : ¬ k < M := by omega
          simp [hnot])]
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [i.isLt, ↓reduceDIte]; ring
      · rw [sf_ite_neg hp]
        refine Finset.sum_eq_zero fun rv₁ _ => Finset.sum_eq_zero fun iv₁ _ =>
          Finset.sum_eq_zero fun rv₂ _ => Finset.sum_eq_zero fun iv₂ _ => by
            simp [hp]
    rw [hdiag_sum]
    -- Match with `H_norm.mat dv₁ dv₂`!
    dsimp only [H_norm, reindexMat, Matrix.of_apply]
    have hprobe_eq : ((shotDataEquiv M K n).symm dv₁).1 = (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) := by
      funext k
      have h1 : (splitAddEquiv M (K * n)).symm dv₁ =
          ((fun j : Fin M => dv₁ ⟨j.val, by omega⟩), (fun j : Fin (K * n) => dv₁ ⟨M + j.val, by omega⟩)) := rfl
      simp [shotDataEquiv, h1]
    have hprobe_eq2 : ((shotDataEquiv M K n).symm dv₂).1 = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) := by
      funext k
      have h1 : (splitAddEquiv M (K * n)).symm dv₂ =
          ((fun j : Fin M => dv₂ ⟨j.val, by omega⟩), (fun j : Fin (K * n) => dv₂ ⟨M + j.val, by omega⟩)) := rfl
      simp [shotDataEquiv, h1]
    change _ = (((sharedStaticScale q_M b_v B_bits u)⁻¹ : ℝ) : ℂ) *
      (sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).mat
        ((shotDataEquiv M K n).symm dv₁) ((shotDataEquiv M K n).symm dv₂)
    have hSH : (sharedQSVTHam u (bitPlaneReal b_v v_sgn v_mag) E).mat
        ((shotDataEquiv M K n).symm dv₁) ((shotDataEquiv M K n).symm dv₂) =
        if (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩) then
          ∑ i : Fin M, ((((u / 2) * bitPlaneReal b_v v_sgn v_mag i : ℝ) : ℂ) +
            ((u / 2 : ℝ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) *
              (E i).mat ((shotDataEquiv M K n).symm dv₁).2 ((shotDataEquiv M K n).symm dv₂).2
        else 0 := by
      change (∑ i : Fin M, _ : Matrix _ _ ℂ) ((shotDataEquiv M K n).symm dv₁) ((shotDataEquiv M K n).symm dv₂) = _
      rw [Matrix.sum_apply]
      by_cases hp : (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)
      · rw [sf_ite_pos hp]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          hprobe_eq, hprobe_eq2, hp, ↓reduceIte, probeZ_apply]
        have hpe := congrFun hp i
        rw [hpe]; ring
      · rw [sf_ite_neg hp]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
          hprobe_eq, hprobe_eq2, hp, ↓reduceIte, probeZ_apply, zero_mul, mul_zero, add_zero]
    rw [hSH]
    by_cases hp : (fun k : Fin M => dv₁ ⟨k.val, by omega⟩) = (fun k : Fin M => dv₂ ⟨k.val, by omega⟩)
    · rw [sf_ite_pos hp, sf_ite_pos hp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hscale_ne : (sharedStaticScale q_M b_v B_bits u : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sharedStaticScale_pos q_M b_v B_bits hu).ne'
      have h2qM_ne : ((2 ^ q_M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos q_M).ne'
      have hW_ne : ((bitWeightTotal b_v B_bits : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (bitWeightTotal_pos b_v B_bits).ne'
      have h2bv_ne : ((2 ^ b_v : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos b_v).ne'
      have h2rpow : (((2 : ℝ) ^ (-(b_v : ℝ)) : ℝ) : ℂ) = (((2 ^ b_v : ℕ) : ℂ)⁻¹) := by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
          Complex.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have hcoef : (((2 ^ q_M : ℕ) : ℂ)⁻¹) * (((bitWeightTotal b_v B_bits : ℕ) : ℂ)⁻¹) *
            (((if v_sgn i then -((v_mag i : ℕ) : ℝ) else ((v_mag i : ℕ) : ℝ)) : ℂ) +
              ((2 ^ b_v : ℕ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) =
          (((sharedStaticScale q_M b_v B_bits u)⁻¹ : ℝ) : ℂ) *
            ((((u / 2) * bitPlaneReal b_v v_sgn v_mag i : ℝ) : ℂ) +
              ((u / 2 : ℝ) : ℂ) * (qubitSign (dv₁ ⟨i.val, by omega⟩) : ℂ)) := by
        unfold sharedStaticScale bitPlaneReal
        push_cast
        rw [h2rpow]
        push_cast
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
        cases v_sgn i <;>
          (simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_neg, Complex.ofReal_natCast];
           field_simp [h2qM_ne, hW_ne, h2bv_ne, hu_ne] <;> ring)
      rw [← mul_assoc, hcoef, mul_assoc]
    · rw [sf_ite_neg hp, sf_ite_neg hp, mul_zero]

end RealizedFreshShotCircuit

end WUP.GeneralTomography
