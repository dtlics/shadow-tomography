import WUP.GeneralTomography
import WUP.GeneralTomography.CompiledEffectsPeeling

/-!
# Shared Address-Indexed Projective-Phase Sampler & Realized Single-Pass Peeling (`WUP.GeneralTomography.CompiledPeelingRealized`)

Completes **Item 05** (`H.1 · H.5–H.7 · Main 2`, `app_general_circuits.tex:10–117`):

1. **Section 1 — Shared Address-Indexed Projective-Phase Sampler (`lem_compiled_indexed_projective_phase`):**
   - Compiles **ONE SHARED** Clifford+T word `compiledIndexedPhaseSamplerWord` on `h1IdxTotal` qubits
     serving ALL `i : Fin M` simultaneously (arbitrary non-power-of-two `M ≥ 1`!), with gate count
     `Õ(K n + √K M S)` and `O(a + log(M K X))` clean ancillas.
   - Wrapping that EXACT SAME word in `≤ 12 * q_M` exact Pauli-X gates (`compiledIndexedPhaseSamplerAtWord`)
     realizes a unitary `V_real i` with **genuine realized-vs-ideal TV distance `≤ 1 / (2 X)`** and
     coupling tail `≤ 1 / X` for every `i : Fin M` and every `ρ`, AND plugs directly into
     `compiledEffectWord` (`evalCliffordTWord_compiledIndexedEffectWord`) for exact (`scale = 1, error = 0`)
     Clifford+T block encodings of `E_i` and `I - E_i`!
2. **Section 2 — Realized Peeling Level Sampler & Adaptive-History Single-Pass Peeling:**
   - `RealizedLevelSampler`, `compiled_peeling_level_sampler_realized`,
   - `prop_single_pass_peeling_of_realized_circuits` & unconditional corollary
     `prop_single_pass_peeling_of_realized_circuits_unconditional`:
     reuses the EXACT realized effects across all peeling levels and adaptive stages for both
     Fresh (`q = 2^{k_q}`) and Retained (`q = 2`) protocols, carrying ALL compilation errors through
     the complete adaptive history to final failure `≤ 1 / (10 M^2)` with ACTUAL realized gate and
     ancilla bounds directly on `w_idx.length` and `w_anc`!
3. **Section 3 — Concrete Unconditional Nonzero-Error Regression (`compiled_phase_sampler_nonzero_err_regression`):**
   - Completely unconditional (`unconditionalFiniteSynthSpec`) 1-qubit `O = Z` regression proving
     `0 < w_samp.length`, explicit gate/step/ancilla bounds, genuine realized-vs-ideal TV `≤ 1/4`
     + coupling `≤ 1/2`, and exact (`error = 0`) `compiledEffectWord` block encodings of BOTH `E`
     and `I - E` reusing THAT EXACT SAME `w_samp`!
-/

noncomputable section

namespace WUP.GeneralTomography

open BigOperators Matrix WUP.Foundations WUP.BlockEncoding
open scoped Matrix.Norms.L2Operator

private lemma ite_pos3 {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg3 {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases3 (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## Section 1: Shared Address-Indexed Projective-Phase Sampler -/

section SharedIndexedPhaseSampler

/-- Clean H.7 ancilla count for the address-indexed projective-phase sampler (`O(a + log(M K X))`). -/
abbrev h1IdxAnc (q_M m_tay q_b q_D a : ℕ) : ℕ :=
  h7AncCount m_tay (idxAncWidth q_M q_b q_D a)

/-- Total qubit count of `compiledIndexedPhaseSamplerWord`. -/
abbrev h1IdxTotal (q_M J q_b m_tay q_D a n : ℕ) : ℕ :=
  h7Total m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)

lemma h1IdxAnc_formula (q_M m_tay q_b q_D a : ℕ) :
    h1IdxAnc q_M m_tay q_b q_D a =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 4 * q_M + 4 * q_b + 8 * q_D + 39 := by
  have h1 := h7AncCount_formula m_tay (idxAncWidth q_M q_b q_D a)
  have h2 := ccAncWidth_formula q_b q_D (a + q_M + 1)
  dsimp only [h1IdxAnc, idxAncWidth, h7QLen] at *; omega

lemma h1IdxAnc_ge_qD_succ (q_M m_tay q_b q_D a : ℕ) :
    q_D + 1 ≤ h1IdxAnc q_M m_tay q_b q_D a := by
  rw [h1IdxAnc_formula]; omega

/-- Wire slices inside `idxDataWidth q_M J q_b q_D n = q_M + ccDataWidth J q_b q_D n`. -/
abbrev idxDataAddrEmb (q_M J q_b q_D n : ℕ) : Fin q_M ↪ Fin (idxDataWidth q_M J q_b q_D n) :=
  offsetEmb _ 0 q_M (by unfold idxDataWidth; omega)

abbrev idxDataJEmb (q_M J q_b q_D n : ℕ) : Fin q_D ↪ Fin (idxDataWidth q_M J q_b q_D n) :=
  offsetEmb _ q_M q_D (by unfold idxDataWidth ccDataWidth; omega)

abbrev idxDataCopyEmb (q_M J q_b q_D n : ℕ) (c : Fin (J * 2 ^ q_b)) :
    Fin n ↪ Fin (idxDataWidth q_M J q_b q_D n) :=
  offsetEmb _ (q_M + q_D + c.val * n) n (by
    unfold idxDataWidth ccDataWidth
    have hc : c.val + 1 ≤ J * 2 ^ q_b := c.isLt
    have hm : (c.val + 1) * n ≤ (J * 2 ^ q_b) * n := Nat.mul_le_mul_right n hc
    have : c.val * n + n = (c.val + 1) * n := by ring
    omega)

/-- Address register embedding `Fin q_M ↪ Fin (h1IdxTotal ...)` via `h7FullWireEquiv ∘ inr ∘ idxDataAddrEmb`. -/
def h1IdxAddrEmb (q_M J q_b m_tay q_D a n : ℕ) :
    Fin q_M ↪ Fin (h1IdxTotal q_M J q_b m_tay q_D a n) where
  toFun r := h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (.inr (idxDataAddrEmb q_M J q_b q_D n r))
  inj' _ _ h := (idxDataAddrEmb q_M J q_b q_D n).injective
    (Sum.inr.inj ((h7FullWireEquiv _ _ _).injective h))

/-- Phase register embedding `Fin q_D ↪ Fin (h1IdxTotal ...)` via `h7FullWireEquiv ∘ inr ∘ idxDataJEmb`. -/
def h1IdxJRegEmb (q_M J q_b m_tay q_D a n : ℕ) :
    Fin q_D ↪ Fin (h1IdxTotal q_M J q_b m_tay q_D a n) where
  toFun r := h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (.inr (idxDataJEmb q_M J q_b q_D n r))
  inj' _ _ h := (idxDataJEmb q_M J q_b q_D n).injective
    (Sum.inr.inj ((h7FullWireEquiv _ _ _).injective h))

/-- Reused clean scratch ancillas for Fejér-window `binaryTreePrepWord` (first `q_D` wires of `h1IdxAnc`). -/
def h1IdxPrepAncEmb (q_M J q_b m_tay q_D a n : ℕ) :
    Fin q_D ↪ Fin (h1IdxTotal q_M J q_b m_tay q_D a n) where
  toFun r := h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (.inl ⟨r.val, lt_of_lt_of_le (lt_trans r.isLt (Nat.lt_succ_self q_D)) (h1IdxAnc_ge_qD_succ q_M m_tay q_b q_D a)⟩)
  inj' _ _ h := by
    have h1 := Sum.inl.inj ((h7FullWireEquiv _ _ _).injective h)
    exact Fin.ext (congrArg (Fin.val (n := h1IdxAnc q_M m_tay q_b q_D a)) h1)

/-- Reused clean flag wire for Fejér-window `binaryTreePrepWord` (wire `q_D` of `h1IdxAnc`). -/
def h1IdxPrepFlag (q_M J q_b m_tay q_D a n : ℕ) :
    Fin (h1IdxTotal q_M J q_b m_tay q_D a n) :=
  h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (.inl ⟨q_D, lt_of_lt_of_le (Nat.lt_succ_self q_D) (h1IdxAnc_ge_qD_succ q_M m_tay q_b q_D a)⟩)

lemma h1IdxJReg_disj_prepAnc (q_M J q_b m_tay q_D a n : ℕ) :
    ∀ r s, h1IdxJRegEmb q_M J q_b m_tay q_D a n r ≠ h1IdxPrepAncEmb q_M J q_b m_tay q_D a n s :=
  fun _ _ h => Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective h)

lemma h1IdxPrepFlag_ne_jReg (q_M J q_b m_tay q_D a n : ℕ) :
    ∀ r, h1IdxPrepFlag q_M J q_b m_tay q_D a n ≠ h1IdxJRegEmb q_M J q_b m_tay q_D a n r :=
  fun _ h => Sum.inl_ne_inr ((h7FullWireEquiv _ _ _).injective h)

lemma h1IdxPrepFlag_ne_prepAnc (q_M J q_b m_tay q_D a n : ℕ) :
    ∀ s, h1IdxPrepFlag q_M J q_b m_tay q_D a n ≠ h1IdxPrepAncEmb q_M J q_b m_tay q_D a n s := by
  intro s h
  have h1 := Sum.inl.inj ((h7FullWireEquiv _ _ _).injective h)
  have h2 := congrArg Fin.val h1; dsimp only at h2
  have := s.isLt; omega

/-- Canonical sampler basis equivalence unpacking `h1IdxTotal` into
    `((QubitVec (h1IdxAnc + q_M) × Fin (2^q_D)) × (Fin (J * 2^q_b) → QubitVec n))`. -/
def h1IdxSplitEquiv (q_M J q_b m_tay q_D a n : ℕ) :
    ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ≃
      QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n) :=
  let e1 : ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ≃
      ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec q_M) ×
        (Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n))) :=
    { toFun := fun ⟨⟨av, j⟩, xs⟩ => ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av, (j, xs))
      invFun := fun ⟨p1, p2⟩ => ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M p1, p2.1), p2.2)
      left_inv := fun ⟨⟨av, j⟩, xs⟩ => by simp
      right_inv := fun ⟨p1, p2⟩ => by simp }
  let e2 : ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec q_M) ×
        (Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n))) ≃
      QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) :=
    { toFun := fun ⟨⟨av7, a_v⟩, jxs⟩ =>
        (av7, splitAddEquiv q_M (ccDataWidth J q_b q_D n) (a_v, ccDataEquiv J q_b q_D n jxs))
      invFun := fun ⟨av7, dv_idx⟩ =>
        let p := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm dv_idx
        ((av7, p.1), (ccDataEquiv J q_b q_D n).symm p.2)
      left_inv := fun ⟨⟨av7, a_v⟩, jxs⟩ => by simp
      right_inv := fun ⟨av7, dv_idx⟩ => by simp }
  (e1.trans e2).trans (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))

lemma h1IdxSplitEquiv_jReg (q_M J q_b m_tay q_D a n : ℕ)
    (av : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))
    (j : Fin (2 ^ q_D)) (xs : Fin (J * 2 ^ q_b) → QubitVec n) (r : Fin q_D) :
    h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av, j), xs) (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) =
      (qubitVecEquivFin q_D).symm j r := by
  change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av).1,
      splitAddEquiv q_M (ccDataWidth J q_b q_D n)
        (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av).2, ccDataEquiv J q_b q_D n (j, xs))))
    (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      (.inr (idxDataJEmb q_M J q_b q_D n r))) = _
  simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
  have h1 : ¬ (idxDataJEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
  simp only [h1, ↓reduceDIte]
  have hfin : (⟨(idxDataJEmb q_M J q_b q_D n r).val - q_M, by
      have := r.isLt; rw [offsetEmb_apply]; unfold ccDataWidth; omega⟩ : Fin (ccDataWidth J q_b q_D n)) =
      ccDataJEmb J q_b q_D n r := by
    apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
  rw [hfin, ccDataEquiv_j]

private lemma h1IdxSplitEquiv_outside_jReg (q_M J q_b m_tay q_D a n : ℕ)
    (av av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))
    (j j' : Fin (2 ^ q_D)) (xs xs' : Fin (J * 2 ^ q_b) → QubitVec n) :
    (∀ u : Fin (h1IdxTotal q_M J q_b m_tay q_D a n), u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) →
      h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av, j), xs) u =
        h1IdxSplitEquiv q_M J q_b m_tay q_D a n ((av', j'), xs') u) ↔ av = av' ∧ xs = xs' := by
  constructor
  · intro ho; constructor
    · funext r
      by_cases hr : r.val < h1IdxAnc q_M m_tay q_b q_D a
      · have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inl ⟨r.val, hr⟩) ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) :=
          fun ⟨k, hk⟩ => Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective hk)
        have h1 := ho _ hnot
        simpa [h1IdxSplitEquiv, h7FullVecEquiv, splitAddEquiv, hr] using h1
      · have hlt : r.val - h1IdxAnc q_M m_tay q_b q_D a < q_M := by have := r.isLt; omega
        have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩)) ∉
            Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
          have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
          exact offsetEmb_disj _ _ (Or.inr (by omega)) k ⟨r.val - h1IdxAnc q_M m_tay q_b q_D a, hlt⟩ h1
        have h1 := ho _ hnot
        simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
          Equiv.symm_apply_apply, splitAddEquiv, Equiv.coe_fn_symm_mk, offsetEmb_apply,
          zero_add, hlt, ↓reduceDIte] at h1
        have hr_eq : (⟨h1IdxAnc q_M m_tay q_b q_D a + (r.val - h1IdxAnc q_M m_tay q_b q_D a), by omega⟩ :
            Fin (h1IdxAnc q_M m_tay q_b q_D a + q_M)) = r := by
          apply Fin.ext; dsimp only; omega
        rw [hr_eq] at h1; exact h1
    · funext c q
      have hnot : h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (.inr (idxDataCopyEmb q_M J q_b q_D n c q)) ∉
          Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
        have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
        exact offsetEmb_disj _ _ (Or.inl (by omega)) k q h1
      have h1 := ho _ hnot
      simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv,
        Equiv.symm_apply_apply, splitAddEquiv] at h1
      have hge : ¬ (idxDataCopyEmb q_M J q_b q_D n c q).val < q_M := by rw [offsetEmb_apply]; omega
      simp only [hge, ↓reduceDIte] at h1
      have hfin : (⟨(idxDataCopyEmb q_M J q_b q_D n c q).val - q_M, by
          have := (idxDataCopyEmb q_M J q_b q_D n c q).isLt; unfold idxDataWidth at this; omega⟩ :
          Fin (ccDataWidth J q_b q_D n)) = ccDataCopyEmb J q_b q_D n c q := by
        apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
      rw [hfin, ccDataEquiv_copy, ccDataEquiv_copy] at h1; exact h1
  · rintro ⟨rfl, rfl⟩ u hu
    simp only [h1IdxSplitEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, h7FullVecEquiv]
    cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
    | inl r => rfl
    | inr d =>
        simp only [splitAddEquiv, Equiv.coe_fn_mk]
        by_cases hd : d.val < q_M
        · simp [hd]
        · simp only [hd, ↓reduceDIte]
          have hnotj : ¬ (d.val - q_M < q_D) := fun hlt => by
            apply hu
            refine ⟨⟨d.val - q_M, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by
              rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv _ _ _ (.inr (idxDataJEmb q_M J q_b q_D n ⟨d.val - q_M, hlt⟩)) =
              h7FullWireEquiv _ _ _ (.inr d)
            congr 2; apply Fin.ext; dsimp only [idxDataJEmb]; rw [offsetEmb_apply]; dsimp only; omega
          simp [ccDataEquiv, hnotj]

/-- **Shared Address-Indexed Projective-Phase Sampler Word (`compiledIndexedPhaseSamplerWord`):**
    ONE single Clifford+T word serving ALL `i : Fin M` simultaneously in `Õ(K n + √K M S)` gates! -/
def compiledIndexedPhaseSamplerWord {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)) ++
  binaryTreePrepWord fsk p_g
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D)

/-- Address-specialized sampler word for observable `i : Fin M`: wraps the ONE shared word
    `compiledIndexedPhaseSamplerWord` in `≤ 12 * q_M` exact Pauli-X gates selecting address `i`! -/
def compiledIndexedPhaseSamplerAtWord {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) (i : Fin M) :
    List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) :=
  let w_addr := xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
  w_addr ++ compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g q_M hqM m_win c_win r_g C ++ w_addr

def compiledIndexedPhaseSamplerSteps {M J m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  ctrlSelectCircuitSteps fsk p_g C +
  binaryTreePrepSteps fsk p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) +
  binaryTreePrepSteps fsk p_g (fejerWindowAmpVec m_win c_win q_D) +
  compiledInvQFTSteps fsk p_g q_D

def compiledIndexedPhaseSamplerTotalSteps {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) : ℕ :=
  compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D) fsk p_g m_win c_win r_g C +
  (compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g q_M hqM m_win c_win r_g C).length

/-- Exact block-diagonal exponential of `idxCommonClockGroupHerm`. -/
lemma unitaryEvol_idxCommonClockGroupHerm {M q_M J q_b q_D n : ℕ} (g : Fin J)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (t : ℝ) :
    unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O) t =
      reindexMat (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm
        (Matrix.of fun p q : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n) =>
          if p.1 = q.1 then
            unitaryEvol (commonClockGroupHerm g (padObs O (qubitVecToNat p.1))) t p.2 q.2
          else 0) := by
  let e := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm
  let blkLM : (QubitVec q_M → Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ) →ₗ[ℂ]
      Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    { toFun := fun F => reindexMat e (Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0)
      map_add' := fun F G => by
        ext u v; simp only [Matrix.add_apply, reindexMat, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c F => by
        ext u v; simp only [Matrix.smul_apply, reindexMat, Matrix.of_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hblk_mul : ∀ F G, blkLM F * blkLM G = blkLM (fun av => F av * G av) := fun F G => by
    ext u v
    simp only [Matrix.mul_apply, blkLM, LinearMap.coe_mk, AddHom.coe_mk, reindexMat, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm]
    have hsim : ∑ z : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n),
        (if (e u).1 = (e (e.symm z)).1 then F (e u).1 (e u).2 (e (e.symm z)).2 else 0) *
        (if (e (e.symm z)).1 = (e v).1 then G (e (e.symm z)).1 (e (e.symm z)).2 (e v).2 else 0) =
      ∑ z : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n),
        (if (e u).1 = z.1 then F (e u).1 (e u).2 z.2 else 0) *
        (if z.1 = (e v).1 then G z.1 z.2 (e v).2 else 0) :=
      Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
    rw [hsim, Fintype.sum_prod_type]
    by_cases h1 : (e u).1 = (e v).1
    · rw [ite_pos3 h1, Finset.sum_eq_single (e u).1]
      · simp [h1]
      · intro av _ hav; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav]
      · simp
    · rw [ite_neg3 h1]
      refine Finset.sum_eq_zero fun av _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hav : (e u).1 = av
      · have hav2 : av ≠ (e v).1 := fun h => h1 (hav.trans h)
        simp [hav, hav2]
      · simp [hav]
  have hblk_one : blkLM (fun _ => 1) = 1 := by
    ext u v
    simp only [blkLM, LinearMap.coe_mk, AddHom.coe_mk, reindexMat, Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_neg3 huv]
      have hne : e u ≠ e v := e.injective.ne huv
      by_cases h1 : (e u).1 = (e v).1
      · rw [ite_pos3 h1, ite_neg3 (fun h => hne (Prod.ext h1 h))]
      · rw [ite_neg3 h1]
  have hblk_pow : ∀ F (k : ℕ), (blkLM F) ^ k = blkLM (fun av => (F av) ^ k) := fun F k => by
    induction k with
    | zero => simpa using hblk_one.symm
    | succ k ih => rw [pow_succ, ih, hblk_mul]; rfl
  let M_av : QubitVec q_M → Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
    fun av => (-Complex.I * (t : ℂ)) • (commonClockGroupHerm g (padObs O (qubitVecToNat av))).mat
  have harg : (-Complex.I * (t : ℂ)) • (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O).mat =
      blkLM M_av := by
    ext u v
    change (-Complex.I * (t : ℂ)) * (if (e u).1 = (e v).1 then
        (commonClockGroupHerm g (padObs O (qubitVecToNat (e u).1))).mat (e u).2 (e v).2 else 0) =
      if (e u).1 = (e v).1 then
        (-Complex.I * (t : ℂ)) * (commonClockGroupHerm g (padObs O (qubitVecToNat (e u).1))).mat (e u).2 (e v).2
      else 0
    split_ifs <;> simp
  unfold unitaryEvol
  rw [harg]
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (idxDataWidth q_M J q_b q_D n))
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (idxDataWidth q_M J q_b q_D n))
  let _ : NormedAlgebra ℚ (Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (ccDataWidth J q_b q_D n))
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (ccDataWidth J q_b q_D n))
  let _ : NormedAlgebra ℚ (Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum_pi : HasSum
      (fun k : ℕ => fun av : QubitVec q_M => ((k.factorial : ℂ)⁻¹) • (M_av av) ^ k)
      (fun av : QubitVec q_M => NormedSpace.exp (M_av av)) := by
    rw [HasSum, tendsto_pi_nhds]
    intro av
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hpow : ∀ k : ℕ, ‖(M_av av) ^ k‖ ≤ ‖M_av av‖ ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hsum_av : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (M_av av) ^ k) :=
      Summable.of_norm_bounded (g := fun k => ‖M_av av‖ ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖M_av av‖) fun k => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hpow k) (by positivity)
    refine hsum_av.hasSum.congr fun s => ?_
    exact (Finset.sum_apply av s (fun k av' => ((k.factorial : ℂ)⁻¹) • (M_av av') ^ k)).symm
  have hcont : Continuous blkLM := blkLM.continuous_of_finiteDimensional
  have hsum_mat : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (blkLM M_av) ^ k)
      (blkLM (fun av => NormedSpace.exp (M_av av))) := by
    have hm := hsum_pi.map blkLM.toAddMonoidHom hcont
    refine hm.congr_fun fun k => ?_
    rw [hblk_pow M_av k, ← map_smul]; rfl
  exact hsum_mat.tsum_eq

/-- Exact common-clock product across all `J` groups on `idxDataWidth`: block-diagonal in `a_vec`,
    and on block `a_i` equals `blockDiag_j (unitaryEvol (copyAvgHerm K (O i)) (-j))`! -/
lemma matFinProd_unitaryEvol_idxCommonClock {M q_M J q_b q_D n : ℕ} (_hJ : 0 < J)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) :
    matFinProd J (fun g =>
        unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O)
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) =
      reindexMat (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm
        (Matrix.of fun p q : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n) =>
          if p.1 = q.1 then
            matFinProd J (fun g =>
              unitaryEvol (commonClockGroupHerm g (padObs O (qubitVecToNat p.1)))
                (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) p.2 q.2
          else 0) := by
  let e := (splitAddEquiv q_M (ccDataWidth J q_b q_D n)).symm
  let mkBlk : (QubitVec q_M → Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ) →
      Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    fun F => reindexMat e (Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0)
  have hmk_mul : ∀ F G, mkBlk F * mkBlk G = mkBlk (fun av => F av * G av) := fun F G => by
    ext u v
    simp only [Matrix.mul_apply, mkBlk, reindexMat, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm]
    have hsim : ∑ z : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n),
        (if (e u).1 = (e (e.symm z)).1 then F (e u).1 (e u).2 (e (e.symm z)).2 else 0) *
        (if (e (e.symm z)).1 = (e v).1 then G (e (e.symm z)).1 (e (e.symm z)).2 (e v).2 else 0) =
      ∑ z : QubitVec q_M × QubitVec (ccDataWidth J q_b q_D n),
        (if (e u).1 = z.1 then F (e u).1 (e u).2 z.2 else 0) *
        (if z.1 = (e v).1 then G z.1 z.2 (e v).2 else 0) :=
      Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
    rw [hsim, Fintype.sum_prod_type]
    by_cases h1 : (e u).1 = (e v).1
    · rw [ite_pos3 h1, Finset.sum_eq_single (e u).1]
      · simp [h1]
      · intro av _ hav; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav]
      · simp
    · rw [ite_neg3 h1]
      refine Finset.sum_eq_zero fun av _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hav : (e u).1 = av
      · have hav2 : av ≠ (e v).1 := fun h => h1 (hav.trans h)
        simp [hav, hav2]
      · simp [hav]
  have hmk_one : mkBlk (fun _ => 1) = 1 := by
    ext u v
    simp only [mkBlk, reindexMat, Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_neg3 huv]
      have hne : e u ≠ e v := e.injective.ne huv
      by_cases h1 : (e u).1 = (e v).1
      · rw [ite_pos3 h1, ite_neg3 (fun h => hne (Prod.ext h1 h))]
      · rw [ite_neg3 h1]
  have hprod_blk : ∀ (t : ℕ)
      (F : Fin t → QubitVec q_M → Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ),
      matFinProd t (fun i => mkBlk (F i)) = mkBlk (fun av => matFinProd t (fun i => F i av)) := by
    intro t; induction t with
    | zero => intro _; simpa [matFinProd] using hmk_one.symm
    | succ k ih =>
        intro F
        change mkBlk (F (Fin.last k)) * matFinProd k (fun i => mkBlk (F i.castSucc)) =
          mkBlk (fun av => F (Fin.last k) av * matFinProd k (fun i => F i.castSucc av))
        have hstep1 := congrArg (fun X => mkBlk (F (Fin.last k)) * X) (ih (fun i => F i.castSucc))
        exact hstep1.trans (hmk_mul (F (Fin.last k)) (fun av => matFinProd k (fun i => F i.castSucc av)))
  have heq_f : (fun g : Fin J =>
      unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O)
        (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) =
      fun g : Fin J => mkBlk (fun av =>
        unitaryEvol (commonClockGroupHerm g (padObs O (qubitVecToNat av)))
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) :=
    funext fun g => unitaryEvol_idxCommonClockGroupHerm g O _
  rw [heq_f]
  exact hprod_blk J (fun g av =>
    unitaryEvol (commonClockGroupHerm g (padObs O (qubitVecToNat av)))
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))

private lemma list_finRange_reverse_flatMap_eval' {N : ℕ} :
    ∀ (t : ℕ) (w : Fin t → List (CliffordTGate N)) (φ : Fin t → ℝ),
      Complex.exp (Complex.I * ((∑ i : Fin t, φ i : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap w) =
        matFinProd t (fun i => Complex.exp (Complex.I * (φ i : ℂ)) • evalCliffordTWord (w i))
  | 0, _, _ => by simp [matFinProd, evalCliffordTWord]
  | t + 1, w, φ => by
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons, evalCliffordTWord_append, ← List.map_reverse, List.flatMap_map,
        Fin.sum_univ_castSucc, add_comm, Complex.ofReal_add, mul_add, Complex.exp_add,
        ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      change (Complex.exp (Complex.I * (φ (Fin.last t) : ℂ)) • evalCliffordTWord (w (Fin.last t))) *
        (Complex.exp (Complex.I * ((∑ i : Fin t, φ i.castSucc : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange t).reverse.flatMap (fun i => w i.castSucc))) = _
      rw [list_finRange_reverse_flatMap_eval' t (fun i => w i.castSucc) (fun i => φ i.castSucc)]
      rfl

private lemma clm_mulVec_norm_le'' {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖A‖ * ‖v‖ := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖v‖
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v

private lemma three_stage_unitary_vec_err'' {α : Type} [Fintype α] [DecidableEq α]
    (U3 U2 U1 : Matrix α α ℂ)
    (hU3 : U3 ∈ Matrix.unitaryGroup α ℂ) (hU2 : U2 ∈ Matrix.unitaryGroup α ℂ)
    (v0 v1 v2 v3 : EuclideanSpace ℂ α) (ε1 ε2 ε3 : ℝ)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1‖ ≤ ε1)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2‖ ≤ ε2)
    (h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3‖ ≤ ε3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3‖ ≤ ε1 + ε2 + ε3 := by
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0)) := by
    ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
  have hdecomp : Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2 * U1) v0 - v3 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1) +
      Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2) +
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U3 v2 - v3) := by
    have hU32_mul : ∀ w : EuclideanSpace ℂ α,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 w) := fun w => by
      ext i; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [hmul, map_sub, map_sub, hU32_mul, hU32_mul]
    abel
  rw [hdecomp]
  have hU32 := Submonoid.mul_mem _ hU3 hU2
  have ht1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U3 * U2) (Matrix.toEuclideanCLM (𝕜 := ℂ) U1 v0 - v1)‖ ≤ ε1 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU32) (norm_nonneg _)).trans (by linarith)
  have ht2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U3 (Matrix.toEuclideanCLM (𝕜 := ℂ) U2 v1 - v2)‖ ≤ ε2 :=
    (clm_mulVec_norm_le'' _ _).trans <|
      (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hU3) (norm_nonneg _)).trans (by linarith)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) h3)

/-- Helper for Stage 3 of `lem_compiled_indexed_projective_phase`: ideal inverse QFT on the
    address-indexed group-evolved state equals the ideal Fejér-window phase-estimation output `v3`. -/
private lemma lem_compiled_indexed_stage3_eq {M J q_b m_tay q_D a n : ℕ}
    (q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (i : Fin M)
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) :
    let K : ℕ := J * 2 ^ q_b
    let a_i : QubitVec q_M := natToQubitVec q_M i.val
    let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
      splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
    let eD := ccDataEquiv J q_b q_D n
    let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
    let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      WithLp.toLp 2 (fun dv =>
        let pa := eA.symm dv
        let pd := eD.symm pa.2
        if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
        else 0)
    let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
        if sp.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
        else 0)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = av_i then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 := by
  intro K a_i av_i eS eA eD U_groups ψ_data v2 V_id_i v3 U_qft
  have hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
  ext ⟨⟨av, y⟩, xs⟩
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, reindexMat, Fintype.sum_prod_type]
  dsimp only [v2, v3]
  have hUqft_e : ∀ (av' : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M)) (j' : Fin (2 ^ q_D))
      (xs' : Fin K → QubitVec n),
      U_qft (eS ((av, y), xs)) (eS ((av', j'), xs')) =
      if av = av' ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0 := fun av' j' xs' => by
    dsimp only [U_qft, liftSubsetMat]
    by_cases hc : av = av' ∧ xs = xs'
    · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mpr hc),
        ite_pos3 hc, hqft1]
      have hy : (fun r => eS ((av, y), xs) (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm y :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av y xs r
      have hj' : (fun r => eS ((av', j'), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) = (qubitVecEquivFin q_D).symm j' :=
        funext fun r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av' j' xs' r
      rw [hy, hj', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [ite_neg3 (mt (h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av' y j' xs xs').mp hc), ite_neg3 hc]
  simp_rw [hUqft_e]
  rw [Finset.sum_eq_single av]
  swap
  · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hav']
  swap
  · simp
  set sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av
  have ha_nat : qubitVecToNat a_i = i.val := by
    dsimp only [a_i]; rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hqM)]
  have hpad : padObs O (qubitVecToNat a_i) = O i := by
    simp only [padObs, ha_nat, i.isLt, ↓reduceDIte]
  have hUg_eval : ∀ j' : Fin (2 ^ q_D),
      (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs))) =
      if sp.2 = a_i then
        ∑ xs' : Fin K → QubitVec n,
          unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            ((fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs')
      else 0 := fun j' => by
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a_i]
    swap
    · intro ax _ hax; rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp only [ψ_data, Equiv.symm_apply_apply, hax, ↓reduceIte, mul_zero]
    swap
    · simp
    rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
    have hUg_blk : ∀ (j'' : Fin (2 ^ q_D)) (xs' : Fin K → QubitVec n),
        U_groups (eA (sp.2, eD (j', xs))) (eA (a_i, eD (j'', xs'))) =
        if sp.2 = a_i then
          if j' = j'' then unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' else 0
        else 0 := fun j'' xs' => by
      dsimp only [U_groups]
      rw [matFinProd_unitaryEvol_idxCommonClock hJ_pos O]
      simp only [reindexMat, Matrix.of_apply, eA, Equiv.symm_apply_apply]
      by_cases ha : sp.2 = a_i
      · rw [ite_pos3 ha, ite_pos3 ha, ha, hpad, matFinProd_unitaryEvol_commonClockGroupHerm hJ_pos (O i)]
        simp only [reindexMat, Matrix.of_apply, eD, Equiv.symm_apply_apply]
        rfl
      · rw [ite_neg3 ha, ite_neg3 ha]
    simp_rw [hUg_blk]
    by_cases ha : sp.2 = a_i
    · rw [ite_pos3 ha, Finset.sum_eq_single j']
      · refine Finset.sum_congr rfl fun xs' _ => by simp [ha, ψ_data]
      · intro j'' _ hj''; refine Finset.sum_eq_zero fun _ _ => by simp [ha, Ne.symm hj'']
      · simp
    · rw [ite_neg3 ha]
      refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha]
  by_cases hav : av = av_i
  · rw [ite_pos3 hav]
    have hsp : sp = (0, a_i) := by simp [sp, hav, av_i]
    have hsp1 : sp.1 = 0 := by rw [hsp]
    have hsp2 : sp.2 = a_i := by rw [hsp]
    have hlhs : (∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin K → QubitVec n,
        (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
          if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
        ∑ xs' : Fin K → QubitVec n,
          (∑ j' : Fin (2 ^ q_D), (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ)) * ψ.ofLp xs' := by
      have hs1 : ∀ j' : Fin (2 ^ q_D),
          (∑ xs' : Fin K → QubitVec n,
            (if av = av ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
              if sp.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (j', xs'))) else 0) =
          ∑ xs' : Fin K → QubitVec n, (qftMat (2 ^ q_D))ᴴ y j' *
            unitaryEvol (copyAvgHerm K (O i)) (-(j'.val : ℝ)) xs xs' *
            (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs' := fun j' => by
        rw [Finset.sum_eq_single xs]
        · rw [ite_pos3 ⟨rfl, rfl⟩, ite_pos3 hsp1, hUg_eval j', ite_pos3 hsp2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xs' _ => by ring
        · intro xs' _ hxs'; simp [Ne.symm hxs']
        · simp
      refine (Finset.sum_congr rfl fun j' _ => hs1 j').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xs' _ => (Finset.sum_mul _ _ _).symm
    rw [hlhs]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ()]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · refine Finset.sum_congr rfl fun xs' _ => ?_
        simp only [↓reduceIte]; congr 1
        dsimp only [V_id_i, idealPhaseUnitary]
        rw [Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ()]
        · refine Finset.sum_congr rfl fun j'' _ => ?_
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single ()]
            · rw [Finset.sum_eq_single j'']
              · simp only [↓reduceIte]
                rw [Finset.sum_eq_single xs']
                · simp only [↓reduceIte]
                  set Z : ℝ := ∑ k ∈ Finset.range (2 ^ q_D), (fejerConvCoeff m_win c_win k) ^ 2
                  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm_win_pos hc_win_pos hD_win)
                  let eFin : Fin (2 ^ q_D) ≃ Fin ((2 ^ q_D - 1) + 1) := finCongr (Nat.sub_add_cancel hD_pos).symm
                  let v : Fin ((2 ^ q_D - 1) + 1) → ℝ := fun k => fejerConvCoeff m_win c_win (eFin.symm k).val / Real.sqrt Z
                  have hv_norm : ∑ k : Fin ((2 ^ q_D - 1) + 1), (v k) ^ 2 = 1 := by
                    rw [Equiv.sum_comp eFin.symm (fun k : Fin (2 ^ q_D) => (fejerConvCoeff m_win c_win k.val / Real.sqrt Z) ^ 2)]
                    simp_rw [div_pow, Real.sq_sqrt hZ_pos.le]
                    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => (fejerConvCoeff m_win c_win k) ^ 2) (2 ^ q_D)]
                    exact div_self hZ_pos.ne'
                  have hcol := householderPrep_col0 v hv_norm (eFin j'')
                  have he0 : eFin 0 = 0 := Fin.ext rfl
                  change (qftMat (2 ^ q_D))ᴴ y j'' *
                    unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                    (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j'') : ℂ) =
                    (qftMat (2 ^ q_D))ᴴ y j'' *
                      (unitaryEvol (copyAvgHerm K (O i)) (-(j''.val : ℝ)) xs xs' *
                        householderPrep v (eFin j'') (eFin 0))
                  rw [he0, hcol]
                  have hnat : qubitVecToNat ((qubitVecEquivFin q_D).symm j'') = j''.val :=
                    congrArg Fin.val ((qubitVecEquivFin q_D).apply_symm_apply j'')
                  simp only [v, Equiv.symm_apply_apply, fejerWindowAmpVec, hnat]; ring
                · intro z _ hz; simp [hz]
                · simp
              · intro j3 _ hj3; refine Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hj3]
              · simp
            · intro u _ hu; cases u; exact (hu rfl).elim
            · simp
          · intro z _ hz; simp [Ne.symm hz]
          · simp
        · intro u _ hu; cases u; exact (hu rfl).elim
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro u _ hu; cases u; exact (hu rfl).elim
    · simp
  · rw [ite_neg3 hav]
    have hne_sp : sp.1 ≠ 0 ∨ sp.2 ≠ a_i := by
      by_contra hall; push Not at hall
      apply hav
      have h1 := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).apply_symm_apply av
      change splitAddEquiv _ _ sp = av at h1
      rw [← h1]; dsimp only [av_i]; congr 1; exact Prod.ext hall.1 hall.2
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
    rcases hne_sp with h1 | h2
    · rw [ite_neg3 h1, mul_zero]
    · by_cases hxs : xs = xs'
      · subst hxs; by_cases hsp1 : sp.1 = 0
        · rw [ite_pos3 hsp1, hUg_eval j', ite_neg3 h2, mul_zero]
        · rw [ite_neg3 hsp1, mul_zero]
      · simp [hxs]

/-- 3-stage state-vector error bound for `compiledIndexedPhaseSamplerAtWord ... i` vs `idealPhaseUnitary (O i)`. -/
private lemma lem_compiled_indexed_vec_err {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (hJ_pos : 0 < J) (hm_win_pos : 0 < m_win) (hc_win_pos : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (C : Fin M → LocalGateCircuitDesc a n S) (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (i : Fin M) (φ_prep φ_groups φ_qft η_g : ℝ)
    (hfejer_norm : ∑ v : QubitVec q_D, (fejerWindowAmpVec m_win c_win q_D v) ^ 2 = 1)
    (hU_prep_entry : ∀ x₀ y : QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n),
      (∀ r, x₀ (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) →
      (∀ r, x₀ (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) →
      x₀ (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 →
      binaryTreePrepTarget fsk p_g
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
        (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
        (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
        (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
        (fejerWindowAmpVec m_win c_win q_D) y x₀ =
      if (∀ u, u ∉ Set.range (h1IdxJRegEmb q_M J q_b m_tay q_D a n) → y u = x₀ u) then
        (fejerWindowAmpVec m_win c_win q_D (fun r => y (h1IdxJRegEmb q_M J q_b m_tay q_D a n r)) : ℂ) else 0)
    (hφ_prep : ‖Complex.exp (Complex.I * (φ_prep : ℂ)) •
        evalCliffordTWord (binaryTreePrepWord fsk p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerWindowAmpVec m_win c_win q_D)) -
        binaryTreePrepTarget fsk p_g
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
          (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
          (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
          (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
          (fejerWindowAmpVec m_win c_win q_D)‖ ≤ (2 : ℝ) ^ q_D * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hqft1 : ∀ y j, (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
        evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)) -
        liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)))
    (hgroups_vec :
      let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
        compiledCleanSimWord (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
          fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
          (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g q_M hqM
            (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
      let w_groups := (List.finRange J).reverse.flatMap w_sim
      let U_groups := matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
        (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
      ∀ φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) •
            evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g)
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) (hψ : ‖ψ‖ = 1) :
    let K : ℕ := J * 2 ^ q_b
    let eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let w_at_i := compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let V_real_i := reindexMat eS (evalCliffordTWord w_at_i)
    let V_id_i := idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    let c_tot : ℂ := Complex.exp (Complex.I * ((φ_qft + φ_groups + φ_prep : ℝ) : ℂ))
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real_i)
        (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
            (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
      WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
          (Fin K → QubitVec n) =>
        if p.1.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
            (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
              if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
        else 0)‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  intro K eS w_at_i V_real_i V_id_i c_tot
  let a_i : QubitVec q_M := natToQubitVec q_M i.val
  let e7 := h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
  let eA := splitAddEquiv q_M (ccDataWidth J q_b q_D n)
  let eD := ccDataEquiv J q_b q_D n
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    compiledCleanSimWord (m := m_tay) (a := idxAncWidth q_M q_b q_D a) (d := idxDataWidth q_M J q_b q_D n)
      fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord (J := J) (q_b := q_b) (q_D := q_D) fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups : Matrix (QubitVec (idxDataWidth q_M J q_b q_D n)) (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
    matFinProd J (fun g : Fin J => unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (J := J) (q_b := q_b)
      (q_D := q_D) g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  let π_x := xorPatternEquiv (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i
  have hw_x : evalCliffordTWord (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) a_i) = permMat π_x :=
    evalCliffordTWord_xorPattern (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
      (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective a_i
  have hπ_inv : ∀ x, π_x (π_x x) = x := fun x => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective,
        xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      rcases qbit_cases3 (x (h1IdxAddrEmb q_M J q_b m_tay q_D a n r)) with hx | hx <;>
        rcases qbit_cases3 (a_i r) with ha | ha <;> simp [hx, ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu, xorPatternEquiv_apply_out _ _ _ hu]
  let av_i : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) :=
    splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, a_i)
  have hπ_eS : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((0, j), xs)) = eS ((av_i, j), xs) := fun j xs => by
    funext u
    by_cases hu : u ∈ Set.range (h1IdxAddrEmb q_M J q_b m_tay q_D a n)
    · obtain ⟨r, rfl⟩ := hu
      dsimp only [π_x]
      rw [xorPatternEquiv_apply_reg _ (h1IdxAddrEmb q_M J q_b m_tay q_D a n).injective]
      have h0 : eS ((0, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = 0 := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = 0
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        rfl
      have hai : eS ((av_i, j), xs) (h1IdxAddrEmb q_M J q_b m_tay q_D a n r) = a_i r := by
        change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs))))
          (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
            (.inr (idxDataAddrEmb q_M J q_b q_D n r))) = a_i r
        dsimp only [av_i]
        rw [Equiv.symm_apply_apply]
        simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, splitAddEquiv]
        have hlt : (idxDataAddrEmb q_M J q_b q_D n r).val < q_M := by rw [offsetEmb_apply]; omega
        simp only [hlt, ↓reduceDIte]
        congr 1; exact Fin.ext (by rw [offsetEmb_apply]; omega)
      rw [h0, hai]; rcases qbit_cases3 (a_i r) with ha | ha <;> simp [ha]
    · dsimp only [π_x]
      rw [xorPatternEquiv_apply_out _ _ _ hu]
      change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm 0).2, ccDataEquiv J q_b q_D n (j, xs)))) u =
        (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
          (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
            splitAddEquiv q_M (ccDataWidth J q_b q_D n)
              (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2, ccDataEquiv J q_b q_D n (j, xs)))) u
      dsimp only [av_i]
      rw [Equiv.symm_apply_apply]
      simp only [h7FullVecEquiv, Equiv.coe_fn_mk]
      cases hs : (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)).symm u with
      | inl r => rfl
      | inr d =>
          simp only [splitAddEquiv, Equiv.coe_fn_mk]
          have hge : ¬ d.val < q_M := fun hlt => by
            apply hu; refine ⟨⟨d.val, hlt⟩, ?_⟩
            have hu_eq : u = h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a)
                (idxDataWidth q_M J q_b q_D n) (.inr d) := by rw [← hs, Equiv.apply_symm_apply]
            rw [hu_eq]
            change h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (.inr (idxDataAddrEmb q_M J q_b q_D n ⟨d.val, hlt⟩)) = _
            congr 2; exact Fin.ext (by rw [offsetEmb_apply]; dsimp only; omega)
          simp only [hge, ↓reduceDIte]
  have hπ_eS_inv : ∀ (j : Fin (2 ^ q_D)) (xs : Fin K → QubitVec n),
      π_x (eS ((av_i, j), xs)) = eS ((0, j), xs) := fun j xs => by
    rw [← hπ_eS j xs, hπ_inv]
  let P_x := reindexMat eS (permMat π_x)
  have hPx_u : P_x ∈ Matrix.unitaryGroup _ ℂ :=
    reindexMat_mem_unitary eS (by rw [← hw_x]; exact evalCliffordTWord_mem_unitary _)
  let M_prp := reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) •
    evalCliffordTWord (binaryTreePrepWord fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)))
  let M_grp := reindexMat eS (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups)
  let M_qft := reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) •
    evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)))
  have hphase_u : ∀ (φ : ℝ) (w : List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n))),
      reindexMat eS (Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w) ∈ Matrix.unitaryGroup _ ℂ := by
    intro φ w; refine reindexMat_mem_unitary eS ?_
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w)
  have hMgrp_u : M_grp ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_groups w_groups
  have hMqft_u : M_qft ∈ Matrix.unitaryGroup _ ℂ := hphase_u φ_qft _
  have hV_fac : c_tot • V_real_i = P_x * (M_qft * M_grp * M_prp) * P_x := by
    dsimp only [V_real_i, w_at_i, compiledIndexedPhaseSamplerAtWord, compiledIndexedPhaseSamplerWord,
      P_x, M_qft, M_grp, M_prp, c_tot, w_groups, w_sim]
    rw [← reindexMat_smul, evalCliffordTWord_append, evalCliffordTWord_append,
      evalCliffordTWord_append, evalCliffordTWord_append, hw_x]
    simp only [← reindexMat_mul]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  let v_in0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
  let v0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p => if p.1 = (av_i, 0) then ψ.ofLp p.2 else 0)
  let v1 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2
      else 0)
  let ψ_data : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n)) :=
    WithLp.toLp 2 (fun dv =>
      let pa := eA.symm dv
      let pd := eD.symm pa.2
      if pa.1 = a_i then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm pd.1) : ℂ) * ψ.ofLp pd.2
      else 0)
  let v2 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      let sp := (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm p.1.1
      if sp.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (sp.2, eD (p.1.2, p.2)))
      else 0)
  let v3 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = av_i then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  let v_out0 : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) :=
    WithLp.toLp 2 (fun p =>
      if p.1.1 = 0 then
        (Matrix.toEuclideanCLM (𝕜 := ℂ) V_id_i
          (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
            if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
      else 0)
  have hPx_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v_in0 = v0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v_in0, v0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M))]
    · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS 0 xs]
          have hiff : eS ((av, j), xs) = eS ((av_i, 0), xs) ↔ (av, j) = (av_i, 0) :=
            ⟨fun h => congrArg Prod.fst (eS.injective h), fun h => by rw [h]⟩
          by_cases h : (av, j) = (av_i, 0)
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS 0 xs']
          have hne : eS ((av, j), xs) ≠ eS ((av_i, 0), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
    · simp
  have hPx_v3 : Matrix.toEuclideanCLM (𝕜 := ℂ) P_x v3 = v_out0 := by
    ext ⟨⟨av, j⟩, xs⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, P_x, reindexMat, permMat,
      v3, v_out0, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single av_i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single xs]
        · simp only [↓reduceIte, hπ_eS_inv j xs]
          have hiff : eS ((av, j), xs) = eS ((0, j), xs) ↔ av = 0 :=
            ⟨fun h => congrArg (fun p => p.1.1) (eS.injective h), fun h => by rw [h]⟩
          by_cases h : av = 0
          · rw [ite_pos3 (hiff.mpr h), ite_pos3 h, one_mul]
          · rw [ite_neg3 (mt hiff.mp h), ite_neg3 h, zero_mul]
        · intro xs' _ hxs'
          rw [ite_pos3 rfl, hπ_eS_inv j xs']
          have hne : eS ((av, j), xs) ≠ eS ((0, j), xs') := fun h =>
            hxs' (congrArg Prod.snd (eS.injective h)).symm
          rw [ite_neg3 hne, zero_mul]
        · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun xs' _ => ?_
        rw [ite_pos3 rfl, hπ_eS_inv j' xs']
        have hne : eS ((av, j), xs) ≠ eS ((0, j'), xs') := fun h =>
          hj' (congrArg (fun p => p.1.2) (eS.injective h)).symm
        rw [ite_neg3 hne, zero_mul]
      · simp
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hav']
    · simp
  have hv0_norm : ‖v0‖ = 1 := by
    have hsq : ‖v0‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v0]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · refine Finset.sum_congr rfl fun xs _ => by simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← Real.sqrt_sq (norm_nonneg v0), hsq, hψ, one_pow, Real.sqrt_one]
  have hψ_data_norm : ‖ψ_data‖ = 1 := by
    have hsq : ‖ψ_data‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eA, Fintype.sum_prod_type]
      have hstep : ∀ a' : QubitVec q_M,
          (∑ dv' : QubitVec (ccDataWidth J q_b q_D n), ‖ψ_data.ofLp (eA (a', dv'))‖ ^ 2) =
          if a' = a_i then 1 else 0 := by
        intro a'
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        by_cases ha : a' = a_i
        · rw [ite_pos3 ha]
          have hinner : ∀ j' : Fin (2 ^ q_D),
              (∑ xs' : Fin K → QubitVec n, ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2) =
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 := by
            intro j'
            have h1 : ∀ xs', ‖ψ_data.ofLp (eA (a', eD (j', xs')))‖ ^ 2 =
                (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j')) ^ 2 * ‖ψ.ofLp xs'‖ ^ 2 := by
              intro xs'
              simp only [ψ_data, Equiv.symm_apply_apply, ha, ↓reduceIte, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, mul_pow, sq_abs]
            simp_rw [h1, ← Finset.mul_sum]
            have hψsq : ∑ xs' : Fin K → QubitVec n, ‖ψ.ofLp xs'‖ ^ 2 = 1 := by
              rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
            rw [hψsq, mul_one]
          refine (Finset.sum_congr rfl fun j' _ => hinner j').trans ?_
          rw [Equiv.sum_comp (qubitVecEquivFin q_D).symm (fun v => (fejerWindowAmpVec m_win c_win q_D v) ^ 2)]
          exact hfejer_norm
        · rw [ite_neg3 ha]
          refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
          dsimp only [ψ_data]
          simp only [Equiv.symm_apply_apply]
          rw [ite_neg3 ha, norm_zero, zero_pow two_ne_zero]
      simp only [hstep, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Real.sqrt_sq (norm_nonneg ψ_data), hsq, Real.sqrt_one]
  have hv2_norm : ‖v2‖ ≤ 1 := by
    have hUg_u : U_groups ∈ Matrix.unitaryGroup _ ℂ := by
      dsimp only [U_groups]
      have hind_u : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (idxDataWidth q_M J q_b q_D n))
          (QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ),
          (∀ k, F k ∈ Matrix.unitaryGroup _ ℂ) → matFinProd t F ∈ Matrix.unitaryGroup _ ℂ := by
        intro t; induction t with
        | zero => intro _ _; exact one_mem _
        | succ k ih => intro F hF; exact mul_mem (hF (Fin.last k)) (ih _ fun j => hF j.castSucc)
      exact hind_u J _ (fun g => unitaryEvol_unitary _ _)
    have hsq : ‖v2‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
      · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => by simp [v2]
      · intro av7 _ hav7
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [v2, hav7]
      · simp
    have hUle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data‖ ≤ 1 :=
      (clm_mulVec_norm_le'' U_groups ψ_data).trans <|
        (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hUg_u) (norm_nonneg _)).trans
          (by rw [hψ_data_norm, mul_one])
    rw [← Real.sqrt_sq (norm_nonneg v2), hsq, Real.sqrt_sq (norm_nonneg _)]
    exact hUle
  have hstage1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - v1‖ ≤
      ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_prep := binaryTreePrepTarget fsk p_g
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hUprep_v0 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 = v1 := by
      ext ⟨⟨av, j⟩, xs⟩
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindexMat, v0, v1, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single av_i]
      · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
        · have hclean_in : ∀ xs',
              (∀ r, eS ((av_i, 0), xs') (h1IdxJRegEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              (∀ r, eS ((av_i, 0), xs') (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n r) = 0) ∧
              eS ((av_i, 0), xs') (h1IdxPrepFlag q_M J q_b m_tay q_D a n) = 0 := fun xs' => by
            refine ⟨fun r => ?_, fun r => ?_, ?_⟩
            · rw [h1IdxSplitEquiv_jReg]
              have h0 : ∀ w (r : Fin w), natToQubitVec w 0 r = 0 := by
                intro w; induction w with
                | zero => intro r; exact Fin.elim0 r
                | succ w ih => intro r; cases r using Fin.cases with
                  | zero => simp [natToQubitVec]
                  | succ r' => simpa [natToQubitVec] using ih r'
              exact h0 q_D r
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨r.val, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
            · change (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).1,
                  splitAddEquiv q_M (ccDataWidth J q_b q_D n)
                    (((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M).symm av_i).2,
                      ccDataEquiv J q_b q_D n (0, xs'))))
                (h7FullWireEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)
                  (.inl ⟨q_D, _⟩)) = 0
              dsimp only [av_i]; rw [Equiv.symm_apply_apply]
              simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; rfl
          rw [Finset.sum_eq_single xs]
          · simp only [↓reduceIte]
            have hc := hclean_in xs
            dsimp only [U_prep]
            rw [hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2]
            by_cases hav : av = av_i
            · rw [ite_pos3 ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mpr ⟨hav, rfl⟩),
                ite_pos3 hav]
              congr 3; funext r; exact h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av j xs r
            · rw [ite_neg3 (fun h => hav ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs).mp h).1),
                ite_neg3 hav, zero_mul]
          · intro xs' _ hxs'
            have hc := hclean_in xs'
            dsimp only [U_prep]
            rw [ite_pos3 rfl, hU_prep_entry _ _ hc.1 hc.2.1 hc.2.2,
              ite_neg3 (fun h => hxs' ((h1IdxSplitEquiv_outside_jReg q_M J q_b m_tay q_D a n av av_i j 0 xs xs').mp h).2.symm),
              zero_mul]
          · simp
        · intro j' _ hj'; refine Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hj']
        · simp
      · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.ext_iff, hav']
      · simp
    rw [← hUprep_v0, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp v0 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) v0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) v0‖
        ≤ ‖M_prp - reindexMat eS U_prep‖ * ‖v0‖ := clm_mulVec_norm_le'' _ _
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep)‖ := by
            rw [hv0_norm, mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord _ - U_prep‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hφ_prep
  have hstage2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ ≤ (J : ℝ) * η_g := by
    have hnorm_eq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)‖ := by
      set uL := Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2
      set uR := Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p => if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp p.2 else 0)
      suffices hsq : ‖uL‖ ^ 2 = ‖uR‖ ^ 2 by
        rw [← Real.sqrt_sq (norm_nonneg uL), hsq, Real.sqrt_sq (norm_nonneg uR)]
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
        Fintype.sum_prod_type, ← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun av7 _ => ?_
      rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun xs' _ => ?_
      congr 2
      have heS_e7 : ∀ (x7 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)) (ax : QubitVec q_M)
          (jx : Fin (2 ^ q_D)) (xsx : Fin K → QubitVec n),
          eS ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax), jx), xsx) =
            e7 (x7, eA (ax, eD (jx, xsx))) := fun _ _ _ _ => by simp [eS, e7, eA, eD, h1IdxSplitEquiv]
      have hv2_eq : v2.ofLp ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          if av7 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups ψ_data).ofLp (eA (a', eD (j', xs'))) else 0 := by
        simp only [v2, Equiv.symm_apply_apply]
      have hmv_eq : (Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1).ofLp
            ((splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (av7, a'), j'), xs') =
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
            (WithLp.toLp 2 (fun p => if p.1 = 0 then ψ_data.ofLp p.2 else 0))).ofLp (av7, eA (a', eD (j', xs'))) := by
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M_grp, reindexMat, v1, heS_e7,
          Fintype.sum_prod_type]
        rw [← Equiv.sum_comp (splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a)),
            Finset.sum_eq_single (0 : QubitVec (h1IdxAnc q_M m_tay q_b q_D a))]
        · rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun ax _ => ?_
          rw [← Equiv.sum_comp eD, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun jx _ => Finset.sum_congr rfl fun xsx _ => ?_
          simp only [heS_e7, Equiv.symm_apply_apply, ↓reduceIte, ψ_data]
          have hiff : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (0, ax) = av_i ↔ ax = a_i :=
            ⟨fun h => congrArg Prod.snd ((splitAddEquiv _ _).injective h), fun h => by rw [h]⟩
          by_cases ha : ax = a_i
          · rw [ite_pos3 (hiff.mpr ha), ite_pos3 ha]
          · rw [ite_neg3 (mt hiff.mp ha), ite_neg3 ha]
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun _ _ => by simp [hx7]
        · simp
        · intro x7 _ hx7; refine Finset.sum_eq_zero fun ax _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            have hne : splitAddEquiv (h1IdxAnc q_M m_tay q_b q_D a) q_M (x7, ax) ≠ av_i := fun h =>
              hx7 (congrArg Prod.fst ((splitAddEquiv _ _).injective h))
            simp [hne]
        · simp
      simp only [uL, uR, PiLp.sub_apply, hmv_eq, hv2_eq]
    rw [hnorm_eq]; exact hgroups_vec ψ_data hψ_data_norm
  have hstage3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - v3‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    let U_qft := liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
    have hUqft_v2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = v3 :=
      lem_compiled_indexed_stage3_eq q_M hqM m_win c_win hJ_pos hm_win_pos hc_win_pos hD_win O i hqft1 ψ
    rw [← hUqft_v2, show Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2 from by ext u; simp [Matrix.ofLp_toEuclideanCLM]]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2‖
        ≤ ‖M_qft - reindexMat eS U_qft‖ * ‖v2‖ := clm_mulVec_norm_le'' _ _
      _ ≤ ‖M_qft - reindexMat eS U_qft‖ * 1 := mul_le_mul_of_nonneg_left hv2_norm (norm_nonneg _)
      _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft)‖ := by
            rw [mul_one, reindexMat_sub]
      _ ≤ ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord _ - U_qft‖ := reindexMat_l2_opNorm_le _ _
      _ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_qft
  have h3 := three_stage_unitary_vec_err'' M_qft M_grp M_prp hMqft_u hMgrp_u v0 v1 v2 v3 _ _ _
    hstage1 hstage2 hstage3
  rw [hV_fac]
  have hmul_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (P_x * (M_qft * M_grp * M_prp) * P_x) v_in0 - v_out0 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) P_x
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft * M_grp * M_prp) v0 - v3) := by
    have hcomp : ∀ (A B : Matrix ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))
        ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ)
        (w : EuclideanSpace ℂ ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec n))),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B w) := fun A B w => by
      ext u; simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]
    rw [← hPx_v3, ← hPx_v0, map_sub, hcomp, hcomp]
  rw [hmul_eq]
  exact (clm_mulVec_norm_le'' _ _).trans <|
    (mul_le_mul_of_nonneg_right (unitary_l2_opNorm_le_one hPx_u) (norm_nonneg _)).trans
      (by rw [one_mul]; exact h3)

/-- **Compiled Address-Indexed Lemma H.1 (`lem_compiled_indexed_projective_phase`):**
    Given ANY family of `M` finite local-gate circuit descriptions `C : Fin M → LocalGateCircuitDesc a n S`
    (arbitrary non-power-of-two `M ≥ 1`!), compiles **ONE SHARED** Clifford+T word
    `w_idx = compiledIndexedPhaseSamplerWord ... C` of length **`Õ(K n + √K M S)`** on
    `O(a + log(M K X))` clean ancillas, and proves for **EVERY `i : Fin M`** and **EVERY `ρ`**:
    1. Wrapping `w_idx` in `≤ 12 * q_M` Pauli-X gates (`w_at i`) realizes `V_real i` with
       **GENUINE realized-vs-ideal TV distance `≤ 1 / (2 * X)`** against `idealPhaseUnitary (O i)`,
    2. Coupling `ν` to `probProdPi (fun _ => spectralLaw (O i) ρ)` with tail `≤ 1 / X`! -/
theorem lem_compiled_indexed_projective_phase {M a n S : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp : ℕ) (hxExp : 1 ≤ xExp)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let w_at := fun i : Fin M => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let V_real := fun i : Fin M =>
      reindexMat (h1IdxSplitEquiv q_M J q_b m_tay q_D a n) (evalCliffordTWord (w_at i))
    let V_id := fun i : Fin M =>
      idealPhaseUnitary (K := K) (O i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M) ∧
    compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
        fsk p_g m_win c_win r_g C ≤
      M * S * ctrl2LocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g ∧
    h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 ∧
    ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν =
          (samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O i) p.2|) ≤ 1 / (X : ℝ) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at V_real V_id
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hK_eq : K = 2 ^ kExp := by
    dsimp only [K, J, q_J, q_b]
    rw [← pow_add, Nat.add_sub_cancel' (Nat.div_le_self kExp 2)]
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hm_win_pos : 0 < m_win := Nat.pow_pos Nat.zero_lt_two
  have hc_win_pos : 0 < c_win := by dsimp only [c_win]; omega
  have hD_win : c_win * m_win ≤ D := Nat.le_pow_clog (by norm_num) _
  have hr_g1 : 1 ≤ r_g := le_max_left 1 _
  have hp_g1 : 1 ≤ p_g := le_max_left 1 _
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hr_posR : (0 : ℝ) < (r_g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by dsimp only [X]; positivity
  have hx_step : |(-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)| ≤ 1 / 2 := by
    have hceil : 2 * ((D : ℝ) / (J : ℝ)) ≤ (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
    have hrmax : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast le_max_right 1 _
    rw [abs_div, neg_div, abs_neg, abs_of_pos (by positivity : 0 < ((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)),
      abs_of_pos hr_posR, div_le_iff₀ hr_posR]
    dsimp only [D] at hceil; linarith
  -- Per-group common-clock encoding & H.7 clean simulation
  let G_cc : ℕ := M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
    34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29
  let δ_cc : ℝ := (M : ℝ) * (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
  let η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  let w_sim : Fin J → List (CliffordTGate (h1IdxTotal q_M J q_b m_tay q_D a n)) := fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g
      (idxCommonClockGroupEncWord fsk p_g q_M hqM
        (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C)
  have hsim_len : ∀ g : Fin J,
      (w_sim g).length ≤ r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16)) := fun g => by
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1 q_M hqM
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb
    exact (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).1
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := by
    intro g
    have hcc := evalCliffordTWord_idxCommonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D)
      fsk p_g hp_g1 q_M hqM
      (h6En (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold idxLocalTotal; omega))) g C O hO_zb
    obtain ⟨φ_g, hφ_g⟩ := (evalCliffordTWord_compiledCleanSim fsk p_g hp_g1
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g1 hx_step _ _ hcc.2.1 _ hcc.2.2.2 G_cc hcc.1 δ_cc (by positivity) hcc.2.2.1).2.2
    refine ⟨φ_g, fun φ hφ => ?_⟩
    let φU : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit) :=
      WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    let vL : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p => if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × (QubitVec (idxDataWidth q_M J q_b q_D n) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
    have hnorm_eq : ‖vL‖ = ‖vR‖ := by
      have hsq : ‖vL‖ ^ 2 = ‖vR‖ ^ 2 := by
        simp only [vL, vR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.univ_unique,
          Finset.sum_singleton, PiLp.sub_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          liftWorkRef, liftRef, embedClean, Matrix.of_apply, φU]
        refine Finset.sum_congr rfl fun av _ => Finset.sum_congr rfl fun dv _ => ?_
        congr 2
      nlinarith [norm_nonneg vL, norm_nonneg vR]
    change ‖vL‖ ≤ η_g
    rw [hnorm_eq]; exact hspec
  choose φ_g hφ_g using hsim_each
  let φ_groups : ℝ := ∑ g : Fin J, φ_g g
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let U_groups := matFinProd J (fun g =>
    unitaryEvol (idxCommonClockGroupHerm (q_M := q_M) (q_b := q_b) (q_D := q_D) g O)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
  -- Gate length of `w_idx`
  have hw_idx_len : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := by
    have hqft_len := compiledInvQFTWord_length_le fsk p_g hp_g1 q_D
    have hprep_len := binaryTreePrepWord_length_le fsk p_g hp_g1
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
      (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
      (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
      (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
      (fejerWindowAmpVec m_win c_win q_D)
    have hfl : ∀ L : List (Fin J),
        (L.flatMap w_sim).length ≤
          L.length * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a +
              31 * counterBits m_tay + 28) +
            2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
            54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) := by
      intro L; induction L with
      | nil => simp
      | cons g rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h1 := hsim_len g
          calc (w_sim g).length + (rest.flatMap w_sim).length
              ≤ _ + _ := Nat.add_le_add h1 ih
            _ = _ := by ring
    have hgroups_len := hfl (List.finRange J).reverse
    rw [List.length_reverse, List.length_finRange] at hgroups_len
    simp only [w_idx, compiledIndexedPhaseSamplerWord, List.length_append, embedCliffordTWord_length]
    change (compiledInvQFTWord fsk p_g q_D).length + ((List.finRange J).reverse.flatMap w_sim).length + _ ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) + _ + 2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12)
    omega
  -- Length of `w_at i`
  have hw_at_len : ∀ i : Fin M, (w_at i).length ≤ w_idx.length + 12 * q_M := fun i => by
    simp only [w_at, compiledIndexedPhaseSamplerAtWord, List.length_append]
    have hxl := xorPatternWord_length_le (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)
    change (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length +
        w_idx.length +
        (xorPatternWord (h1IdxAddrEmb q_M J q_b m_tay q_D a n) (natToQubitVec q_M i.val)).length ≤
      w_idx.length + 12 * q_M
    omega
  -- Classical synthesis steps bound
  have hsteps : compiledIndexedPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g C ≤
      M * S * ctrl2LocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g := by
    have h1 : ctrlSelectCircuitSteps fsk p_g C ≤ M * S * ctrl2LocalBitOps fsk p_g := by
      dsimp only [ctrlSelectCircuitSteps]
      have hs : ∀ L : List (Fin M),
          (L.map fun i => compiledCtrl2CircuitSteps fsk p_g (C i)).sum ≤ L.length * (S * ctrl2LocalBitOps fsk p_g) := by
        intro L; induction L with
        | nil => simp
        | cons i rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hc := (evalCliffordTWord_compiledCtrl2Circuit (d_full := a + n + 1) (N := a + n + 2)
              fsk p_g hp_g1 ⟨0, by omega⟩ (offsetEmb (a + n + 2) 1 (a + n + 1) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega)))
              ⟨0, by omega⟩ (offsetEmb (a + n + 1) 1 (a + n) (by omega))
              (offsetEmb_ne_wire _ _ (Or.inl (by omega))) (C i)).2.1
            calc _ ≤ S * ctrl2LocalBitOps fsk p_g + rest.length * (S * ctrl2LocalBitOps fsk p_g) := Nat.add_le_add hc ih
              _ = (rest.length + 1) * (S * ctrl2LocalBitOps fsk p_g) := by ring
      simpa [List.length_finRange, Nat.mul_assoc] using hs (List.finRange M)
    have h2 : binaryTreePrepSteps fsk p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) ≤
        2 * (m_tay + 2) * fsk.bitOps 2 p_g :=
      (binaryTreePrepSteps_le fsk p_g hp_g1 _).trans (Nat.mul_le_mul_right _ (h7QLen_pow_le m_tay))
    have h3 : binaryTreePrepSteps fsk p_g (fejerWindowAmpVec m_win c_win q_D) ≤ D * fsk.bitOps 2 p_g :=
      binaryTreePrepSteps_le fsk p_g hp_g1 _
    have h4 : compiledInvQFTSteps fsk p_g q_D ≤ q_D ^ 2 * fsk.bitOps 2 p_g :=
      compiledInvQFTSteps_le fsk p_g hp_g1 q_D
    dsimp only [compiledIndexedPhaseSamplerSteps]
    calc _ ≤ M * S * ctrl2LocalBitOps fsk p_g + 2 * (m_tay + 2) * fsk.bitOps 2 p_g +
            D * fsk.bitOps 2 p_g + q_D ^ 2 * fsk.bitOps 2 p_g := by omega
      _ = M * S * ctrl2LocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g := by ring
  -- Truncation & synthesis error bounds `≤ 1 / (4 * X)` each
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow_le : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        have hbase : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 =
            (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
          rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
        rw [hbase]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
      rw [Real.rpow_natCast] at hpow_le
      rw [_root_.zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
      have hsq : (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
          (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 = 16 := by
        field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']; ring
      calc (16 : ℝ) = (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 *
            (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 := hsq.symm
        _ ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 * (2 : ℝ) ^ m_tay :=
            mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
    have hsqrt : Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))) ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))]
      exact Real.sqrt_le_sqrt h16
    calc (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
        ≤ (J : ℝ) * ((r_g : ℝ) * (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hr_posR.le) hJ_posR.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hJ_posR.ne', hr_posR.ne', hX_posR.ne']
  have hsynth :
      (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by
      exact_mod_cast h7QLen_pow_le m_tay
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    set B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))
    have hB_pos : 0 < B := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      dsimp only [B]; push_cast; positivity
    have hpg_ge : Real.logb 2 (4 * (X : ℝ) * B) ≤ (p_g : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_pg : 4 * (X : ℝ) * B ≤ (2 : ℝ) ^ (p_g : ℝ) := by
      calc 4 * (X : ℝ) * B = (2 : ℝ) ^ (Real.logb 2 (4 * (X : ℝ) * B)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ ≤ (2 : ℝ) ^ (p_g : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpg_ge
    have h2neg : (2 : ℝ) ^ (-(p_g : ℝ)) ≤ 1 / (4 * (X : ℝ) * B) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
      exact inv_anti₀ (by positivity) hpow_pg
    have hfac :
        (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
        B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hmid : (m_tay : ℝ) * δ_cc + 2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
          ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [δ_cc]; nlinarith [h2q', h2p_pos]
      have h1 : (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) = B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [B, D]; ring
      linarith
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  -- Telescope across the `J` groups via `clean_prod_vec_error`!
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (idxDataWidth q_M J q_b q_D n))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_groups φ).ofLp p.2 else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n))
        (QubitVec (h1IdxAnc q_M m_tay q_b q_D a) × QubitVec (idxDataWidth q_M J q_b q_D n)) ℂ :=
      fun g => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [show Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups =
        matFinProd J (fun g => Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g)) from
        list_finRange_reverse_flatMap_eval' J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n))
          (QubitVec (h1IdxTotal q_M J q_b m_tay q_D a n)) ℂ),
          reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (matFinProd t F) =
            matFinProd t (fun i => reindexMat (h7FullVecEquiv m_tay (idxAncWidth q_M q_b q_D a) (idxDataWidth q_M J q_b q_D n)) (F i)) := by
        intro t; induction t with
        | zero => intro _; ext p q; simp [matFinProd, reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih => intro F; simp only [matFinProd]; rw [reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (idxCommonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  -- Stage 1 (Fejér prep) and Stage 3 (InvQFT) specs
  have hfejer_nn := fejerWindowAmpVec_nonneg m_win c_win q_D
  have hfejer_norm := fejerWindowAmpVec_sq_sum hm_win_pos hc_win_pos hD_win
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_g hp_g1
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxPrepAncEmb q_M J q_b m_tay q_D a n).injective
    (h1IdxJReg_disj_prepAnc q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_jReg q_M J q_b m_tay q_D a n)
    (h1IdxPrepFlag_ne_prepAnc q_M J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D) hfejer_nn hfejer_norm
  obtain ⟨_, ⟨φ_prep, hφ_prep⟩, hU_prep_entry⟩ := hprep_spec
  have hqft_spec := evalCliffordTWord_compiledInvQFT fsk p_g hp_g1 q_D
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) •
      evalCliffordTWord (embedCliffordTWord (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)) -
      liftSubsetMat (h1IdxJRegEmb q_M J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  -- TV bound + coupling for EVERY `i : Fin M` and EVERY `ρ`!
  have htv_all : ∀ (i : Fin M) (ρ : MState (QubitVec n)),
      tvDist ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (V_id i) (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := by
    intro i ρ
    set eS := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    set φ_tot : ℝ := φ_qft + φ_groups + φ_prep
    set c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
    have hV_real := reindexMat_mem_unitary eS (evalCliffordTWord_mem_unitary (w_at i))
    have hV_id : V_id i ∈ Matrix.unitaryGroup ((Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ :=
      idealPhaseUnitary_unitary (K := K) (O i) hm_win_pos hc_win_pos hD_win
    have hcV_real : c_tot • V_real i ∈ Matrix.unitaryGroup _ ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c_tot * c_tot = 1 := by
        dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp hV_real
    set ε_tot : ℝ := ((2 ^ q_D : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) + (J : ℝ) * η_g +
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))
    have hε_le : ε_tot ≤ 1 / (2 * (X : ℝ)) := by
      have hrew : ε_tot = (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) +
          (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) := by
        dsimp only [ε_tot, η_g]; push_cast; ring
      have h2 : 1 / (4 * (X : ℝ)) + 1 / (4 * (X : ℝ)) = 1 / (2 * (X : ℝ)) := by ring
      linarith only [hrew, htrunc, hsynth, h2]
    have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin K → QubitVec n), ‖ψ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real i)
            (WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
                (Fin K → QubitVec n) => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : (QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) ×
              (Fin K → QubitVec n) =>
            if p.1.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ) (V_id i)
                (WithLp.toLp 2 (fun q : (Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n) =>
                  if q.1 = ((), 0) then ψ.ofLp q.2 else 0))).ofLp (((), p.1.2), p.2)
            else 0)‖ ≤ ε_tot := fun ψ hψ =>
      lem_compiled_indexed_vec_err fsk p_g q_M hqM m_win c_win r_g hJ_pos hm_win_pos hc_win_pos hD_win
        C O i φ_prep φ_groups φ_qft η_g hfejer_norm hU_prep_entry hφ_prep hqft_spec.1 hφ_qft hgroups_vec ψ hψ
    have hsame : (samplerPOVM (V_real i) hV_real).measure (ρ ⊗ᴹ^ K) =
        (samplerPOVM (c_tot • V_real i) hcV_real).measure (ρ ⊗ᴹ^ K) := by
      rw [samplerPOVM_smul_phase (V_real i) hV_real φ_tot]
    rw [hsame]
    exact (samplerPOVM_tvDist_le_vec_err hcV_real hV_id (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ K)).trans hε_le
  refine ⟨hK_eq, hw_idx_len, hw_at_len, hsteps, by rw [h1IdxAnc_formula]; ring, fun i ρ => ⟨htv_all i ρ, ?_⟩⟩
  have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge (O i) (hO_norm i) ρ).2
    ((samplerPOVM (V_real i) (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
    (htv_all i ρ)

/-- **Exact (`scale = 1, error = 0`) Realized Effect Block Encoding from the Shared Address-Indexed Sampler:**
    Directly reuses `compiledIndexedPhaseSamplerAtWord ... i` (built from the ONE shared word `w_idx`)
    inside `compiledEffectWord`, yielding exact block encodings of BOTH `E_i` (`flipOnReject = true`)
    and `I - E_i` (`flipOnReject = false`)! -/
theorem evalCliffordTWord_compiledIndexedEffectWord {M J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g q_M : ℕ) (hqM : M ≤ 2 ^ q_M) (m_win c_win r_g : ℕ)
    (C : Fin M → LocalGateCircuitDesc a n S) (i : Fin M)
    (b_acc : ℕ) (acc : Fin (2 ^ q_D) → ℕ) (hacc : ∀ y, acc y ≤ 2 ^ b_acc)
    (flipOnReject : Bool) :
    let w_at := compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i
    let e_s := h1IdxSplitEquiv q_M J q_b m_tay q_D a n
    let V_real := reindexMat e_s (evalCliffordTWord w_at)
    have hV_real : V_real ∈ Matrix.unitaryGroup
        ((QubitVec (h1IdxAnc q_M m_tay q_b q_D a + q_M) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ℂ :=
      reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary w_at)
    let w_eff := compiledEffectWord (b_acc := b_acc) (h1IdxJRegEmb q_M J q_b m_tay q_D a n) w_at acc flipOnReject
    let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
    let E_mat := (compiledEffect (M := 1) (b := b_acc) (fun _ => V_real) (fun _ => hV_real) (fun _ => acc) 0).mat
    w_eff.length ≤ 2 * w_at.length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
    effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
    IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0 :=
  evalCliffordTWord_compiledEffectWord
    (h1IdxSplitEquiv q_M J q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J q_b m_tay q_D a n)
    (fun av y z r => h1IdxSplitEquiv_jReg q_M J q_b m_tay q_D a n av y z r)
    (compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i)
    acc hacc flipOnReject

end SharedIndexedPhaseSampler

/-! ## Section 2: Realized Peeling Level Sampler & Adaptive-History Single-Pass Peeling -/

section RealizedPeeling

private lemma paperLog_le_two_mul {B : ℝ} (hB : 2 ≤ B) :
    paperLog B ≤ 2 * B := by
  unfold paperLog
  refine max_le (by linarith) ?_
  rw [Real.logb]
  have hlogB : Real.log B ≤ B - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

private lemma pow_clog2_le_two_mul (m : ℕ) (hm : 1 ≤ m) :
    2 ^ Nat.clog 2 m ≤ 2 * m := by
  by_cases hm1 : m = 1
  · subst hm1; norm_num
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hc_pos, pow_succ']
    omega

private lemma clog2_le_paperLog {m k : ℕ} {B : ℝ} (_hB : 2 ≤ B) (hm : (m : ℝ) ≤ B ^ k) :
    (Nat.clog 2 m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * paperLog B := by
  have hLB : 1 ≤ paperLog B := paperLog_ge_one B
  by_cases hm1 : m ≤ 1
  · have hc0 : Nat.clog 2 m = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl <;> norm_num
    rw [hc0]; push_cast; positivity
  · have h2 : 2 ≤ m := by omega
    have hc_pos : 0 < Nat.clog 2 m := by
      by_contra h0
      have hc0 : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) m
      rw [hc0, pow_zero] at hle; omega
    have hlt : ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) < (m : ℝ) := by
      have hnat := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m)
      rw [Nat.pred_eq_sub_one] at hnat
      exact_mod_cast hnat
    have hle_pow : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ B ^ k := by
      simpa using hlt.le.trans hm
    have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) hle_pow
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hsub] at hlog
    have hlb : Real.logb 2 B ≤ paperLog B := logb_two_le_paperLog B
    have hk_le : (k : ℝ) * Real.logb 2 B ≤ (k : ℝ) * paperLog B :=
      mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg k)
    push_cast; linarith

private lemma exp_le_paperLog_of_pow_le {e k : ℕ} {B : ℝ} (_hB : 2 ≤ B)
    (he : ((2 ^ e : ℕ) : ℝ) ≤ B ^ k) :
    (e : ℝ) ≤ (k : ℝ) * paperLog B := by
  have he' : (2 : ℝ) ^ e ≤ B ^ k := by simpa using he
  have hlog := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) he'
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Real.logb_pow] at hlog
  exact hlog.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (Nat.cast_nonneg k))

private lemma h7QLen_le_add_two (m : ℕ) : h7QLen m ≤ m + 2 := by
  unfold h7QLen
  by_contra hgt
  have h3 : 2 ^ (m + 2) ≤ 2 ^ (Nat.clog 2 (m + 2) - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 2)
  rw [Nat.pred_eq_sub_one] at h4
  have h5 := Nat.lt_two_pow_self (n := m + 2)
  omega

private lemma counterBits_le_add_two (m : ℕ) : counterBits m ≤ m + 2 := by
  unfold counterBits
  by_cases hm0 : m = 0
  · subst hm0; norm_num
  · by_contra hgt
    have h3 : 2 ^ (m + 1) ≤ 2 ^ (Nat.clog 2 (m + 1) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < m + 1)
    rw [Nat.pred_eq_sub_one] at h4
    have h5 := Nat.lt_two_pow_self (n := m + 1)
    omega

private lemma sum_fin_rev_eq_range' (J : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin J, f (J - 1 - j.val)) = ∑ l ∈ Finset.range J, f l := by
  refine Finset.sum_bij (fun (j : Fin J) _ => J - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_range]; omega
  · intro j₁ _ j₂ _ h; ext; omega
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨⟨J - 1 - l, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro _ _; rfl

/-- **Asymptotic Gate & Ancilla Bounds directly on the Realized Shared Word `compiledIndexedPhaseSamplerWord`:**
    Bounds ACTUAL `w_idx.length ≤ 2^42 * max 1 fsk.constC * 1520^d * (K n + √K M S) * L_gate^(d+3)`
    and ACTUAL `h1IdxAnc + q_M ≤ 75 * (S + 450 * paperLog (M / ε))` (NO abstract cost proxies!). -/
theorem lem_compiled_indexed_projective_phase_asymptotic {M a n S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (kExp xExp : ℕ) (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hk1 : 1 ≤ kExp) (hx1 : 1 ≤ xExp) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hK_poly : ((2 ^ kExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (hX_poly : ((2 ^ xExp : ℕ) : ℝ) ≤ ((M : ℝ) / ε) ^ (29 : ℕ))
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let q_M : ℕ := Nat.clog 2 M
    let hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) *
        L_gate ^ (fsk.polyDeg + 3) ∧
    ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
  intro q_M hqM q_J q_b J K X c_win m_win q_D D r_g m_tay p_g w_idx L_gate
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hx1 C O hO_norm hO_zb
  have hK_eq : K = 2 ^ kExp := hmain.1
  have hw_len_nat : w_idx.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * idxAncWidth q_M q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) := hmain.2.1
  have hanc_eq : h1IdxAnc q_M m_tay q_b q_D a + q_M =
      8 * h7QLen m_tay + 4 * counterBits m_tay + 4 * a + 5 * q_M + 4 * q_b + 8 * q_D + 39 :=
    hmain.2.2.2.2.1
  clear hmain
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hK_ge1 : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ _ (by norm_num)
  have hJ_pos : 0 < J := Nat.pow_pos Nat.zero_lt_two
  have hJ_posR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
  have hsqrtK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK_ge1)
  -- Key relation between `J = 2^(kExp/2)`, `2^q_b`, and `√K`
  have hJ_le_sqrtK : (J : ℝ) ≤ Real.sqrt (K : ℝ) := by
    have hsq : J * J ≤ K := by
      dsimp only [J, K, q_J, q_b]
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (J : ℝ) ^ 2 ≤ (K : ℝ) := by rw [sq]; exact_mod_cast hsq
    calc (J : ℝ) = Real.sqrt ((J : ℝ) ^ 2) := (Real.sqrt_sq hJ_posR.le).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsqR
  have hsqrtK_le_twoJ : Real.sqrt (K : ℝ) ≤ 2 * (J : ℝ) := by
    have hsq : K ≤ 4 * (J * J) := by
      dsimp only [J, K, q_J, q_b]
      have h4 : 4 = 2 ^ 2 := by norm_num
      rw [h4, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsqR : (K : ℝ) ≤ (2 * (J : ℝ)) ^ 2 := by
      have : (4 : ℝ) * ((J : ℝ) * (J : ℝ)) = (2 * (J : ℝ)) ^ 2 := by ring
      rw [← this]; exact_mod_cast hsq
    exact (Real.sqrt_le_sqrt hsqR).trans (by rw [Real.sqrt_sq (by positivity)])
  have hsqrtK_div_J : Real.sqrt (K : ℝ) / (J : ℝ) ≤ 2 :=
    (div_le_iff₀ hJ_posR).mpr hsqrtK_le_twoJ
  -- Bound parameters uniformly for any base `B ≥ 2` dominating `M / ε`!
  have hparams_of_base : ∀ (B : ℝ), 2 ≤ B → (M : ℝ) / ε ≤ B →
      let L : ℝ := paperLog B
      (q_M : ℝ) ≤ 2 * L ∧ (q_b : ℝ) ≤ 29 * L ∧ (c_win : ℝ) ≤ 30 * L ∧
      (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) ∧
      (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) ∧ (D : ℝ) ≤ B ^ (45 : ℕ) ∧
      (q_D : ℝ) ≤ 45 * L ∧ (r_g : ℝ) ≤ 31201 * L ∧ (r_g : ℝ) ≤ B ^ (17 : ℕ) ∧
      (m_tay : ℝ) ≤ 159 * L ∧ (h7QLen m_tay : ℝ) ≤ 161 * L ∧
      (counterBits m_tay : ℝ) ≤ 161 * L ∧
      ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
    intro B hB hMepsB L
    have hL1 : 1 ≤ L := paperLog_ge_one B
    have hL2B : L ≤ 2 * B := paperLog_le_two_mul hB
    have hM_le_B : (M : ℝ) ≤ B := by
      have h1 : (M : ℝ) ≤ (M : ℝ) / ε := (le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)
      exact h1.trans hMepsB
    have hK_le_B29 : (K : ℝ) ≤ B ^ (29 : ℕ) := by
      rw [hK_eq]
      exact hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
      dsimp only [X]
      exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29)
    have hsqrtK_le_B29 : Real.sqrt (K : ℝ) ≤ B ^ (29 : ℕ) := by
      have h1 : Real.sqrt (K : ℝ) ≤ (K : ℝ) := by
        have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
        have hsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hK1
        exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
      exact h1.trans hK_le_B29
    have hqM_le : (q_M : ℝ) ≤ 2 * L := by
      simpa using clog2_le_paperLog (k := 1) hB (by simpa using hM_le_B)
    have hk_le : (kExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hqb_le : (q_b : ℝ) ≤ 29 * L :=
      (Nat.cast_le.mpr (Nat.sub_le kExp (kExp / 2))).trans hk_le
    have hx_le : (xExp : ℝ) ≤ 29 * L := exp_le_paperLog_of_pow_le hB
      (hX_poly.trans (pow_le_pow_left₀ (by positivity) hMepsB 29))
    have hc_le : (c_win : ℝ) ≤ 30 * L := by
      dsimp only [c_win]; push_cast; linarith
    have hm_ceil_pos : 1 ≤ ⌈64 * Real.sqrt (K : ℝ)⌉₊ := by
      have : (1 : ℝ) ≤ 64 * Real.sqrt (K : ℝ) := by linarith
      exact Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil (64 * Real.sqrt (K : ℝ))
        rw [h0, Nat.cast_zero] at this; linarith)
    have hm_le : (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := by
      have h1 : (m_win : ℝ) ≤ 2 * (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul _ hm_ceil_pos
      have h2 : (⌈64 * Real.sqrt (K : ℝ)⌉₊ : ℝ) < 64 * Real.sqrt (K : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hcm_pos : 1 ≤ c_win * m_win :=
      Nat.mul_pos (by dsimp only [c_win]; omega) (Nat.pow_pos Nat.zero_lt_two)
    have hD_le1 : (D : ℝ) ≤ 7800 * L * Real.sqrt (K : ℝ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win : ℝ) * (m_win : ℝ)) := by
        have hnat := pow_clog2_le_two_mul (c_win * m_win) hcm_pos
        simpa [D, q_D, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hnat
      have h2 : (c_win : ℝ) * (m_win : ℝ) ≤ (30 * L) * (130 * Real.sqrt (K : ℝ)) :=
        mul_le_mul hc_le hm_le (Nat.cast_nonneg _) (by positivity)
      linarith
    have hcm_le_B44 : ((c_win * m_win : ℕ) : ℝ) ≤ B ^ (44 : ℕ) := by
      push_cast
      have hcB : (c_win : ℝ) ≤ B ^ (7 : ℕ) := by
        have h60 : (60 : ℝ) ≤ B ^ (6 : ℕ) :=
          (by norm_num : (60 : ℝ) ≤ 2 ^ (6 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 6)
        have : (c_win : ℝ) ≤ 60 * B := by linarith
        calc (c_win : ℝ) ≤ 60 * B := this
          _ ≤ B ^ (6 : ℕ) * B := mul_le_mul_of_nonneg_right h60 (by linarith)
          _ = B ^ (7 : ℕ) := by ring
      have hmB : (m_win : ℝ) ≤ B ^ (37 : ℕ) := by
        have h130 : (130 : ℝ) ≤ B ^ (8 : ℕ) :=
          (by norm_num : (130 : ℝ) ≤ 2 ^ (8 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 8)
        calc (m_win : ℝ) ≤ 130 * Real.sqrt (K : ℝ) := hm_le
          _ ≤ B ^ (8 : ℕ) * B ^ (29 : ℕ) := mul_le_mul h130 hsqrtK_le_B29 (by positivity) (by positivity)
          _ = B ^ (37 : ℕ) := by ring
      calc (c_win : ℝ) * (m_win : ℝ) ≤ B ^ (7 : ℕ) * B ^ (37 : ℕ) :=
            mul_le_mul hcB hmB (Nat.cast_nonneg _) (by positivity)
        _ = B ^ (44 : ℕ) := by ring
    have hD_le_B45 : (D : ℝ) ≤ B ^ (45 : ℕ) := by
      have h1 : (D : ℝ) ≤ 2 * ((c_win * m_win : ℕ) : ℝ) := by
        exact_mod_cast pow_clog2_le_two_mul (c_win * m_win) hcm_pos
      calc (D : ℝ) ≤ 2 * B ^ (44 : ℕ) := by linarith [hcm_le_B44]
        _ ≤ B * B ^ (44 : ℕ) := mul_le_mul_of_nonneg_right hB (by positivity)
        _ = B ^ (45 : ℕ) := by ring
    have hqD_le : (q_D : ℝ) ≤ 45 * L := by
      simpa using clog2_le_paperLog (k := 44) hB hcm_le_B44
    have hrg_le : (r_g : ℝ) ≤ 31201 * L := by
      have hdiv : 2 * ((D : ℝ) / (J : ℝ)) ≤ 31200 * L := by
        have h1 : (D : ℝ) / (J : ℝ) ≤ (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) :=
          div_le_div_of_nonneg_right hD_le1 hJ_posR.le
        have h2 : (7800 * L * Real.sqrt (K : ℝ)) / (J : ℝ) = 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) := by ring
        rw [h2] at h1
        have h3 : 7800 * L * (Real.sqrt (K : ℝ) / (J : ℝ)) ≤ 7800 * L * 2 :=
          mul_le_mul_of_nonneg_left hsqrtK_div_J (by positivity)
        linarith
      have hceil : (⌈2 * ((D : ℝ) / (J : ℝ))⌉₊ : ℝ) ≤ 31201 * L := by
        have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * ((D : ℝ) / (J : ℝ)))
        linarith
      dsimp only [r_g]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hceil
    have hrg_le_B17 : (r_g : ℝ) ≤ B ^ (17 : ℕ) := by
      have h62 : (62402 : ℝ) ≤ B ^ (16 : ℕ) :=
        (by norm_num : (62402 : ℝ) ≤ 2 ^ (16 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 16)
      calc (r_g : ℝ) ≤ 31201 * (2 * B) := hrg_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 62402 * B := by ring
        _ ≤ B ^ (16 : ℕ) * B := mul_le_mul_of_nonneg_right h62 (by linarith)
        _ = B ^ (17 : ℕ) := by ring
    have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := hJ_le_sqrtK.trans hsqrtK_le_B29
    have harg_mtay : 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) ≤ B ^ (79 : ℕ) := by
      have h16 : (16 : ℝ) ≤ B ^ (4 : ℕ) :=
        (by norm_num : (16 : ℝ) ≤ 2 ^ (4 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB 4)
      calc 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)
          ≤ B ^ (4 : ℕ) * B ^ (29 : ℕ) * B ^ (17 : ℕ) * B ^ (29 : ℕ) :=
            mul_le_mul (mul_le_mul (mul_le_mul h16 hJ_le_B29 (by positivity) (by positivity))
              hrg_le_B17 (by positivity) (by positivity)) hX_le_B29 (by positivity) (by positivity)
        _ = B ^ (79 : ℕ) := by ring
    have hmtay_le : (m_tay : ℝ) ≤ 159 * L := by
      have hlog : Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ 79 * L := by
        have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) harg_mtay
        rw [Real.logb_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
      have hpos : 0 ≤ 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) := by
        have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_pos
        have hr1 : (1 : ℝ) ≤ (r_g : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ r_g)
        have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Nat.pow_pos Nat.zero_lt_two : 0 < X)
        have hge1 : (1 : ℝ) ≤ 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by
          have h1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hJ1 hr1) hX1
          linarith
        have hln := Real.logb_nonneg one_lt_two hge1
        linarith
      have hceil := Nat.ceil_lt_add_one hpos
      dsimp only [m_tay]; linarith
    have hqlen_le : (h7QLen m_tay : ℝ) ≤ 161 * L := by
      have h1R : (h7QLen m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast h7QLen_le_add_two m_tay
      linarith
    have hcb_le : (counterBits m_tay : ℝ) ≤ 161 * L := by
      have h1R : (counterBits m_tay : ℝ) ≤ (m_tay : ℝ) + 2 := by exact_mod_cast counterBits_le_add_two m_tay
      linarith
    have h2qlen_le : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 322 * L := by
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 2 * ((m_tay : ℝ) + 2) := by
        exact_mod_cast h7QLen_pow_le m_tay
      linarith
    exact ⟨hqM_le, hqb_le, hc_le, hm_le, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
      hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩
  -- Part 2: ACTUAL ancilla bound using base `B₀ = M / ε`!
  have hanc_bd : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) ≤
      75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε)) := by
    obtain ⟨hqM0, hqb0, _, _, _, _, hqD0, _, _, _, hqlen0, hcb0, _⟩ :=
      hparams_of_base ((M : ℝ) / ε) hMeps2 le_rfl
    have haR : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
    have hL0 : 1 ≤ paperLog ((M : ℝ) / ε) := paperLog_ge_one _
    have hancR : ((h1IdxAnc q_M m_tay q_b q_D a + q_M : ℕ) : ℝ) =
        8 * (h7QLen m_tay : ℝ) + 4 * (counterBits m_tay : ℝ) + 4 * (a : ℝ) +
        5 * (q_M : ℝ) + 4 * (q_b : ℝ) + 8 * (q_D : ℝ) + 39 := by
      exact_mod_cast hanc_eq
    rw [hancR]; linarith only [hqM0, hqb0, hqD0, hqlen0, hcb0, haR, hL0]
  -- Part 1: ACTUAL Clifford+T gate bound on `w_idx.length` using base `B = max 2 (M*(n+1)*S/ε)`!
  refine ⟨?_, hanc_bd⟩
  set B : ℝ := max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hMeps_le_B : (M : ℝ) / ε ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
    have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
      calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
        _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
    exact div_le_div_of_nonneg_right h1 hε0.le
  obtain ⟨hqM_le, hqb_le, _, _, hD_le1, hD_le_B45, hqD_le, hrg_le, hrg_le_B17,
    hmtay_le, hqlen_le, hcb_le, h2qlen_le⟩ := hparams_of_base B hB2 hMeps_le_B
  have hL1 : 1 ≤ L_gate := paperLog_ge_one B
  have hL2B : L_gate ≤ 2 * B := paperLog_le_two_mul hB2
  have hM_le_B : (M : ℝ) ≤ B :=
    ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg M) hε1)).trans hMeps_le_B
  have hS_le_B : (S : ℝ) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hmn : (1 : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hn1
    have h1 : (S : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hmn
    exact ((le_div_iff₀ hε0).mpr (mul_le_of_le_one_right (Nat.cast_nonneg S) hε1)).trans
      (div_le_div_of_nonneg_right h1 hε0.le)
  have hJ_le_B29 : (J : ℝ) ≤ B ^ (29 : ℕ) := by
    have h1 : (J : ℝ) ≤ (K : ℝ) := by
      have : J ≤ K := Nat.le_mul_of_pos_right J (Nat.pow_pos Nat.zero_lt_two)
      exact_mod_cast this
    rw [hK_eq] at h1
    exact h1.trans (hK_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29))
  have hX_le_B29 : (X : ℝ) ≤ B ^ (29 : ℕ) := by
    dsimp only [X]; exact hX_poly.trans (pow_le_pow_left₀ (by positivity) hMeps_le_B 29)
  have hpg_le : (p_g : ℝ) ≤ 95 * L_gate := by
    have hqD_B8 : (q_D : ℝ) ≤ B ^ (8 : ℕ) := by
      have h90 : (90 : ℝ) ≤ B ^ (7 : ℕ) :=
        (by norm_num : (90 : ℝ) ≤ 2 ^ (7 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 7)
      calc (q_D : ℝ) ≤ 45 * (2 * B) := hqD_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 90 * B := by ring
        _ ≤ B ^ (7 : ℕ) * B := mul_le_mul_of_nonneg_right h90 (by linarith only [hB2])
        _ = B ^ (8 : ℕ) := by ring
    have hmtay_B10 : (m_tay : ℝ) ≤ B ^ (10 : ℕ) := by
      have h318 : (318 : ℝ) ≤ B ^ (9 : ℕ) :=
        (by norm_num : (318 : ℝ) ≤ 2 ^ (9 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 9)
      calc (m_tay : ℝ) ≤ 159 * (2 * B) := hmtay_le.trans (mul_le_mul_of_nonneg_left hL2B (by norm_num))
        _ = 318 * B := by ring
        _ ≤ B ^ (9 : ℕ) * B := mul_le_mul_of_nonneg_right h318 (by linarith only [hB2])
        _ = B ^ (10 : ℕ) := by ring
    have harg_pg : 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) ≤ B ^ (94 : ℕ) := by
      have hqD2 : (q_D : ℝ) ^ 2 ≤ B ^ (45 : ℕ) := by
        calc (q_D : ℝ) ^ 2 ≤ (B ^ (8 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_B8 2
          _ = B ^ (16 : ℕ) := by ring
          _ ≤ B ^ (45 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by omega)
      have hqDD : ((q_D ^ 2 + D : ℕ) : ℝ) ≤ B ^ (46 : ℕ) := by
        push_cast
        have hsum : (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := by linarith only [hqD2, hD_le_B45]
        calc (q_D : ℝ) ^ 2 + (D : ℝ) ≤ 2 * B ^ (45 : ℕ) := hsum
          _ ≤ B * B ^ (45 : ℕ) := mul_le_mul_of_nonneg_right hB2 (by positivity)
          _ = B ^ (46 : ℕ) := by ring
      have hMS : (M : ℝ) * (S : ℝ) ≤ B ^ (2 : ℕ) := by
        calc (M : ℝ) * (S : ℝ) ≤ B * B := mul_le_mul hM_le_B hS_le_B (by positivity) (by positivity)
          _ = B ^ (2 : ℕ) := by ring
      have hinner : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2) ≤ B ^ (14 : ℕ) := by
        have h1 : (m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) ≤ B ^ (12 : ℕ) := by
          calc _ ≤ B ^ (10 : ℕ) * B ^ (2 : ℕ) := mul_le_mul hmtay_B10 hMS (by positivity) (by positivity)
            _ = B ^ (12 : ℕ) := by ring
        have h2 : 4 * ((m_tay : ℝ) + 2) ≤ 3 * B ^ (12 : ℕ) := by
          have hB1 : (1 : ℝ) ≤ B := by linarith only [hB2]
          have hB10 : (2 : ℝ) ≤ B ^ (10 : ℕ) := hB2.trans (le_self_pow₀ hB1 (by decide))
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          have h8 : 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := by linarith only [hmtay_B10, hB10]
          have hB12_nn : (0 : ℝ) ≤ B ^ (12 : ℕ) := by positivity
          calc 4 * ((m_tay : ℝ) + 2) ≤ 8 * B ^ (10 : ℕ) := h8
            _ = 2 * 4 * B ^ (10 : ℕ) := by ring
            _ ≤ 2 * B ^ (2 : ℕ) * B ^ (10 : ℕ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2_4 (by norm_num)) (by positivity)
            _ = 2 * B ^ (12 : ℕ) := by ring
            _ ≤ 3 * B ^ (12 : ℕ) := by linarith only [hB12_nn]
        have h4le : (4 : ℝ) * B ^ (12 : ℕ) ≤ B ^ (14 : ℕ) := by
          have hB2_4 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
            (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
          calc 4 * B ^ (12 : ℕ) ≤ B ^ (2 : ℕ) * B ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hB2_4 (by positivity)
            _ = B ^ (14 : ℕ) := by ring
        linarith only [h1, h2, h4le]
      have hmid : 3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          3 * B ^ (60 : ℕ) := by
        have hJr : (J : ℝ) * (r_g : ℝ) ≤ B ^ (46 : ℕ) := by
          calc _ ≤ B ^ (29 : ℕ) * B ^ (17 : ℕ) := mul_le_mul hJ_le_B29 hrg_le_B17 (by positivity) (by positivity)
            _ = B ^ (46 : ℕ) := by ring
        have hprod : (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤ B ^ (60 : ℕ) := by
          calc _ ≤ B ^ (46 : ℕ) * B ^ (14 : ℕ) := mul_le_mul hJr hinner (by positivity) (by positivity)
            _ = B ^ (60 : ℕ) := by ring
        linarith only [hprod]
      have hsum_le : ((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)) ≤
          B ^ (63 : ℕ) := by
        have h46_60 : B ^ (46 : ℕ) ≤ B ^ (60 : ℕ) := pow_le_pow_right₀ (by linarith only [hB2]) (by decide)
        have h4_B3 : (4 : ℝ) ≤ B ^ (3 : ℕ) :=
          (by norm_num : (4 : ℝ) ≤ 2 ^ (3 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 3)
        calc _ ≤ 4 * B ^ (60 : ℕ) := by linarith only [hqDD, h46_60, hmid]
          _ ≤ B ^ (3 : ℕ) * B ^ (60 : ℕ) := mul_le_mul_of_nonneg_right h4_B3 (by positivity)
          _ = B ^ (63 : ℕ) := by ring
      have h4_B2 : (4 : ℝ) ≤ B ^ (2 : ℕ) :=
        (by norm_num : (4 : ℝ) ≤ 2 ^ (2 : ℕ)).trans (pow_le_pow_left₀ (by norm_num) hB2 2)
      calc 4 * (X : ℝ) * _ ≤ B ^ (2 : ℕ) * B ^ (29 : ℕ) * B ^ (63 : ℕ) :=
            mul_le_mul (mul_le_mul h4_B2 hX_le_B29 (by positivity) (by positivity))
              hsum_le (by positivity) (by positivity)
        _ = B ^ (94 : ℕ) := by ring
    have hlog : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 94 * L_gate := by
      have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
      have hpos : 0 < 4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))) := by
        push_cast; positivity
      have h1 := Real.logb_le_logb_of_le (b := 2) one_lt_two hpos harg_pg
      rw [Real.logb_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (logb_two_le_paperLog B) (by norm_num))
    have hceil : (⌈Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊ : ℝ) ≤
        95 * L_gate := by
      by_cases hneg : Real.logb 2 (4 * (X : ℝ) * (((q_D ^ 2 + D : ℕ) : ℝ) +
          3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2)))) ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hneg]; push_cast; linarith only [hL1]
      · have hlt := Nat.ceil_lt_add_one (le_of_not_ge hneg); linarith only [hlt, hlog, hL1]
    dsimp only [p_g]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith only [hL1]) hceil
  -- Bound `fsk.gateCount 2 p_g` and `ctrl2LocalGateCount fsk p_g` by `G_syn`!
  set C_syn : ℝ := max 1 fsk.constC
  set G_syn : ℝ := C_syn * (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg
  have hCsyn1 : 1 ≤ C_syn := le_max_left _ _
  have hGsyn1 : 1 ≤ G_syn := by
    dsimp only [G_syn]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hCsyn1 (one_le_pow₀ (by norm_num)))
      (one_le_pow₀ hL1)
  have hgc_le : ∀ q : ℕ, q ≤ 4 → (fsk.gateCount q p_g : ℝ) ≤ G_syn := fun q hq => by
    have h1 := fsk.gateCount_poly q p_g (le_max_left 1 _)
    have h2q : ((2 : ℝ) ^ q) ≤ 16 :=
      (pow_le_pow_right₀ (by norm_num) hq).trans (by norm_num)
    have hpow : (((2 : ℝ) ^ q) ^ fsk.polyDeg) * (p_g : ℝ) ^ fsk.polyDeg ≤
        (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by
      have ha : ((2 : ℝ) ^ q) ^ fsk.polyDeg ≤ (16 : ℝ) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (by positivity) h2q _
      have hb : (p_g : ℝ) ^ fsk.polyDeg ≤ (95 * L_gate) ^ fsk.polyDeg :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hpg_le _
      calc _ ≤ (16 : ℝ) ^ fsk.polyDeg * (95 * L_gate) ^ fsk.polyDeg :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ = (16 * 95 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by rw [mul_pow, mul_pow]; ring
        _ = (1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg := by norm_num
    calc (fsk.gateCount q p_g : ℝ)
        ≤ fsk.constC * ((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg := h1
      _ = fsk.constC * (((2 : ℝ) ^ q) ^ fsk.polyDeg * (p_g : ℝ) ^ fsk.polyDeg) := by ring
      _ ≤ C_syn * ((1520 : ℝ) ^ fsk.polyDeg * L_gate ^ fsk.polyDeg) :=
          mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)
      _ = G_syn := by ring
  have hgc2 : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn := hgc_le 2 (by omega)
  have hgc4 : (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn := by
    unfold ctrl2LocalGateCount
    rw [Nat.cast_max]
    exact max_le (hgc_le 3 (by omega)) (hgc_le 4 (by omega))
  -- Bound the pieces of `hw_len_nat` in ℝ (explicit monotonicity, zero `nlinarith`!)
  have hMS1 : (1 : ℝ) ≤ (M : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hM1 hS1
  have hL2_ge1 : (1 : ℝ) ≤ L_gate ^ 2 := one_le_pow₀ hL1
  have hL_le_L2 : L_gate ≤ L_gate ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by positivity) hL1
  have hL2_le_L3 : L_gate ^ 2 ≤ L_gate ^ 3 := by
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hL1
  have hS_le_MS : (S : ℝ) ≤ (M : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hM1
  have ha_le_S : (a : ℝ) ≤ (S : ℝ) := by exact_mod_cast haS
  have hL_MS : L_gate ≤ L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hSL : (S : ℝ) ≤ L_gate * ((M : ℝ) * (S : ℝ)) :=
    hS_le_MS.trans (le_mul_of_one_le_left (by positivity) hL1)
  have hGL_MS : L_gate ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hGL2_MS : L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
    calc L_gate ^ 2 ≤ G_syn * L_gate ^ 2 := le_mul_of_one_le_left (by positivity) hGsyn1
      _ ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := le_mul_of_one_le_right (by positivity) hMS1
  have hidxAnc_le : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : idxAncWidth q_M q_b q_D a = a + q_M + q_b + 2 * q_D + 6 := by
      have := ccAncWidth_formula q_b q_D (a + q_M + 1); unfold idxAncWidth; omega
    have h1R : (idxAncWidth q_M q_b q_D a : ℝ) = (a : ℝ) + (q_M : ℝ) + (q_b : ℝ) + 2 * (q_D : ℝ) + 6 := by
      rw [h1]; push_cast; ring
    rw [h1R]; linarith only [ha_le_S, hSL, hqM_le, hqb_le, hqD_le, hL1, hL_MS]
  have hcoreAnc_le : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
      1237 * L_gate * ((M : ℝ) * (S : ℝ)) := by
    have h1 : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) =
        4 * (h7QLen m_tay : ℝ) + 2 * (counterBits m_tay : ℝ) + 2 * (idxAncWidth q_M q_b q_D a : ℝ) + 7 := by
      unfold h7CoreAncCount h6WorkQubits; push_cast; ring
    rw [h1]; linarith only [hqlen_le, hcb_le, hidxAnc_le, hL1, hL_MS]
  have hGcc_le : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
      34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤
      4726 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
    have hsub : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ ((2 ^ q_b : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (2 ^ q_b) 1
    have h1 : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) : ℕ) : ℝ) ≤
        229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast
      have ht1 : (S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate * (S : ℝ) := by
        have h1' : (ctrl2LocalGateCount fsk p_g : ℝ) ≤ G_syn * L_gate :=
          hgc4.trans (le_mul_of_one_le_right (by positivity) hL1)
        calc (S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ)
            ≤ (S : ℝ) * (G_syn * L_gate) := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg S)
          _ = G_syn * L_gate * (S : ℝ) := by ring
      have ht2 : 108 * (q_M : ℝ) + 12 ≤ 228 * G_syn * L_gate * (S : ℝ) := by
        have hGL : L_gate ≤ G_syn * L_gate * (S : ℝ) :=
          (le_mul_of_one_le_left (by positivity) hGsyn1).trans (le_mul_of_one_le_right (by positivity) hS1)
        linarith only [hqM_le, hL1, hGL]
      calc (M : ℝ) * ((S : ℝ) * (ctrl2LocalGateCount fsk p_g : ℝ) + 108 * (q_M : ℝ) + 12)
          ≤ (M : ℝ) * (G_syn * L_gate * (S : ℝ) + 228 * G_syn * L_gate * (S : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2]) (Nat.cast_nonneg M)
        _ = 229 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
    have h2 : ((34 * (2 ^ q_b - 1) * n : ℕ) : ℝ) ≤ 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hsub' : ((2 ^ q_b - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q_b := by push_cast at hsub; exact hsub
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub' (by norm_num)) (Nat.cast_nonneg n)
    have h3 : ((98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) ≤ 4497 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
      push_cast; linarith only [hqD_le, hqb_le, hL1, hGL_MS]
    push_cast at h1 h2 h3 ⊢; linarith only [h1, h2, h3]
  -- Bound the three top-level summands of `w_idx.length`!
  have hw_len_R : (w_idx.length : ℝ) ≤
      (((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) +
       (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) +
       (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)) := by
    have hcast : (w_idx.length : ℝ) ≤ _ := (Nat.cast_le (α := ℝ)).mpr hw_len_nat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hT1 : ((q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D : ℕ) : ℝ) ≤
      2160 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    push_cast
    have hqD2 : (q_D : ℝ) ^ 2 ≤ 2025 * L_gate ^ 2 := by
      calc (q_D : ℝ) ^ 2 ≤ (45 * L_gate) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqD_le 2
        _ = 2025 * L_gate ^ 2 := by ring
    have ha : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) ≤ 2025 * G_syn * L_gate ^ 2 := by
      calc _ ≤ (2025 * L_gate ^ 2) * G_syn := mul_le_mul hqD2 hgc2 (Nat.cast_nonneg _) (by positivity)
        _ = 2025 * G_syn * L_gate ^ 2 := by ring
    have hb : 3 * (q_D : ℝ) ≤ 135 * L_gate := by linarith only [hqD_le]
    have hsum : (q_D : ℝ) ^ 2 * (fsk.gateCount 2 p_g : ℝ) + 3 * (q_D : ℝ) ≤ 2160 * G_syn * L_gate ^ 3 := by
      have hL23 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 3 := mul_le_mul_of_nonneg_left hL2_le_L3 (by positivity)
      have hL13 : L_gate ≤ G_syn * L_gate ^ 3 :=
        (hL_le_L2.trans hL2_le_L3).trans (le_mul_of_one_le_left (by positivity) hGsyn1)
      linarith only [ha, hb, hL23, hL13]
    have hmul : 1 ≤ Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ) := by
      have := one_le_mul_of_one_le_of_one_le hsqrtK_ge1 hMS1; linarith only [this]
    exact hsum.trans (le_mul_of_one_le_right (by positivity) hmul)
  have hT3 : (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12) ≤
      40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12 ≤ 4873 * G_syn * L_gate := by
      have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
        hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
      have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
      linarith only [ha, hb, hqD_le, hL1]
    calc (D : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (q_D : ℝ) + 12)
        ≤ (7800 * L_gate * Real.sqrt (K : ℝ)) * (4873 * G_syn * L_gate) :=
          mul_le_mul hD_le1 hf (by positivity) (by positivity)
      _ = 38009400 * G_syn * (L_gate ^ 2 * Real.sqrt (K : ℝ)) := by ring
      _ ≤ 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hB' : Real.sqrt (K : ℝ) ≤ Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hMS1
          have := mul_le_mul hL2_le_L3 hB' (Real.sqrt_nonneg _) (by positivity)
          linarith only [this]
      _ ≤ 40000000 * G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
          have hnn : 0 ≤ G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by positivity
          have hrew : 38009400 * G_syn * (L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) =
              38009400 * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ))) := by ring
          linarith only [hrew, hnn]
  have hT2 : (J : ℝ) * ((r_g : ℝ) * (3 * ((m_tay : ℝ) *
          (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
              34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28) +
          2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
          54 * (h7QLen m_tay : ℝ) + 8) +
          2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16))) ≤
      (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hA : ((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
        34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
        120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
        31 * (counterBits m_tay : ℝ) + 28 ≤
        43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) + 34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      have hidxG : (idxAncWidth q_M q_b q_D a : ℝ) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
        have hGL : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        have h1 : 132 * L_gate * ((M : ℝ) * (S : ℝ)) ≤ 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by
          calc 132 * L_gate * ((M : ℝ) * (S : ℝ))
              = 132 * (L_gate * ((M : ℝ) * (S : ℝ))) := by ring
            _ ≤ 132 * ((G_syn * L_gate) * ((M : ℝ) * (S : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGL (by positivity)) (by norm_num)
            _ = 132 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) := by ring
        linarith only [hidxAnc_le, h1]
      linarith only [hGcc_le, hqlen_le, hidxG, hcb_le, hGL_MS, hL1]
    have hB_term : (m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) ≤
        6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      calc (m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
            34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
            120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
            31 * (counterBits m_tay : ℝ) + 28)
          ≤ (159 * L_gate) * (43323 * G_syn * L_gate * ((M : ℝ) * (S : ℝ)) +
              34 * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ)) :=
            mul_le_mul hmtay_le hA (by positivity) (by positivity)
        _ = 6888357 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
              5406 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by ring
    have hC_term : 2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) ≤
        11206244 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hf : (fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12 ≤ 17401 * G_syn * L_gate := by
        have ha : (fsk.gateCount 2 p_g : ℝ) ≤ G_syn * L_gate :=
          hgc2.trans (le_mul_of_one_le_right (by positivity) hL1)
        have hb : L_gate ≤ G_syn * L_gate := le_mul_of_one_le_left (by positivity) hGsyn1
        linarith only [ha, hb, hqlen_le, hL1]
      have h1 : ((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12) ≤
          (322 * L_gate) * (17401 * G_syn * L_gate) :=
        mul_le_mul h2qlen_le hf (by positivity) (by positivity)
      have h2 : 2 * ((322 * L_gate) * (17401 * G_syn * L_gate)) = 11206244 * (G_syn * L_gate ^ 2) := by ring
      have h3 : G_syn * L_gate ^ 2 ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
        le_mul_of_one_le_right (by positivity) hMS1
      linarith only [h1, h2, h3]
    have hD_term : 54 * (h7QLen m_tay : ℝ) + 8 ≤ 8702 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hL12 : L_gate ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL_le_L2.trans hGL2_MS
      linarith only [hqlen_le, hL1, hL12]
    have hE_term : 2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        267224 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
      have hcoreG : (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) ≤
          1237 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := by
        have h1 : L_gate * ((M : ℝ) * (S : ℝ)) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) :=
          mul_le_mul_of_nonneg_right (hL_le_L2.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
        linarith only [hcoreAnc_le, h1]
      have h12 : (1 : ℝ) ≤ G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) := hL1.trans (hL_le_L2.trans hGL2_MS)
      linarith only [hcoreG, h12]
    have hinner_tot : 3 * ((m_tay : ℝ) * (((M * (S * ctrl2LocalGateCount fsk p_g + 108 * q_M + 12) +
          34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 : ℕ) : ℝ) +
          120 * (h7QLen m_tay : ℝ) + 108 * (idxAncWidth q_M q_b q_D a : ℝ) +
          31 * (counterBits m_tay : ℝ) + 28) +
        2 * (((2 ^ h7QLen m_tay : ℕ) : ℝ) * ((fsk.gateCount 2 p_g : ℝ) + 108 * (h7QLen m_tay : ℝ) + 12)) +
        54 * (h7QLen m_tay : ℝ) + 8) +
        2 * (108 * (h7CoreAncCount m_tay (idxAncWidth q_M q_b q_D a) : ℝ) + 16) ≤
        54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) + 16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ) := by
      linarith only [hB_term, hC_term, hD_term, hE_term]
    have hrg_mul := mul_le_mul hrg_le hinner_tot (by positivity) (by positivity)
    have hJ_mul := mul_le_mul_of_nonneg_left hrg_mul hJ_posR.le
    have hJ2qb : (J : ℝ) * ((2 ^ q_b : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast rfl
    have hJ_rhs : (J : ℝ) * ((31201 * L_gate) *
        (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
          16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) ≤
        (2 : ℝ) ^ (41 : ℕ) * G_syn * L_gate ^ 3 *
          ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
      have hexp : (J : ℝ) * ((31201 * L_gate) *
          (54577133 * G_syn * L_gate ^ 2 * ((M : ℝ) * (S : ℝ)) +
            16218 * L_gate * ((2 ^ q_b : ℕ) : ℝ) * (n : ℝ))) =
          (31201 * 54577133 : ℝ) * (G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ)))) +
          (31201 * 16218 : ℝ) * (L_gate ^ 2 * ((K : ℝ) * (n : ℝ))) := by
        rw [← hJ2qb]; ring
      rw [hexp]
      have h1 : G_syn * L_gate ^ 3 * ((J : ℝ) * ((M : ℝ) * (S : ℝ))) ≤
          G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_le_sqrtK (by positivity)) (by positivity)
      have h2 : L_gate ^ 2 * ((K : ℝ) * (n : ℝ)) ≤ G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hL2_le_L3.trans (le_mul_of_one_le_left (by positivity) hGsyn1)) (by positivity)
      have hc1 : (31201 * 54577133 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      have hc2 : (31201 * 16218 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
      calc _ ≤ (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * (Real.sqrt (K : ℝ) * ((M : ℝ) * (S : ℝ)))) +
            (2 : ℝ) ^ (41 : ℕ) * (G_syn * L_gate ^ 3 * ((K : ℝ) * (n : ℝ))) :=
          add_le_add
            (mul_le_mul hc1 h1 (by positivity) (by positivity))
            (mul_le_mul hc2 h2 (by positivity) (by positivity))
        _ = _ := by ring
    exact hJ_mul.trans hJ_rhs
  have hsum_all : (w_idx.length : ℝ) ≤
      ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000) * G_syn * L_gate ^ 3 *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) := by
    have hpad : (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * (Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) ≤
        (2160 + 40000000 : ℝ) * (G_syn * L_gate ^ 3) * ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    linarith only [hw_len_R, hT1, hT2, hT3, hpad]
  have hnum : ((2 : ℝ) ^ (41 : ℕ) + 2160 + 40000000 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ) := by norm_num
  have hrew : (2 : ℝ) ^ (42 : ℕ) * G_syn * L_gate ^ 3 *
      ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) =
      (2 : ℝ) ^ (42 : ℕ) * C_syn * (1520 : ℝ) ^ fsk.polyDeg *
        ((K : ℝ) * (n : ℝ) + Real.sqrt (K : ℝ) * (M : ℝ) * (S : ℝ)) * L_gate ^ (fsk.polyDeg + 3) := by
    dsimp only [G_syn]; rw [pow_add]; ring
  rw [← hrew]
  exact hsum_all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (by positivity)) (by positivity))
    (by positivity))

/-- **Realized Peeling Level Sampler (`RealizedLevelSampler`):**
    Bundles ONE concrete shared Clifford+T word `w_idx` (serving all `i : Fin M`) + its address-wrapped
    words `w_at i`, exact unitary realizations `V_real i = reindexMat e_s (evalCliffordTWord (w_at i))`,
    genuine realized-vs-ideal TV bound `≤ 1 / (2 * X_l)`, coupled readout `hcouple`, exact (`scale = 1, error = 0`)
    Clifford+T effect block encodings reusing `w_at i`, AND actual gate/ancilla bounds directly on
    `w_idx.length` and `w_anc`! -/
structure RealizedLevelSampler {n M a S : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ) (k_q j l : ℕ) where
  N_idx : ℕ
  w_anc : ℕ
  q_D : ℕ
  q_M : ℕ
  hqM_eq : q_M = Nat.clog 2 M
  w_idx : List (CliffordTGate N_idx)
  w_at : Fin M → List (CliffordTGate N_idx)
  hw_at_len : ∀ i, (w_at i).length ≤ w_idx.length + 12 * q_M
  e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin (peelingK M k_q j l) → QubitVec n) ≃ QubitVec N_idx
  yEmb : Fin q_D ↪ Fin N_idx
  hyEmb : ∀ av y xs r, e_s ((av, y), xs) (yEmb r) = (qubitVecEquivFin q_D).symm y r
  V_real : Fin M → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × (Fin (peelingK M k_q j l) → QubitVec n))
      ((QubitVec w_anc × Fin (2 ^ q_D)) × (Fin (peelingK M k_q j l) → QubitVec n)) ℂ
  hV_eq : ∀ i, V_real i = reindexMat e_s (evalCliffordTWord (w_at i))
  hV_u : ∀ i, V_real i ∈ Matrix.unitaryGroup
      ((QubitVec w_anc × Fin (2 ^ q_D)) × (Fin (peelingK M k_q j l) → QubitVec n)) ℂ
  z : Fin (2 ^ q_D) → ℝ
  htv_ideal : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
    let m_w := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (peelingK M k_q j l : ℝ)⌉₊
    let c_w := 1 + peelingAExp M l
    ∃ hD_ge : c_w * m_w ≤ 2 ^ q_D,
      tvDist ((samplerPOVM (V_real i) (hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j l))
        ((samplerPOVM (idealPhaseUnitary (K := peelingK M k_q j l) (O i) m_w c_w (2 ^ q_D)
            (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O i) (Nat.pow_pos Nat.zero_lt_two) (by dsimp only [c_w]; omega) hD_ge)).measure
          (ρ ⊗ᴹ^ peelingK M k_q j l)) ≤ 1 / (2 * (peelingX M l : ℝ))
  hcouple : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
    ∃ π : ProbDistribution (Fin (2 ^ q_D) × (Fin (peelingK M k_q j l) → QubitVec n)),
      probMap Prod.fst π = (samplerPOVM (V_real i) (hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j l) ∧
      probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
      probEvent π (fun p => 1 / (2 * Real.sqrt (peelingK M k_q j l : ℝ)) <
          |z p.1 - copyAvgEig (peelingK M k_q j l) (O i) p.2|) ≤ 1 / (peelingX M l : ℝ)
  heffect : ∀ (i : Fin M) (b_acc : ℕ) (acc : Fin (2 ^ q_D) → ℕ) (_hacc : ∀ y, acc y ≤ 2 ^ b_acc)
      (flipOnReject : Bool),
    let w_eff := compiledEffectWord (b_acc := b_acc) yEmb (w_at i) acc flipOnReject
    let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
    let E_mat := (compiledEffect (M := 1) (b := b_acc) (fun _ => V_real i) (fun _ => hV_u i)
      (fun _ => acc) 0).mat
    w_eff.length ≤ 2 * (w_at i).length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
    effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
    IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0
  hgate_actual : (w_idx.length : ℝ) ≤
    (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
      ((peelingK M k_q j l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M k_q j l : ℝ) * (M : ℝ) * (S : ℝ)) *
      (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3)
  haux_actual : (w_anc : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))

/-- Helper to transport a realized sampler along `K₁ = K₂` cleanly by `rfl` without unfolding `let`s. -/
private def transportRealizedLevelSampler {n M a S k_q j l N_idx w_anc q_D q_M K₁ : ℕ} {ε : ℝ}
    (fsk : FiniteSynthSpec) (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hK : K₁ = peelingK M k_q j l)
    (hqM_eq : q_M = Nat.clog 2 M)
    (w_idx : List (CliffordTGate N_idx))
    (w_at : Fin M → List (CliffordTGate N_idx))
    (hw_at_len : ∀ i, (w_at i).length ≤ w_idx.length + 12 * q_M)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × (Fin K₁ → QubitVec n) ≃ QubitVec N_idx)
    (yEmb : Fin q_D ↪ Fin N_idx)
    (hyEmb : ∀ av y xs r, e_s ((av, y), xs) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (z : Fin (2 ^ q_D) → ℝ)
    (hD_ge : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) ≤ 2 ^ q_D)
    (htv : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      tvDist ((samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁))
        ((samplerPOVM (idealPhaseUnitary (K := K₁) (O i)
            (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K₁ : ℝ)⌉₊) (1 + peelingAExp M l) (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (K := K₁) (O i) (Nat.pow_pos Nat.zero_lt_two) (by omega) hD_ge)).measure
          (ρ ⊗ᴹ^ K₁)) ≤ 1 / (2 * (peelingX M l : ℝ)))
    (hcp : ∀ (ρ : MState (QubitVec n)) (i : Fin M),
      ∃ π : ProbDistribution (Fin (2 ^ q_D) × (Fin K₁ → QubitVec n)),
        probMap Prod.fst π = (samplerPOVM (reindexMat e_s (evalCliffordTWord (w_at i)))
          (reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i)))).measure (ρ ⊗ᴹ^ K₁) ∧
        probMap Prod.snd π = probProdPi (fun _ => spectralLaw (O i) ρ) ∧
        probEvent π (fun p => 1 / (2 * Real.sqrt (K₁ : ℝ)) <
            |z p.1 - copyAvgEig K₁ (O i) p.2|) ≤ 1 / (peelingX M l : ℝ))
    (heff : ∀ (i : Fin M) (b_acc : ℕ) (acc : Fin (2 ^ q_D) → ℕ) (_hacc : ∀ y, acc y ≤ 2 ^ b_acc)
        (flipOnReject : Bool),
      let V_i := reindexMat e_s (evalCliffordTWord (w_at i))
      let hV_i := reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
      let w_eff := compiledEffectWord (b_acc := b_acc) yEmb (w_at i) acc flipOnReject
      let U_eff := reindexMat (effSplitEquiv (b_acc := b_acc) e_s) (evalCliffordTWord w_eff)
      let E_mat := (compiledEffect (M := 1) (b := b_acc) (fun _ => V_i) (fun _ => hV_i) (fun _ => acc) 0).mat
      w_eff.length ≤ 2 * (w_at i).length + 2 * b_acc + 2 ^ q_D * (108 * q_D + 120 * b_acc + 51) ∧
      effExtraWidth q_D b_acc = 3 * b_acc + q_D + 6 ∧
      IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0)
    (hgate : (w_idx.length : ℝ) ≤
      (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        ((K₁ : ℝ) * (n : ℝ) + Real.sqrt (K₁ : ℝ) * (M : ℝ) * (S : ℝ)) *
        (paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))) ^ (fsk.polyDeg + 3))
    (haux : (w_anc : ℝ) ≤ 75 * ((S : ℝ) + 450 * paperLog ((M : ℝ) / ε))) :
    RealizedLevelSampler (ε := ε) fsk C O k_q j l := by
  cases hK
  exact {
    N_idx := N_idx
    w_anc := w_anc
    q_D := q_D
    q_M := q_M
    hqM_eq := hqM_eq
    w_idx := w_idx
    w_at := w_at
    hw_at_len := hw_at_len
    e_s := e_s
    yEmb := yEmb
    hyEmb := hyEmb
    V_real := fun i => reindexMat e_s (evalCliffordTWord (w_at i))
    hV_eq := fun _ => rfl
    hV_u := fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    z := z
    htv_ideal := fun ρ i => ⟨hD_ge, htv ρ i⟩
    hcouple := hcp
    heffect := heff
    hgate_actual := hgate
    haux_actual := haux
  }

/-- Construct a concrete state-independent `RealizedLevelSampler` at peeling level `(k_q, j)`
    directly from `C : Fin M → LocalGateCircuitDesc a n S` (ZERO dependence on `ρ`!). -/
theorem compiled_peeling_level_sampler_realized {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (fsk : FiniteSynthSpec)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (j : Fin (peelingLevels ε)) :
    Nonempty (RealizedLevelSampler (ε := ε) fsk C O k_q j.val (peelingLevels ε - 1 - j.val)) := by
  set l : ℕ := peelingLevels ε - 1 - j.val
  set kExp : ℕ := peelingKExp M k_q j.val l
  set xExp : ℕ := peelingAExp M l
  have hk1 : 1 ≤ kExp := le_max_left _ _
  have hx1 : 1 ≤ xExp := by dsimp only [xExp, peelingAExp]; omega
  have hpoly := peeling_polyK_bounds hM hε0 hε1 hMeps2 j.isLt hkq (kq_le_peelingAExp hkq_le l)
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp hx1 C O hO_norm hO_zb
  have hasymp := lem_compiled_indexed_projective_phase_asymptotic fsk kExp xExp hM haS hS hk1 hx1
    hε0 hε1 hMeps2 hpoly.1 hpoly.2 C O hO_norm hO_zb
  set q_M : ℕ := Nat.clog 2 M
  have hqM : M ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) M
  set q_J : ℕ := kExp / 2
  set q_b : ℕ := kExp - kExp / 2
  set J_g : ℕ := 2 ^ q_J
  set K_raw : ℕ := J_g * 2 ^ q_b
  set c_win : ℕ := 1 + xExp
  set m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊
  set q_D : ℕ := Nat.clog 2 (c_win * m_win)
  set D_val : ℕ := 2 ^ q_D
  set s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K_raw : ℝ)⌉₊
  set r_g : ℕ := max 1 ⌈2 * ((D_val : ℝ) / (J_g : ℝ))⌉₊
  set m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J_g : ℝ) * (r_g : ℝ) * ((2 ^ xExp : ℕ) : ℝ))⌉₊
  set p_g : ℕ := max 1 ⌈Real.logb 2 (4 * ((2 ^ xExp : ℕ) : ℝ) *
    (((q_D ^ 2 + D_val : ℕ) : ℝ) +
      3 * (J_g : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((M : ℝ) * (S : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
  have hK_eq : K_raw = peelingK M k_q j.val l := by
    change K_raw = 2 ^ kExp; exact hmain.1
  have hD_ge_raw : (1 + peelingAExp M l) * (2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K_raw : ℝ)⌉₊) ≤ 2 ^ q_D :=
    Nat.le_pow_clog (by norm_num) _
  exact ⟨transportRealizedLevelSampler fsk C O hK_eq rfl
    (compiledIndexedPhaseSamplerWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C)
    (fun i => compiledIndexedPhaseSamplerAtWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C i)
    hmain.2.2.1
    (h1IdxSplitEquiv q_M J_g q_b m_tay q_D a n)
    (h1IdxJRegEmb q_M J_g q_b m_tay q_D a n)
    (fun av y xs r => h1IdxSplitEquiv_jReg q_M J_g q_b m_tay q_D a n av y xs r)
    (dyadicPhase s_dyad (2 ^ q_D))
    hD_ge_raw
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).1)
    (fun ρ i => (hmain.2.2.2.2.2 i ρ).2)
    (fun i b_acc acc hacc flipOnReject =>
      evalCliffordTWord_compiledIndexedEffectWord (J := J_g) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
        fsk p_g q_M hqM m_win c_win r_g C i b_acc acc hacc flipOnReject)
    hasymp.1
    hasymp.2⟩

/-- Stage-level fresh protocol assembled directly from a `RealizedLevelSampler`. -/
private def realizedFreshStageProto {n M a S k_q j l B_f : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (q X : ℕ) (hq2 : 2 ≤ q) (hXM : M ≤ X) (hX2 : 2 ≤ X)
    (hB : 1 * peelingK M k_q j l ≤ B_f)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (S_lvl : RealizedLevelSampler (ε := ε) fsk C O k_q j l)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M)
    (fresh : FreshL2EngineSpec) :
    AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f :=
  let E := fun i => compiledEffect (b := 0) S_lvl.V_real S_lvl.hV_u (stageAccTable S_lvl.z p_mid Δ k σ) i
  let hE_bd := fun i => compiledEffect_bounds S_lvl.V_real S_lvl.hV_u
    (stageAccTable S_lvl.z p_mid Δ k σ) (stageAccTable_le_one S_lvl.z p_mid Δ k σ) i
  let hop := effect_half_op_bounds E (fun i => (hE_bd i).1) (fun i => (hE_bd i).2)
  let eng := fresh.run hM (fun i => (1 / 2 : ℝ) • E i) (fun i => (1 / 4 : ℝ) • E i)
    (fun i => (hop i).2.2.1) (fun i => (hop i).2.2.2)
    (X := (X : ℝ)) (η := 1 / (64 * (q : ℝ))) (γ := 1)
    (by exact_mod_cast hXM) (by exact_mod_cast hX2)
    (by have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega); positivity)
    (by have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        rw [div_le_one (by linarith)]; linarith)
    zero_lt_one le_rfl
  protoLiftBlock (peelingK M k_q j l) hB (protoMapOut (nextPeelingSigns σ) eng.proto)

/-- Stage-level retained protocol assembled directly from a `RealizedLevelSampler` + certified `thm_keep`. -/
private def realizedRetainedStageProto {n M a S j l B_r : ℕ} {ε : ℝ}
    (X : ℕ)
    (hB : (Nat.ceil (1 + 65536 * (keepStepsSpec (X : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (X : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) * peelingK M 1 j l ≤ B_r)
    {fsk : FiniteSynthSpec} {C : Fin M → LocalGateCircuitDesc a n S}
    {O : Fin M → HermitianMat (QubitVec n) ℂ}
    (S_lvl : RealizedLevelSampler (ε := ε) fsk C O 1 j l)
    (p_mid : Fin M → ℝ) (Δ : ℝ) (k : ℕ) (σ : PeelingSigns M) :
    (Fin (keepStepsSpec (X : ℝ)) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
  let η : ℝ := 1 / (64 * ((2 : ℕ) : ℝ))
  let T := keepStepsSpec (X : ℝ)
  let h_avg := Nat.ceil (20 * (T : ℝ) / η)
  let B_blk := Nat.ceil (1 + 65536 * (T : ℝ))
  let b_star := min (4 * Real.sqrt 4096 / η) (2 * Real.sqrt 4096 * (M : ℝ) * (X : ℝ))
  let N_cnt := keepCounterCutoffSpec T b_star
  let R := fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) S_lvl.V_real S_lvl.hV_u
    (stageAccTable S_lvl.z p_mid Δ k σ) i
  seededLiftBlock (peelingK M 1 j l) hB (keepSeedStageProto h_avg B_blk T N_cnt R b_star σ)

/-- **Proposition H.3 (Fully Realized Single-Pass Peeling from Input Circuits — Item 05 Headline):**
    Takes certified `S`-gate local circuit descriptions `C : Fin M → LocalGateCircuitDesc a n S`
    (with certified evaluator `evalLocalCircuit`), compiles ONE shared address-indexed Clifford+T
    sampler per peeling level, reuses THOSE EXACT realized effects across ALL levels and ALL adaptive
    stages for both Fresh (`q = 2^k_q`) and Retained (`q = 2`) single-pass peeling, carries ALL
    compilation errors through the complete adaptive history to final failure `≤ 1 / (10 M^2)`, and
    proves ACTUAL gate (`Õ(M^2 S / ε + M n / ε^2)`) and ancilla bounds directly on `w_idx.length`
    and `w_anc`! -/
theorem prop_single_pass_peeling_of_realized_circuits {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (fsk : FiniteSynthSpec)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat)
    (fresh : FreshL2EngineSpec) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    -- (1) Fresh single-pass peeling on realized Clifford+T samplers (reusing exact realized effects!)
    (∃ (S_f : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val))
      (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_f j).yEmb ((S_f j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_f j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_f j).V_real (S_f j).hV_u
          (stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    -- (2) Retained (`q = 2`) single-pass peeling on realized Clifford+T samplers + ACTUAL gate/ancilla bounds!
    (∃ (S_r : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O 1 j.val (J - 1 - j.val))
      (B_r S_seed : ℕ)
      (P_r : (Fin S_seed → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M 1 (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_r j).yEmb ((S_r j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_r j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
          (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_seed → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + ((S_r j).w_anc : ℝ) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          (((S_r j).w_idx.length : ℕ) : ℝ) ≤
        max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (fsk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) := by
  intro J q L_gate
  have h1_le_max : 2 ^ 1 ≤ max 2 M := by omega
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hkq
    simpa [q] using this
  let S_f : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O k_q j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε0 hε1 hMeps2 hkq hkq_le
      fsk C O hO_norm hO_zb j)
  let S_r : (j : Fin J) → RealizedLevelSampler (ε := ε) fsk C O 1 j.val (J - 1 - j.val) :=
    fun j => Classical.choice (compiled_peeling_level_sampler_realized hM haS hS hε0 hε1 hMeps2 le_rfl h1_le_max
      fsk C O hO_norm hO_zb j)
  -- (1) Fresh protocol assembly directly from `S_f`
  let B_f : ℕ := Finset.univ.sup (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val))
  have hBf_ge : ∀ j : Fin J, 1 * peelingK M k_q j.val (J - 1 - j.val) ≤ B_f := fun j => by
    rw [one_mul]; exact Finset.le_sup (f := fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let stageF : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M k_q (J - 1 - j.val)) → PeelingSigns M →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist k σ =>
    realizedFreshStageProto hM q (peelingX M (J - 1 - j.val)) hq2
      (peelingX_ge_bounds M (J - 1 - j.val)).2.2
      (by have := (peelingX_ge_bounds M (J - 1 - j.val)).2.1; omega)
      (hBf_ge j) (S_f j) (peelingMidAt j.val hist)
      (peelingDelta M k_q j.val (J - 1 - j.val)) k.val σ fresh
  let lvlF : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_f := fun j hist =>
    protoIterStage (fun _ => true) (peelingStages M k_q (J - 1 - j.val)) (stageF j hist)
  let P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f :=
    protoIterLevels J lvlF
  obtain ⟨hf_b, hf_c, _⟩ := peeling_fresh_resource_bounds hM hε0 hε1 hMeps2 hkq hkq_le fresh.hC_fresh
  have hlogq_pos : 0 < Real.logb 2 (q : ℝ) := by
    dsimp only [q]; push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    exact Nat.cast_pos.mpr (by omega)
  have hFresh_part :
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_f j).yEmb ((S_f j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_f j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_f j).V_real (S_f j).hV_u
          (stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * fresh.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
    refine ⟨fun j hist k σ i flipOnReject => ?_, ?_, ?_, ?_⟩
    · exact ((S_f j).heffect i 0 _ (stageAccTable_le_one _ _ _ _ _ i) flipOnReject).2.2
    · refine nat_sup_cast_le (fun j : Fin J => peelingK M k_q j.val (J - 1 - j.val)) ?_ hf_b
      have : 0 ≤ paperLog (M : ℝ) := (paperLog_ge_one _).trans' zero_le_one; positivity
    · intro tr
      refine (transcriptCopies_protoIterLevels_real_le J lvlF
        (fun j => (peelingStages M k_q (J - 1 - j.val) : ℝ) *
          (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun j hist tr_lvl => ?_) tr).trans hf_c
      have hst := transcriptCopies_protoIterStage_real_le (fun _ => true)
        (peelingStages M k_q (J - 1 - j.val)) (stageF j hist)
        (fun _ => (fresh.C_fresh * (64 * (q : ℝ)) ^ 2 * (paperLog (peelingX M (J - 1 - j.val) : ℝ)) ^ 3) *
          (peelingK M k_q j.val (J - 1 - j.val) : ℝ))
        (fun k σ tr_st => by
          dsimp only [stageF, realizedFreshStageProto] at tr_st ⊢
          refine transcriptCopies_protoLiftBlock_real_le _ (hBf_ge j) _ ?_ tr_st
          refine transcriptCopies_protoMapOut_real_le _ _ fun tr_e => ?_
          have h1 := (fresh.run hM _ _ _ _ (X := (peelingX M (J - 1 - j.val) : ℝ))
            (η := 1 / (64 * (q : ℝ))) (γ := 1) _ _ _ _ _ _).hcopies tr_e
          have hinv : (1 * (1 / (64 * (q : ℝ))))⁻¹ ^ 2 = (64 * (q : ℝ)) ^ 2 := by
            rw [one_mul, one_div, inv_inv]
          rwa [hinv] at h1) tr_lvl
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hst
    · intro ρ
      let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_f j).q_D)) := fun j i =>
        (samplerPOVM ((S_f j).V_real i) ((S_f j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M k_q j.val (J - 1 - j.val))
      let stageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
          Fin (peelingStages M k_q (J - 1 - j.val)) →
          PeelingSigns M → ProbDistribution (PeelingSigns M) := fun j hist k σ =>
        AdaptiveBatchProtocol.protocolLaw (stageF j hist k σ) ρ
      have hlaw_eq : AdaptiveBatchProtocol.protocolLaw P_f ρ =
          pathLaw J (fun j hist => markovChainLaw (fun _ => true)
            (peelingStages M k_q (J - 1 - j.val)) (stageK j hist)) := by
        unfold P_f lvlF AdaptiveBatchProtocol.protocolLaw
        rw [outputLaw_protoIterLevels]
        congr 1; funext j hist; rw [outputLaw_protoIterStage]; rfl
      rw [hlaw_eq]
      refine peeling_multi_level_fail_le hM hε0 hkq (fun j => kq_le_peelingAExp hkq_le _)
        ρ O hO_norm (fun j => Fin (2 ^ (S_f j).q_D)) p_read (fun j => (S_f j).z)
        (fun j => (S_f j).hcouple ρ) stageK ?_
      intro j hist k σ
      dsimp only
      let l : ℕ := J - 1 - j.val
      have hw := peelingLevels_width_bounds hε0 j.isLt
      have hX_bd := peelingX_ge_bounds M l
      have hK_bd := peelingK_bounds hε0 j.isLt hkq (kq_le_peelingAExp hkq_le l)
      dsimp only [stageK, stageF, realizedFreshStageProto]
      rw [protocolLaw_protoLiftBlock]
      unfold AdaptiveBatchProtocol.protocolLaw AdaptiveBatchProtocol.outputLaw
      rw [probExpect_map, probExpect_transcriptLaw_protoMapOut
        (h := fun s => stagePotential (p_read j) (S_f j).z (peelingMidAt j.val hist)
          (peelingDelta M k_q j.val l) (k.val + 1) (signsToReal s))]
      exact (mistake_contraction_step_fresh hM hw.2.1 hw.2.2 hq2 hX_bd.2.1 hX_bd.2.2 hK_bd.2.1
        ρ O hO_norm (p_read j) (S_f j).z ((S_f j).hcouple ρ) (peelingMidAt j.val hist) k.val σ _
        (fun i => (compiledEffect_bounds (S_f j).V_real (S_f j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
        (fun i => (compiledEffect_bounds (S_f j).V_real (S_f j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
        (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_f j).V_real (S_f j).hV_u _ _ _ _ _ _ i) _).2
  -- (2) Retained (`q = 2`) protocol assembly directly from `S_r` + certified `thm_keep`
  let B_r : ℕ := Finset.univ.sup (fun j : Fin J =>
    (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
      Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
      peelingK M 1 j.val (J - 1 - j.val))
  have hBr_ge : ∀ j : Fin J,
      (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val) ≤ B_r :=
    fun j => Finset.le_sup (f := fun j : Fin J =>
      (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
        Nat.ceil (20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
        peelingK M 1 j.val (J - 1 - j.val)) (Finset.mem_univ j)
  let S_of : Fin J → ℕ := fun j =>
    mulSeeds (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ)) (peelingStages M 1 (J - 1 - j.val))
  let S_seed : ℕ := sumSeeds J S_of
  let stageR : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      Fin (peelingStages M 1 (J - 1 - j.val)) → PeelingSigns M →
      (Fin (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ)) → ℝ) →
      AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r :=
    fun j hist k σ =>
      realizedRetainedStageProto (peelingX M (J - 1 - j.val)) (hBr_ge j)
        (S_r j) (peelingMidAt j.val hist) (peelingDelta M 1 j.val (J - 1 - j.val)) k.val σ
  have hstageR_meas : ∀ j hist k σ (ρ : MState (QubitVec n)) (σ' : PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (stageR j hist k σ u) ρ σ' : ℝ)) :=
    fun j hist k σ ρ σ' => seededLiftBlock_meas _ (hBr_ge j) _ (keepSeedStageProto_meas _ _ _ _ _ _ _) ρ σ'
  let lvlR : (j : Fin J) → (Fin j.val → PeelingSigns M) →
      (Fin (S_of j) → ℝ) → AdaptiveBatchProtocol (QubitVec n) (PeelingSigns M) B_r := fun j hist =>
    seededIterStage (fun _ => true) (peelingStages M 1 (J - 1 - j.val)) (stageR j hist)
  have hlvlR_meas : ∀ j hist (ρ : MState (QubitVec n)) (σ' : PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (lvlR j hist u) ρ σ' : ℝ)) :=
    fun j hist => seededIterStage_meas _ _ _ (hstageR_meas j hist)
  let P_r : (Fin S_seed → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r :=
    seededIterLevels J S_of lvlR
  have hmeas_r : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
      Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ)) :=
    seededIterLevels_meas J S_of lvlR hlvlR_meas
  obtain ⟨hr_b, hr_c, hr_q⟩ := peeling_retained_resource_bounds hM hS hε0 hε1 hMeps2
  have hRetained_part :
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M 1 (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_r j).yEmb ((S_r j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_r j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
          (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_seed → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + ((S_r j).w_anc : ℝ) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          (((S_r j).w_idx.length : ℕ) : ℝ) ≤
        max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (fsk.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas_r ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2)) := by
    refine ⟨fun j hist k σ i flipOnReject => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((S_r j).heffect i 0 _ (stageAccTable_le_one _ _ _ _ _ i) flipOnReject).2.2
    · refine nat_sup_cast_le _ (by have := paperLog_ge_one (M : ℝ); positivity) fun j => ?_
      set l := J - 1 - j.val
      have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
      have hh : (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
          1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
        rw [h128]; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
      have hB' : (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
          2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
        (Nat.cast_nonneg (peelingK M 1 j.val l))
      have hrew : (((Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) *
          Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ))))) *
          peelingK M 1 j.val l : ℕ) : ℝ) =
          (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
          (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) *
          (peelingK M 1 j.val l : ℝ) := by push_cast; ring
      rw [hrew]; exact hmul.trans (hr_b j)
    · intro u tr
      refine (seededIterLevels_copies_real_le J S_of lvlR
        (fun j => (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          (1 + 20 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M (J - 1 - j.val) : ℝ) : ℝ)) *
          (peelingK M 1 j.val (J - 1 - j.val) : ℝ))
        (fun j hist u_lvl tr_lvl => ?_) u tr).trans hr_c
      set l := J - 1 - j.val
      have hst := seededIterStage_copies_real_le (fun _ => true) (peelingStages M 1 l) (stageR j hist)
        (fun _ => (1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ)) *
          (2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) * (peelingK M 1 j.val l : ℝ))
        (fun k σ u_st tr_st => by
          dsimp only [stageR, realizedRetainedStageProto] at tr_st ⊢
          have h1 := transcriptCopies_protoLiftBlock_real_le _ (hBr_ge j) _
            (keepSeedStageProto_copies_real_le _ _ _ _ _ _ σ u_st) tr_st
          have h128 : (1 / (64 * ((2 : ℕ) : ℝ)) : ℝ) = (1 / 128 : ℝ) := by norm_num
          have hh : (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) ≤
              1 + 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ) := by
            rw [h128]; linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / 128 : ℝ))]
          have hB' : (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) ≤
              2 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) := by
            linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ))]
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hh hB' (Nat.cast_nonneg _) (by positivity))
            (Nat.cast_nonneg (peelingK M 1 j.val l))
          refine h1.trans ?_
          linarith [show (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) *
              (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
              (peelingK M 1 j.val l : ℝ) =
              (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))) : ℝ) *
              (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)) : ℝ) *
              (peelingK M 1 j.val l : ℝ) by ring]) u_lvl tr_lvl
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using hst
    · intro j l P_comp
      have haux := (S_r j).haux_actual
      have hqj := hr_q j
      dsimp only [P_comp, l, J] at haux hqj ⊢
      linarith only [hqj, haux]
    · -- ACTUAL summed Clifford+T gate bound directly on `(S_r j).w_idx.length`!
      have hL_ge1 : 1 ≤ L_gate := paperLog_ge_one _
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      have hMeps_le_base : (M : ℝ) / ε ≤ max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε) := by
        refine le_trans ?_ (le_max_right _ _)
        have hns : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (S : ℝ) := one_le_mul_of_one_le_of_one_le hn1 hS1
        have h1 : (M : ℝ) ≤ (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by
          calc (M : ℝ) = (M : ℝ) * 1 := (mul_one _).symm
            _ ≤ (M : ℝ) * (((n + 1 : ℕ) : ℝ) * (S : ℝ)) := mul_le_mul_of_nonneg_left hns (by positivity)
            _ = (M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) := by ring
        exact div_le_div_of_nonneg_right h1 hε0.le
      have hPLM_le : paperLog (M : ℝ) ≤ L_gate := by
        unfold paperLog L_gate
        refine max_le_max_left 1 (Real.logb_le_logb_of_le one_lt_two (by linarith) ?_)
        exact ((le_div_iff₀ hε0).mpr (by nlinarith)).trans hMeps_le_base
      let a₀ : ℝ := ((12 + 3 * Nat.clog 2 M : ℕ) : ℝ)
      have ha0_bd := peelingAExp_paperLog_bounds hM 0
      have ha0_ge1 : 1 ≤ a₀ := ha0_bd.1
      have ha0_ub : a₀ ≤ 18 * L_gate := ha0_bd.2.1.trans (by linarith)
      set C_sk : ℝ := (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
        L_gate ^ (fsk.polyDeg + 3)
      have hCsk_nn : 0 ≤ C_sk := by dsimp only [C_sk]; positivity
      have hterm : ∀ j : Fin J,
          let l := J - 1 - j.val
          (peelingStages M 1 l : ℝ) * ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3) *
            (((S_r j).w_idx.length : ℕ) : ℝ) ≤
            C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by
        intro j l
        have hgate : (((S_r j).w_idx.length : ℕ) : ℝ) ≤
            C_sk * ((peelingK M 1 j.val l : ℝ) * (n : ℝ) +
              Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) := by
          have hg := (S_r j).hgate_actual
          dsimp only [C_sk, L_gate]; linarith [show (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
            ((peelingK M 1 j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) *
            paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ^ (fsk.polyDeg + 3) =
            (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
            paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε)) ^ (fsk.polyDeg + 3) *
            ((peelingK M 1 j.val l : ℝ) * (n : ℝ) + Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ)) by ring]
        have hK_ub := (peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)).2.2
        have ha_eq : (peelingAExp M l : ℝ) = a₀ + (l : ℝ) := (peelingAExp_paperLog_bounds hM l).2.2.1
        have hL1_eq : (peelingStages M 1 l : ℝ) = (peelingAExp M l : ℝ) := by unfold peelingStages; simp
        have hK_le : (peelingK M 1 j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 := by
          simpa [l, J, ha_eq] using hK_ub
        have hsqrtK_le : Real.sqrt (peelingK M 1 j.val l : ℝ) ≤ 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by
          have h1 := Real.sqrt_le_sqrt hK_le
          have h916_sq : (9 / 16 : ℝ) ^ l = ((3 / 4 : ℝ) ^ l) ^ 2 := by
            rw [← pow_mul, mul_comm l 2, pow_mul]; norm_num
          have hsq_eq : 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 =
              18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) ^ 2 := by rw [h916_sq]; ring
          rw [hsq_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)] at h1
          have hrt : Real.sqrt 18504 ≤ 18504 :=
            (Real.sqrt_le_sqrt (by norm_num : (18504 : ℝ) ≤ 18504 ^ 2)).trans (by rw [Real.sqrt_sq (by norm_num)])
          calc Real.sqrt (peelingK M 1 j.val l : ℝ)
              ≤ 18504 * ((a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε) :=
                h1.trans (mul_le_mul_of_nonneg_right hrt (by positivity))
            _ = 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε := by ring
        have hinner : (peelingK M 1 j.val l : ℝ) * (n : ℝ) +
              Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ) ≤
            18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
              (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) := by
          have h1 := mul_le_mul_of_nonneg_right hK_le (Nat.cast_nonneg n)
          have h2 := mul_le_mul_of_nonneg_right hsqrtK_le (by positivity : (0 : ℝ) ≤ (M : ℝ) * (S : ℝ))
          linarith [show 18504 * (a₀ + (l : ℝ)) ^ 2 * (9 / 16 : ℝ) ^ l / ε ^ 2 * (n : ℝ) =
              18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2)) by ring,
            show 18504 * (a₀ + (l : ℝ)) * (3 / 4 : ℝ) ^ l / ε * ((M : ℝ) * (S : ℝ)) =
              18504 * ((M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))) by ring,
            show Real.sqrt (peelingK M 1 j.val l : ℝ) * (M : ℝ) * (S : ℝ) =
              Real.sqrt (peelingK M 1 j.val l : ℝ) * ((M : ℝ) * (S : ℝ)) by ring]
        rw [hL1_eq]
        calc (peelingAExp M l : ℝ) * ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3) *
              (((S_r j).w_idx.length : ℕ) : ℝ)
            ≤ (peelingAExp M l : ℝ) * ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M l : ℝ) ^ 3) *
              (C_sk * (18504 * ((n : ℝ) / ε ^ 2 * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 2) +
                (M : ℝ) * (S : ℝ) / ε * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)))))) :=
              mul_le_mul_of_nonneg_left (hgate.trans (mul_le_mul_of_nonneg_left hinner hCsk_nn)) (by positivity)
          _ = C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
              (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
               ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by rw [ha_eq]; ring
      have hsum6 := (geom_poly_sum_bound (d := 6) (by omega) ha0_ge1 J).2.2.2
      have hsum5 := (geom_poly_sum_bound (d := 5) (by omega) ha0_ge1 J).2.1
      have ha6 : a₀ ^ 6 ≤ (18 * L_gate) ^ 6 := pow_le_pow_left₀ (by positivity) ha0_ub 6
      have ha5 : 20 * (40 : ℝ) ^ 5 * a₀ ^ 5 ≤ 20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6 := by
        have h40 : (40 : ℝ) ^ 5 ≤ (40 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        have ha56 : a₀ ^ 5 ≤ (18 * L_gate) ^ 6 :=
          (pow_le_pow_left₀ (by positivity) ha0_ub 5).trans (pow_le_pow_right₀ (by linarith) (by omega))
        nlinarith [show (0 : ℝ) ≤ 20 * (40 : ℝ) ^ 5 by positivity, show (0 : ℝ) ≤ (18 * L_gate) ^ 6 by positivity]
      have hsum_le :
          ∑ j : Fin J,
            (peelingStages M 1 (J - 1 - j.val) : ℝ) *
              ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
              (((S_r j).w_idx.length : ℕ) : ℝ) ≤
          C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) := by
        calc _ ≤ ∑ j : Fin J, (C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
                (((M : ℝ) * (n : ℝ) / ε ^ 2) * ((9 / 16 : ℝ) ^ (J - 1 - j.val) *
                    (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 6) +
                 ((M : ℝ) ^ 2 * (S : ℝ) / ε) * ((3 / 4 : ℝ) ^ (J - 1 - j.val) *
                    (a₀ + ((J - 1 - j.val : ℕ) : ℝ)) ^ 5))) := Finset.sum_le_sum fun j _ => hterm j
          _ = C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
                (((M : ℝ) * (n : ℝ) / ε ^ 2) *
                  (∑ l ∈ Finset.range J, (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6) +
                 ((M : ℝ) ^ 2 * (S : ℝ) / ε) *
                  (∑ l ∈ Finset.range J, (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                sum_fin_rev_eq_range' J (fun l => (9 / 16 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 6),
                sum_fin_rev_eq_range' J (fun l => (3 / 4 : ℝ) ^ l * (a₀ + (l : ℝ)) ^ 5)]
          _ ≤ C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 *
                (((M : ℝ) * (n : ℝ) / ε ^ 2) * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) +
                 ((M : ℝ) ^ 2 * (S : ℝ) / ε) * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6)) :=
              mul_le_mul_of_nonneg_left (add_le_add
                (mul_le_mul_of_nonneg_left (hsum6.trans (mul_le_mul_of_nonneg_left ha6 (by positivity))) (by positivity))
                (mul_le_mul_of_nonneg_left (hsum5.trans ha5) (by positivity))) (by positivity)
          _ = _ := by ring
      refine hsum_le.trans ?_
      have hcoeff : C_sk * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) ≤
          max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (fsk.polyDeg + 9) := by
        dsimp only [C_sk]
        have hrew : (2 : ℝ) ^ (42 : ℕ) * max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
            L_gate ^ (fsk.polyDeg + 3) * (2 : ℝ) ^ (33 : ℕ) * 18504 * (20 * (40 : ℝ) ^ 6 * (18 * L_gate) ^ 6) =
            max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
            ((2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6) *
            L_gate ^ (fsk.polyDeg + 9) := by
          rw [mul_pow (18 : ℝ) L_gate 6]
          have hL9 : L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 6 = L_gate ^ (fsk.polyDeg + 9) := by rw [← pow_add]
          calc _ = max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg *
                ((2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6) *
                (L_gate ^ (fsk.polyDeg + 3) * L_gate ^ 6) := by ring
            _ = _ := by rw [hL9]
        rw [hrew]
        have hnum : ((2 : ℝ) ^ (42 : ℕ) * (2 : ℝ) ^ (33 : ℕ) * 18504 * 20 * (40 : ℝ) ^ 6 * (18 : ℝ) ^ 6 : ℝ) ≤
            (2 : ℝ) ^ (160 : ℕ) := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) (by positivity)
      calc _ ≤ (max 1 fsk.constC * (1520 : ℝ) ^ fsk.polyDeg * (2 : ℝ) ^ (160 : ℕ) * L_gate ^ (fsk.polyDeg + 9)) *
            ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = _ := by ring
    · intro ρ
      let p_read : (j : Fin J) → Fin M → ProbDistribution (Fin (2 ^ (S_r j).q_D)) := fun j i =>
        (samplerPOVM ((S_r j).V_real i) ((S_r j).hV_u i)).measure (ρ ⊗ᴹ^ peelingK M 1 j.val (J - 1 - j.val))
      let stageK : (j : Fin J) → (Fin j.val → PeelingSigns M) →
          Fin (peelingStages M 1 (J - 1 - j.val)) →
          PeelingSigns M → ProbDistribution (PeelingSigns M) := fun j hist k σ =>
        avgOutputLaw (stageR j hist k σ) (hstageR_meas j hist k σ) ρ
      have hlaw_eq : avgOutputLaw P_r hmeas_r ρ =
          pathLaw J (fun j hist => markovChainLaw (fun _ => true)
            (peelingStages M 1 (J - 1 - j.val)) (stageK j hist)) := by
        unfold P_r; rw [avgOutputLaw_seededIterLevels]
        congr 1; funext j hist
        exact avgOutputLaw_seededIterStage _ _ _ (hstageR_meas j hist) ρ
      rw [hlaw_eq]
      refine peeling_multi_level_fail_le hM hε0 le_rfl (fun j => kq_le_peelingAExp h1_le_max _)
        ρ O hO_norm (fun j => Fin (2 ^ (S_r j).q_D)) p_read (fun j => (S_r j).z)
        (fun j => (S_r j).hcouple ρ) stageK ?_
      intro j hist k σ
      dsimp only
      let l : ℕ := J - 1 - j.val
      have hw := peelingLevels_width_bounds hε0 j.isLt
      have hX_bd := peelingX_ge_bounds M l
      have hK_bd := peelingK_bounds hε0 j.isLt le_rfl (kq_le_peelingAExp h1_le_max l)
      have hlaw_st : stageK j hist k σ = avgOutputLaw
          (keepSeedStageProto
            (Nat.ceil (20 * (keepStepsSpec (peelingX M l : ℝ) : ℝ) / (1 / (64 * ((2 : ℕ) : ℝ)))))
            (Nat.ceil (1 + 65536 * (keepStepsSpec (peelingX M l : ℝ) : ℝ)))
            (keepStepsSpec (peelingX M l : ℝ))
            (keepCounterCutoffSpec (keepStepsSpec (peelingX M l : ℝ))
              (min (4 * Real.sqrt 4096 / (1 / (64 * ((2 : ℕ) : ℝ)))) (2 * Real.sqrt 4096 * (M : ℝ) * (peelingX M l : ℝ))))
            (fun i => (1 / 2 : ℝ) • compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
              (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i)
            (min (4 * Real.sqrt 4096 / (1 / (64 * ((2 : ℕ) : ℝ)))) (2 * Real.sqrt 4096 * (M : ℝ) * (peelingX M l : ℝ)))
            σ)
          (keepSeedStageProto_meas _ _ _ _ _ _ _) (ρ ⊗ᴹ^ peelingK M 1 j.val l) :=
        avgOutputLaw_seededLiftBlock _ (hBr_ge j) _ (keepSeedStageProto_meas _ _ _ _ _ _ _) ρ
      rw [hlaw_st, pow_one]
      exact mistake_contraction_step_retained hM hw.2.1 hw.2.2 (q := 2) le_rfl hX_bd.2.1 hX_bd.2.2
        (by simpa [peelingDelta] using hK_bd.2.1) ρ O hO_norm (p_read j) (S_r j).z ((S_r j).hcouple ρ)
        (peelingMidAt j.val hist) k.val σ _
        (fun i => (compiledEffect_bounds (S_r j).V_real (S_r j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).1)
        (fun i => (compiledEffect_bounds (S_r j).V_real (S_r j).hV_u _ (stageAccTable_le_one _ _ _ _ _) i).2)
        (fun i => compiledEffect_exp_val_eq_stageAlarmProb (S_r j).V_real (S_r j).hV_u _ _ _ _ _ _ i)
  exact ⟨⟨S_f, B_f, P_f, hFresh_part⟩, ⟨S_r, B_r, S_seed, P_r, hmeas_r, hRetained_part⟩⟩

/-- **Completely Unconditional Realized Single-Pass Peeling (`prop_single_pass_peeling_of_realized_circuits_unconditional`):**
    Instantiates `prop_single_pass_peeling_of_realized_circuits` with `unconditionalFiniteSynthSpec`
    (backed by certified `WUP.Foundations.uniformSolovayKitaevInstance`) AND
    `freshL2EngineSpec_of_feedbackInfo` (ZERO Solovay–Kitaev, synthesis, or `FreshL2EngineSpec` assumptions!). -/
theorem prop_single_pass_peeling_of_realized_circuits_unconditional {n M a S k_q : ℕ} {ε : ℝ}
    (hM : 1 ≤ M) (haS : a ≤ S) (hS : 1 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hMeps2 : 2 ≤ (M : ℝ) / ε)
    (hkq : 1 ≤ k_q) (hkq_le : 2 ^ k_q ≤ max 2 M)
    (C : Fin M → LocalGateCircuitDesc a n S)
    (O : Fin M → HermitianMat (QubitVec n) ℂ)
    (hO_norm : ∀ i, ‖(O i).mat‖ ≤ 1)
    (hO_zb : ∀ i, zeroBlock (evalLocalCircuit (C i)) = (O i).mat) :
    let J := peelingLevels ε
    let q : ℕ := 2 ^ k_q
    let L_gate : ℝ := paperLog (max 2 ((M : ℝ) * ((n + 1 : ℕ) : ℝ) * (S : ℝ) / ε))
    (∃ (S_f : (j : Fin J) → RealizedLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O k_q j.val (J - 1 - j.val))
      (B_f : ℕ) (P_f : AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_f),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M k_q (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_f j).yEmb ((S_f j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_f j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_f j).V_real (S_f j).hV_u
          (stageAccTable (S_f j).z (peelingMidAt j.val hist) (peelingDelta M k_q j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_f : ℝ) ≤ (18504 * 40 ^ 2 * 18 ^ 2 : ℝ) * (paperLog (M : ℝ)) ^ 2 / (ε ^ 2 * Real.logb 2 (q : ℝ)) ∧
      (∀ tr : AdaptiveBatchProtocol.Transcript P_f,
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (2 * 4096 * 18504 * 20 * 40 ^ 6 * 18 ^ 6 : ℝ) * freshL2EngineSpec_of_feedbackInfo.C_fresh * (q : ℝ) ^ 2 *
            (paperLog (M : ℝ)) ^ 6 / (ε ^ 2 * (Real.logb 2 (q : ℝ)) ^ 2)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (AdaptiveBatchProtocol.protocolLaw P_f ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) ∧
    (∃ (S_r : (j : Fin J) → RealizedLevelSampler (ε := ε) unconditionalFiniteSynthSpec C O 1 j.val (J - 1 - j.val))
      (B_r S_seed : ℕ)
      (P_r : (Fin S_seed → ℝ) → AdaptiveBatchProtocol (QubitVec n) (Fin J → PeelingSigns M) B_r)
      (hmeas : ∀ (ρ : MState (QubitVec n)) (traj : Fin J → PeelingSigns M),
        Measurable (fun u => (AdaptiveBatchProtocol.protocolLaw (P_r u) ρ traj : ℝ))),
      (∀ (j : Fin J) (hist : Fin j.val → PeelingSigns M) (k : Fin (peelingStages M 1 (J - 1 - j.val)))
          (σ : PeelingSigns M) (i : Fin M) (flipOnReject : Bool),
        let l := J - 1 - j.val
        let acc_i := stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ i
        let w_eff := compiledEffectWord (b_acc := 0) (S_r j).yEmb ((S_r j).w_at i) acc_i flipOnReject
        let U_eff := reindexMat (effSplitEquiv (b_acc := 0) (S_r j).e_s) (evalCliffordTWord w_eff)
        let E_i := compiledEffect (b := 0) (S_r j).V_real (S_r j).hV_u
          (stageAccTable (S_r j).z (peelingMidAt j.val hist) (peelingDelta M 1 j.val l) k.val σ) i
        IsBlockEncoding U_eff (if flipOnReject then E_i.mat else 1 - E_i.mat) 1 0) ∧
      (B_r : ℝ) ≤ (10241 * 262146 * 18504 * 40 ^ 4 * 18 ^ 4 : ℝ) * (paperLog (M : ℝ)) ^ 4 / ε ^ 2 ∧
      (∀ (u : Fin S_seed → ℝ) (tr : AdaptiveBatchProtocol.Transcript (P_r u)),
        (AdaptiveBatchProtocol.transcriptCopies tr : ℝ) ≤
          (10241 * 262146 * 18504 * 20 * 40 ^ 5 * 18 ^ 5 : ℝ) * (paperLog (M : ℝ)) ^ 5 / ε ^ 2) ∧
      (∀ j : Fin J,
        let l := J - 1 - j.val
        let P_comp : ℕ := Nat.ceil (64 * 4096 * (32768 : ℝ) ^ 2 * (M : ℝ)) +
          16 * keepStepsSpec (peelingX M l : ℝ)
        (2 * (M + P_comp) : ℝ) + ((S_r j).w_anc : ℝ) ≤
          (2 : ℝ) ^ (50 : ℕ) * ((S : ℝ) + (M : ℝ) + paperLog ((M : ℝ) / ε))) ∧
      (∑ j : Fin J,
        (peelingStages M 1 (J - 1 - j.val) : ℝ) *
          ((2 : ℝ) ^ (33 : ℕ) * (M : ℝ) * (peelingAExp M (J - 1 - j.val) : ℝ) ^ 3) *
          (((S_r j).w_idx.length : ℕ) : ℝ) ≤
        max 1 unconditionalFiniteSynthSpec.constC * (1520 : ℝ) ^ unconditionalFiniteSynthSpec.polyDeg * (2 : ℝ) ^ (160 : ℕ) *
          ((M : ℝ) ^ 2 * (S : ℝ) / ε + (M : ℝ) * (n : ℝ) / ε ^ 2) *
          L_gate ^ (unconditionalFiniteSynthSpec.polyDeg + 9)) ∧
      (∀ ρ : MState (QubitVec n),
        probEvent (avgOutputLaw P_r hmeas ρ)
          (fun traj => ∃ i : Fin M, ε < |peelingMidAt J traj i - ρ.exp_val (O i)|) ≤
          1 / (10 * (M : ℝ) ^ 2))) :=
  prop_single_pass_peeling_of_realized_circuits hM haS hS hε0 hε1 hMeps2 hkq hkq_le
    unconditionalFiniteSynthSpec C O hO_norm hO_zb freshL2EngineSpec_of_feedbackInfo

end RealizedPeeling

/-! ## Section 3: Concrete Unconditional Nonzero-Error & Non-Power-of-Two Regressions -/

section ConcreteUnconditionalRegression

/-- Concrete 1-qubit Pauli-Z matrix on `QubitVec 1`. -/
private def pauliZ1Mat : Matrix (QubitVec 1) (QubitVec 1) ℂ :=
  Matrix.of fun x y => if x = y then (if x 0 = 0 then 1 else -1) else 0

private lemma pauliZ1Mat_herm : pauliZ1Mat.IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliZ1Mat, Matrix.of_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]; rcases qbit_cases3 (x 0) with h0 | h0 <;> simp [h0]
  · simp [h, Ne.symm h]

private lemma pauliZ1Mat_unitary : pauliZ1Mat ∈ Matrix.unitaryGroup (QubitVec 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    pauliZ1Mat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : x = y
    · subst h; simp only [↓reduceIte]; rcases qbit_cases3 (x 0) with h0 | h0 <;> simp [h0]
    · simp [h]
  · intro z _ hz; simp [hz]
  · simp

private def pauliZ1Obs : HermitianMat (QubitVec 1) ℂ := ⟨pauliZ1Mat, pauliZ1Mat_herm⟩

private lemma pauliZ1Obs_norm_le_one : ‖pauliZ1Obs.mat‖ ≤ 1 :=
  unitary_l2_opNorm_le_one pauliZ1Mat_unitary

private def pauliZ1Approx (b : ℕ) : DyadicMat 1 :=
  fun x y => if x = y then (if x 0 = 0 then (2 : ℤ) ^ b else -((2 : ℤ) ^ b), 0) else (0, 0)

private lemma pauliZ1Approx_exact (b : ℕ) (x y : QubitVec 1) :
    ‖decodeDyadicMat b (pauliZ1Approx b) x y - pauliZ1Mat x y‖ ≤ (2 : ℝ) ^ (-(b : ℝ)) := by
  have hmul : (2 : ℝ) ^ b * (2 : ℝ) ^ (-(b : ℝ)) = 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  have heq : decodeDyadicMat b (pauliZ1Approx b) x y = pauliZ1Mat x y := by
    simp only [decodeDyadicMat, decodeDyadicEntry, pauliZ1Approx, pauliZ1Mat, Matrix.of_apply]
    by_cases h : x = y
    · subst h; simp only [↓reduceIte]
      rcases qbit_cases3 (x 0) with h0 | h0
      · simp only [h0, ↓reduceIte, Int.cast_pow, Int.cast_ofNat, Int.cast_zero, zero_mul,
          Complex.ofReal_zero, mul_zero, add_zero, hmul, Complex.ofReal_one]
      · simp only [h0, Fin.isValue, one_ne_zero, ↓reduceIte, Int.cast_neg, Int.cast_pow,
          Int.cast_ofNat, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, add_zero,
          neg_mul, hmul, Complex.ofReal_neg, Complex.ofReal_one]
    · simp [h]
  rw [heq, sub_self, norm_zero]; positivity

/-- Concrete 1-gate `LocalGateCircuitDesc 0 1 1` realizing `O = Z` with 0 ancillas and 1 local gate. -/
def pauliZ1CircuitDesc : LocalGateCircuitDesc 0 1 1 where
  gates := [LocalGate.one (0 : Fin (0 + 1)) pauliZ1Mat pauliZ1Mat_unitary pauliZ1Approx pauliZ1Approx_exact]
  hlen := le_rfl
  haS := Nat.zero_le 1

private lemma pauliZ1CircuitDesc_zb :
    zeroBlock (evalLocalCircuit pauliZ1CircuitDesc) = pauliZ1Obs.mat := by
  ext x y
  change evalLocalCircuitFlat pauliZ1CircuitDesc (splitAddEquiv 0 1 (0, x)) (splitAddEquiv 0 1 (0, y)) =
    pauliZ1Mat x y
  have hflat : evalLocalCircuitFlat pauliZ1CircuitDesc = liftSubsetMat (singleEmb (0 : Fin 1)) pauliZ1Mat := by
    simp [evalLocalCircuitFlat, pauliZ1CircuitDesc, evalLocalGate]
  rw [hflat, liftSubsetMat]
  have hout : ∀ j : Fin 1, j ∉ Set.range (singleEmb (0 : Fin 1)) →
      splitAddEquiv 0 1 (0, x) j = splitAddEquiv 0 1 (0, y) j := fun j hj =>
    (hj ⟨0, Fin.ext (by fin_cases j; rfl)⟩).elim
  rw [ite_pos3 hout]
  have hsp : ∀ z : QubitVec 1, (fun r : Fin 1 => splitAddEquiv 0 1 (0, z) (singleEmb (0 : Fin 1) r)) = z := by
    intro z; funext r; fin_cases r; rfl
  rw [hsp x, hsp y]

/-- Concrete 1-gate `LocalGateCircuitDesc 0 1 1` realizing `O = I` (for non-power-of-two `M = 3` regression). -/
def pauliI1CircuitDesc : LocalGateCircuitDesc 0 1 1 where
  gates := []
  hlen := Nat.zero_le 1
  haS := Nat.zero_le 1

private lemma pauliI1CircuitDesc_zb :
    zeroBlock (evalLocalCircuit pauliI1CircuitDesc) = (1 : HermitianMat (QubitVec 1) ℂ).mat := by
  ext x y
  change (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) (splitAddEquiv 0 1 (0, x)) (splitAddEquiv 0 1 (0, y)) =
    (1 : Matrix (QubitVec 1) (QubitVec 1) ℂ) x y
  simp only [Matrix.one_apply]
  by_cases h : x = y
  · rw [ite_pos3 h, ite_pos3 (by rw [h])]
  · rw [ite_neg3 h, ite_neg3 (fun heq => h (congrArg Prod.snd ((splitAddEquiv 0 1).injective heq)))]

private lemma compiledInvQFTWord_length_pos (fsk : FiniteSynthSpec) (p_g q : ℕ) (hq : 1 ≤ q) :
    0 < (compiledInvQFTWord fsk p_g q).length := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [compiledInvQFTWord, adjointCliffordTWord_length, List.length_append, qftRevWord,
    List.length_cons, List.length_nil]
  omega

/-- **Concrete Unconditional Nonzero-Error End-to-End Regression (`compiled_phase_sampler_nonzero_err_regression`):**
    Completely unconditional (`unconditionalFiniteSynthSpec`, ZERO oracle/SK hypotheses!), on the
    concrete 1-qubit observable `O = Z` (`pauliZ1CircuitDesc`, `kExp = 1, xExp = 1`):
    1. `0 < w_samp.length` (genuine non-empty compiled Clifford+T word) and
       `w_samp.length ≤ compiledPhaseSamplerTotalSteps`,
    2. Genuine realized-vs-ideal TV distance `≤ 1 / 4` (NOT self-comparison!) AND coupling `≤ 1 / 2`
       for EVERY 1-qubit state `ρ`,
    3. Exact (`scale = 1, error = 0`) Clifford+T block encodings via `compiledEffectWord` of BOTH
       `E` (`flipOnReject = true`) and `I - E` (`flipOnReject = false`) reusing THAT EXACT SAME `w_samp`! -/
theorem compiled_phase_sampler_nonzero_err_regression :
    let fsk := unconditionalFiniteSynthSpec
    let kExp : ℕ := 1
    let xExp : ℕ := 1
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * ((1 : ℕ) : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_samp := compiledPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g pauliZ1CircuitDesc
    let e_s := h1SplitEquiv J q_b m_tay q_D 0 1
    let V_real := reindexMat e_s (evalCliffordTWord w_samp)
    have hV_real : V_real ∈ Matrix.unitaryGroup ((QubitVec (h1Anc m_tay q_b q_D 0) × Fin (2 ^ q_D)) × (Fin K → QubitVec 1)) ℂ :=
      reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary w_samp)
    let V_id := idealPhaseUnitary (K := K) pauliZ1Obs m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    0 < w_samp.length ∧
    w_samp.length ≤ compiledPhaseSamplerTotalSteps (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g pauliZ1CircuitDesc ∧
    (∀ ρ : MState (QubitVec 1),
      tvDist ((samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM V_id (idealPhaseUnitary_unitary pauliZ1Obs (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ (1 / 4 : ℝ) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec 1)),
        probMap Prod.fst ν = (samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw pauliZ1Obs ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K pauliZ1Obs p.2|) ≤ (1 / 2 : ℝ)) ∧
    (∀ (flipOnReject : Bool),
      let acc : Fin (2 ^ q_D) → ℕ := fun y => if y.val < 2 ^ q_D / 2 then 1 else 0
      let w_eff := compiledEffectWord (b_acc := 0) (h1JRegEmb J q_b m_tay q_D 0 1) w_samp acc flipOnReject
      let U_eff := reindexMat (effSplitEquiv (b_acc := 0) e_s) (evalCliffordTWord w_eff)
      let E_mat := (compiledEffect (M := 1) (b := 0) (fun _ => V_real) (fun _ => hV_real) (fun _ => acc) 0).mat
      IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0) := by
  intro fsk kExp xExp q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_samp e_s V_real hV_real V_id
  have hmain := lem_compiled_projective_phase fsk kExp xExp le_rfl pauliZ1CircuitDesc pauliZ1Obs
    pauliZ1Obs_norm_le_one pauliZ1CircuitDesc_zb
  have hqD_ge1 : 1 ≤ q_D := by
    have hm1 : 1 ≤ m_win := Nat.pow_pos Nat.zero_lt_two
    have hcm2 : 2 ≤ c_win * m_win := by dsimp only [c_win, xExp]; omega
    by_contra h0
    have hq0 : q_D = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (c_win * m_win)
    change c_win * m_win ≤ 2 ^ q_D at hle
    rw [hq0, pow_zero] at hle; omega
  have hw_pos : 0 < w_samp.length := by
    dsimp only [w_samp, compiledPhaseSamplerWord, compiledPhaseSamplerWordOf]
    simp only [List.length_append, embedCliffordTWord_length]
    have hqft := compiledInvQFTWord_length_pos fsk p_g q_D hqD_ge1
    omega
  have hw_tot : w_samp.length ≤ compiledPhaseSamplerTotalSteps (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g pauliZ1CircuitDesc :=
    Nat.le_add_left _ _
  refine ⟨hw_pos, hw_tot, fun ρ => ?_, fun flipOnReject => ?_⟩
  · have hρ := hmain.2.2.2.2 ρ
    have hX4 : (1 / (2 * (X : ℝ)) : ℝ) = (1 / 4 : ℝ) := by dsimp only [X, xExp]; norm_num
    have hX2 : (1 / (X : ℝ) : ℝ) = (1 / 2 : ℝ) := by dsimp only [X, xExp]; norm_num
    refine ⟨hρ.1.trans_eq hX4, ?_⟩
    obtain ⟨ν, h1, h2, h3⟩ := hρ.2
    exact ⟨ν, h1, h2, h3.trans_eq hX2⟩
  · have hy : ∀ av y xs r, e_s ((av, y), xs) (h1JRegEmb J q_b m_tay q_D 0 1 r) = (qubitVecEquivFin q_D).symm y r := by
      intro av y xs r
      change (h7FullVecEquiv m_tay (ccAncWidth q_b q_D 0) (ccDataWidth J q_b q_D 1)
        (av, ccDataEquiv J q_b q_D 1 (y, xs)))
        (h7FullWireEquiv m_tay (ccAncWidth q_b q_D 0) (ccDataWidth J q_b q_D 1)
          (.inr (ccDataJEmb J q_b q_D 1 r))) = _
      simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      exact ccDataEquiv_j J q_b q_D 1 y xs r
    exact (evalCliffordTWord_compiledEffectWord e_s (h1JRegEmb J q_b m_tay q_D 0 1) hy w_samp
      (fun y => if y.val < 2 ^ q_D / 2 then 1 else 0) (fun y => by split_ifs <;> norm_num) flipOnReject).2.2

/-- **Concrete Unconditional Non-Power-of-Two (`M = 3`) Shared Indexed Sampler & Effect Regression:**
    Compiles ONE shared Clifford+T word for the 3-observable family `![Z, I, Z]` (`M = 3`, NOT a
    power of two!), proving `0 < w_idx.length`, genuine realized-vs-ideal TV `≤ 1 / 4` & coupling
    `≤ 1 / 2` for EVERY `i : Fin 3` and EVERY 1-qubit `ρ`, AND exact `error = 0` block encodings
    for BOTH `E_i` and `I - E_i` reusing `w_at i`! -/
theorem compiled_indexed_sampler_nonpow2_M3_regression :
    let fsk := unconditionalFiniteSynthSpec
    let C3 : Fin 3 → LocalGateCircuitDesc 0 1 1 := ![pauliZ1CircuitDesc, pauliI1CircuitDesc, pauliZ1CircuitDesc]
    let O3 : Fin 3 → HermitianMat (QubitVec 1) ℂ := ![pauliZ1Obs, 1, pauliZ1Obs]
    let kExp : ℕ := 1
    let xExp : ℕ := 1
    let q_M : ℕ := Nat.clog 2 3
    have hqM : 3 ≤ 2 ^ q_M := Nat.le_pow_clog (by norm_num) 3
    let q_J : ℕ := kExp / 2
    let q_b : ℕ := kExp - kExp / 2
    let J : ℕ := 2 ^ q_J
    let K : ℕ := J * 2 ^ q_b
    let X : ℕ := 2 ^ xExp
    let c_win : ℕ := 1 + xExp
    let m_win : ℕ := 2 ^ Nat.clog 2 ⌈64 * Real.sqrt (K : ℝ)⌉₊
    let q_D : ℕ := Nat.clog 2 (c_win * m_win)
    let D : ℕ := 2 ^ q_D
    let s_dyad : ℕ := Nat.clog 2 ⌈4 * Real.sqrt (K : ℝ)⌉₊
    let r_g : ℕ := max 1 ⌈2 * ((D : ℝ) / (J : ℝ))⌉₊
    let m_tay : ℕ := ⌈2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))⌉₊
    let p_g : ℕ := max 1 ⌈Real.logb 2 (4 * (X : ℝ) *
      (((q_D ^ 2 + D : ℕ) : ℝ) +
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_idx := compiledIndexedPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C3
    let w_at := fun i : Fin 3 => compiledIndexedPhaseSamplerAtWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C3 i
    let e_s := h1IdxSplitEquiv q_M J q_b m_tay q_D 0 1
    let V_real := fun i : Fin 3 => reindexMat e_s (evalCliffordTWord (w_at i))
    have hV_real : ∀ i : Fin 3, V_real i ∈ Matrix.unitaryGroup
        ((QubitVec (h1IdxAnc q_M m_tay q_b q_D 0 + q_M) × Fin (2 ^ q_D)) × (Fin K → QubitVec 1)) ℂ :=
      fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    q_M = 2 ∧ 0 < w_idx.length ∧
    (∀ i : Fin 3, (w_at i).length ≤ w_idx.length + 24) ∧
    (∀ (i : Fin 3) (ρ : MState (QubitVec 1)),
      tvDist ((samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM (idealPhaseUnitary (K := K) (O3 i) m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two))
          (idealPhaseUnitary_unitary (O3 i) (Nat.pow_pos Nat.zero_lt_two) (by omega)
            (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ (1 / 4 : ℝ) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec 1)),
        probMap Prod.fst ν = (samplerPOVM (V_real i) (hV_real i)).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw (O3 i) ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K (O3 i) p.2|) ≤ (1 / 2 : ℝ)) ∧
    (∀ (i : Fin 3) (flipOnReject : Bool),
      let acc : Fin (2 ^ q_D) → ℕ := fun y => if y.val < 2 ^ q_D / 2 then 1 else 0
      let w_eff := compiledEffectWord (b_acc := 0) (h1IdxJRegEmb q_M J q_b m_tay q_D 0 1) (w_at i) acc flipOnReject
      let U_eff := reindexMat (effSplitEquiv (b_acc := 0) e_s) (evalCliffordTWord w_eff)
      let E_mat := (compiledEffect (M := 1) (b := 0) (fun _ => V_real i) (fun _ => hV_real i) (fun _ => acc) 0).mat
      IsBlockEncoding U_eff (if flipOnReject then E_mat else 1 - E_mat) 1 0) := by
  intro fsk C3 O3 kExp xExp q_M hqM q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_idx w_at e_s V_real hV_real
  have hO3_norm : ∀ i : Fin 3, ‖(O3 i).mat‖ ≤ 1 := fun i => by
    fin_cases i
    · exact pauliZ1Obs_norm_le_one
    · exact unitary_l2_opNorm_le_one (one_mem _)
    · exact pauliZ1Obs_norm_le_one
  have hO3_zb : ∀ i : Fin 3, zeroBlock (evalLocalCircuit (C3 i)) = (O3 i).mat := fun i => by
    fin_cases i
    · exact pauliZ1CircuitDesc_zb
    · exact pauliI1CircuitDesc_zb
    · exact pauliZ1CircuitDesc_zb
  have hmain := lem_compiled_indexed_projective_phase fsk kExp xExp le_rfl C3 O3 hO3_norm hO3_zb
  have hqM2 : q_M = 2 := by dsimp only [q_M]; decide
  have hqD_ge1 : 1 ≤ q_D := by
    have hm1 : 1 ≤ m_win := Nat.pow_pos Nat.zero_lt_two
    have hcm2 : 2 ≤ c_win * m_win := by dsimp only [c_win, xExp]; omega
    by_contra h0
    have hq0 : q_D = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (c_win * m_win)
    change c_win * m_win ≤ 2 ^ q_D at hle
    rw [hq0, pow_zero] at hle; omega
  have hw_pos : 0 < w_idx.length := by
    dsimp only [w_idx, compiledIndexedPhaseSamplerWord]
    simp only [List.length_append, embedCliffordTWord_length]
    have hqft := compiledInvQFTWord_length_pos fsk p_g q_D hqD_ge1
    omega
  refine ⟨hqM2, hw_pos, fun i => ?_, fun i ρ => ?_, fun i flipOnReject => ?_⟩
  · have h1 : (w_at i).length ≤ w_idx.length + 12 * q_M := hmain.2.2.1 i
    exact h1.trans (Nat.add_le_add_left (by rw [hqM2]) w_idx.length)
  · have hρ := hmain.2.2.2.2.2 i ρ
    have hX4 : (1 / (2 * (X : ℝ)) : ℝ) = (1 / 4 : ℝ) := by dsimp only [X, xExp]; norm_num
    have hX2 : (1 / (X : ℝ) : ℝ) = (1 / 2 : ℝ) := by dsimp only [X, xExp]; norm_num
    refine ⟨hρ.1.trans_eq hX4, ?_⟩
    obtain ⟨ν, h1, h2, h3⟩ := hρ.2
    exact ⟨ν, h1, h2, h3.trans_eq hX2⟩
  · exact (evalCliffordTWord_compiledIndexedEffectWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g q_M hqM m_win c_win r_g C3 i 0 (fun y => if y.val < 2 ^ q_D / 2 then 1 else 0)
      (fun y => by split_ifs <;> norm_num) flipOnReject).2.2

end ConcreteUnconditionalRegression

end WUP.GeneralTomography

end
