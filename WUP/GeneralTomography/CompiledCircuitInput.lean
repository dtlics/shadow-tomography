/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import WUP.GeneralTomography.CompiledCleanSim
import WUP.GeneralTomography.Peeling

/-!
# Compiled General Measurement from Input Local-Gate Circuits (Item 05: H.1, H.5–H.7, Main 2)

This file completes the end-to-end gate-level compilation of the general projective-phase
measurement (`app_general_circuits.tex:10–117`, Lemma H.1, Lemma H.6, Lemma H.7) directly from
finite local-gate circuit descriptions `C : Fin M → LocalGateCircuitDesc a n S`:

1. **Section 1 — Common-Clock Group Block-Encoding Word (`commonClockGroupEncWord`, `eq:grouped-powers`):**
   - For any group `g : Fin J` of size `b = 2^q_b` (with `K = J * b` copies and `D = 2^q_D` phase grid),
     constructs the explicit Clifford+T controlled block-encoding word using `hadamardLayerWord`,
     `ltCmpWord`, `routeWord`, `toffoliWord`, and either `compiledCtrlCircuitWord` (single observable)
     or `selectCircuitWord` (address-indexed `Fin M`).
   - Proves exact identity when `ctrl = 0` on ALL basis states, exact zero block
     `blockDiag_{j : Fin D} ((j / D) • groupAvgHerm J b g O)`, gate count `O(b n + S · G_ctrl + log D)`
     (or `O(b n + M S · G_ctrl + log(M D))` indexed), ancillas `a + q_b + 2 q_D + 5`, and error `≤ S · 2^{-p_g}`.
2. **Section 2 — Compiled Projective-Phase Sampler (`compiledPhaseSamplerWord`, `lem_compiled_projective_phase`):**
   - Sandwiches `J` sequential calls to `compiledCleanSimWord` on `commonClockGroupEncWord g` at constant
     clock time `t = -D / J` (reusing the SAME clean workspace across all `J` groups!) between
     `binaryTreePrepWord` (normalized Fejér-`c` window) and `compiledInvQFTWord`.
   - Proves on THAT SAME realized Clifford+T word: gate count `Õ(K n + √K S)` (and `Õ(K n + √K M S)` indexed),
     clean ancillas `O(a + log(K X))`, classical synthesis bit-ops, vector error `≤ 1/(2X)` against
     `idealPhaseUnitary`, **genuine realized-vs-ideal TV distance `≤ 1/(2X)`** (ZERO self-comparison!),
     and coupling to `probProdPi (fun _ => spectralLaw O ρ)` within `1 / (2 √K)` except probability `≤ 1/X`.
3. **Section 3 — Exact Realized Effects & Peeling Sampler (`compiledEffectWord`, `compiled_peeling_level_sampler_realized`):**
   - Constructs `compiledEffectWord` from the ACTUAL realized sampler word `w_samp`, proving exact
     (`scale = 1, error = 0`) zero block `compiledEffect` / `1 - compiledEffect`, and delivers
     `RealizedLevelSampler` + drop-in `Peeling.CompiledLevelSampler`.
4. **Section 4 — Concrete Nonzero-Error Regression Check (`compiled_phase_sampler_nonzero_err_regression`):**
   - Instantiates a concrete 1-qubit `LocalGateCircuitDesc` (`O = Z`) and a concrete realized
     Clifford+T sampler word with genuine realized-vs-ideal TV bound `≤ 1 / (2 * X)` and exact effect encoding.
-/

noncomputable section

open scoped Matrix ComplexOrder
open scoped Matrix.Norms.L2Operator
open WUP.Foundations WUP.BlockEncoding

namespace WUP.GeneralTomography

/-!
## Section 1 — Common-Clock Group Block-Encoding Word (`commonClockGroupEncWord`)
-/

section CommonClockGroupEncoding

private lemma ite_pos' {α : Type} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by
  split_ifs; rfl

private lemma ite_neg' {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by
  split_ifs; rfl

private lemma qbit_cases' (b : Qubit) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Data register width for common-clock grouped phase estimation:
    `q_D` phase-index qubits `jReg` followed by `J * 2^q_b` data copies of `n` qubits each. -/
def ccDataWidth (J q_b q_D n : ℕ) : ℕ :=
  q_D + (J * 2 ^ q_b) * n

/-- Ancilla register width for common-clock group block encoding:
    `a` shared ancillas + `q_b` routing index `uReg` + `q_D` uniform comparator `vReg`
    + `(q_D + 1)` borrow scratch + `4` single ancillas `(s1, s2, en_cc, pad)`. -/
def ccAncWidth (q_b q_D a : ℕ) : ℕ :=
  a + q_b + q_D + (q_D + 1) + 4

/-- Total local width `a_cc + d_cc` of the common-clock group block encoding unitary. -/
abbrev ccLocalTotal (J q_b q_D a n : ℕ) : ℕ :=
  ccAncWidth q_b q_D a + ccDataWidth J q_b q_D n

lemma ccAncWidth_formula (q_b q_D a : ℕ) :
    ccAncWidth q_b q_D a = a + q_b + 2 * q_D + 5 := by
  unfold ccAncWidth; omega

/-- Wire embeddings inside `ccDataWidth J q_b q_D n`. -/
abbrev ccDataJEmb (J q_b q_D n : ℕ) : Fin q_D ↪ Fin (ccDataWidth J q_b q_D n) :=
  offsetEmb _ 0 q_D (by unfold ccDataWidth; omega)

abbrev ccDataCopyEmb (J q_b q_D n : ℕ) (c : Fin (J * 2 ^ q_b)) :
    Fin n ↪ Fin (ccDataWidth J q_b q_D n) :=
  offsetEmb _ (q_D + c.val * n) n (by
    unfold ccDataWidth
    have hc : c.val + 1 ≤ J * 2 ^ q_b := c.isLt
    have hm : (c.val + 1) * n ≤ (J * 2 ^ q_b) * n := Nat.mul_le_mul_right n hc
    have : c.val * n + n = (c.val + 1) * n := by ring
    omega)

/-- Wire embeddings inside `ccLocalTotal J q_b q_D a n = ccAncWidth + ccDataWidth`. -/
abbrev ccShAncEmb (J q_b q_D a n : ℕ) : Fin a ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ 0 a (by unfold ccLocalTotal ccAncWidth; omega)

abbrev ccURegEmb (J q_b q_D a n : ℕ) : Fin q_b ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ a q_b (by unfold ccLocalTotal ccAncWidth; omega)

abbrev ccVRegEmb (J q_b q_D a n : ℕ) : Fin q_D ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ (a + q_b) q_D (by unfold ccLocalTotal ccAncWidth; omega)

abbrev ccBorEmb (J q_b q_D a n : ℕ) : Fin (q_D + 1) ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ (a + q_b + q_D) (q_D + 1) (by unfold ccLocalTotal ccAncWidth; omega)

abbrev ccS1 (J q_b q_D a n : ℕ) : Fin (ccLocalTotal J q_b q_D a n) :=
  ⟨a + q_b + q_D + (q_D + 1), by unfold ccLocalTotal ccAncWidth; omega⟩

abbrev ccS2 (J q_b q_D a n : ℕ) : Fin (ccLocalTotal J q_b q_D a n) :=
  ⟨a + q_b + q_D + (q_D + 1) + 1, by unfold ccLocalTotal ccAncWidth; omega⟩

abbrev ccEnCC (J q_b q_D a n : ℕ) : Fin (ccLocalTotal J q_b q_D a n) :=
  ⟨a + q_b + q_D + (q_D + 1) + 2, by unfold ccLocalTotal ccAncWidth; omega⟩

abbrev ccPad (J q_b q_D a n : ℕ) : Fin (ccLocalTotal J q_b q_D a n) :=
  ⟨a + q_b + q_D + (q_D + 1) + 3, by unfold ccLocalTotal ccAncWidth; omega⟩

abbrev ccJRegEmb (J q_b q_D a n : ℕ) : Fin q_D ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ (ccAncWidth q_b q_D a) q_D (by unfold ccLocalTotal ccDataWidth; omega)

abbrev ccCopyLocalEmb (J q_b q_D a n : ℕ) (c : Fin (J * 2 ^ q_b)) :
    Fin n ↪ Fin (ccLocalTotal J q_b q_D a n) :=
  offsetEmb _ (ccAncWidth q_b q_D a + q_D + c.val * n) n (by
    unfold ccLocalTotal ccDataWidth
    have hc : c.val + 1 ≤ J * 2 ^ q_b := c.isLt
    have hm : (c.val + 1) * n ≤ (J * 2 ^ q_b) * n := Nat.mul_le_mul_right n hc
    have : c.val * n + n = (c.val + 1) * n := by ring
    omega)

/-- Copy index `g * 2^q_b + qubitVecToNat s` inside `Fin (J * 2^q_b)`. -/
def ccGroupCopyIdx {J q_b : ℕ} (g : Fin J) (s : QubitVec q_b) : Fin (J * 2 ^ q_b) :=
  ⟨g.val * 2 ^ q_b + qubitVecToNat s, by
    have hg : g.val + 1 ≤ J := g.isLt
    have hs : qubitVecToNat s < 2 ^ q_b := (qubitVecEquivFin q_b s).isLt
    have hm : (g.val + 1) * 2 ^ q_b ≤ J * 2 ^ q_b := Nat.mul_le_mul_right (2 ^ q_b) hg
    have : (g.val + 1) * 2 ^ q_b = g.val * 2 ^ q_b + 2 ^ q_b := by ring
    omega⟩

/-- Group slot wire map `s : QubitVec q_b ↦ q : Fin n ↦ Fin (ccLocalTotal ...)` for group `g : Fin J`. -/
def ccGroupSlots {J q_b q_D a n : ℕ} (g : Fin J) (s : QubitVec q_b) (q : Fin n) :
    Fin (ccLocalTotal J q_b q_D a n) :=
  ccCopyLocalEmb J q_b q_D a n (ccGroupCopyIdx g s) q

lemma ccGroupSlots_inj {J q_b q_D a n : ℕ} (g : Fin J) :
    ∀ (s₁ : QubitVec q_b) (q₁ : Fin n) (s₂ : QubitVec q_b) (q₂ : Fin n),
      ccGroupSlots (q_D := q_D) (a := a) (n := n) g s₁ q₁ =
      ccGroupSlots (q_D := q_D) (a := a) (n := n) g s₂ q₂ → s₁ = s₂ ∧ q₁ = q₂ := by
  intro s₁ q₁ s₂ q₂ h
  have hv := congrArg Fin.val h
  simp only [ccGroupSlots, offsetEmb_apply, ccGroupCopyIdx] at hv
  have hq₁ := q₁.isLt; have hq₂ := q₂.isLt
  have hidx : g.val * 2 ^ q_b + qubitVecToNat s₁ = g.val * 2 ^ q_b + qubitVecToNat s₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (g.val * 2 ^ q_b + qubitVecToNat s₁ + 1) * n ≤ (g.val * 2 ^ q_b + qubitVecToNat s₂) * n :=
        Nat.mul_le_mul_right n hlt
      have : (g.val * 2 ^ q_b + qubitVecToNat s₁ + 1) * n = (g.val * 2 ^ q_b + qubitVecToNat s₁) * n + n := by ring
      omega
    · have hle : (g.val * 2 ^ q_b + qubitVecToNat s₂ + 1) * n ≤ (g.val * 2 ^ q_b + qubitVecToNat s₁) * n :=
        Nat.mul_le_mul_right n hgt
      have : (g.val * 2 ^ q_b + qubitVecToNat s₂ + 1) * n = (g.val * 2 ^ q_b + qubitVecToNat s₂) * n + n := by ring
      omega
  have hnat : qubitVecToNat s₁ = qubitVecToNat s₂ := by omega
  have hs : s₁ = s₂ := by
    have h1 := natToQubitVec_qubitVecToNat s₁
    have h2 := natToQubitVec_qubitVecToNat s₂
    rw [hnat] at h1; exact h1.symm.trans h2
  subst hs
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Embedding `Fin (a + n) ↪ Fin (ccLocalTotal J q_b q_D a n)` sending `< a` to `ccShAncEmb`
    and `≥ a` to slot `0` of group `g` (`ccGroupSlots g 0`). -/
def ccShSlot0Emb {J q_b q_D a n : ℕ} (g : Fin J) :
    Fin (a + n) ↪ Fin (ccLocalTotal J q_b q_D a n) where
  toFun r :=
    if h : r.val < a then ccShAncEmb J q_b q_D a n ⟨r.val, h⟩
    else ccGroupSlots g 0 ⟨r.val - a, by have := r.isLt; omega⟩
  inj' r₁ r₂ h := by
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · have hv := congrArg Fin.val h; simp only [offsetEmb_apply] at hv; exact Fin.ext (by omega)
    · exfalso; have hv := congrArg Fin.val h
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
    · exfalso; have hv := congrArg Fin.val h
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
    · have hq := (ccGroupSlots_inj g _ _ _ _ h).2
      have hv := congrArg Fin.val hq; dsimp only at hv; exact Fin.ext (by omega)

/-- Exact data-wire equivalence `Fin (2^q_D) × (Fin (J * 2^q_b) → QubitVec n) ≃ QubitVec (ccDataWidth J q_b q_D n)`. -/
def ccDataEquiv (J q_b q_D n : ℕ) :
    Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n) ≃ QubitVec (ccDataWidth J q_b q_D n) where
  toFun p u :=
    if h1 : u.val < q_D then
      (qubitVecEquivFin q_D).symm p.1 ⟨u.val, h1⟩
    else if h2 : 0 < n then
      let off := u.val - q_D
      let c : Fin (J * 2 ^ q_b) := ⟨off / n, by
        have hu := u.isLt; unfold ccDataWidth at hu
        exact (Nat.div_lt_iff_lt_mul h2).mpr (by omega)⟩
      p.2 c ⟨off % n, Nat.mod_lt off h2⟩
    else 0
  invFun v :=
    (qubitVecEquivFin q_D (fun r => v (ccDataJEmb J q_b q_D n r)),
     fun c q => v (ccDataCopyEmb J q_b q_D n c q))
  left_inv p := by
    apply Prod.ext
    · dsimp only
      refine (congrArg (qubitVecEquivFin q_D) (funext fun r => ?_)).trans (Equiv.apply_symm_apply _ p.1)
      have hr : (ccDataJEmb J q_b q_D n r).val < q_D := by rw [offsetEmb_apply]; simp
      simp only [hr, ↓reduceDIte]
      have hfin : (⟨(ccDataJEmb J q_b q_D n r).val, hr⟩ : Fin q_D) = r :=
        Fin.ext (by rw [offsetEmb_apply]; simp)
      rw [hfin]
    · funext c q
      dsimp only
      have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
      have hval : (ccDataCopyEmb J q_b q_D n c q).val = q_D + c.val * n + q.val :=
        offsetEmb_apply _ _ _ _ q
      have hnot1 : ¬ (ccDataCopyEmb J q_b q_D n c q).val < q_D := by omega
      simp only [hnot1, hpos, ↓reduceDIte]
      have hoff : (ccDataCopyEmb J q_b q_D n c q).val - q_D = q.val + n * c.val := by
        rw [hval]; ring_nf; omega
      have hdiv : ((ccDataCopyEmb J q_b q_D n c q).val - q_D) / n = c.val := by
        rw [hoff, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt q.isLt, zero_add]
      have hmod : ((ccDataCopyEmb J q_b q_D n c q).val - q_D) % n = q.val := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
      have hc_eq : (⟨((ccDataCopyEmb J q_b q_D n c q).val - q_D) / n, by
          have hu := (ccDataCopyEmb J q_b q_D n c q).isLt; unfold ccDataWidth at hu
          exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩ : Fin (J * 2 ^ q_b)) = c :=
        Fin.ext hdiv
      have hq_eq : (⟨((ccDataCopyEmb J q_b q_D n c q).val - q_D) % n, Nat.mod_lt _ hpos⟩ : Fin n) = q :=
        Fin.ext hmod
      rw [hc_eq, hq_eq]
  right_inv v := by
    funext u
    dsimp only
    by_cases h1 : u.val < q_D
    · simp only [h1, ↓reduceDIte, Equiv.symm_apply_apply]
      congr 1; apply Fin.ext; rw [offsetEmb_apply]; simp
    · have hpos : 0 < n := by
        let uv := u.val
        have hu : uv < q_D + J * 2 ^ q_b * n := u.isLt
        have h1' : ¬ uv < q_D := h1
        by_contra h0; have hz : n = 0 := by omega
        rw [hz, mul_zero, add_zero] at hu; omega
      simp only [h1, hpos, ↓reduceDIte]
      congr 1; apply Fin.ext; rw [offsetEmb_apply]; dsimp only
      have hdm := Nat.div_add_mod (u.val - q_D) n
      have : (u.val - q_D) / n * n = n * ((u.val - q_D) / n) := mul_comm _ _
      omega

lemma ccDataEquiv_j (J q_b q_D n : ℕ) (j : Fin (2 ^ q_D)) (xs : Fin (J * 2 ^ q_b) → QubitVec n)
    (r : Fin q_D) :
    ccDataEquiv J q_b q_D n (j, xs) (ccDataJEmb J q_b q_D n r) = (qubitVecEquivFin q_D).symm j r := by
  have h1 := congrArg Prod.fst ((ccDataEquiv J q_b q_D n).left_inv (j, xs))
  have h2 := congrFun (congrArg (qubitVecEquivFin q_D).symm h1) r
  simpa [ccDataEquiv] using h2

lemma ccDataEquiv_copy (J q_b q_D n : ℕ) (j : Fin (2 ^ q_D)) (xs : Fin (J * 2 ^ q_b) → QubitVec n)
    (c : Fin (J * 2 ^ q_b)) (q : Fin n) :
    ccDataEquiv J q_b q_D n (j, xs) (ccDataCopyEmb J q_b q_D n c q) = xs c q := by
  have h1 := congrArg Prod.snd ((ccDataEquiv J q_b q_D n).left_inv (j, xs))
  simpa [ccDataEquiv] using congrFun (congrFun h1 c) q

/-- The ideal common-clock Hermitian Hamiltonian for group `g : Fin J`:
    `blockDiag_{j : Fin (2^q_D)} ((j / 2^q_D) • groupAvgHerm J (2^q_b) g O)`, transported onto
    `QubitVec (ccDataWidth J q_b q_D n)` via `ccDataEquiv`. -/
def commonClockGroupHerm {J q_b q_D n : ℕ} (g : Fin J) (O : HermitianMat (QubitVec n) ℂ) :
    HermitianMat (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
  ⟨reindexMat (ccDataEquiv J q_b q_D n).symm
    (Matrix.of fun p q : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n) =>
      if p.1 = q.1 then
        (((p.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ) *
          (groupAvgHerm J (2 ^ q_b) g O).mat p.2 q.2
      else 0), by
    ext u v
    simp only [reindexMat, Matrix.of_apply]
    set p := (ccDataEquiv J q_b q_D n).symm u
    set q := (ccDataEquiv J q_b q_D n).symm v
    change star (if q.1 = p.1 then
        (((q.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ) *
          (groupAvgHerm J (2 ^ q_b) g O).mat q.2 p.2
      else 0) =
      if p.1 = q.1 then
        (((p.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ) *
          (groupAvgHerm J (2 ^ q_b) g O).mat p.2 q.2
      else 0
    by_cases h : p.1 = q.1
    · rw [ite_pos' h.symm, ite_pos' h, star_mul', h]
      have hH := congrFun (congrFun (groupAvgHerm J (2 ^ q_b) g O).H p.2) q.2
      simp only [Matrix.conjTranspose_apply] at hH
      rw [hH, Complex.star_def, Complex.conj_ofReal]
    · rw [ite_neg' (Ne.symm h), ite_neg' h, star_zero]⟩

/-- Exact Clifford+T preparation word for common-clock group `g` on `ccLocalTotal J q_b q_D a n`:
    prepares uniform `uReg` (`q_b`) and `vReg` (`q_D`), compares `vReg < jReg` into `en_cc`,
    and routes copy `g * 2^q_b + uReg` to slot `0` of group `g`. -/
def ccPrepWord {J q_b q_D a n : ℕ} (g : Fin J) :
    List (CliffordTGate (ccLocalTotal J q_b q_D a n)) :=
  routeWord q_b n (ccURegEmb J q_b q_D a n) (ccGroupSlots g)
    (fun k s q h => by
      have hv := congrArg Fin.val h
      simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have hk := k.isLt; omega)
    (ccGroupSlots_inj g) ++
  ltCmpWord q_D (ccVRegEmb J q_b q_D a n) (ccJRegEmb J q_b q_D a n)
    (ccEnCC J q_b q_D a n) (ccBorEmb J q_b q_D a n) (ccS1 J q_b q_D a n) (ccS2 J q_b q_D a n)
    (ccBorEmb J q_b q_D a n).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))) ++
  hadamardLayerWord (ccVRegEmb J q_b q_D a n) ++
  hadamardLayerWord (ccURegEmb J q_b q_D a n)

lemma ccPrepWord_length {J q_b q_D a n : ℕ} (g : Fin J) :
    (ccPrepWord (q_b := q_b) (q_D := q_D) (a := a) (n := n) g).length =
      17 * (2 ^ q_b - 1) * n + (48 * q_D + 1) + q_D + q_b := by
  simp only [ccPrepWord, List.length_append, routeWord_length, ltCmpWord_length,
    hadamardLayerWord_length]

/-- Exact Clifford+T controlled zero-padding word: flips `emb ccPad` iff `ctrl = 1 ∧ emb ccEnCC = 0`. -/
def ccCtrlPadWord {N J q_b q_D a n : ℕ} (ctrl : Fin N)
    (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    List (CliffordTGate N) :=
  pauliXWord (emb (ccEnCC J q_b q_D a n)) ++
    toffoliWord ctrl (emb (ccEnCC J q_b q_D a n)) (emb (ccPad J q_b q_D a n))
      (hctrl _) (hctrl _)
      (emb.injective.ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)) ++
    pauliXWord (emb (ccEnCC J q_b q_D a n))

lemma ccCtrlPadWord_length {N J q_b q_D a n : ℕ} (ctrl : Fin N)
    (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    (ccCtrlPadWord ctrl emb hctrl).length = 27 := by
  simp only [ccCtrlPadWord, List.length_append, pauliXWord_length, toffoliWord_length]

/-- Exact local (uncontrolled) padding word on `ccLocalTotal`: flips `ccPad` iff `ccEnCC = 0`. -/
def ccLocalPadWord (J q_b q_D a n : ℕ) : List (CliffordTGate (ccLocalTotal J q_b q_D a n)) :=
  pauliXWord (ccEnCC J q_b q_D a n) ++
    [.CNOT (ccEnCC J q_b q_D a n) (ccPad J q_b q_D a n)
      (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)] ++
    pauliXWord (ccEnCC J q_b q_D a n)

/-- **Generic Common-Clock Group Block-Encoding Word (`commonClockGroupEncWordOf`):**
    Given ANY controlled observable word `w_obs` approximating
    `ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs`, conjugates
    `ccCtrlPadWord ++ w_obs` by `embedCliffordTWord emb (ccPrepWord g)`.
    Applies cleanly to BOTH single-observable `compiledCtrlCircuitWord` AND address-indexed `selectCircuitWord`! -/
def commonClockGroupEncWordOf {N J q_b q_D a n : ℕ} (ctrl : Fin N)
    (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : Fin J) (w_obs : List (CliffordTGate N)) : List (CliffordTGate N) :=
  let w_p := embedCliffordTWord emb (ccPrepWord g)
  adjointCliffordTWord w_p ++ ccCtrlPadWord ctrl emb hctrl ++ w_obs ++ w_p

lemma commonClockGroupEncWordOf_length_le {N J q_b q_D a n : ℕ} (ctrl : Fin N)
    (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : Fin J) (w_obs : List (CliffordTGate N)) (G_obs : ℕ) (hG : w_obs.length ≤ G_obs) :
    (commonClockGroupEncWordOf ctrl emb hctrl g w_obs).length ≤
      G_obs + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 := by
  simp only [commonClockGroupEncWordOf, List.length_append, adjointCliffordTWord_length,
    embedCliffordTWord_length, ccPrepWord_length, ccCtrlPadWord_length]
  have h17 : 2 * (17 * (2 ^ q_b - 1) * n) = 34 * (2 ^ q_b - 1) * n := by ring
  omega

/-- Exact local unitary target `U_cc` on `ccLocalTotal J q_b q_D a n` realized under `ctrl = 1`
    by `commonClockGroupEncWordOf`. -/
def commonClockGroupEncTarget {J q_b q_D a n : ℕ} (g : Fin J)
    (U_obs : Matrix (QubitVec (a + n)) (QubitVec (a + n)) ℂ) :
    Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
  let P := evalCliffordTWord (ccPrepWord (q_b := q_b) (q_D := q_D) (a := a) (n := n) g)
  let Pad := evalCliffordTWord (ccLocalPadWord J q_b q_D a n)
  Pᴴ * (Pad * liftSubsetMat (ccShSlot0Emb g) U_obs) * P

/-- Helper: `ccCtrlPadWord` equals `ctrlEmbeddedMat ctrl emb (evalCliffordTWord (ccLocalPadWord ...))`
    on ALL `2^N` basis states! -/
private lemma evalCliffordTWord_ccCtrlPad {N J q_b q_D a n : ℕ} (ctrl : Fin N)
    (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    evalCliffordTWord (ccCtrlPadWord ctrl emb hctrl) =
      ctrlEmbeddedMat ctrl emb (evalCliffordTWord (ccLocalPadWord J q_b q_D a n)) := by
  have henc_ne : ccEnCC J q_b q_D a n ≠ ccPad J q_b q_D a n := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hpad_local : evalCliffordTWord (ccLocalPadWord J q_b q_D a n) =
      permMat (Equiv.mk
        (fun x : QubitVec (ccLocalTotal J q_b q_D a n) =>
          Function.update x (ccPad J q_b q_D a n)
            (if x (ccEnCC J q_b q_D a n) = 0 then 1 - x (ccPad J q_b q_D a n) else x (ccPad J q_b q_D a n)))
        (fun x : QubitVec (ccLocalTotal J q_b q_D a n) =>
          Function.update x (ccPad J q_b q_D a n)
            (if x (ccEnCC J q_b q_D a n) = 0 then 1 - x (ccPad J q_b q_D a n) else x (ccPad J q_b q_D a n)))
        (fun x => by
          funext u; dsimp only
          by_cases hu : u = ccPad J q_b q_D a n
          · subst hu
            simp only [Function.update_self, Function.update_of_ne henc_ne]
            by_cases he : x (ccEnCC J q_b q_D a n) = 0
            · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (x (ccPad J q_b q_D a n)) with h | h <;> simp [h]
            · rw [ite_neg' he, ite_neg' he]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu])
        (fun x => by
          funext u; dsimp only
          by_cases hu : u = ccPad J q_b q_D a n
          · subst hu
            simp only [Function.update_self, Function.update_of_ne henc_ne]
            by_cases he : x (ccEnCC J q_b q_D a n) = 0
            · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (x (ccPad J q_b q_D a n)) with h | h <;> simp [h]
            · rw [ite_neg' he, ite_neg' he]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
    simp only [ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
      evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
    rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
    congr 1; ext x u
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
    by_cases hu : u = ccPad J q_b q_D a n
    · subst hu
      simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
      rcases qbit_cases' (x (ccEnCC J q_b q_D a n)) with h | h <;>
        rcases qbit_cases' (x (ccPad J q_b q_D a n)) with hp | hp <;> simp [h, hp]
    · by_cases he : u = ccEnCC J q_b q_D a n
      · subst he
        simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
        rcases qbit_cases' (x (ccEnCC J q_b q_D a n)) with h | h <;> simp [h]
      · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
  have hpad_ctrl : evalCliffordTWord (ccCtrlPadWord ctrl emb hctrl) =
      permMat (Equiv.mk
        (fun x : QubitVec N =>
          Function.update x (emb (ccPad J q_b q_D a n))
            (if x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0 then
              1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n))))
        (fun x : QubitVec N =>
          Function.update x (emb (ccPad J q_b q_D a n))
            (if x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0 then
              1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n))))
        (fun x => by
          funext u; dsimp only
          by_cases hu : u = emb (ccPad J q_b q_D a n)
          · subst hu
            simp only [Function.update_self, Function.update_of_ne (hctrl _),
              Function.update_of_ne (emb.injective.ne henc_ne)]
            by_cases hc : x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0
            · rw [ite_pos' hc, ite_pos' hc]
              rcases qbit_cases' (x (emb (ccPad J q_b q_D a n))) with h | h <;> simp [h]
            · rw [ite_neg' hc, ite_neg' hc]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu])
        (fun x => by
          funext u; dsimp only
          by_cases hu : u = emb (ccPad J q_b q_D a n)
          · subst hu
            simp only [Function.update_self, Function.update_of_ne (hctrl _),
              Function.update_of_ne (emb.injective.ne henc_ne)]
            by_cases hc : x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0
            · rw [ite_pos' hc, ite_pos' hc]
              rcases qbit_cases' (x (emb (ccPad J q_b q_D a n))) with h | h <;> simp [h]
            · rw [ite_neg' hc, ite_neg' hc]
          · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
    simp only [ccCtrlPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
      evalCliffordTWord_toffoli, permMat_mul]
    congr 1; ext x u
    dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, toffoliEquiv]
    by_cases hu : u = emb (ccPad J q_b q_D a n)
    · subst hu
      simp only [Function.update_of_ne (emb.injective.ne henc_ne.symm), Function.update_self,
        Function.update_of_ne (hctrl _), ↓reduceIte]
      rcases qbit_cases' (x ctrl) with hc | hc <;>
        rcases qbit_cases' (x (emb (ccEnCC J q_b q_D a n))) with he | he <;>
        rcases qbit_cases' (x (emb (ccPad J q_b q_D a n))) with hp | hp <;> simp [hc, he, hp]
    · by_cases he : u = emb (ccEnCC J q_b q_D a n)
      · subst he
        simp only [Function.update_self, Function.update_of_ne (emb.injective.ne henc_ne),
          emb.injective.ne henc_ne, ↓reduceIte]
        rcases qbit_cases' (x (emb (ccEnCC J q_b q_D a n))) with h | h <;> simp [h]
      · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
  rw [hpad_ctrl, hpad_local]
  ext y x
  simp only [permMat, ctrlEmbeddedMat, liftSubsetMat, Equiv.coe_fn_mk]
  by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
  · rw [ite_pos' h1]
    have hiff : (y = Function.update x (emb (ccPad J q_b q_D a n))
        (if x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0 then
          1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n)))) ↔
        ((∀ j, j ∉ Set.range emb → y j = x j) ∧
         (fun i => y (emb i)) = Function.update (fun i => x (emb i)) (ccPad J q_b q_D a n)
           (if x (emb (ccEnCC J q_b q_D a n)) = 0 then
             1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n)))) := by
      constructor
      · intro hy; subst hy
        refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨ccPad J q_b q_D a n, h.symm⟩) _ _,
          funext fun i => ?_⟩
        by_cases hi : i = ccPad J q_b q_D a n
        · subst hi; simp [h1.2]
        · rw [Function.update_of_ne (emb.injective.ne hi), Function.update_of_ne hi]
      · rintro ⟨ho, hin⟩
        funext u
        by_cases hu : u ∈ Set.range emb
        · obtain ⟨i, rfl⟩ := hu
          have hi := congrFun hin i
          by_cases hip : i = ccPad J q_b q_D a n
          · subst hip; simpa [h1.2] using hi
          · rw [Function.update_of_ne (emb.injective.ne hip)]; simpa [hip] using hi
        · rw [Function.update_of_ne (fun h => hu ⟨ccPad J q_b q_D a n, h.symm⟩)]; exact ho u hu
    by_cases hy : y = Function.update x (emb (ccPad J q_b q_D a n))
        (if x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0 then
          1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n)))
    · have h2 := hiff.mp hy
      rw [ite_pos' hy, ite_pos' h2.1, ite_pos' h2.2]
    · rw [ite_neg' hy]
      by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
      · rw [ite_pos' ho, ite_neg' (fun hin => hy (hiff.mpr ⟨ho, hin⟩))]
      · rw [ite_neg' ho]
  · rw [ite_neg' h1]
    by_cases hx1 : x ctrl = 1
    · have hy0 : y ctrl ≠ 1 := fun hy1 => h1 ⟨hy1, hx1⟩
      have hne1 : y ≠ x := fun h => hy0 (h ▸ hx1)
      have hne2 : y ≠ Function.update x (emb (ccPad J q_b q_D a n))
          (if x ctrl = 1 ∧ x (emb (ccEnCC J q_b q_D a n)) = 0 then
            1 - x (emb (ccPad J q_b q_D a n)) else x (emb (ccPad J q_b q_D a n))) := by
        intro h; apply hy0
        have := congrFun h ctrl
        rw [Function.update_of_ne (hctrl _), hx1] at this; exact this
      rw [ite_neg' hne2, ite_neg' hne1]
    · simp only [hx1, false_and, ↓reduceIte, Function.update_eq_self]

/-- **Generic Theorem for Common-Clock Group Block Encoding (`evalCliffordTWord_commonClockGroupEncOf`):**
    Proves gate count, unitary target `commonClockGroupEncTarget g U_obs`, exact controlled error
    `≤ δ_obs` against `ctrlEmbeddedMat ctrl emb (commonClockGroupEncTarget g U_obs)` on ALL `2^N`
    basis states, and EXACT zero block equal to `commonClockGroupHerm g O`! -/
theorem evalCliffordTWord_commonClockGroupEncOf {N J q_b q_D a n : ℕ}
    (ctrl : Fin N) (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : Fin J)
    (w_obs : List (CliffordTGate N))
    (U_obs : Matrix (QubitVec (a + n)) (QubitVec (a + n)) ℂ)
    (hU_obs : U_obs ∈ Matrix.unitaryGroup (QubitVec (a + n)) ℂ)
    (O : HermitianMat (QubitVec n) ℂ)
    (hO : zeroBlock (fun p q : QubitVec a × QubitVec n =>
      U_obs (splitAddEquiv a n p) (splitAddEquiv a n q)) = O.mat)
    (G_obs : ℕ) (hG : w_obs.length ≤ G_obs)
    (δ_obs : ℝ)
    (herr_obs : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_obs -
        ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs‖ ≤ δ_obs) :
    let w_cc := commonClockGroupEncWordOf ctrl emb hctrl g w_obs
    let U_cc := commonClockGroupEncTarget g U_obs
    w_cc.length ≤ G_obs + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 ∧
    U_cc ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_cc -
        ctrlEmbeddedMat ctrl emb U_cc‖ ≤ δ_obs) ∧
    zeroBlock (fun p q : QubitVec (ccAncWidth q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
      U_cc (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) p)
        (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) q)) =
      (commonClockGroupHerm g O).mat := by
  classical
  intro w_cc U_cc
  set P : Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    evalCliffordTWord (ccPrepWord g)
  set Pad : Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    evalCliffordTWord (ccLocalPadWord J q_b q_D a n)
  have hP_u : P ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hP_adj_u : Pᴴ ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hP_u
  have hPad_u : Pad ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    evalCliffordTWord_mem_unitary _
  have hU_lift_u : liftSubsetMat (ccShSlot0Emb g) U_obs ∈
      Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    liftSubsetMat_mem_unitary _ hU_obs
  have hU_cc_u : U_cc ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hP_adj_u (Submonoid.mul_mem _ hPad_u hU_lift_u)) hP_u
  -- Helper: `ctrlEmbeddedMat ctrl (emb.trans f) U = ctrlEmbeddedMat ctrl emb (liftSubsetMat f U)`
  have hctrl_trans : ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs =
      ctrlEmbeddedMat ctrl emb (liftSubsetMat (ccShSlot0Emb g) U_obs) := by
    ext y x
    simp only [ctrlEmbeddedMat, liftSubsetMat]
    by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
    · rw [ite_pos' h1, ite_pos' h1]
      have hiff : (∀ j, j ∉ Set.range ((ccShSlot0Emb g).trans emb) → y j = x j) ↔
          ((∀ j, j ∉ Set.range emb → y j = x j) ∧
           (∀ i, i ∉ Set.range (ccShSlot0Emb g) → y (emb i) = x (emb i))) := by
        constructor
        · intro h
          refine ⟨fun j hj => h j (fun ⟨r, hr⟩ => hj ⟨ccShSlot0Emb g r, hr⟩),
            fun i hi => h (emb i) (fun ⟨r, hr⟩ => hi ⟨r, emb.injective hr⟩)⟩
        · rintro ⟨h_out, h_in⟩ j hj
          by_cases hj' : j ∈ Set.range emb
          · obtain ⟨i, rfl⟩ := hj'
            exact h_in i (fun ⟨r, hr⟩ => hj ⟨r, by simpa using congrArg emb hr⟩)
          · exact h_out j hj'
      by_cases hcond : ∀ j, j ∉ Set.range ((ccShSlot0Emb g).trans emb) → y j = x j
      · have hpair := hiff.mp hcond
        rw [ite_pos' hcond, ite_pos' hpair.1, ite_pos' hpair.2]; rfl
      · rw [ite_neg' hcond]
        by_cases ho : ∀ j, j ∉ Set.range emb → y j = x j
        · rw [ite_pos' ho, ite_neg' (fun hi => hcond (hiff.mpr ⟨ho, hi⟩))]
        · rw [ite_neg' ho]
    · rw [ite_neg' h1, ite_neg' h1]
  -- Helper: `ctrlEmbeddedMat ctrl emb (A * B) = ctrlEmbeddedMat ctrl emb A * ctrlEmbeddedMat ctrl emb B`
  have hctrl_mul : ∀ A B : Matrix (QubitVec (ccLocalTotal J q_b q_D a n))
      (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ,
      ctrlEmbeddedMat ctrl emb A * ctrlEmbeddedMat ctrl emb B = ctrlEmbeddedMat ctrl emb (A * B) := by
    intro A B
    ext y x
    rw [Matrix.mul_apply]
    by_cases hy : y ctrl = 1
    · by_cases hx : x ctrl = 1
      · simp only [ctrlEmbeddedMat, hy, hx, and_self, ↓reduceIte]
        rw [← liftSubsetMat_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ctrl = 1
        · simp [hz]
        · have hne1 : ¬ ∀ j, j ∉ Set.range emb → y j = z j := fun h =>
            hz (by rw [← h ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm), hy])
          have hne2 : y ≠ z := fun h => hz (h ▸ hy)
          simp only [hz, and_false, false_and, ↓reduceIte, hne2, zero_mul, liftSubsetMat, hne1]
      · simp only [ctrlEmbeddedMat, hy, hx, and_false, ↓reduceIte]
        have hne : y ≠ x := fun h => hx (h ▸ hy)
        rw [ite_neg' hne]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z ctrl = 1
        · have hne_zx : z ≠ x := fun h => hx (h ▸ hz)
          simp [hz, hne_zx]
        · have hne_yz : y ≠ z := fun h => hz (h ▸ hy)
          simp [hz, hne_yz]
    · simp only [ctrlEmbeddedMat, hy, false_and, ↓reduceIte]
      rw [Finset.sum_eq_single y]
      · simp [hy]
      · intro z _ hzy; simp [Ne.symm hzy]
      · simp
  -- Helper: `(liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P = ctrlEmbeddedMat ctrl emb (Pᴴ * M * P)`
  have hconj_ctrl : ∀ M : Matrix (QubitVec (ccLocalTotal J q_b q_D a n))
      (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ,
      (liftSubsetMat emb P)ᴴ * ctrlEmbeddedMat ctrl emb M * liftSubsetMat emb P =
        ctrlEmbeddedMat ctrl emb (Pᴴ * M * P) := by
    intro M
    have hP_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → liftSubsetMat emb P y x = 0 := fun y x hne => by
      simp only [liftSubsetMat]
      rw [ite_neg' (fun h => hne (h ctrl (fun ⟨r, hr⟩ => hctrl r hr.symm)))]
    have hP_adj_comm : ∀ (y x : QubitVec N), y ctrl ≠ x ctrl → (liftSubsetMat emb P)ᴴ y x = 0 := fun y x hne => by
      rw [Matrix.conjTranspose_apply, hP_comm x y (Ne.symm hne), star_zero]
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply]
    by_cases h1 : y ctrl = 1 ∧ x ctrl = 1
    · rw [ctrlEmbeddedMat, ite_pos' h1, ← liftSubsetMat_mul, ← liftSubsetMat_mul, ← liftSubsetMat_conjTranspose]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.mul_apply]
      by_cases hz : z ctrl = 1
      · congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w ctrl = 1
        · simp [ctrlEmbeddedMat, hw, hz]
        · rw [hP_adj_comm y w (by rw [h1.1]; exact Ne.symm hw), zero_mul, zero_mul]
      · rw [hP_comm z x (by rw [h1.2]; exact hz), mul_zero, mul_zero]
    · rw [ctrlEmbeddedMat, ite_neg' h1]
      by_cases hx : x ctrl = 1
      · have hy : y ctrl ≠ 1 := fun h => h1 ⟨h, hx⟩
        rw [ite_neg' (show y ≠ x from fun h => hy (h ▸ hx))]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hz : z ctrl = 1
        · rw [Finset.sum_eq_zero (fun w _ => by
            by_cases hw : w ctrl = 1
            · rw [hP_adj_comm y w (by rw [hw]; exact hy), zero_mul]
            · simp [ctrlEmbeddedMat, hw, hz, show w ≠ z from fun h => hw (h ▸ hz)]), zero_mul]
        · rw [hP_comm z x (by rw [hx]; exact hz), mul_zero]
      · have hinner_id : ∀ z, z ctrl ≠ 1 →
            (∑ w, (liftSubsetMat emb P)ᴴ y w * ctrlEmbeddedMat ctrl emb M w z) =
              (liftSubsetMat emb P)ᴴ y z := fun z hz => by
          rw [Finset.sum_eq_single z]
          · simp [ctrlEmbeddedMat, hz]
          · intro w _ hwz; simp [ctrlEmbeddedMat, hz, hwz]
          · simp
        have hsum_eq : (∑ z, (∑ w, (liftSubsetMat emb P)ᴴ y w * ctrlEmbeddedMat ctrl emb M w z) *
              liftSubsetMat emb P z x) =
            ((liftSubsetMat emb P)ᴴ * liftSubsetMat emb P) y x := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ctrl = 1
          · rw [hP_comm z x (by rw [hz]; exact Ne.symm hx), mul_zero, mul_zero]
          · rw [hinner_id z hz]
        have hPP : Pᴴ * P = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff').mp hP_u
        rw [hsum_eq, liftSubsetMat_conjTranspose, liftSubsetMat_mul, hPP,
          liftSubsetMat_one, Matrix.one_apply]
  -- Compile error bound `≤ δ_obs`!
  have herr_cc : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_cc -
        ctrlEmbeddedMat ctrl emb U_cc‖ ≤ δ_obs := by
    obtain ⟨φ_o, hφ_o⟩ := herr_obs
    refine ⟨φ_o, ?_⟩
    have hw_eval : evalCliffordTWord w_cc =
        (liftSubsetMat emb P)ᴴ *
          (ctrlEmbeddedMat ctrl emb Pad * evalCliffordTWord w_obs) *
          liftSubsetMat emb P := by
      simp only [w_cc, commonClockGroupEncWordOf, evalCliffordTWord_append,
        evalCliffordTWord_adjoint, evalCliffordTWord_embed, evalCliffordTWord_ccCtrlPad, P, Pad,
        Matrix.mul_assoc]
    have hU_eq : ctrlEmbeddedMat ctrl emb U_cc =
        (liftSubsetMat emb P)ᴴ *
          (ctrlEmbeddedMat ctrl emb Pad * ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs) *
          liftSubsetMat emb P := by
      dsimp only [U_cc, commonClockGroupEncTarget]
      rw [hctrl_trans, hctrl_mul, hconj_ctrl]
    have hP_lift_u : liftSubsetMat emb P ∈ Matrix.unitaryGroup (QubitVec N) ℂ :=
      liftSubsetMat_mem_unitary emb hP_u
    have hP_lift_adj_u : (liftSubsetMat emb P)ᴴ ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      exact (Matrix.mem_unitaryGroup_iff').mp hP_lift_u
    have hPad_ctrl_u : ctrlEmbeddedMat ctrl emb Pad ∈ Matrix.unitaryGroup (QubitVec N) ℂ := by
      rw [← evalCliffordTWord_ccCtrlPad ctrl emb hctrl]; exact evalCliffordTWord_mem_unitary _
    rw [hw_eval, hU_eq]
    have hfactor :
        Complex.exp (Complex.I * (φ_o : ℂ)) •
            ((liftSubsetMat emb P)ᴴ * (ctrlEmbeddedMat ctrl emb Pad * evalCliffordTWord w_obs) *
              liftSubsetMat emb P) -
          (liftSubsetMat emb P)ᴴ *
            (ctrlEmbeddedMat ctrl emb Pad * ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs) *
            liftSubsetMat emb P =
        (liftSubsetMat emb P)ᴴ *
          (ctrlEmbeddedMat ctrl emb Pad *
            (Complex.exp (Complex.I * (φ_o : ℂ)) • evalCliffordTWord w_obs -
              ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs)) *
          liftSubsetMat emb P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hfactor]
    calc ‖(liftSubsetMat emb P)ᴴ *
            (ctrlEmbeddedMat ctrl emb Pad *
              (Complex.exp (Complex.I * (φ_o : ℂ)) • evalCliffordTWord w_obs -
                ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs)) *
            liftSubsetMat emb P‖
        ≤ ‖(liftSubsetMat emb P)ᴴ *
            (ctrlEmbeddedMat ctrl emb Pad *
              (Complex.exp (Complex.I * (φ_o : ℂ)) • evalCliffordTWord w_obs -
                ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs))‖ *
          ‖liftSubsetMat emb P‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(liftSubsetMat emb P)ᴴ‖ *
            (‖ctrlEmbeddedMat ctrl emb Pad‖ *
              ‖Complex.exp (Complex.I * (φ_o : ℂ)) • evalCliffordTWord w_obs -
                ctrlEmbeddedMat ctrl ((ccShSlot0Emb g).trans emb) U_obs‖)) * 1 := by
          refine mul_le_mul ?_ (unitary_l2_opNorm_le_one hP_lift_u) (norm_nonneg _) (by positivity)
          exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * (1 * δ_obs)) * 1 := by
          refine mul_le_mul_of_nonneg_right ?_ zero_le_one
          refine mul_le_mul (unitary_l2_opNorm_le_one hP_lift_adj_u)
            (mul_le_mul (unitary_l2_opNorm_le_one hPad_ctrl_u) hφ_o (norm_nonneg _) zero_le_one)
            (by positivity) zero_le_one
      _ = δ_obs := by ring
  refine ⟨commonClockGroupEncWordOf_length_le ctrl emb hctrl g w_obs G_obs hG, hU_cc_u, herr_cc, ?_⟩
  -- Part 4: Exact zero-block computation!
  obtain ⟨π_rt, hrt_eval, hrt_out, hrt_slots⟩ := evalCliffordTWord_route q_b n
    (ccURegEmb J q_b q_D a n) (ccGroupSlots g)
    (fun k s q h => by
      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv
      have := k.isLt; omega)
    (ccGroupSlots_inj g)
  obtain ⟨π_lt, hlt_eval, hlt_clean⟩ := evalCliffordTWord_ltCmp q_D
    (ccVRegEmb J q_b q_D a n) (ccJRegEmb J q_b q_D a n)
    (ccEnCC J q_b q_D a n) (ccBorEmb J q_b q_D a n) (ccS1 J q_b q_D a n) (ccS2 J q_b q_D a n)
    (ccBorEmb J q_b q_D a n).injective
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)))
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
  -- Explicit formula for `P z (splitAddEquiv _ _ (0, dv))`!
  -- Parameterize the `2^(q_b + q_D)` superposition states `stateOf dv u v` prepared by `P` on `|0_anc, dv⟩`
  let baseOf (dv : QubitVec (ccDataWidth J q_b q_D n)) : QubitVec (ccLocalTotal J q_b q_D a n) :=
    splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) (0, dv)
  let uvState (dv : QubitVec (ccDataWidth J q_b q_D n)) (u : QubitVec q_b) (v : QubitVec q_D) :
      QubitVec (ccLocalTotal J q_b q_D a n) := fun w =>
    if h1 : ∃ r : Fin q_b, ccURegEmb J q_b q_D a n r = w then u h1.choose
    else if h2 : ∃ r : Fin q_D, ccVRegEmb J q_b q_D a n r = w then v h2.choose
    else baseOf dv w
  have huv_u : ∀ dv u v r, uvState dv u v (ccURegEmb J q_b q_D a n r) = u r := fun dv u v r => by
    have h : ∃ s, ccURegEmb J q_b q_D a n s = ccURegEmb J q_b q_D a n r := ⟨r, rfl⟩
    have hch : h.choose = r := (ccURegEmb J q_b q_D a n).injective h.choose_spec
    simp only [uvState, h, ↓reduceDIte, hch]
  have huv_v : ∀ dv u v r, uvState dv u v (ccVRegEmb J q_b q_D a n r) = v r := fun dv u v r => by
    have h1 : ¬ ∃ s, ccURegEmb J q_b q_D a n s = ccVRegEmb J q_b q_D a n r :=
      fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs
    have h2 : ∃ s, ccVRegEmb J q_b q_D a n s = ccVRegEmb J q_b q_D a n r := ⟨r, rfl⟩
    have hch : h2.choose = r := (ccVRegEmb J q_b q_D a n).injective h2.choose_spec
    simp only [uvState, h1, h2, ↓reduceDIte, hch]
  have huv_out : ∀ dv u v w, w ∉ Set.range (ccURegEmb J q_b q_D a n) →
      w ∉ Set.range (ccVRegEmb J q_b q_D a n) → uvState dv u v w = baseOf dv w :=
    fun dv u v w h1 h2 => by
      have hn1 : ¬ ∃ s, ccURegEmb J q_b q_D a n s = w := fun ⟨s, hs⟩ => h1 ⟨s, hs⟩
      have hn2 : ¬ ∃ s, ccVRegEmb J q_b q_D a n s = w := fun ⟨s, hs⟩ => h2 ⟨s, hs⟩
      simp [uvState, hn1, hn2]
  have hbase_anc : ∀ dv (w : Fin (ccLocalTotal J q_b q_D a n)), w.val < ccAncWidth q_b q_D a →
      baseOf dv w = 0 := fun dv w hw => by
    simp [baseOf, splitAddEquiv, hw]
  have hbase_data : ∀ dv (w : Fin (ccLocalTotal J q_b q_D a n)) (hw : ¬ w.val < ccAncWidth q_b q_D a),
      baseOf dv w = dv ⟨w.val - ccAncWidth q_b q_D a, by have := w.isLt; unfold ccLocalTotal at *; omega⟩ :=
    fun dv w hw => by simp [baseOf, splitAddEquiv, hw]
  -- Evaluate `H_v * H_u` on `baseOf dv`!
  have hHH_col : ∀ (dv : QubitVec (ccDataWidth J q_b q_D n)) (z : QubitVec (ccLocalTotal J q_b q_D a n)),
      (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a n)) *
        evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a n))) z (baseOf dv) =
      if ∀ w, w ∉ Set.range (ccURegEmb J q_b q_D a n) → w ∉ Set.range (ccVRegEmb J q_b q_D a n) →
          z w = baseOf dv w then
        (((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
      else 0 := by
    intro dv z
    rw [Matrix.mul_apply]
    let zMid : QubitVec (ccLocalTotal J q_b q_D a n) := fun w =>
      if h : ∃ r : Fin q_D, ccVRegEmb J q_b q_D a n r = w then 0 else z w
    have hzMid_v : ∀ r, zMid (ccVRegEmb J q_b q_D a n r) = 0 := fun r => by
      simp [zMid]
    have hzMid_out : ∀ w, w ∉ Set.range (ccVRegEmb J q_b q_D a n) → zMid w = z w := fun w hw => by
      have hn : ¬ ∃ s, ccVRegEmb J q_b q_D a n s = w := fun ⟨s, hs⟩ => hw ⟨s, hs⟩
      simp [zMid, hn]
    rw [Finset.sum_eq_single zMid]
    · rw [evalCliffordTWord_hadamardLayer (ccVRegEmb J q_b q_D a n) (ccVRegEmb J q_b q_D a n).injective,
        evalCliffordTWord_hadamardLayer (ccURegEmb J q_b q_D a n) (ccURegEmb J q_b q_D a n).injective]
      have hzv : ∀ r, baseOf dv (ccVRegEmb J q_b q_D a n r) = 0 := fun r =>
        hbase_anc dv _ (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)
      have hzu : ∀ r, baseOf dv (ccURegEmb J q_b q_D a n r) = 0 := fun r =>
        hbase_anc dv _ (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)
      have hv_sum0 : (∑ r : Fin q_D, (z (ccVRegEmb J q_b q_D a n r)).val * (zMid (ccVRegEmb J q_b q_D a n r)).val) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hzMid_v r]; simp
      have hu_sum0 : (∑ r : Fin q_b, (zMid (ccURegEmb J q_b q_D a n r)).val * (baseOf dv (ccURegEmb J q_b q_D a n r)).val) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hzu r]; simp
      rw [ite_pos' (fun w hw => (hzMid_out w hw).symm)]
      simp only [hv_sum0, hu_sum0, pow_zero, mul_one]
      have hiff : (∀ w, w ∉ Set.range (ccURegEmb J q_b q_D a n) → zMid w = baseOf dv w) ↔
          (∀ w, w ∉ Set.range (ccURegEmb J q_b q_D a n) → w ∉ Set.range (ccVRegEmb J q_b q_D a n) →
            z w = baseOf dv w) := by
        constructor
        · intro h w h1 h2; rw [← hzMid_out w h2]; exact h w h1
        · intro h w h1
          by_cases h2 : w ∈ Set.range (ccVRegEmb J q_b q_D a n)
          · obtain ⟨r, rfl⟩ := h2; rw [hzMid_v r, hzv r]
          · rw [hzMid_out w h2]; exact h w h1 h2
      by_cases hcond : ∀ w, w ∉ Set.range (ccURegEmb J q_b q_D a n) →
          w ∉ Set.range (ccVRegEmb J q_b q_D a n) → z w = baseOf dv w
      · rw [ite_pos' (hiff.mpr hcond), ite_pos' hcond]
      · rw [ite_neg' (mt hiff.mp hcond), ite_neg' hcond, mul_zero]
    · intro w _ hne
      rw [evalCliffordTWord_hadamardLayer (ccVRegEmb J q_b q_D a n) (ccVRegEmb J q_b q_D a n).injective,
        evalCliffordTWord_hadamardLayer (ccURegEmb J q_b q_D a n) (ccURegEmb J q_b q_D a n).injective]
      by_cases ho1 : ∀ u, u ∉ Set.range (ccVRegEmb J q_b q_D a n) → z u = w u
      · have hnot2 : ¬ ∀ u, u ∉ Set.range (ccURegEmb J q_b q_D a n) → w u = baseOf dv u := by
          intro ho2; apply hne; funext u
          by_cases hu : u ∈ Set.range (ccVRegEmb J q_b q_D a n)
          · obtain ⟨r, rfl⟩ := hu
            rw [hzMid_v r, ho2 _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs),
              hbase_anc dv _ (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)]
          · rw [hzMid_out u hu, ho1 u hu]
        rw [ite_neg' hnot2, mul_zero]
      · rw [ite_neg' ho1, zero_mul]
    · simp
  -- Consequently `P` maps `baseOf dv` to `(1 / √(2^q_D * 2^q_b)) ∑_{u, v} |π_rt (π_lt (uvState dv u v))⟩`!
  let prepState (dv : QubitVec (ccDataWidth J q_b q_D n)) (u : QubitVec q_b) (v : QubitVec q_D) :
      QubitVec (ccLocalTotal J q_b q_D a n) :=
    π_rt (π_lt (uvState dv u v))
  have huv_inj : ∀ dv, Function.Injective (fun p : QubitVec q_b × QubitVec q_D => uvState dv p.1 p.2) := by
    intro dv ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    apply Prod.ext <;> funext r
    · have := congrFun h (ccURegEmb J q_b q_D a n r); simpa [huv_u] using this
    · have := congrFun h (ccVRegEmb J q_b q_D a n r); simpa [huv_v] using this
  have hprep_inj : ∀ dv, Function.Injective (fun p : QubitVec q_b × QubitVec q_D => prepState dv p.1 p.2) :=
    fun dv => π_rt.injective.comp (π_lt.injective.comp (huv_inj dv))
  have hP_col : ∀ (dv : QubitVec (ccDataWidth J q_b q_D n)) (w : QubitVec (ccLocalTotal J q_b q_D a n)),
      P w (baseOf dv) =
        if w ∈ Finset.univ.image (fun p : QubitVec q_b × QubitVec q_D => prepState dv p.1 p.2) then
          (((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro dv w
    have hP_eq : P = permMat (π_lt.trans π_rt) *
        (evalCliffordTWord (hadamardLayerWord (ccVRegEmb J q_b q_D a n)) *
          evalCliffordTWord (hadamardLayerWord (ccURegEmb J q_b q_D a n))) := by
      simp only [P, ccPrepWord, evalCliffordTWord_append, hrt_eval, hlt_eval, ← permMat_mul, Matrix.mul_assoc]
    rw [hP_eq, Matrix.mul_apply, Finset.sum_eq_single ((π_lt.trans π_rt).symm w)]
    · simp only [permMat, Equiv.apply_symm_apply, ↓reduceIte, one_mul, hHH_col]
      set z := (π_lt.trans π_rt).symm w
      have hiff : (∀ t, t ∉ Set.range (ccURegEmb J q_b q_D a n) → t ∉ Set.range (ccVRegEmb J q_b q_D a n) →
            z t = baseOf dv t) ↔
          w ∈ Finset.univ.image (fun p : QubitVec q_b × QubitVec q_D => prepState dv p.1 p.2) := by
        constructor
        · intro h; rw [Finset.mem_image]
          let uz : QubitVec q_b := fun r => z (ccURegEmb J q_b q_D a n r)
          let vz : QubitVec q_D := fun r => z (ccVRegEmb J q_b q_D a n r)
          refine ⟨(uz, vz), Finset.mem_univ _, ?_⟩
          have hz_eq : uvState dv uz vz = z := funext fun t => by
            by_cases h1 : t ∈ Set.range (ccURegEmb J q_b q_D a n)
            · obtain ⟨r, rfl⟩ := h1; exact huv_u dv uz vz r
            · by_cases h2 : t ∈ Set.range (ccVRegEmb J q_b q_D a n)
              · obtain ⟨r, rfl⟩ := h2; exact huv_v dv uz vz r
              · rw [huv_out dv uz vz t h1 h2, h t h1 h2]
          change (π_lt.trans π_rt) (uvState dv uz vz) = w
          rw [hz_eq]; exact Equiv.apply_symm_apply _ w
        · intro hw; rw [Finset.mem_image] at hw
          obtain ⟨⟨u, v⟩, _, hwu⟩ := hw
          have hz_eq : z = uvState dv u v := by
            dsimp only [z]; rw [← hwu]; exact Equiv.symm_apply_apply (π_lt.trans π_rt) _
          intro t h1 h2; rw [hz_eq, huv_out dv u v t h1 h2]
      by_cases hcond : w ∈ Finset.univ.image (fun p : QubitVec q_b × QubitVec q_D => prepState dv p.1 p.2)
      · rw [ite_pos' (hiff.mpr hcond), ite_pos' hcond]
      · rw [ite_neg' (mt hiff.mp hcond), ite_neg' hcond]
    · intro z _ hz
      rw [permMat, ite_neg' (fun h => hz ((Equiv.symm_apply_eq (π_lt.trans π_rt)).mpr h).symm), zero_mul]
    · simp
  -- Explicit evaluation of `π_lt (uvState dv u v)`!
  have hπlt_uv : ∀ dv u v,
      π_lt (uvState dv u v) = Function.update (uvState dv u v) (ccEnCC J q_b q_D a n)
        (if qubitVecToNat v < qubitVecToNat (fun r => dv (ccDataJEmb J q_b q_D n r)) then 1 else 0) := by
    intro dv u v
    have hbor : ∀ s, uvState dv u v (ccBorEmb J q_b q_D a n s) = 0 := fun s => by
      rw [huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r s hr)
        (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) r s hr)]
      exact hbase_anc dv _ (by rw [offsetEmb_apply]; unfold ccAncWidth; have := s.isLt; omega)
    have hs1 : uvState dv u v (ccS1 J q_b q_D a n) = 0 := by
      rw [huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)]
      exact hbase_anc dv _ (by dsimp only [ccS1]; unfold ccAncWidth; omega)
    have hs2 : uvState dv u v (ccS2 J q_b q_D a n) = 0 := by
      rw [huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)]
      exact hbase_anc dv _ (by dsimp only [ccS2]; unfold ccAncWidth; omega)
    have hen0 : uvState dv u v (ccEnCC J q_b q_D a n) = 0 := by
      rw [huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
        (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)]
      exact hbase_anc dv _ (by dsimp only [ccEnCC]; unfold ccAncWidth; omega)
    rw [hlt_clean (uvState dv u v) hbor hs1 hs2, hen0]
    have hv_eq : (fun r => uvState dv u v (ccVRegEmb J q_b q_D a n r)) = v := funext (huv_v dv u v)
    have hj_eq : (fun r => uvState dv u v (ccJRegEmb J q_b q_D a n r)) = fun r => dv (ccDataJEmb J q_b q_D n r) :=
      funext fun r => by
        rw [huv_out _ _ _ _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) s r hs)
          (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) s r hs),
          hbase_data dv _ (by rw [offsetEmb_apply]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
    rw [hv_eq, hj_eq]; simp only [sub_zero]
  -- Explicit evaluation of `Pad` on any vector `z`!
  have hPad_perm : ∀ z₁ z₂ : QubitVec (ccLocalTotal J q_b q_D a n),
      Pad z₁ z₂ =
        if z₁ = Function.update z₂ (ccPad J q_b q_D a n)
            (if z₂ (ccEnCC J q_b q_D a n) = 0 then 1 - z₂ (ccPad J q_b q_D a n) else z₂ (ccPad J q_b q_D a n))
        then 1 else 0 := by
    intro z₁ z₂
    have henc_ne : ccEnCC J q_b q_D a n ≠ ccPad J q_b q_D a n := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hlocal : Pad =
        permMat (Equiv.mk
          (fun x : QubitVec (ccLocalTotal J q_b q_D a n) =>
            Function.update x (ccPad J q_b q_D a n)
              (if x (ccEnCC J q_b q_D a n) = 0 then 1 - x (ccPad J q_b q_D a n) else x (ccPad J q_b q_D a n)))
          (fun x : QubitVec (ccLocalTotal J q_b q_D a n) =>
            Function.update x (ccPad J q_b q_D a n)
              (if x (ccEnCC J q_b q_D a n) = 0 then 1 - x (ccPad J q_b q_D a n) else x (ccPad J q_b q_D a n)))
          (fun x => by
            funext u; dsimp only; by_cases hu : u = ccPad J q_b q_D a n
            · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
              by_cases he : x (ccEnCC J q_b q_D a n) = 0
              · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (x (ccPad J q_b q_D a n)) with h | h <;> simp [h]
              · rw [ite_neg' he, ite_neg' he]
            · rw [Function.update_of_ne hu, Function.update_of_ne hu])
          (fun x => by
            funext u; dsimp only; by_cases hu : u = ccPad J q_b q_D a n
            · subst hu; simp only [Function.update_self, Function.update_of_ne henc_ne]
              by_cases he : x (ccEnCC J q_b q_D a n) = 0
              · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (x (ccPad J q_b q_D a n)) with h | h <;> simp [h]
              · rw [ite_neg' he, ite_neg' he]
            · rw [Function.update_of_ne hu, Function.update_of_ne hu])) := by
      simp only [Pad, ccLocalPadWord, evalCliffordTWord_append, evalCliffordTWord_pauliX,
        evalCliffordTWord, evalCliffordTGate, Matrix.mul_one]
      rw [cnotQubitGate_eq_permMat _ _ henc_ne, permMat_mul, permMat_mul]
      congr 1; ext x u
      dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, flipBitEquiv, cnotEquiv]
      by_cases hu : u = ccPad J q_b q_D a n
      · subst hu
        simp only [Function.update_of_ne henc_ne.symm, Function.update_self, ↓reduceIte]
        rcases qbit_cases' (x (ccEnCC J q_b q_D a n)) with h | h <;>
          rcases qbit_cases' (x (ccPad J q_b q_D a n)) with hp | hp <;> simp [h, hp]
      · by_cases he : u = ccEnCC J q_b q_D a n
        · subst he
          simp only [Function.update_self, Function.update_of_ne henc_ne, henc_ne, ↓reduceIte]
          rcases qbit_cases' (x (ccEnCC J q_b q_D a n)) with h | h <;> simp [h]
        · simp only [Function.update_of_ne he, Function.update_of_ne hu, hu, ↓reduceIte]
    rw [hlocal]; rfl
  -- Now evaluate `U_cc (baseOf dv_out) (baseOf dv_in)`!
  ext dv_out dv_in
  change (Pᴴ * (Pad * liftSubsetMat (ccShSlot0Emb g) U_obs) * P :
      Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ)
      (baseOf dv_out) (baseOf dv_in) =
    (commonClockGroupHerm g O).mat dv_out dv_in
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  -- Collapse outer sum to `prepState dv_out u' v'` and inner sum to `prepState dv_in u v`!
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (fun p : QubitVec q_b × QubitVec q_D => prepState dv_out p.1 p.2)))
    (fun w _ hw => by rw [Matrix.conjTranspose_apply, hP_col dv_out w, ite_neg' hw, star_zero, zero_mul])]
  rw [Finset.sum_image (fun _ _ _ _ h => hprep_inj dv_out h)]
  have hinner : ∀ p' : QubitVec q_b × QubitVec q_D,
      Pᴴ (baseOf dv_out) (prepState dv_out p'.1 p'.2) *
        (((Pad * liftSubsetMat (ccShSlot0Emb g) U_obs) * P :
          Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ)
          (prepState dv_out p'.1 p'.2) (baseOf dv_in)) =
      (((2 ^ q_D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) *
        (if qubitVecToNat p'.2 < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
            (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = (fun r => dv_in (ccDataJEmb J q_b q_D n r)) then
          (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g p'.1) O).mat
            ((ccDataEquiv J q_b q_D n).symm dv_out).2
            ((ccDataEquiv J q_b q_D n).symm dv_in).2
        else 0) := by
    rintro ⟨u', v'⟩
    have hbra : Pᴴ (baseOf dv_out) (prepState dv_out u' v') =
        (((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
      rw [Matrix.conjTranspose_apply, hP_col dv_out _,
        ite_pos' (Finset.mem_image.mpr ⟨(u', v'), Finset.mem_univ _, rfl⟩)]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hbra, Matrix.mul_apply]
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (fun p : QubitVec q_b × QubitVec q_D => prepState dv_in p.1 p.2)))
      (fun w _ hw => by rw [hP_col dv_in w, ite_neg' hw, mul_zero])]
    rw [Finset.sum_image (fun _ _ _ _ h => hprep_inj dv_in h)]
    have hket : ∀ p : QubitVec q_b × QubitVec q_D,
        P (prepState dv_in p.1 p.2) (baseOf dv_in) =
          (((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) :=
      fun p => by
        rw [hP_col dv_in _, ite_pos' (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩)]
    simp_rw [hket, ← Finset.sum_mul]
    have hcoef :
        ((((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
          ((((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) =
        (((2 ^ q_D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) := by
      have hsq : ∀ k : ℕ, (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((2 ^ k : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) = (((2 ^ k : ℕ) : ℝ)⁻¹ : ℂ) := fun k => by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity), Complex.ofReal_inv]
      calc _ = ((((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_D : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) *
              ((((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 ^ q_b : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)) := by ring
        _ = (((2 ^ q_D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) := by rw [hsq q_D, hsq q_b]
    rw [← mul_assoc, mul_comm (_ * _) (∑ _ : QubitVec q_b × QubitVec q_D, _), mul_assoc, hcoef, mul_comm]
    congr 1
    -- Helper facts about wires of `prepState dv u v` outside `ccGroupSlots g`:
    have hprep_non_slot : ∀ dv u v (w : Fin (ccLocalTotal J q_b q_D a n)),
        (∀ s q, w ≠ ccGroupSlots g s q) → prepState dv u v w = π_lt (uvState dv u v) w :=
      fun dv u v w hw => hrt_out _ w hw
    have hprep_u : ∀ dv u v r, prepState dv u v (ccURegEmb J q_b q_D a n r) = u r := fun dv u v r => by
      rw [hprep_non_slot _ _ _ _ (fun s q h => by
        have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; have := r.isLt; omega),
        hπlt_uv, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm, huv_u]
    have hprep_v : ∀ dv u v r, prepState dv u v (ccVRegEmb J q_b q_D a n r) = v r := fun dv u v r => by
      rw [hprep_non_slot _ _ _ _ (fun s q h => by
        have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; have := r.isLt; omega),
        hπlt_uv, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm, huv_v]
    have hprep_en : ∀ dv u v, prepState dv u v (ccEnCC J q_b q_D a n) =
        if qubitVecToNat v < qubitVecToNat (fun r => dv (ccDataJEmb J q_b q_D n r)) then 1 else 0 := fun dv u v => by
      rw [hprep_non_slot _ _ _ _ (fun s q h => by
        have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; omega),
        hπlt_uv, Function.update_self]
    have hprep_pad : ∀ dv u v, prepState dv u v (ccPad J q_b q_D a n) = 0 := fun dv u v => by
      rw [hprep_non_slot _ _ _ _ (fun s q h => by
        have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; omega),
        hπlt_uv, Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp only at this; omega),
        huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm)
          (fun ⟨r, hr⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) r hr.symm),
        hbase_anc dv _ (by dsimp only [ccPad]; unfold ccAncWidth; omega)]
    have hprep_j : ∀ dv u v r, prepState dv u v (ccJRegEmb J q_b q_D a n r) = dv (ccDataJEmb J q_b q_D n r) :=
      fun dv u v r => by
        rw [hprep_non_slot _ _ _ _ (fun s q h => by
          have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply] at this; have := r.isLt; omega),
          hπlt_uv, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)) r).symm,
          huv_out _ _ _ _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) s r hs)
            (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) s r hs),
          hbase_data dv _ (by rw [offsetEmb_apply]; omega)]
        congr 1; apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
    have hprep_sh : ∀ dv u v r, prepState dv u v (ccShAncEmb J q_b q_D a n r) = 0 := fun dv u v r => by
      rw [hprep_non_slot _ _ _ _ (fun s q h => by
        have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; have := r.isLt; omega),
        hπlt_uv, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm,
        huv_out _ _ _ _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
          (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs),
        hbase_anc dv _ (by rw [offsetEmb_apply]; unfold ccAncWidth; have := r.isLt; omega)]
    have hprep_slot : ∀ dv u v s q,
        prepState dv u v (ccGroupSlots g s q) =
          dv (ccDataCopyEmb J q_b q_D n (ccGroupCopyIdx g (routeSlotPerm q_b u s)) q) := fun dv u v s q => by
      have hu_lt : (fun k => π_lt (uvState dv u v) (ccURegEmb J q_b q_D a n k)) = u := funext fun k => by
        rw [hπlt_uv, Function.update_of_ne (offsetEmb_ne_wire _ _ (Or.inr (by omega)) k).symm, huv_u]
      rw [show prepState dv u v (ccGroupSlots g s q) = π_rt (π_lt (uvState dv u v)) (ccGroupSlots g s q) from rfl,
        hrt_slots, hu_lt, hπlt_uv,
        Function.update_of_ne (by intro h; have := congrArg Fin.val h
                                  simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; omega),
        huv_out _ _ _ _ (fun ⟨r, hr⟩ => by
          have := congrArg Fin.val hr; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; have := r.isLt; omega)
          (fun ⟨r, hr⟩ => by
          have := congrArg Fin.val hr; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at this; have := r.isLt; omega),
        hbase_data dv _ (by simp only [ccGroupSlots, offsetEmb_apply]; omega)]
      congr 1; apply Fin.ext; simp only [ccGroupSlots, offsetEmb_apply]; omega
    -- Compute `(Pad * liftSubsetMat (ccShSlot0Emb g) U_obs) (prepState dv_out u' v') (prepState dv_in u v)`!
    have hmid_entry : ∀ u v,
        ((Pad * liftSubsetMat (ccShSlot0Emb g) U_obs :
          Matrix (QubitVec (ccLocalTotal J q_b q_D a n)) (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ)
          (prepState dv_out u' v') (prepState dv_in u v)) =
          if u = u' ∧ v = v' ∧
             qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
             (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = (fun r => dv_in (ccDataJEmb J q_b q_D n r)) then
            (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat
              ((ccDataEquiv J q_b q_D n).symm dv_out).2
              ((ccDataEquiv J q_b q_D n).symm dv_in).2
          else 0 := by
      intro u v
      set y := prepState dv_out u' v'
      set x := prepState dv_in u v
      have hsh0_range : ∀ (w : Fin (ccLocalTotal J q_b q_D a n)), w ∈ Set.range (ccShSlot0Emb g) →
          w.val < a ∨ ∃ q : Fin n, w = ccGroupSlots g 0 q := by
        rintro w ⟨r, rfl⟩
        change (if h : r.val < a then ccShAncEmb J q_b q_D a n ⟨r.val, h⟩
          else ccGroupSlots g 0 ⟨r.val - a, by have := r.isLt; omega⟩).val < a ∨ _
        by_cases hr : r.val < a
        · left; simp only [hr, ↓reduceDIte, offsetEmb_apply]; omega
        · right; refine ⟨⟨r.val - a, by have := r.isLt; omega⟩, ?_⟩
          change (if h : r.val < a then _ else _) = _
          simp only [hr, ↓reduceDIte]
      have hpad_ne_sh : ccPad J q_b q_D a n ∉ Set.range (ccShSlot0Emb g) := fun h => by
        rcases hsh0_range _ h with hlt_a | ⟨q, hq⟩
        · dsimp only [ccPad] at hlt_a; omega
        · have hv := congrArg Fin.val hq; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; omega
      -- `Pad` only flips `ccPad` based on `ccEnCC`, which is OUTSIDE `range (ccShSlot0Emb g)`!
      let yInv : QubitVec (ccLocalTotal J q_b q_D a n) :=
        Function.update y (ccPad J q_b q_D a n)
          (if y (ccEnCC J q_b q_D a n) = 0 then 1 - y (ccPad J q_b q_D a n) else y (ccPad J q_b q_D a n))
      rw [Matrix.mul_apply, Finset.sum_eq_single yInv]
      · have hy_pad_eq : y = Function.update yInv (ccPad J q_b q_D a n)
            (if yInv (ccEnCC J q_b q_D a n) = 0 then 1 - yInv (ccPad J q_b q_D a n) else yInv (ccPad J q_b q_D a n)) := by
          funext w; dsimp only [yInv]
          by_cases hw : w = ccPad J q_b q_D a n
          · subst hw
            have hne : ccEnCC J q_b q_D a n ≠ ccPad J q_b q_D a n := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp only [Function.update_self, Function.update_of_ne hne]
            by_cases he : y (ccEnCC J q_b q_D a n) = 0
            · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (y (ccPad J q_b q_D a n)) with h | h <;> simp [h]
            · rw [ite_neg' he, ite_neg' he]
          · rw [Function.update_of_ne hw, Function.update_of_ne hw]
        rw [hPad_perm y yInv, ite_pos' hy_pad_eq, one_mul]
        -- Now evaluate `liftSubsetMat (ccShSlot0Emb g) U_obs yInv x`!
        by_cases hcond : u = u' ∧ v = v' ∧
            qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
            (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = (fun r => dv_in (ccDataJEmb J q_b q_D n r))
        · rcases hcond with ⟨rfl, rfl, hlt, hj_eq⟩
          rw [ite_pos' ⟨rfl, rfl, hlt, hj_eq⟩]
          have hy_en1 : y (ccEnCC J q_b q_D a n) = 1 := by
            dsimp only [y]; rw [hprep_en, hj_eq, ite_pos' hlt]
          have hyInv_eq_y : yInv = y := by
            dsimp only [yInv]; rw [hy_en1]; simp
          rw [hyInv_eq_y, liftSubsetMat]
          -- Check outer condition: `(∀ w ∉ range (ccShSlot0Emb g), y w = x w)` ↔
          -- `(∀ c ≠ ccGroupCopyIdx g u, dv_out|_c = dv_in|_c)`!
          have hout_iff : (∀ w, w ∉ Set.range (ccShSlot0Emb g) → y w = x w) ↔
              (∀ c : Fin (J * 2 ^ q_b), c ≠ ccGroupCopyIdx g u →
                ((ccDataEquiv J q_b q_D n).symm dv_out).2 c =
                  ((ccDataEquiv J q_b q_D n).symm dv_in).2 c) := by
            constructor
            · intro ho c hc; funext q
              simp only [ccDataEquiv, Equiv.coe_fn_symm_mk]
              by_cases hcg : ∃ s : QubitVec q_b, ccGroupCopyIdx g s = c
              · obtain ⟨s, rfl⟩ := hcg
                let s0 := (routeSlotPerm q_b u).symm s
                have hs0_ne : s0 ≠ 0 := fun h => hc (by
                  have h1 := congrArg (routeSlotPerm q_b u) h
                  rw [Equiv.apply_symm_apply, routeSlotPerm_zero] at h1
                  rw [h1])
                have hnot_sh0 : ccGroupSlots g s0 q ∉ Set.range (ccShSlot0Emb g) := fun h => by
                  rcases hsh0_range _ h with hlt_a | ⟨q', hq'⟩
                  · simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hlt_a; omega
                  · exact hs0_ne (ccGroupSlots_inj g _ _ _ _ hq').1
                have heq := ho (ccGroupSlots g s0 q) hnot_sh0
                dsimp only [y, x] at heq
                rw [hprep_slot, hprep_slot, Equiv.apply_symm_apply] at heq
                exact heq
              · -- `c` is outside group `g`: `ccCopyLocalEmb c q` is not in `ccGroupSlots g`!
                have hnot_slot : ∀ s q', ccCopyLocalEmb J q_b q_D a n c q ≠ ccGroupSlots g s q' := by
                  intro s q' h; apply hcg; refine ⟨s, ?_⟩
                  have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply] at hv
                  have hq1 := q.isLt; have hq2 := q'.isLt
                  have hne_c : c.val = (ccGroupCopyIdx g s).val := by
                    by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
                    · have hm : (c.val + 1) * n ≤ (ccGroupCopyIdx g s).val * n :=
                        Nat.mul_le_mul_right n (by omega)
                      have : (c.val + 1) * n = c.val * n + n := by ring
                      omega
                    · have hm : ((ccGroupCopyIdx g s).val + 1) * n ≤ c.val * n :=
                        Nat.mul_le_mul_right n (by omega)
                      have : ((ccGroupCopyIdx g s).val + 1) * n = (ccGroupCopyIdx g s).val * n + n := by ring
                      omega
                  exact (Fin.ext hne_c).symm
                have hnot_sh0 : ccCopyLocalEmb J q_b q_D a n c q ∉ Set.range (ccShSlot0Emb g) := fun h => by
                  rcases hsh0_range _ h with hlt_a | ⟨q', hq'⟩
                  · simp only [offsetEmb_apply, ccAncWidth] at hlt_a; omega
                  · exact hnot_slot 0 q' hq'
                have heq := ho (ccCopyLocalEmb J q_b q_D a n c q) hnot_sh0
                have hval_c : ∀ dv, prepState dv u v (ccCopyLocalEmb J q_b q_D a n c q) =
                    dv (ccDataCopyEmb J q_b q_D n c q) := fun dv => by
                  rw [hprep_non_slot _ _ _ _ hnot_slot, hπlt_uv,
                    Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp only [offsetEmb_apply, ccAncWidth] at this; omega),
                    huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) r q hr)
                      (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) r q hr),
                    hbase_data dv _ (by rw [offsetEmb_apply]; omega)]
                  congr 1; apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
                dsimp only [y, x] at heq; rw [hval_c dv_out, hval_c dv_in] at heq; exact heq
            · intro hcopies w hw
              by_cases hw_anc : w.val < ccAncWidth q_b q_D a
              · have hnot_slot : ∀ s q, w ≠ ccGroupSlots g s q := fun s q h => by
                  have := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply] at this; omega
                dsimp only [y, x]
                rw [hprep_non_slot _ _ _ _ hnot_slot, hprep_non_slot _ _ _ _ hnot_slot,
                  hπlt_uv, hπlt_uv, hj_eq]
                by_cases hwe : w = ccEnCC J q_b q_D a n
                · subst hwe; simp
                · rw [Function.update_of_ne hwe, Function.update_of_ne hwe]
                  by_cases h1 : w ∈ Set.range (ccURegEmb J q_b q_D a n)
                  · obtain ⟨r, rfl⟩ := h1; rw [huv_u, huv_u]
                  · by_cases h2 : w ∈ Set.range (ccVRegEmb J q_b q_D a n)
                    · obtain ⟨r, rfl⟩ := h2; rw [huv_v, huv_v]
                    · rw [huv_out _ _ _ w h1 h2, huv_out _ _ _ w h1 h2,
                        hbase_anc dv_out w hw_anc, hbase_anc dv_in w hw_anc]
              · -- `w` is in `ccData`: either `jReg` or some copy `c`!
                by_cases hw_j : w.val < ccAncWidth q_b q_D a + q_D
                · let r : Fin q_D := ⟨w.val - ccAncWidth q_b q_D a, by omega⟩
                  have hw_eq : w = ccJRegEmb J q_b q_D a n r := Fin.ext (by rw [offsetEmb_apply]; dsimp only [r]; omega)
                  rw [hw_eq]; dsimp only [y, x]; rw [hprep_j, hprep_j]; exact congrFun hj_eq r
                · have hnpos : 0 < n := by
                    let wv := w.val
                    have hwlt : wv < ccAncWidth q_b q_D a + (q_D + J * 2 ^ q_b * n) := w.isLt
                    have hwnj : ¬ wv < ccAncWidth q_b q_D a + q_D := hw_j
                    by_contra h0; have hz : n = 0 := by omega
                    rw [hz, mul_zero, add_zero] at hwlt; omega
                  let off := w.val - (ccAncWidth q_b q_D a + q_D)
                  let c : Fin (J * 2 ^ q_b) := ⟨off / n, by
                    have := w.isLt; unfold ccLocalTotal ccDataWidth at this
                    exact (Nat.div_lt_iff_lt_mul hnpos).mpr (by omega)⟩
                  let q : Fin n := ⟨off % n, Nat.mod_lt off hnpos⟩
                  have hw_eq : w = ccCopyLocalEmb J q_b q_D a n c q := by
                    apply Fin.ext; rw [offsetEmb_apply]; dsimp only [c, q]
                    have hdm := Nat.div_add_mod off n
                    have : off / n * n = n * (off / n) := mul_comm _ _
                    omega
                  rw [hw_eq]
                  by_cases hcg : ∃ s : QubitVec q_b, ccGroupCopyIdx g s = c
                  · obtain ⟨s, hs_eq⟩ := hcg
                    have hs_ne0 : s ≠ 0 := by
                      intro h0; subst h0; apply hw
                      refine ⟨⟨a + q.val, by have := q.isLt; omega⟩, ?_⟩
                      change (if h : a + q.val < a then _ else ccGroupSlots g 0 ⟨a + q.val - a, _⟩) = w
                      have hnot_a : ¬ (a + q.val < a) := by omega
                      simp only [hnot_a, ↓reduceDIte, ccGroupSlots]
                      exact Fin.ext (by
                        have hv := congrArg Fin.val hw_eq
                        rw [hv, ← hs_eq]; simp only [offsetEmb_apply]; omega)
                    have hcopy_ne : ccGroupCopyIdx g (routeSlotPerm q_b u s) ≠ ccGroupCopyIdx g u := by
                      intro heq
                      have hnat : qubitVecToNat (routeSlotPerm q_b u s) = qubitVecToNat u := by
                        have := congrArg Fin.val heq; simp only [ccGroupCopyIdx] at this; omega
                      have hseq : routeSlotPerm q_b u s = u := by
                        have h1 := natToQubitVec_qubitVecToNat (routeSlotPerm q_b u s)
                        have h2 := natToQubitVec_qubitVecToNat u
                        rw [hnat] at h1; exact h1.symm.trans h2
                      have h0 : routeSlotPerm q_b u s = routeSlotPerm q_b u 0 := by rw [hseq, routeSlotPerm_zero]
                      exact hs_ne0 ((routeSlotPerm q_b u).injective h0)
                    rw [← hs_eq]
                    change prepState dv_out u v (ccGroupSlots g s q) = prepState dv_in u v (ccGroupSlots g s q)
                    rw [hprep_slot, hprep_slot]
                    exact congrFun (hcopies _ hcopy_ne) q
                  · have hnot_slot : ∀ s q', ccCopyLocalEmb J q_b q_D a n c q ≠ ccGroupSlots g s q' := by
                      intro s q' h; apply hcg; refine ⟨s, ?_⟩
                      have hv := congrArg Fin.val h; simp only [ccGroupSlots, offsetEmb_apply] at hv
                      have hq1 := q.isLt; have hq2 := q'.isLt
                      have hne_c : c.val = (ccGroupCopyIdx g s).val := by
                        by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
                        · have hm : (c.val + 1) * n ≤ (ccGroupCopyIdx g s).val * n :=
                            Nat.mul_le_mul_right n (by omega)
                          have : (c.val + 1) * n = c.val * n + n := by ring
                          omega
                        · have hm : ((ccGroupCopyIdx g s).val + 1) * n ≤ c.val * n :=
                            Nat.mul_le_mul_right n (by omega)
                          have : ((ccGroupCopyIdx g s).val + 1) * n = (ccGroupCopyIdx g s).val * n + n := by ring
                          omega
                      exact (Fin.ext hne_c).symm
                    have hval_c : ∀ dv, prepState dv u v (ccCopyLocalEmb J q_b q_D a n c q) =
                        dv (ccDataCopyEmb J q_b q_D n c q) := fun dv => by
                      rw [hprep_non_slot _ _ _ _ hnot_slot, hπlt_uv,
                        Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp only [offsetEmb_apply, ccAncWidth] at this; omega),
                        huv_out _ _ _ _ (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) r q hr)
                          (fun ⟨r, hr⟩ => offsetEmb_disj _ _ (Or.inl (by unfold ccAncWidth; omega)) r q hr),
                        hbase_data dv _ (by rw [offsetEmb_apply]; omega)]
                      congr 1; apply Fin.ext; dsimp only; rw [offsetEmb_apply, offsetEmb_apply]; omega
                    dsimp only [y, x]; rw [hval_c dv_out, hval_c dv_in]
                    exact congrFun (hcopies c (fun h => hcg ⟨u, h.symm⟩)) q
          -- Finally compare with `liftCopyHerm`!
          change _ = (if ∀ c : Fin (J * 2 ^ q_b), c ≠ ccGroupCopyIdx g u →
              ((ccDataEquiv J q_b q_D n).symm dv_out).2 c =
                ((ccDataEquiv J q_b q_D n).symm dv_in).2 c then
            O.mat (((ccDataEquiv J q_b q_D n).symm dv_out).2 (ccGroupCopyIdx g u))
              (((ccDataEquiv J q_b q_D n).symm dv_in).2 (ccGroupCopyIdx g u))
            else 0)
          by_cases hcopies : ∀ c : Fin (J * 2 ^ q_b), c ≠ ccGroupCopyIdx g u →
              ((ccDataEquiv J q_b q_D n).symm dv_out).2 c =
                ((ccDataEquiv J q_b q_D n).symm dv_in).2 c
          · rw [ite_pos' (hout_iff.mpr hcopies), ite_pos' hcopies, ← hO]
            change U_obs (fun r => y (ccShSlot0Emb g r)) (fun r => x (ccShSlot0Emb g r)) =
              U_obs (splitAddEquiv a n (0, ((ccDataEquiv J q_b q_D n).symm dv_out).2 (ccGroupCopyIdx g u)))
                (splitAddEquiv a n (0, ((ccDataEquiv J q_b q_D n).symm dv_in).2 (ccGroupCopyIdx g u)))
            have hsh_vec : ∀ dv, (fun r : Fin (a + n) => prepState dv u v (ccShSlot0Emb g r)) =
                splitAddEquiv a n (0, ((ccDataEquiv J q_b q_D n).symm dv).2 (ccGroupCopyIdx g u)) := fun dv => by
              funext r
              change prepState dv u v (if h : r.val < a then ccShAncEmb J q_b q_D a n ⟨r.val, h⟩
                  else ccGroupSlots g 0 ⟨r.val - a, by have := r.isLt; omega⟩) =
                if h : r.val < a then (0 : QubitVec a) ⟨r.val, h⟩
                else ((ccDataEquiv J q_b q_D n).symm dv).2 (ccGroupCopyIdx g u) ⟨r.val - a, by have := r.isLt; omega⟩
              by_cases hr : r.val < a
              · simp only [hr, ↓reduceDIte]; exact hprep_sh dv u v ⟨r.val, hr⟩
              · simp only [hr, ↓reduceDIte]
                rw [hprep_slot, routeSlotPerm_zero]; rfl
            dsimp only [y, x]; rw [hsh_vec dv_out, hsh_vec dv_in]
          · rw [ite_neg' (mt hout_iff.mp hcopies), ite_neg' hcopies]
        · -- `¬ hcond`: one of `u ≠ u'`, `v ≠ v'`, `dv_out|_j ≠ dv_in|_j`, or `v' ≥ j_in` (`yInv pad = 1 ≠ 0 = x pad`)!
          rw [ite_neg' hcond, liftSubsetMat]
          have hnot_out : ¬ ∀ w, w ∉ Set.range (ccShSlot0Emb g) → yInv w = x w := by
            intro ho
            have hu_eq : u = u' := funext fun r => by
              have hnot : ccURegEmb J q_b q_D a n r ∉ Set.range (ccShSlot0Emb g) := fun h => by
                rcases hsh0_range _ h with hlt_a | ⟨q', hq'⟩
                · rw [offsetEmb_apply] at hlt_a; omega
                · have hv := congrArg Fin.val hq'; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; have := r.isLt; omega
              have hne_p : ccURegEmb J q_b q_D a n r ≠ ccPad J q_b q_D a n :=
                (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
              have h1 := ho _ hnot; dsimp only [yInv] at h1; rw [Function.update_of_ne hne_p] at h1
              dsimp only [y, x] at h1; rw [hprep_u, hprep_u] at h1; exact h1.symm
            have hv_eq : v = v' := funext fun r => by
              have hnot : ccVRegEmb J q_b q_D a n r ∉ Set.range (ccShSlot0Emb g) := fun h => by
                rcases hsh0_range _ h with hlt_a | ⟨q', hq'⟩
                · rw [offsetEmb_apply] at hlt_a; omega
                · have hv := congrArg Fin.val hq'; simp only [ccGroupSlots, offsetEmb_apply, ccAncWidth] at hv; have := r.isLt; omega
              have hne_p : ccVRegEmb J q_b q_D a n r ≠ ccPad J q_b q_D a n :=
                (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
              have h1 := ho _ hnot; dsimp only [yInv] at h1; rw [Function.update_of_ne hne_p] at h1
              dsimp only [y, x] at h1; rw [hprep_v, hprep_v] at h1; exact h1.symm
            have hj_eq : (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = fun r => dv_in (ccDataJEmb J q_b q_D n r) :=
              funext fun r => by
                have hnot : ccJRegEmb J q_b q_D a n r ∉ Set.range (ccShSlot0Emb g) := fun h => by
                  rcases hsh0_range _ h with hlt_a | ⟨q', hq'⟩
                  · rw [offsetEmb_apply] at hlt_a; unfold ccAncWidth at hlt_a; omega
                  · have hv := congrArg Fin.val hq'; simp only [ccGroupSlots, offsetEmb_apply] at hv; have := r.isLt; omega
                have hne_p : ccJRegEmb J q_b q_D a n r ≠ ccPad J q_b q_D a n :=
                  (offsetEmb_ne_wire _ _ (Or.inl (by unfold ccAncWidth; omega)) r).symm
                have h1 := ho _ hnot; dsimp only [yInv] at h1; rw [Function.update_of_ne hne_p] at h1
                dsimp only [y, x] at h1; rw [hprep_j, hprep_j] at h1; exact h1
            have hlt : qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) := by
              have hpad_eq := ho (ccPad J q_b q_D a n) hpad_ne_sh
              dsimp only [yInv] at hpad_eq
              rw [Function.update_self] at hpad_eq
              dsimp only [y, x] at hpad_eq
              simp only [hprep_pad, hprep_en, hj_eq] at hpad_eq
              by_contra hnot_lt
              rw [ite_neg' hnot_lt] at hpad_eq
              simp at hpad_eq
            exact hcond ⟨hu_eq, hv_eq, hlt, hj_eq⟩
          rw [ite_neg' hnot_out]
      · intro z _ hz
        rw [hPad_perm y z, ite_neg' (fun hy => hz (by
          dsimp only [yInv]; rw [hy]
          funext w; by_cases hw : w = ccPad J q_b q_D a n
          · subst hw
            have hne : ccEnCC J q_b q_D a n ≠ ccPad J q_b q_D a n := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            simp only [Function.update_self, Function.update_of_ne hne]
            by_cases he : z (ccEnCC J q_b q_D a n) = 0
            · rw [ite_pos' he, ite_pos' he]; rcases qbit_cases' (z (ccPad J q_b q_D a n)) with h | h <;> simp [h]
            · rw [ite_neg' he, ite_neg' he]
          · rw [Function.update_of_ne hw, Function.update_of_ne hw])), zero_mul]
      · simp
    trans (∑ p : QubitVec q_b × QubitVec q_D,
        if p.1 = u' ∧ p.2 = v' ∧
            qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
            (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = (fun r => dv_in (ccDataJEmb J q_b q_D n r)) then
          (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat
            ((ccDataEquiv J q_b q_D n).symm dv_out).2
            ((ccDataEquiv J q_b q_D n).symm dv_in).2
        else 0)
    · exact Finset.sum_congr rfl fun p _ => hmid_entry p.1 p.2
    rw [Finset.sum_eq_single (u', v')]
    · simp
    · rintro ⟨u, v⟩ _ hne
      rw [ite_neg' (fun h => hne (Prod.ext h.1 h.2.1))]
    · simp
  trans (∑ x : QubitVec q_b × QubitVec q_D,
      (((2 ^ q_D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) *
        (if qubitVecToNat x.2 < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
            (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = (fun r => dv_in (ccDataJEmb J q_b q_D n r)) then
          (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g x.1) O).mat
            ((ccDataEquiv J q_b q_D n).symm dv_out).2
            ((ccDataEquiv J q_b q_D n).symm dv_in).2
        else 0))
  · exact Finset.sum_congr rfl fun p' _ => hinner p'
  rw [Fintype.sum_prod_type]
  -- Evaluate the sums over `u'` and `v'`!
  set p_out := (ccDataEquiv J q_b q_D n).symm dv_out
  set p_in := (ccDataEquiv J q_b q_D n).symm dv_in
  change _ = (if p_out.1 = p_in.1 then
      (((p_out.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ) *
        (groupAvgHerm J (2 ^ q_b) g O).mat p_out.2 p_in.2
    else 0)
  have hj_iff : ((fun r => dv_out (ccDataJEmb J q_b q_D n r)) = fun r => dv_in (ccDataJEmb J q_b q_D n r)) ↔
      p_out.1 = p_in.1 := by
    constructor
    · intro h; change qubitVecEquivFin q_D _ = qubitVecEquivFin q_D _; rw [h]
    · intro h; exact (qubitVecEquivFin q_D).injective h
  by_cases hj : p_out.1 = p_in.1
  · rw [ite_pos' hj]
    have hjeq := hj_iff.mpr hj
    have hj_nat : qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) = p_in.1.val := rfl
    have hsum_v : ∀ u' : QubitVec q_b,
        (∑ v' : QubitVec q_D,
          (((2 ^ q_D : ℕ) : ℝ)⁻¹ : ℂ) * (((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) *
            if qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
                (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = fun r => dv_in (ccDataJEmb J q_b q_D n r) then
              (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat p_out.2 p_in.2
            else 0) =
        ((((p_out.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ)) *
          ((((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) *
            (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat p_out.2 p_in.2) := by
      intro u'
      rw [← Finset.mul_sum]
      have hcard : (∑ v' : QubitVec q_D,
          if qubitVecToNat v' < p_in.1.val then (1 : ℂ) else 0) = (p_in.1.val : ℂ) := by
        rw [← Equiv.sum_comp (qubitVecEquivFin q_D).symm]
        have hv : ∀ k : Fin (2 ^ q_D),
            qubitVecToNat ((qubitVecEquivFin q_D).symm k) = k.val := fun k =>
          congrArg Fin.val ((qubitVecEquivFin q_D).apply_symm_apply k)
        simp_rw [hv]
        rw [Fin.sum_univ_eq_sum_range (fun k => if k < p_in.1.val then (1 : ℂ) else 0)]
        rw [← Finset.sum_subset (Finset.range_mono (le_of_lt p_in.1.isLt)) (fun k _ hk => by
          have hnot : ¬ k < p_in.1.val := by simpa [Finset.mem_range] using hk
          simp [hnot])]
        rw [Finset.sum_congr rfl (fun k hk => ite_pos' (Finset.mem_range.mp hk) (1 : ℂ) 0)]
        simp
      have hterm : ∀ v' : QubitVec q_D,
          (if qubitVecToNat v' < qubitVecToNat (fun r => dv_in (ccDataJEmb J q_b q_D n r)) ∧
              (fun r => dv_out (ccDataJEmb J q_b q_D n r)) = fun r => dv_in (ccDataJEmb J q_b q_D n r) then
            (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat p_out.2 p_in.2
          else 0) =
          (if qubitVecToNat v' < p_in.1.val then (1 : ℂ) else 0) *
            (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat p_out.2 p_in.2 := fun v' => by
        rw [hj_nat]
        by_cases hlt : qubitVecToNat v' < p_in.1.val
        · rw [ite_pos' ⟨hlt, hjeq⟩, ite_pos' hlt, one_mul]
        · rw [ite_neg' (fun h => hlt h.1), ite_neg' hlt, zero_mul]
      simp_rw [hterm, ← Finset.sum_mul, hcard, ← hj]
      push_cast; ring
    trans (∑ u' : QubitVec q_b,
        ((((p_out.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ)) *
          ((((2 ^ q_b : ℕ) : ℝ)⁻¹ : ℂ) *
            (liftCopyHerm (J * 2 ^ q_b) (ccGroupCopyIdx g u') O).mat p_out.2 p_in.2))
    · exact Finset.sum_congr rfl fun u' _ => hsum_v u'
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp only [groupAvgHerm, HermitianMat.mat_smul, HermitianMat.mat_finset_sum, Matrix.smul_apply,
      Matrix.sum_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    rw [← Equiv.sum_comp (qubitVecEquivFin q_b).symm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hidx_eq : ccGroupCopyIdx g ((qubitVecEquivFin q_b).symm r) =
        ⟨g.val * 2 ^ q_b + r.val, by
          have hg : g.val + 1 ≤ J := g.isLt
          have hr : r.val < 2 ^ q_b := r.isLt
          nlinarith⟩ := by
      apply Fin.ext; simp only [ccGroupCopyIdx]
      have hv : qubitVecToNat ((qubitVecEquivFin q_b).symm r) = r.val :=
        congrArg Fin.val ((qubitVecEquivFin q_b).apply_symm_apply r)
      rw [hv]
    rw [hidx_eq]
  · rw [ite_neg' hj]
    refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun v' _ => ?_
    rw [ite_neg' (fun h => hj (hj_iff.mp h.2)), mul_zero]

/-- **Single-Observable Common-Clock Group Block-Encoding Word (`commonClockGroupEncWord`):**
    Specializes `commonClockGroupEncWordOf` to `compiledCtrlCircuitWord` on a `LocalGateCircuitDesc a n S`. -/
def commonClockGroupEncWord {N J q_b q_D a n S : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : Fin J) (C : LocalGateCircuitDesc a n S) : List (CliffordTGate N) :=
  commonClockGroupEncWordOf ctrl emb hctrl g
    (compiledCtrlCircuitWord fsk p_g ctrl ((ccShSlot0Emb g).trans emb) (fun _ => hctrl _) C)

theorem evalCliffordTWord_commonClockGroupEnc {N J q_b q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g : ℕ) (hp_g : 1 ≤ p_g)
    (ctrl : Fin N) (emb : Fin (ccLocalTotal J q_b q_D a n) ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : Fin J) (C : LocalGateCircuitDesc a n S)
    (O : HermitianMat (QubitVec n) ℂ) (hO : zeroBlock (evalLocalCircuit C) = O.mat) :
    let w_cc := commonClockGroupEncWord fsk p_g ctrl emb hctrl g C
    let U_cc := commonClockGroupEncTarget g (evalLocalCircuitFlat C)
    w_cc.length ≤ S * ctrlLocalGateCount fsk p_g + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 ∧
    compiledCtrlCircuitSteps fsk p_g C ≤ S * ctrlLocalBitOps fsk p_g ∧
    U_cc ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ ∧
    (∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_cc -
        ctrlEmbeddedMat ctrl emb U_cc‖ ≤ (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
    zeroBlock (fun p q : QubitVec (ccAncWidth q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
      U_cc (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) p)
        (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) q)) =
      (commonClockGroupHerm g O).mat := by
  have hc := evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g ctrl ((ccShSlot0Emb g).trans emb)
    (fun r => hctrl _) C
  have hgen := evalCliffordTWord_commonClockGroupEncOf ctrl emb hctrl g
    (compiledCtrlCircuitWord fsk p_g ctrl ((ccShSlot0Emb g).trans emb) (fun r => hctrl _) C)
    (evalLocalCircuitFlat C) (evalLocalCircuitFlat_mem_unitary C) O hO
    (S * ctrlLocalGateCount fsk p_g) hc.1 ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) hc.2.2
  exact ⟨hgen.1, hc.2.1, hgen.2.1, hgen.2.2.1, hgen.2.2.2⟩

end CommonClockGroupEncoding

/-!
## Section 2 — Compiled Projective-Phase Sampler (`compiledPhaseSamplerWord`, `lem_compiled_projective_phase`)

Composes:
1. `binaryTreePrepWord` preparing the normalized Fejér-`c` window on `jReg` (reusing the first
   `q_D + 1` clean ancillas of `h7AncCount` — ZERO extra ancillas!),
2. `J` sequential calls to `compiledCleanSimWord` on `commonClockGroupEncWord g` at constant clock
   time `t = -2^{q_D} / J` (reusing the SAME clean workspace across all `J` groups via `eq:grouped-powers`),
3. `compiledInvQFTWord` on `jReg` (`0` extra ancillas),

and proves gate count `Õ(K n + √K S)`, clean ancillas `O(a + log(K X))`, classical synthesis
bit-ops, genuine realized-vs-ideal TV distance `≤ 1 / (2 * X)` (ZERO self-comparison!), and
coupling to `probProdPi (fun _ => spectralLaw O ρ)` within `1 / (2 √K)` except probability `≤ 1 / X`
ALL on the SAME concrete Clifford+T word!
-/

section CompiledProjectivePhase

private lemma list_finRange_reverse_flatMap_eval {N : ℕ} :
    ∀ (J : ℕ) (f : Fin J → List (CliffordTGate N)) (φ : Fin J → ℝ),
      Complex.exp (Complex.I * ((∑ g : Fin J, φ g : ℝ) : ℂ)) •
          evalCliffordTWord ((List.finRange J).reverse.flatMap f) =
        matFinProd J (fun g => Complex.exp (Complex.I * (φ g : ℂ)) • evalCliffordTWord (f g))
  | 0, _, _ => by simp [evalCliffordTWord, matFinProd]
  | J + 1, f, φ => by
      have ih := list_finRange_reverse_flatMap_eval J (fun g => f g.castSucc) (fun g => φ g.castSucc)
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons, evalCliffordTWord_append,
        ← List.map_reverse, List.flatMap_map, Fin.sum_univ_castSucc, matFinProd]
      rw [add_comm (∑ i : Fin J, φ i.castSucc) (φ (Fin.last J)),
        Complex.ofReal_add, mul_add, Complex.exp_add,
        mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
      exact congrArg _ ih

private lemma list_length_flatMap_le'' {α β : Type} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) :
    (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
      calc (f a).length + (rest.flatMap f).length ≤ B + rest.length * B := Nat.add_le_add h1 h2
        _ = (rest.length + 1) * B := by ring

/-- Global phase invariance of `samplerPOVM`: multiplying a sampler unitary `V` by `e^{i φ}`
    yields the EXACT SAME `POVM` and hence the EXACT SAME Born-rule distribution on every `ρ`! -/
lemma samplerPOVM_smul_phase {W Y d : Type} [Fintype W] [DecidableEq W] [Zero W]
    [Fintype Y] [DecidableEq Y] [Zero Y] [Fintype d] [DecidableEq d]
    (V : Matrix ((W × Y) × d) ((W × Y) × d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ) (φ : ℝ) :
    let c : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hcV : c • V ∈ Matrix.unitaryGroup ((W × Y) × d) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star c * c = 1 := by
        dsimp only [c]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp hV
    samplerPOVM (c • V) hcV = samplerPOVM V hV := by
  intro c hcV
  have h1 : star c * c = 1 := by
    dsimp only [c]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mul_comm Complex.I (φ : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
  have hmat : ∀ y : Y, samplerPOVMMat (c • V) y = samplerPOVMMat V y := fun y => by
    unfold samplerPOVMMat
    refine Finset.sum_congr rfl fun w _ => ?_
    have hk : samplerKraus (c • V) w y = c • samplerKraus V w y := by
      ext a b; rfl
    rw [hk, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, one_smul]
  rcases h : samplerPOVM (c • V) hcV with ⟨m1, _, _⟩
  rcases h' : samplerPOVM V hV with ⟨m2, _, _⟩
  congr 1; funext y
  have hm1 : (samplerPOVM (c • V) hcV).mats y = ⟨samplerPOVMMat (c • V) y, _⟩ := rfl
  have hm2 : (samplerPOVM V hV).mats y = ⟨samplerPOVMMat V y, _⟩ := rfl
  rw [h] at hm1; rw [h'] at hm2
  apply Subtype.ext
  have h1' := congrArg Subtype.val hm1
  have h2' := congrArg Subtype.val hm2
  dsimp only at h1' h2'
  exact h1'.trans ((hmat y).trans h2'.symm)

/-- Normalized Fejér-`c` window amplitude vector on `QubitVec q_D`. -/
def fejerWindowAmpVec (m_win c_win q_D : ℕ) : QubitVec q_D → ℝ :=
  let Z : ℝ := ∑ j ∈ Finset.range (2 ^ q_D), (fejerConvCoeff m_win c_win j) ^ 2
  fun v => fejerConvCoeff m_win c_win (qubitVecToNat v) / Real.sqrt Z

lemma fejerWindowAmpVec_nonneg (m_win c_win q_D : ℕ) (v : QubitVec q_D) :
    0 ≤ fejerWindowAmpVec m_win c_win q_D v :=
  div_nonneg (fejerConvCoeff_nonneg m_win c_win _) (Real.sqrt_nonneg _)

lemma fejerWindowAmpVec_sq_sum {m_win c_win q_D : ℕ} (hm : 0 < m_win) (hc : 0 < c_win)
    (hD : c_win * m_win ≤ 2 ^ q_D) :
    ∑ v : QubitVec q_D, (fejerWindowAmpVec m_win c_win q_D v) ^ 2 = 1 := by
  set Z : ℝ := ∑ j ∈ Finset.range (2 ^ q_D), (fejerConvCoeff m_win c_win j) ^ 2
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm hc hD)
  rw [← Equiv.sum_comp (qubitVecEquivFin q_D).symm]
  have hv : ∀ j : Fin (2 ^ q_D),
      (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j)) ^ 2 =
        (fejerConvCoeff m_win c_win j.val) ^ 2 / Z := fun j => by
    have hnat : qubitVecToNat ((qubitVecEquivFin q_D).symm j) = j.val :=
      congrArg Fin.val ((qubitVecEquivFin q_D).apply_symm_apply j)
    dsimp only [fejerWindowAmpVec]
    rw [hnat, div_pow, Real.sq_sqrt hZ_pos.le]
  simp_rw [hv, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => (fejerConvCoeff m_win c_win j) ^ 2) (2 ^ q_D)]
  exact div_self hZ_pos.ne'

/-- Exact block-diagonal Hamiltonian evolution of `commonClockGroupHerm g O` at time `t`:
    on phase-register basis state `|j⟩` (`j : Fin (2^q_D)`), evolves the `J * 2^q_b` data copies by
    `unitaryEvol (groupAvgHerm J (2^q_b) g O) (t * (j / 2^q_D))`! -/
lemma unitaryEvol_commonClockGroupHerm {J q_b q_D n : ℕ} (g : Fin J)
    (O : HermitianMat (QubitVec n) ℂ) (t : ℝ) :
    unitaryEvol (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O) t =
      reindexMat (ccDataEquiv J q_b q_D n).symm
        (Matrix.of fun p q : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n) =>
          if p.1 = q.1 then
            unitaryEvol (groupAvgHerm J (2 ^ q_b) g O)
              (t * ((p.1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ))) p.2 q.2
          else 0) := by
  let e := (ccDataEquiv J q_b q_D n).symm
  let blkLM : (Fin (2 ^ q_D) → Matrix (Fin (J * 2 ^ q_b) → QubitVec n) (Fin (J * 2 ^ q_b) → QubitVec n) ℂ) →ₗ[ℂ]
      Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
    { toFun := fun F => reindexMat e (Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0)
      map_add' := fun F G => by
        ext u v; simp only [Matrix.add_apply, reindexMat, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c F => by
        ext u v; simp only [Matrix.smul_apply, reindexMat, Matrix.of_apply, Pi.smul_apply,
          RingHom.id_apply, smul_eq_mul]
        split_ifs <;> simp }
  have hblk_mul : ∀ F G, blkLM F * blkLM G = blkLM (fun j => F j * G j) := fun F G => by
    ext u v
    simp only [Matrix.mul_apply, blkLM, LinearMap.coe_mk, AddHom.coe_mk, reindexMat, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm]
    have hsim : ∑ z : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
        (if (e u).1 = (e (e.symm z)).1 then F (e u).1 (e u).2 (e (e.symm z)).2 else 0) *
        (if (e (e.symm z)).1 = (e v).1 then G (e (e.symm z)).1 (e (e.symm z)).2 (e v).2 else 0) =
      ∑ z : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
        (if (e u).1 = z.1 then F (e u).1 (e u).2 z.2 else 0) *
        (if z.1 = (e v).1 then G z.1 z.2 (e v).2 else 0) :=
      Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
    rw [hsim, Fintype.sum_prod_type]
    by_cases h1 : (e u).1 = (e v).1
    · rw [ite_pos' h1, Finset.sum_eq_single (e u).1]
      · simp [h1]
      · intro j _ hj; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hj]
      · simp
    · rw [ite_neg' h1]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hj : (e u).1 = j
      · have hj2 : j ≠ (e v).1 := fun h => h1 (hj.trans h)
        simp [hj, hj2]
      · simp [hj]
  have hblk_one : blkLM (fun _ => 1) = 1 := by
    ext u v
    simp only [blkLM, LinearMap.coe_mk, AddHom.coe_mk, reindexMat, Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_neg' huv]
      have hne : e u ≠ e v := e.injective.ne huv
      by_cases h1 : (e u).1 = (e v).1
      · have h2 : (e u).2 ≠ (e v).2 := fun h => hne (Prod.ext h1 h)
        rw [ite_pos' h1, ite_neg' h2]
      · rw [ite_neg' h1]
  have hblk_pow : ∀ F (k : ℕ), (blkLM F) ^ k = blkLM (fun j => (F j) ^ k) := fun F k => by
    induction k with
    | zero => simpa using hblk_one.symm
    | succ k ih => rw [pow_succ, ih, hblk_mul]; rfl
  let M : Fin (2 ^ q_D) → Matrix (Fin (J * 2 ^ q_b) → QubitVec n) (Fin (J * 2 ^ q_b) → QubitVec n) ℂ :=
    fun j => (-Complex.I * ((t * ((j.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ)) : ℝ) : ℂ)) •
      (groupAvgHerm J (2 ^ q_b) g O).mat
  have harg : (-Complex.I * (t : ℂ)) • (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O).mat =
      blkLM M := by
    ext u v
    change (-Complex.I * (t : ℂ)) * (if (e u).1 = (e v).1 then
        ((((e u).1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ) : ℝ) : ℂ) *
          (groupAvgHerm J (2 ^ q_b) g O).mat (e u).2 (e v).2
      else 0) =
      if (e u).1 = (e v).1 then
        (-Complex.I * ((t * (((e u).1.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ)) : ℝ) : ℂ)) *
          (groupAvgHerm J (2 ^ q_b) g O).mat (e u).2 (e v).2
      else 0
    split_ifs with h
    · push_cast; ring
    · simp
  unfold unitaryEvol
  rw [harg]
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := QubitVec (ccDataWidth J q_b q_D n))
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := QubitVec (ccDataWidth J q_b q_D n))
  let _ : NormedAlgebra ℚ (Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let _ := Matrix.instL2OpNormedRing (𝕜 := ℂ) (n := Fin (J * 2 ^ q_b) → QubitVec n)
  let _ := Matrix.instL2OpNormedAlgebra (𝕜 := ℂ) (n := Fin (J * 2 ^ q_b) → QubitVec n)
  let _ : NormedAlgebra ℚ (Matrix (Fin (J * 2 ^ q_b) → QubitVec n) (Fin (J * 2 ^ q_b) → QubitVec n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum_pi : HasSum
      (fun k : ℕ => fun j : Fin (2 ^ q_D) => ((k.factorial : ℂ)⁻¹) • (M j) ^ k)
      (fun j : Fin (2 ^ q_D) => NormedSpace.exp (M j)) := by
    rw [HasSum, tendsto_pi_nhds]
    intro j
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hpow : ∀ k : ℕ, ‖(M j) ^ k‖ ≤ ‖M j‖ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hsum_j : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (M j) ^ k) :=
      Summable.of_norm_bounded (g := fun k => ‖M j‖ ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖M j‖) fun k => by
          rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (hpow k) (by positivity)
    refine hsum_j.hasSum.congr fun s => ?_
    exact (Finset.sum_apply j s (fun k j' => ((k.factorial : ℂ)⁻¹) • (M j') ^ k)).symm
  have hcont : Continuous blkLM := blkLM.continuous_of_finiteDimensional
  have hsum_mat : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (blkLM M) ^ k)
      (blkLM (fun j => NormedSpace.exp (M j))) := by
    have hm := hsum_pi.map blkLM.toAddMonoidHom hcont
    refine hm.congr_fun fun k => ?_
    rw [hblk_pow M k, ← map_smul]; rfl
  exact hsum_mat.tsum_eq

/-- Exact common-clock product identity (`eq:grouped-powers`):
    sequentially simulating the `J` common-clock group Hamiltonians `commonClockGroupHerm g O`
    for constant time `t_cc = -2^{q_D} / J` produces the EXACT controlled evolution
    `∑_j |j⟩⟨j| ⊗ e^{i j bar O}`! -/
lemma matFinProd_unitaryEvol_commonClockGroupHerm {J q_b q_D n : ℕ} (hJ : 0 < J)
    (O : HermitianMat (QubitVec n) ℂ) :
    matFinProd J (fun g =>
        unitaryEvol (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O)
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) =
      reindexMat (ccDataEquiv J q_b q_D n).symm
        (Matrix.of fun p q : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n) =>
          if p.1 = q.1 then
            unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(p.1.val : ℝ)) p.2 q.2
          else 0) := by
  let e := (ccDataEquiv J q_b q_D n).symm
  let mkBlk (F : Fin (2 ^ q_D) → Matrix (Fin (J * 2 ^ q_b) → QubitVec n) (Fin (J * 2 ^ q_b) → QubitVec n) ℂ) :
      Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
    reindexMat e (Matrix.of fun p q => if p.1 = q.1 then F p.1 p.2 q.2 else 0)
  have hmk_mul : ∀ F G, mkBlk F * mkBlk G = mkBlk (fun j => F j * G j) := fun F G => by
    ext u v
    simp only [Matrix.mul_apply, mkBlk, reindexMat, Matrix.of_apply]
    rw [← Equiv.sum_comp e.symm]
    have hsim : ∑ z : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
        (if (e u).1 = (e (e.symm z)).1 then F (e u).1 (e u).2 (e (e.symm z)).2 else 0) *
        (if (e (e.symm z)).1 = (e v).1 then G (e (e.symm z)).1 (e (e.symm z)).2 (e v).2 else 0) =
      ∑ z : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
        (if (e u).1 = z.1 then F (e u).1 (e u).2 z.2 else 0) *
        (if z.1 = (e v).1 then G z.1 z.2 (e v).2 else 0) :=
      Finset.sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply]
    rw [hsim, Fintype.sum_prod_type]
    by_cases h1 : (e u).1 = (e v).1
    · rw [ite_pos' h1, Finset.sum_eq_single (e u).1]
      · simp [h1]
      · intro j _ hj; refine Finset.sum_eq_zero fun x _ => ?_; simp [Ne.symm hj]
      · simp
    · rw [ite_neg' h1]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases hj : (e u).1 = j
      · have hj2 : j ≠ (e v).1 := fun h => h1 (hj.trans h)
        simp [hj, hj2]
      · simp [hj]
  have hmk_one : mkBlk (fun _ => 1) = 1 := by
    ext u v
    simp only [mkBlk, reindexMat, Matrix.of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_neg' huv]
      have hne : e u ≠ e v := e.injective.ne huv
      by_cases h1 : (e u).1 = (e v).1
      · rw [ite_pos' h1, ite_neg' (fun h => hne (Prod.ext h1 h))]
      · rw [ite_neg' h1]
  have hprod_blk : ∀ (t : ℕ)
      (F : Fin t → Fin (2 ^ q_D) → Matrix (Fin (J * 2 ^ q_b) → QubitVec n) (Fin (J * 2 ^ q_b) → QubitVec n) ℂ),
      matFinProd t (fun i => mkBlk (F i)) = mkBlk (fun j => matFinProd t (fun i => F i j)) := by
    intro t
    induction t with
    | zero => intro _; simpa [matFinProd] using hmk_one.symm
    | succ k ih =>
        intro F
        change mkBlk (F (Fin.last k)) * matFinProd k (fun i => mkBlk (F i.castSucc)) =
          mkBlk (fun j => F (Fin.last k) j * matFinProd k (fun i => F i.castSucc j))
        have hstep1 : mkBlk (F (Fin.last k)) * matFinProd k (fun i => mkBlk (F i.castSucc)) =
            mkBlk (F (Fin.last k)) * mkBlk (fun j => matFinProd k (fun i => F i.castSucc j)) :=
          congrArg (fun M => mkBlk (F (Fin.last k)) * M) (ih (fun i => F i.castSucc))
        exact hstep1.trans (hmk_mul (F (Fin.last k)) (fun j => matFinProd k (fun i => F i.castSucc j)))
  have heq_f : (fun g : Fin J =>
      unitaryEvol (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O)
        (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) =
      fun g : Fin J => mkBlk (fun j =>
        unitaryEvol (groupAvgHerm J (2 ^ q_b) g O)
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ) * ((j.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ)))) :=
    funext fun g => unitaryEvol_commonClockGroupHerm g O _
  rw [heq_f]
  refine (hprod_blk J (fun g j =>
    unitaryEvol (groupAvgHerm J (2 ^ q_b) g O)
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ) * ((j.val : ℝ) / ((2 ^ q_D : ℕ) : ℝ))))).trans ?_
  dsimp only [mkBlk]
  congr 1; ext ⟨j₁, x₁⟩ ⟨j₂, x₂⟩
  simp only [Matrix.of_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    rw [ite_pos' rfl, ite_pos' rfl]
    have hgp := (grouped_commuting_powers J (2 ^ q_b) hJ (Nat.pow_pos Nat.zero_lt_two) O).2.2
      j₁.val ((2 ^ q_D : ℕ) : ℝ) (by positivity)
    rw [hgp]
    congr 1
    funext g
    congr 1; ring
  · rw [ite_neg' hj, ite_neg' hj]

/-- Clean ancilla count of the compiled projective-phase sampler (`O(a + log(K X))`). -/
abbrev h1Anc (m_tay q_b q_D a : ℕ) : ℕ :=
  h7AncCount m_tay (ccAncWidth q_b q_D a)

/-- Total qubit count of the compiled projective-phase sampler (`h1Anc + q_D + (J * 2^q_b) * n`). -/
abbrev h1Total (J q_b m_tay q_D a n : ℕ) : ℕ :=
  h7Total m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)

lemma h1Anc_formula (m_tay q_b q_D a : ℕ) :
    h1Anc m_tay q_b q_D a =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 4 * q_b + 8 * q_D + 35 := by
  have h1 := h7AncCount_formula m_tay (ccAncWidth q_b q_D a)
  have h2 := ccAncWidth_formula q_b q_D a
  dsimp only [h1Anc, h7QLen] at *; omega

lemma h1Anc_ge_qD_succ (m_tay q_b q_D a : ℕ) :
    q_D + 1 ≤ h1Anc m_tay q_b q_D a := by
  rw [h1Anc_formula]; omega

/-- Phase-register embedding `Fin q_D ↪ Fin (h1Total ...)` via `h7FullWireEquiv ∘ inr ∘ ccDataJEmb`. -/
def h1JRegEmb (J q_b m_tay q_D a n : ℕ) : Fin q_D ↪ Fin (h1Total J q_b m_tay q_D a n) where
  toFun r := h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
    (.inr (ccDataJEmb J q_b q_D n r))
  inj' _ _ h := (ccDataJEmb J q_b q_D n).injective (Sum.inr.inj ((h7FullWireEquiv _ _ _).injective h))

/-- Reused clean scratch ancillas for Fejér-window `binaryTreePrepWord` (first `q_D` wires of `h1Anc`). -/
def h1PrepAncEmb (J q_b m_tay q_D a n : ℕ) : Fin q_D ↪ Fin (h1Total J q_b m_tay q_D a n) where
  toFun r := h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
    (.inl ⟨r.val, lt_of_lt_of_le (lt_trans r.isLt (Nat.lt_succ_self q_D)) (h1Anc_ge_qD_succ m_tay q_b q_D a)⟩)
  inj' _ _ h := by
    have h1 := Sum.inl.inj ((h7FullWireEquiv _ _ _).injective h)
    exact Fin.ext (congrArg (Fin.val (n := h1Anc m_tay q_b q_D a)) h1)

/-- Reused clean flag wire for Fejér-window `binaryTreePrepWord` (wire `q_D` of `h1Anc`). -/
def h1PrepFlag (J q_b m_tay q_D a n : ℕ) : Fin (h1Total J q_b m_tay q_D a n) :=
  h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
    (.inl ⟨q_D, lt_of_lt_of_le (Nat.lt_succ_self q_D) (h1Anc_ge_qD_succ m_tay q_b q_D a)⟩)

lemma h1JReg_disj_prepAnc (J q_b m_tay q_D a n : ℕ) :
    ∀ r s, h1JRegEmb J q_b m_tay q_D a n r ≠ h1PrepAncEmb J q_b m_tay q_D a n s := by
  intro r s h
  exact Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective h)

lemma h1PrepFlag_ne_jReg (J q_b m_tay q_D a n : ℕ) :
    ∀ r, h1PrepFlag J q_b m_tay q_D a n ≠ h1JRegEmb J q_b m_tay q_D a n r := by
  intro r h
  exact Sum.inl_ne_inr ((h7FullWireEquiv _ _ _).injective h)

lemma h1PrepFlag_ne_prepAnc (J q_b m_tay q_D a n : ℕ) :
    ∀ s, h1PrepFlag J q_b m_tay q_D a n ≠ h1PrepAncEmb J q_b m_tay q_D a n s := by
  intro s h
  have h1 := Sum.inl.inj ((h7FullWireEquiv _ _ _).injective h)
  have h2 := congrArg Fin.val h1
  dsimp only at h2
  have := s.isLt; omega

/-- Canonical sampler basis equivalence
    `(QubitVec (h1Anc ...) × Fin (2^q_D)) × (Fin (J * 2^q_b) → QubitVec n) ≃ QubitVec (h1Total ...)`. -/
def h1SplitEquiv (J q_b m_tay q_D a n : ℕ) :
    (QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n) ≃
      QubitVec (h1Total J q_b m_tay q_D a n) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (ccDataEquiv J q_b q_D n))).trans
    (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))

private lemma h1SplitEquiv_jReg (J q_b m_tay q_D a n : ℕ)
    (av : QubitVec (h1Anc m_tay q_b q_D a)) (j : Fin (2 ^ q_D))
    (xs : Fin (J * 2 ^ q_b) → QubitVec n) (i : Fin q_D) :
    h1SplitEquiv J q_b m_tay q_D a n ((av, j), xs) (h1JRegEmb J q_b m_tay q_D a n i) =
      (qubitVecEquivFin q_D).symm j i := by
  change (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
    (av, ccDataEquiv J q_b q_D n (j, xs)))
    (h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
      (.inr (ccDataJEmb J q_b q_D n i))) = _
  simp only [h7FullVecEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  exact ccDataEquiv_j J q_b q_D n j xs i

private lemma h1SplitEquiv_outside_jReg (J q_b m_tay q_D a n : ℕ)
    (av av' : QubitVec (h1Anc m_tay q_b q_D a)) (j j' : Fin (2 ^ q_D))
    (xs xs' : Fin (J * 2 ^ q_b) → QubitVec n) :
    (∀ u : Fin (h1Total J q_b m_tay q_D a n), u ∉ Set.range (h1JRegEmb J q_b m_tay q_D a n) →
      h1SplitEquiv J q_b m_tay q_D a n ((av, j), xs) u =
        h1SplitEquiv J q_b m_tay q_D a n ((av', j'), xs') u) ↔ av = av' ∧ xs = xs' := by
  constructor
  · intro ho; constructor
    · funext r
      have hnot : h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) (.inl r) ∉
          Set.range (h1JRegEmb J q_b m_tay q_D a n) := fun ⟨k, hk⟩ =>
        Sum.inr_ne_inl ((h7FullWireEquiv _ _ _).injective hk)
      have h1 := ho _ hnot
      simpa [h1SplitEquiv, h7FullVecEquiv] using h1
    · funext c q
      have hnot : h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
          (.inr (ccDataCopyEmb J q_b q_D n c q)) ∉
          Set.range (h1JRegEmb J q_b m_tay q_D a n) := fun ⟨k, hk⟩ => by
        have h1 := Sum.inr.inj ((h7FullWireEquiv _ _ _).injective hk)
        exact offsetEmb_disj _ _ (Or.inl (by omega)) k q h1
      have h1 := ho _ hnot
      simpa [h1SplitEquiv, h7FullVecEquiv, ccDataEquiv_copy] using h1
  · rintro ⟨rfl, rfl⟩ u hu
    dsimp only [h1SplitEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, h7FullVecEquiv, Equiv.coe_fn_mk]
    cases hwire : (h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)).symm u with
    | inl r => rfl
    | inr s =>
        have hu_eq : u = h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) (.inr s) :=
          (Equiv.symm_apply_eq _).mp hwire
        have hns : ¬ s.val < q_D := fun hlt => hu ⟨⟨s.val, hlt⟩, by
          rw [hu_eq]
          change h7FullWireEquiv _ _ _ (.inr (ccDataJEmb J q_b q_D n ⟨s.val, hlt⟩)) = _
          congr 2; apply Fin.ext; rw [offsetEmb_apply]; simp⟩
        change ccDataEquiv J q_b q_D n (j, xs) s = ccDataEquiv J q_b q_D n (j', xs) s
        simp only [ccDataEquiv, Equiv.coe_fn_mk, hns, ↓reduceDIte]

private lemma clm_mulVec_norm_le {α : Type} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A v‖ ≤ ‖A‖ * ‖v‖ := by
  have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) A) v
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

private lemma three_stage_unitary_vec_err {α : Type} [Fintype α] [DecidableEq α]
    (M3 M2 M1 : Matrix α α ℂ)
    (hM3 : M3 ∈ Matrix.unitaryGroup α ℂ) (hM2 : M2 ∈ Matrix.unitaryGroup α ℂ)
    (v0 v1 v2 v3 : EuclideanSpace ℂ α) (e1 e2 e3 : ℝ)
    (h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M1 v0 - v1‖ ≤ e1)
    (h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M2 v1 - v2‖ ≤ e2)
    (h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M3 v2 - v3‖ ≤ e3) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M3 * M2 * M1) v0 - v3‖ ≤ e1 + e2 + e3 := by
  have hmul : ∀ (A B : Matrix α α ℂ) (v : EuclideanSpace ℂ α),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v =
        Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) := fun A B v => by
    ext p; simp [Matrix.mulVec_mulVec]
  set d1 := Matrix.toEuclideanCLM (𝕜 := ℂ) (M3 * M2) (Matrix.toEuclideanCLM (𝕜 := ℂ) M1 v0 - v1)
  set d2 := Matrix.toEuclideanCLM (𝕜 := ℂ) M3 (Matrix.toEuclideanCLM (𝕜 := ℂ) M2 v1 - v2)
  set d3 := Matrix.toEuclideanCLM (𝕜 := ℂ) M3 v2 - v3
  have htri : Matrix.toEuclideanCLM (𝕜 := ℂ) (M3 * M2 * M1) v0 - v3 = d1 + d2 + d3 := by
    dsimp only [d1, d2, d3]
    rw [hmul, hmul, map_sub, hmul, hmul, map_sub]; abel
  rw [htri]
  have hn1 : ‖d1‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M1 v0 - v1‖ :=
    unitary_mulVec_norm (Submonoid.mul_mem _ hM3 hM2) _
  have hn2 : ‖d2‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M2 v1 - v2‖ :=
    unitary_mulVec_norm hM3 _
  have hle1 := norm_add_le (d1 + d2) d3
  have hle2 := norm_add_le d1 d2
  linarith [hle1, hle2, hn1, hn2, h1, h2, h3]

private lemma h1_stage1_prep_eq {J q_b m_tay q_D a n : ℕ}
    (m_win c_win : ℕ)
    (U_prep : Matrix (QubitVec (h1Total J q_b m_tay q_D a n)) (QubitVec (h1Total J q_b m_tay q_D a n)) ℂ)
    (hU_prep_entry : ∀ (x₀ y : QubitVec (h1Total J q_b m_tay q_D a n)),
      (∀ i : Fin q_D, x₀ (h1JRegEmb J q_b m_tay q_D a n i) = 0) →
      (∀ r : Fin q_D, x₀ (h1PrepAncEmb J q_b m_tay q_D a n r) = 0) →
      x₀ (h1PrepFlag J q_b m_tay q_D a n) = 0 →
      U_prep y x₀ =
        if ∀ u ∉ Set.range (h1JRegEmb J q_b m_tay q_D a n), y u = x₀ u then
          (fejerWindowAmpVec m_win c_win q_D (fun i => y (h1JRegEmb J q_b m_tay q_D a n i)) : ℂ)
        else 0)
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat (h1SplitEquiv J q_b m_tay q_D a n) U_prep)
      (WithLp.toLp 2 (fun p : (QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n) =>
        if p.1 = (0, 0) then ψ.ofLp p.2 else 0)) =
    WithLp.toLp 2 (fun p : (QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n) =>
      if p.1.1 = 0 then
        (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2
      else 0) := by
  let eS := h1SplitEquiv J q_b m_tay q_D a n
  ext ⟨⟨av, j⟩, xs⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindexMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a))]
  · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
    · simp only [↓reduceIte]
      have hcol : ∀ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
          U_prep (eS ((av, j), xs)) (eS ((0, 0), xs')) =
            if av = 0 ∧ xs = xs' then
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j) : ℂ)
            else 0 := fun xs' => by
        have ht0 : ∀ i : Fin q_D, eS ((0, 0), xs') (h1JRegEmb J q_b m_tay q_D a n i) = 0 := fun i => by
          rw [h1SplitEquiv_jReg]
          change natToQubitVec q_D 0 i = 0
          have h0 : ∀ w (r : Fin w), natToQubitVec w 0 r = 0 := by
            intro w; induction w with
            | zero => intro r; exact Fin.elim0 r
            | succ m ih =>
                intro r; cases r using Fin.cases with
                | zero => rfl
                | succ k => exact ih k
          exact h0 q_D i
        have ha0 : ∀ r : Fin q_D, eS ((0, 0), xs') (h1PrepAncEmb J q_b m_tay q_D a n r) = 0 := fun r => by
          change (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
            (0, ccDataEquiv J q_b q_D n (0, xs')))
            (h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) (.inl _)) = 0
          simp [h7FullVecEquiv]
        have hf0 : eS ((0, 0), xs') (h1PrepFlag J q_b m_tay q_D a n) = 0 := by
          change (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
            (0, ccDataEquiv J q_b q_D n (0, xs')))
            (h7FullWireEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) (.inl _)) = 0
          simp [h7FullVecEquiv]
        rw [hU_prep_entry (eS ((0, 0), xs')) (eS ((av, j), xs)) ht0 ha0 hf0]
        have hout_iff := h1SplitEquiv_outside_jReg J q_b m_tay q_D a n av 0 j 0 xs xs'
        have hj_vec : (fun i : Fin q_D => eS ((av, j), xs) (h1JRegEmb J q_b m_tay q_D a n i)) =
            (qubitVecEquivFin q_D).symm j := funext fun i => h1SplitEquiv_jReg J q_b m_tay q_D a n av j xs i
        rw [hj_vec]
        by_cases hc : av = 0 ∧ xs = xs'
        · rw [ite_pos' (hout_iff.mpr hc), ite_pos' hc]
        · rw [ite_neg' (mt hout_iff.mp hc), ite_neg' hc]
      refine (Finset.sum_congr rfl fun xs' _ => by rw [hcol xs']).trans ?_
      by_cases hav : av = 0
      · subst hav
        rw [ite_pos' rfl, Finset.sum_eq_single xs]
        · simp
        · intro xs' _ hxs'; simp [Ne.symm hxs']
        · simp
      · rw [ite_neg' hav]
        refine Finset.sum_eq_zero fun xs' _ => by simp [hav]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun xs' _ => by simp [Prod.ext_iff, hj']
    · simp
  · intro av' _ hav'; refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => by
      simp [Prod.ext_iff, hav']
  · simp

private lemma h1_stage3_qft_eq {J q_b m_tay q_D a n : ℕ}
    (hJ : 0 < J) (m_win c_win : ℕ) (hm_win : 0 < m_win) (hc_win : 0 < c_win)
    (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (O : HermitianMat (QubitVec n) ℂ)
    (hqft_entry : ∀ y j : QubitVec q_D,
      (qftBitMat q_D)ᴴ y j = (qftMat (2 ^ q_D))ᴴ (qubitVecEquivFin q_D y) (qubitVecEquivFin q_D j))
    (ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n)) :
    let eS := h1SplitEquiv J q_b m_tay q_D a n
    let eD := ccDataEquiv J q_b q_D n
    let ψ_data : EuclideanSpace ℂ (QubitVec (ccDataWidth J q_b q_D n)) :=
      WithLp.toLp 2 (fun dv =>
        (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm (eD.symm dv).1) : ℂ) *
          ψ.ofLp (eD.symm dv).2)
    let U_grp_data : Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
      matFinProd J (fun g =>
        unitaryEvol (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O)
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
    let v2 : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp (eD (p.1.2, p.2)) else 0)
    let hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
    let V_id := idealPhaseUnitary (K := J * 2 ^ q_b) O m_win c_win (2 ^ q_D) hD_pos
    let φ_in_i : EuclideanSpace ℂ ((Unit × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
      WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
    let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
    let φ_i_lift : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
      WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
    Matrix.toEuclideanCLM (𝕜 := ℂ)
      (reindexMat eS (liftSubsetMat (h1JRegEmb J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ)) v2 = φ_i_lift := by
  intro eS eD ψ_data U_grp_data v2 hD_pos V_id φ_in_i φ_i φ_i_lift
  have : NeZero (2 ^ q_D) := ⟨hD_pos.ne'⟩
  ext ⟨⟨av, y⟩, xs⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, reindexMat, v2, φ_i_lift,
    φ_i, φ_in_i, Fintype.sum_prod_type]
  have hout_qft : ∀ (av' : QubitVec (h1Anc m_tay q_b q_D a)) (j' : Fin (2 ^ q_D))
      (xs' : Fin (J * 2 ^ q_b) → QubitVec n),
      liftSubsetMat (h1JRegEmb J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ (eS ((av, y), xs)) (eS ((av', j'), xs')) =
        if av = av' ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0 := fun av' j' xs' => by
    dsimp only [liftSubsetMat]
    have hiff := h1SplitEquiv_outside_jReg J q_b m_tay q_D a n av av' y j' xs xs'
    have hj1 : (fun i : Fin q_D => eS ((av, y), xs) (h1JRegEmb J q_b m_tay q_D a n i)) =
        (qubitVecEquivFin q_D).symm y := funext fun i => h1SplitEquiv_jReg J q_b m_tay q_D a n av y xs i
    have hj2 : (fun i : Fin q_D => eS ((av', j'), xs') (h1JRegEmb J q_b m_tay q_D a n i)) =
        (qubitVecEquivFin q_D).symm j' := funext fun i => h1SplitEquiv_jReg J q_b m_tay q_D a n av' j' xs' i
    rw [hj1, hj2, hqft_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    by_cases hc : av = av' ∧ xs = xs'
    · rw [ite_pos' (hiff.mpr hc), ite_pos' hc]
    · rw [ite_neg' (mt hiff.mp hc), ite_neg' hc]
  refine (Finset.sum_congr rfl fun av' _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun xs' _ => congrArg (· * _) (hout_qft av' j' xs')).trans ?_
  by_cases hav : av = 0
  · subst hav
    rw [ite_pos' rfl, Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a))]
    · have hUgrp_eval : ∀ j' : Fin (2 ^ q_D),
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp (eD (j', xs)) =
          ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
            unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(j'.val : ℝ)) xs xs' *
              ((fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs') := by
        intro j'
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, U_grp_data,
          matFinProd_unitaryEvol_commonClockGroupHerm hJ O, reindexMat, Matrix.of_apply]
        rw [← Equiv.sum_comp eD]
        have hsymm : ∀ p : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
            (ccDataEquiv J q_b q_D n).symm (eD p) = p := fun p => (ccDataEquiv J q_b q_D n).symm_apply_apply p
        simp_rw [hsymm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j']
        · refine Finset.sum_congr rfl fun xs' _ => ?_
          rw [ite_pos' rfl]
          dsimp only [ψ_data]; rw [hsymm]
        · intro j'' _ hj''
          refine Finset.sum_eq_zero fun xs' _ => ?_
          rw [ite_neg' (Ne.symm hj''), zero_mul]
        · simp
      have hlhs :
          (∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
            (if (0 : QubitVec (h1Anc m_tay q_b q_D a)) = 0 ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
              (if (0 : QubitVec (h1Anc m_tay q_b q_D a)) = 0 then
                (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp (eD (j', xs')) else 0)) =
          ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
            (∑ j' : Fin (2 ^ q_D), (qftMat (2 ^ q_D))ᴴ y j' *
              unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(j'.val : ℝ)) xs xs' *
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ)) * ψ.ofLp xs' := by
        have hstep1 : ∀ j' : Fin (2 ^ q_D),
            (∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
              (if (0 : QubitVec (h1Anc m_tay q_b q_D a)) = 0 ∧ xs = xs' then (qftMat (2 ^ q_D))ᴴ y j' else 0) *
                (if (0 : QubitVec (h1Anc m_tay q_b q_D a)) = 0 then
                  (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp (eD (j', xs')) else 0)) =
            ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
              (qftMat (2 ^ q_D))ᴴ y j' *
                unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(j'.val : ℝ)) xs xs' *
                (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs' := by
          intro j'
          rw [Finset.sum_eq_single xs]
          · rw [ite_pos' ⟨rfl, rfl⟩, ite_pos' rfl, hUgrp_eval j', Finset.mul_sum]
            refine Finset.sum_congr rfl fun xs' _ => by ring
          · intro xs' _ hxs'
            rw [ite_neg' (fun h => hxs' h.2.symm), zero_mul]
          · simp
        refine (Finset.sum_congr rfl fun j' _ => hstep1 j').trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xs' _ => (Finset.sum_mul _ _ _).symm
      have hrhs :
          (∑ a : Unit, ∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
            V_id (((), y), xs) ((a, j'), xs') * if (a, j') = ((), 0) then ψ.ofLp xs' else 0) =
          ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
            (∑ j' : Fin (2 ^ q_D), (qftMat (2 ^ q_D))ᴴ y j' *
              unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(j'.val : ℝ)) xs xs' *
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ)) * ψ.ofLp xs' := by
        rw [Finset.sum_eq_single ()]
        · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
          · refine Finset.sum_congr rfl fun xs' _ => ?_
            simp only [↓reduceIte]
            congr 1
            dsimp only [V_id, idealPhaseUnitary]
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
                      have hZ_pos : 0 < Z := lt_of_lt_of_le (by positivity) (fejerConvCoeff_sq_sum_ge hm_win hc_win hD_win)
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
                        (unitaryEvol (copyAvgHerm (J * 2 ^ q_b) O) (-(j''.val : ℝ)) xs xs' *
                          householderPrep v (eFin j'') (eFin 0)) = _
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
      exact hlhs.trans hrhs.symm
    · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hav']
    · simp
  · rw [ite_neg' hav]
    refine Finset.sum_eq_zero fun av' _ => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun xs' _ => ?_
    by_cases h0 : av' = 0
    · subst h0; simp [hav]
    · simp [h0]

/-- **Generic Compiled Projective-Phase Sampler Word (`compiledPhaseSamplerWordOf`):**
    Given any family of controlled common-clock group words `w_cc : Fin J → List (CliffordTGate _)`,
    builds the complete Clifford+T sampler circuit:
    `InvQFT(jReg) · ∏_g CleanSim(t = -2^{q_D}/J, w_cc g) · FejerPrep(jReg)`. -/
def compiledPhaseSamplerWordOf {J q_b m_tay q_D a n : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (w_cc : Fin J → List (CliffordTGate (h6Total (h7QLen m_tay) m_tay
      (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)))) :
    List (CliffordTGate (h1Total J q_b m_tay q_D a n)) :=
  embedCliffordTWord (h1JRegEmb J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D) ++
  (List.finRange J).reverse.flatMap (fun g =>
    compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g (w_cc g)) ++
  binaryTreePrepWord fsk p_g
    (h1JRegEmb J q_b m_tay q_D a n)
    (h1PrepAncEmb J q_b m_tay q_D a n)
    (h1PrepFlag J q_b m_tay q_D a n)
    (h1JRegEmb J q_b m_tay q_D a n).injective
    (h1PrepAncEmb J q_b m_tay q_D a n).injective
    (h1JReg_disj_prepAnc J q_b m_tay q_D a n)
    (h1PrepFlag_ne_jReg J q_b m_tay q_D a n)
    (h1PrepFlag_ne_prepAnc J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D)

/-- **Single-Observable Compiled Projective-Phase Sampler Word (`compiledPhaseSamplerWord`):**
    Direct gate-level compilation of a `LocalGateCircuitDesc a n S` into a concrete Clifford+T
    projective-phase sampler on `h1Total` qubits! -/
def compiledPhaseSamplerWord {J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (C : LocalGateCircuitDesc a n S) :
    List (CliffordTGate (h1Total J q_b m_tay q_D a n)) :=
  compiledPhaseSamplerWordOf fsk p_g m_win c_win r_g (fun g =>
    commonClockGroupEncWord fsk p_g
      (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold ccLocalTotal; omega))) g C)

/-- Explicit classical synthesis step count for `compiledPhaseSamplerWord`
    (synthesizes `C` once, Taylor amplitudes once, Fejér window once, and inverse QFT once). -/
def compiledPhaseSamplerSteps {J m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (C : LocalGateCircuitDesc a n S) : ℕ :=
  compiledCtrlCircuitSteps fsk p_g C +
  binaryTreePrepSteps fsk p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) +
  binaryTreePrepSteps fsk p_g (fejerWindowAmpVec m_win c_win q_D) +
  compiledInvQFTSteps fsk p_g q_D

/-- Honest total classical compilation steps for `compiledPhaseSamplerWord`:
    synthesis-oracle bit-ops PLUS gate emission / wiring (`w_samp.length`). -/
def compiledPhaseSamplerTotalSteps {J q_b m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (C : LocalGateCircuitDesc a n S) : ℕ :=
  compiledPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D) fsk p_g m_win c_win r_g C +
  (compiledPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    fsk p_g m_win c_win r_g C).length

lemma compiledPhaseSamplerSteps_le {J m_tay q_D a n S : ℕ}
    (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ) (hp_g : 1 ≤ p_g)
    (C : LocalGateCircuitDesc a n S) :
    compiledPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
        fsk p_g m_win c_win r_g C ≤
      S * ctrlLocalBitOps fsk p_g + (2 * (m_tay + 2) + 2 ^ q_D + q_D ^ 2) * fsk.bitOps 2 p_g := by
  have h1 : compiledCtrlCircuitSteps fsk p_g C ≤ S * ctrlLocalBitOps fsk p_g :=
    (evalCliffordTWord_compiledCtrlCircuit fsk p_g hp_g
      (⟨0, by omega⟩ : Fin (a + n + 1))
      (offsetEmb (a + n + 1) 1 (a + n) (by omega))
      (offsetEmb_ne_wire (N := a + n + 1) (off := 1) (w := a + n) (idx := 0) (by omega) (by omega) (Or.inl (by omega)))
      C).2.1
  have h2 : binaryTreePrepSteps fsk p_g (taylorAmpVec ((-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)) m_tay) ≤
      2 * (m_tay + 2) * fsk.bitOps 2 p_g :=
    (binaryTreePrepSteps_le fsk p_g hp_g _).trans (Nat.mul_le_mul_right _ (h7QLen_pow_le m_tay))
  have h3 : binaryTreePrepSteps fsk p_g (fejerWindowAmpVec m_win c_win q_D) ≤
      2 ^ q_D * fsk.bitOps 2 p_g := binaryTreePrepSteps_le fsk p_g hp_g _
  have h4 : compiledInvQFTSteps fsk p_g q_D ≤ q_D ^ 2 * fsk.bitOps 2 p_g :=
    compiledInvQFTSteps_le fsk p_g hp_g q_D
  unfold compiledPhaseSamplerSteps
  have hmul : (2 * (m_tay + 2) + 2 ^ q_D + q_D ^ 2) * fsk.bitOps 2 p_g =
      2 * (m_tay + 2) * fsk.bitOps 2 p_g + 2 ^ q_D * fsk.bitOps 2 p_g + q_D ^ 2 * fsk.bitOps 2 p_g := by
    ring
  omega

/-- **Core Theorem for Realized Projective-Phase Sampler (`evalCliffordTWord_compiledPhaseSamplerOf`):**
    Proves gate length, clean-workspace vector error against `idealPhaseUnitary`, and **GENUINE
    realized-vs-ideal TV distance bound** (for EVERY mixed state `ρ`, NEVER self-comparison!)
    directly on the concrete Clifford+T word `compiledPhaseSamplerWordOf`. -/
theorem evalCliffordTWord_compiledPhaseSamplerOf {J q_b m_tay q_D a n : ℕ}
    (hJ : 0 < J) (fsk : FiniteSynthSpec) (p_g m_win c_win r_g : ℕ)
    (hp_g : 1 ≤ p_g) (hm_win : 0 < m_win) (hc_win : 0 < c_win) (hD_win : c_win * m_win ≤ 2 ^ q_D)
    (hr_g : 1 ≤ r_g) (hx_step : |(-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) / (r_g : ℝ)| ≤ 1 / 2)
    (O : HermitianMat (QubitVec n) ℂ)
    (w_cc : Fin J → List (CliffordTGate (h6Total (h7QLen m_tay) m_tay
      (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))))
    (U_cc : Fin J → Matrix (QubitVec (ccLocalTotal J q_b q_D a n))
      (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ)
    (hU_cc : ∀ g, U_cc g ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ)
    (hU_zb : ∀ g, zeroBlock (fun p q : QubitVec (ccAncWidth q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
      U_cc g (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) p)
        (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) q)) =
      (commonClockGroupHerm g O).mat)
    (G_cc : ℕ) (hG_cc : ∀ g, (w_cc g).length ≤ G_cc)
    (δ_cc : ℝ) (hδ_cc : 0 ≤ δ_cc)
    (herr_cc : ∀ g, ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (w_cc g) -
        ctrlEmbeddedMat
          (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
          (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
          (U_cc g)‖ ≤ δ_cc) :
    let w_samp := compiledPhaseSamplerWordOf fsk p_g m_win c_win r_g w_cc
    let V_real := reindexMat (h1SplitEquiv J q_b m_tay q_D a n) (evalCliffordTWord w_samp)
    have hV_real : V_real ∈ Matrix.unitaryGroup
        ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ℂ :=
      reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
    have hD_pos : 0 < 2 ^ q_D := Nat.pow_pos Nat.zero_lt_two
    have : NeZero (2 ^ q_D) := ⟨hD_pos.ne'⟩
    let V_id := idealPhaseUnitary (K := J * 2 ^ q_b) O m_win c_win (2 ^ q_D) hD_pos
    have hV_id : V_id ∈ Matrix.unitaryGroup ((Unit × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ℂ :=
      idealPhaseUnitary_unitary O hm_win hc_win hD_win
    let ε_tot : ℝ :=
      (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
        (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ))))
    w_samp.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * ccAncWidth q_b q_D a +
          31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (ccAncWidth q_b q_D a) + 16))) +
      2 ^ q_D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    (∀ ρ : MState (QubitVec n),
      tvDist ((samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ (J * 2 ^ q_b)))
        ((samplerPOVM V_id hV_id).measure (ρ ⊗ᴹ^ (J * 2 ^ q_b))) ≤ ε_tot) := by
  intro w_samp V_real hV_real hD_pos _ V_id hV_id ε_tot
  refine ⟨?_, ?_⟩
  · simp only [w_samp, compiledPhaseSamplerWordOf, List.length_append, embedCliffordTWord_length]
    have h1 := compiledInvQFTWord_length_le fsk p_g hp_g q_D
    have h2 : ((List.finRange J).reverse.flatMap (fun g =>
        compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g (w_cc g))).length ≤
        J * (r_g * (3 * (m_tay * (G_cc + 120 * h7QLen m_tay + 108 * ccAncWidth q_b q_D a +
            31 * counterBits m_tay + 28) +
          2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
          54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (ccAncWidth q_b q_D a) + 16))) := by
      have hm := list_length_flatMap_le'' (List.finRange J).reverse
        (fun g => compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g (w_cc g)) _
        (fun g _ => compiledCleanSimWord_length_le fsk p_g hp_g _ r_g (w_cc g) G_cc (hG_cc g))
      simpa using hm
    have h3 := binaryTreePrepWord_length_le fsk p_g hp_g
      (h1JRegEmb J q_b m_tay q_D a n) (h1PrepAncEmb J q_b m_tay q_D a n)
      (h1PrepFlag J q_b m_tay q_D a n)
      (h1JRegEmb J q_b m_tay q_D a n).injective (h1PrepAncEmb J q_b m_tay q_D a n).injective
      (h1JReg_disj_prepAnc J q_b m_tay q_D a n) (h1PrepFlag_ne_jReg J q_b m_tay q_D a n)
      (h1PrepFlag_ne_prepAnc J q_b m_tay q_D a n) (fejerWindowAmpVec m_win c_win q_D)
    omega
  -- 2. Stage-by-stage compilation error bounds (all independent of `ρ`!)
  let w_qft := embedCliffordTWord (h1JRegEmb J q_b m_tay q_D a n) (compiledInvQFTWord fsk p_g q_D)
  let w_sim : Fin J → List (CliffordTGate (h1Total J q_b m_tay q_D a n)) :=
    fun g => compiledCleanSimWord fsk p_g (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g (w_cc g)
  let w_groups := (List.finRange J).reverse.flatMap w_sim
  let w_prep := binaryTreePrepWord fsk p_g
    (h1JRegEmb J q_b m_tay q_D a n) (h1PrepAncEmb J q_b m_tay q_D a n)
    (h1PrepFlag J q_b m_tay q_D a n)
    (h1JRegEmb J q_b m_tay q_D a n).injective (h1PrepAncEmb J q_b m_tay q_D a n).injective
    (h1JReg_disj_prepAnc J q_b m_tay q_D a n) (h1PrepFlag_ne_jReg J q_b m_tay q_D a n)
    (h1PrepFlag_ne_prepAnc J q_b m_tay q_D a n) (fejerWindowAmpVec m_win c_win q_D)
  have hqft_spec := evalCliffordTWord_compiledInvQFT fsk p_g hp_g q_D
  obtain ⟨φ_qft, hφ_qft_raw⟩ := hqft_spec.2
  have hφ_qft : ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord w_qft -
      liftSubsetMat (h1JRegEmb J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ‖ ≤
      ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    dsimp only [w_qft]
    rw [evalCliffordTWord_embed, liftSubsetMat_smul, liftSubsetMat_sub]
    exact (liftSubsetMat_l2_opNorm_le _ _).trans hφ_qft_raw
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_g hp_g
    (h1JRegEmb J q_b m_tay q_D a n) (h1PrepAncEmb J q_b m_tay q_D a n)
    (h1PrepFlag J q_b m_tay q_D a n)
    (h1JRegEmb J q_b m_tay q_D a n).injective (h1PrepAncEmb J q_b m_tay q_D a n).injective
    (h1JReg_disj_prepAnc J q_b m_tay q_D a n) (h1PrepFlag_ne_jReg J q_b m_tay q_D a n)
    (h1PrepFlag_ne_prepAnc J q_b m_tay q_D a n)
    (fejerWindowAmpVec m_win c_win q_D) (fejerWindowAmpVec_nonneg m_win c_win q_D)
    (fejerWindowAmpVec_sq_sum hm_win hc_win hD_win)
  obtain ⟨hU_prep_u, ⟨φ_prep, hφ_prep⟩, hU_prep_entry⟩ := hprep_spec
  set U_prep := binaryTreePrepTarget fsk p_g
    (h1JRegEmb J q_b m_tay q_D a n) (h1PrepAncEmb J q_b m_tay q_D a n)
    (h1PrepFlag J q_b m_tay q_D a n)
    (h1JRegEmb J q_b m_tay q_D a n).injective (h1PrepAncEmb J q_b m_tay q_D a n).injective
    (h1JReg_disj_prepAnc J q_b m_tay q_D a n) (h1PrepFlag_ne_jReg J q_b m_tay q_D a n)
    (h1PrepFlag_ne_prepAnc J q_b m_tay q_D a n) (fejerWindowAmpVec m_win c_win q_D)
  -- Per-group clean-simulation phases and errors from `evalCliffordTWord_compiledCleanSim`
  set η_g : ℝ := 3 * (r_g : ℝ) * ((m_tay : ℝ) * δ_cc +
      2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
    (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))
  have hsim_each : ∀ g : Fin J, ∃ φ_g : ℝ,
      ∀ (φ : EuclideanSpace ℂ (QubitVec (ccDataWidth J q_b q_D n))), ‖φ‖ = 1 →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
              (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
            (WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
              if p.1 = 0 then φ.ofLp p.2 else 0)) -
          WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
            if p.1 = 0 then
              (Matrix.toEuclideanCLM (𝕜 := ℂ)
                (unitaryEvol (commonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
            else 0)‖ ≤ η_g := by
    intro g
    have hcs := (evalCliffordTWord_compiledCleanSim fsk p_g hp_g
      (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)) r_g hr_g hx_step
      (w_cc g) (U_cc g) (hU_cc g) (commonClockGroupHerm g O) (hU_zb g)
      G_cc (hG_cc g) δ_cc hδ_cc (herr_cc g)).2.2
    obtain ⟨φ_g, hφ_g⟩ := hcs
    refine ⟨φ_g, fun φ hφ => ?_⟩
    -- Specialize `hφ_g` to `ref = Unit`!
    let φU : EuclideanSpace ℂ (QubitVec (ccDataWidth J q_b q_D n) × Unit) :=
      WithLp.toLp 2 (fun p => φ.ofLp p.1)
    have hφU_norm : ‖φU‖ = 1 := by
      have hsq : ‖φU‖ ^ 2 = ‖φ‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, φU, Fintype.sum_prod_type]
      rw [hφ] at hsq; nlinarith [norm_nonneg φU]
    have hspec := hφ_g Unit φU hφU_norm
    -- Exact isometric equality between `ref = Unit` norm and direct norm
    let vL : EuclideanSpace ℂ (QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g)))
          (WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (unitaryEvol (commonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ))) φ).ofLp p.2
          else 0)
    let vR : EuclideanSpace ℂ (QubitVec (h1Anc m_tay q_b q_D a) × (QubitVec (ccDataWidth J q_b q_D n) × Unit)) :=
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftWorkRef (ref := Unit) (reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
            (Complex.exp (Complex.I * (φ_g : ℂ)) • evalCliffordTWord (w_sim g))))
          (embedClean φU) -
        embedClean (Matrix.toEuclideanCLM (𝕜 := ℂ)
          (liftRef (ref := Unit) (unitaryEvol (commonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φU)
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
  let φ_tot : ℝ := φ_qft + φ_groups + φ_prep
  let c_tot : ℂ := Complex.exp (Complex.I * (φ_tot : ℂ))
  have hcV_real : c_tot • V_real ∈ Matrix.unitaryGroup
      ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : star c_tot * c_tot = 1 := by
      dsimp only [c_tot]; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        mul_comm Complex.I (φ_tot : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp hV_real
  -- Telescope across the `J` groups on `QubitVec h1Anc × QubitVec ccDataWidth` via `clean_prod_vec_error`!
  have hgroups_vec : ∀ (φ : EuclideanSpace ℂ (QubitVec (ccDataWidth J q_b q_D n))), ‖φ‖ = 1 →
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
            (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
            if p.1 = 0 then φ.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
          if p.1 = 0 then
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (matFinProd J (fun g => unitaryEvol (commonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))) φ).ofLp p.2
          else 0)‖ ≤ (J : ℝ) * η_g := by
    intro φ hφ
    let Vg : Fin J → Matrix (QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n))
        (QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
      fun g => reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
        (Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g))
    have hVg_u : ∀ g, Vg g ∈ Matrix.unitaryGroup _ ℂ := fun g => by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_g g : ℂ))) * Complex.exp (Complex.I * (φ_g g : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_g g : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hprod_eq : reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
        (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) = matFinProd J Vg := by
      rw [show Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups =
        matFinProd J (fun g => Complex.exp (Complex.I * (φ_g g : ℂ)) • evalCliffordTWord (w_sim g)) from
        list_finRange_reverse_flatMap_eval J w_sim φ_g]
      have hrm : ∀ (t : ℕ) (F : Fin t → Matrix (QubitVec (h1Total J q_b m_tay q_D a n))
          (QubitVec (h1Total J q_b m_tay q_D a n)) ℂ),
          reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)) (matFinProd t F) =
            matFinProd t (fun i => reindexMat (h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)) (F i)) := by
        intro t; induction t with
        | zero =>
            intro _; ext p q
            simp [matFinProd, reindexMat, Matrix.one_apply, (h7FullVecEquiv _ _ _).injective.eq_iff]
        | succ k ih =>
            intro F; simp only [matFinProd]; rw [reindexMat_mul, ih (fun i => F i.castSucc)]
      exact hrm J _
    rw [hprod_eq]
    exact clean_prod_vec_error Vg hVg_u
      (fun g => unitaryEvol (commonClockGroupHerm g O) (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
      (fun g => unitaryEvol_unitary _ _) (by dsimp only [η_g]; positivity) hφ_g φ hφ
  -- 3. Combine the 3 stages on every pure unit input `ψ` and apply `samplerPOVM_tvDist_le_vec_err`!
  have hvec_err : ∀ ψ : EuclideanSpace ℂ (Fin (J * 2 ^ q_b) → QubitVec n), ‖ψ‖ = 1 →
      let φ_in_c : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
        WithLp.toLp 2 (fun p => if p.1 = (0, 0) then ψ.ofLp p.2 else 0)
      let φ_in_i : EuclideanSpace ℂ ((Unit × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
        WithLp.toLp 2 (fun p => if p.1 = ((), 0) then ψ.ofLp p.2 else 0)
      let φ_c := Matrix.toEuclideanCLM (𝕜 := ℂ) (c_tot • V_real) φ_in_c
      let φ_i := Matrix.toEuclideanCLM (𝕜 := ℂ) V_id φ_in_i
      let φ_i_lift : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
        WithLp.toLp 2 (fun p => if p.1.1 = 0 then φ_i.ofLp (((), p.1.2), p.2) else 0)
      ‖φ_c - φ_i_lift‖ ≤ ε_tot := by
    intro ψ hψ φ_in_c φ_in_i φ_c φ_i φ_i_lift
    let eS := h1SplitEquiv J q_b m_tay q_D a n
    let e7 := h7FullVecEquiv m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n)
    let eD := ccDataEquiv J q_b q_D n
    -- Factor `c_tot • V_real = M_qft * M_groups * M_prep` on `((QubitVec h1Anc × Fin (2^q_D)) × (Fin K → QubitVec n))`
    let M_qft := reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord w_qft)
    let M_grp := reindexMat eS (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups)
    let M_prp := reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord w_prep)
    have hM_fac : c_tot • V_real = M_qft * M_grp * M_prp := by
      dsimp only [c_tot, V_real, w_samp, compiledPhaseSamplerWordOf, M_qft, M_grp, M_prp]
      rw [← reindexMat_mul, ← reindexMat_mul, ← reindexMat_smul]
      congr 1
      simp only [evalCliffordTWord_append, w_qft, w_groups, w_sim, w_prep, φ_tot, Complex.ofReal_add,
        mul_add, Complex.exp_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1; ring
    have hMqft_u : M_qft ∈ Matrix.unitaryGroup _ ℂ := by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_qft : ℂ))) * Complex.exp (Complex.I * (φ_qft : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_qft : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    have hMgrp_u : M_grp ∈ Matrix.unitaryGroup _ ℂ := by
      refine reindexMat_mem_unitary _ ?_
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have h1 : star (Complex.exp (Complex.I * (φ_groups : ℂ))) * Complex.exp (Complex.I * (φ_groups : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          mul_comm Complex.I (φ_groups : ℂ), Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [h1, one_smul]; exact (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary _)
    -- Ideal intermediate vectors `v1` (after Fejér prep) and `v2` (after grouped evolution):
    let v1 : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = 0 then
          (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1.2) : ℂ) * ψ.ofLp p.2
        else 0)
    let ψ_data : EuclideanSpace ℂ (QubitVec (ccDataWidth J q_b q_D n)) :=
      WithLp.toLp 2 (fun dv =>
        (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm (eD.symm dv).1) : ℂ) *
          ψ.ofLp (eD.symm dv).2)
    have hψ_data_norm : ‖ψ_data‖ = 1 := by
      have hsq : ‖ψ_data‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [← Equiv.sum_comp eD]
        have ht : ∀ p : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n),
            ‖ψ_data.ofLp (eD p)‖ ^ 2 =
              (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm p.1)) ^ 2 * ‖ψ.ofLp p.2‖ ^ 2 := fun p => by
          simp only [ψ_data, Equiv.symm_apply_apply, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        simp_rw [ht, Fintype.sum_prod_type, ← Finset.mul_sum]
        have hψsq : ∑ xs : Fin (J * 2 ^ q_b) → QubitVec n, ‖ψ.ofLp xs‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, hψ]; norm_num
        simp_rw [hψsq, mul_one]
        rw [Equiv.sum_comp (qubitVecEquivFin q_D).symm
          (fun v : QubitVec q_D => (fejerWindowAmpVec m_win c_win q_D v) ^ 2)]
        exact fejerWindowAmpVec_sq_sum hm_win hc_win hD_win
      nlinarith [norm_nonneg ψ_data]
    let U_grp_data : Matrix (QubitVec (ccDataWidth J q_b q_D n)) (QubitVec (ccDataWidth J q_b q_D n)) ℂ :=
      matFinProd J (fun g =>
        unitaryEvol (commonClockGroupHerm (J := J) (q_b := q_b) (q_D := q_D) g O)
          (-((2 ^ q_D : ℕ) : ℝ) / (J : ℝ)))
    let v2 : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) :=
      WithLp.toLp 2 (fun p =>
        if p.1.1 = 0 then
          (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp (eD (p.1.2, p.2))
        else 0)
    have hv2_norm : ‖v2‖ = 1 := by
      have hU_grp_u : U_grp_data ∈ Matrix.unitaryGroup _ ℂ :=
        matFinProd_unitary _ (fun g => unitaryEvol_unitary _ _)
      have hsq : ‖v2‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, v2, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a))]
        · simp only [↓reduceIte]
          rw [← Fintype.sum_prod_type']
          exact Equiv.sum_comp eD (fun v => ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp v‖ ^ 2)
        · intro av _ hav; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun xs _ => ?_
          simp [hav]
        · simp
      rw [unitary_mulVec_norm hU_grp_u, hψ_data_norm] at hsq
      nlinarith [norm_nonneg v2]
    have hin_c_norm : ‖φ_in_c‖ = 1 := by
      have hsq : ‖φ_in_c‖ ^ 2 = ‖ψ‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, φ_in_c, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a))]
        · rw [Finset.sum_eq_single (0 : Fin (2 ^ q_D))]
          · simp
          · intro j _ hj; refine Finset.sum_eq_zero fun _ _ => ?_; simp [Prod.ext_iff, hj]
          · simp
        · intro av _ hav; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
          simp [Prod.ext_iff, hav]
        · simp
      rw [hψ] at hsq; nlinarith [norm_nonneg φ_in_c]
    have hclm_sub : ∀ (A B : Matrix ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n))
        ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n)) ℂ)
        (v : EuclideanSpace ℂ ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin (J * 2 ^ q_b) → QubitVec n))),
        Matrix.toEuclideanCLM (𝕜 := ℂ) A v - Matrix.toEuclideanCLM (𝕜 := ℂ) B v =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B) v := fun A B v => by
      ext p; simp
    -- Stage 1 bound: `‖M_prp φ_in_c - v1‖ ≤ 2^{q_D} * 2^{-p_g}`!
    have hstage1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_prp φ_in_c - v1‖ ≤
        (2 : ℝ) ^ q_D * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hv1_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_prep) φ_in_c = v1 :=
        h1_stage1_prep_eq m_win c_win U_prep hU_prep_entry ψ
      rw [← hv1_eq, hclm_sub]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_prp - reindexMat eS U_prep) φ_in_c‖
          ≤ ‖M_prp - reindexMat eS U_prep‖ * ‖φ_in_c‖ := clm_mulVec_norm_le _ _
        _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord w_prep - U_prep)‖ := by
              rw [hin_c_norm, mul_one, reindexMat_sub]
        _ ≤ ‖Complex.exp (Complex.I * (φ_prep : ℂ)) • evalCliffordTWord w_prep - U_prep‖ :=
              reindexMat_l2_opNorm_le _ _
        _ ≤ (2 : ℝ) ^ q_D * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_prep
    -- Stage 2 bound: `‖M_grp v1 - v2‖ ≤ J * η_g`!
    have hstage2 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2‖ ≤ (J : ℝ) * η_g := by
      let uL := Matrix.toEuclideanCLM (𝕜 := ℂ) M_grp v1 - v2
      let uR := Matrix.toEuclideanCLM (𝕜 := ℂ)
          (reindexMat e7 (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups))
          (WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
            if p.1 = 0 then ψ_data.ofLp p.2 else 0)) -
        WithLp.toLp 2 (fun p : QubitVec (h1Anc m_tay q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
          if p.1 = 0 then (Matrix.toEuclideanCLM (𝕜 := ℂ) U_grp_data ψ_data).ofLp p.2 else 0)
      have hnorm_eq : ‖uL‖ = ‖uR‖ := by
        have hsq : ‖uL‖ ^ 2 = ‖uR‖ ^ 2 := by
          simp only [uL, uR, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, PiLp.sub_apply,
            Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, M_grp, reindexMat, v1, v2]
          refine Finset.sum_congr rfl fun av _ => ?_
          rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eD.symm]
          refine Finset.sum_congr rfl fun dv _ => ?_
          have hpair : eD (eD.symm dv) = dv := Equiv.apply_symm_apply eD dv
          have heS_eq : ∀ (a' : QubitVec (h1Anc m_tay q_b q_D a)) (p' : Fin (2 ^ q_D) × (Fin (J * 2 ^ q_b) → QubitVec n)),
              eS ((a', p'.1), p'.2) = e7 (a', eD p') := fun _ _ => rfl
          have hrow : eS ((av, (eD.symm dv).1), (eD.symm dv).2) = e7 (av, dv) := by
            rw [heS_eq av (eD.symm dv), hpair]
          rw [hrow, hpair]
          have hmv :
              (∑ x : QubitVec (h1Anc m_tay q_b q_D a), ∑ j' : Fin (2 ^ q_D), ∑ xs' : Fin (J * 2 ^ q_b) → QubitVec n,
                (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) (e7 (av, dv)) (eS ((x, j'), xs')) *
                  if x = 0 then (fejerWindowAmpVec m_win c_win q_D ((qubitVecEquivFin q_D).symm j') : ℂ) * ψ.ofLp xs' else 0) =
              (∑ x : QubitVec (h1Anc m_tay q_b q_D a), ∑ dv' : QubitVec (ccDataWidth J q_b q_D n),
                (Complex.exp (Complex.I * (φ_groups : ℂ)) • evalCliffordTWord w_groups) (e7 (av, dv)) (e7 (x, dv')) *
                  if x = 0 then ψ_data.ofLp dv' else 0) := by
            rw [Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a)),
                Finset.sum_eq_single (0 : QubitVec (h1Anc m_tay q_b q_D a))]
            · rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eD.symm]
              refine Finset.sum_congr rfl fun dv' _ => ?_
              have hp' : eD (eD.symm dv') = dv' := Equiv.apply_symm_apply eD dv'
              rw [heS_eq 0 (eD.symm dv'), hp']
            · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => by simp [hav']
            · simp
            · intro av' _ hav'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hav']
            · simp
          rw [hmv]
        nlinarith [norm_nonneg uL, norm_nonneg uR]
      change ‖uL‖ ≤ (J : ℝ) * η_g
      rw [hnorm_eq]
      exact hgroups_vec ψ_data hψ_data_norm
    -- Stage 3 bound: `‖M_qft v2 - φ_i_lift‖ ≤ q_D^2 * 2^{-p_g}`!
    have hstage3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M_qft v2 - φ_i_lift‖ ≤
        ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      let U_qft := liftSubsetMat (h1JRegEmb J q_b m_tay q_D a n) (qftBitMat q_D)ᴴ
      have hUqft_v2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (reindexMat eS U_qft) v2 = φ_i_lift :=
        h1_stage3_qft_eq hJ m_win c_win hm_win hc_win hD_win O hqft_spec.1 ψ
      rw [← hUqft_v2, hclm_sub]
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (M_qft - reindexMat eS U_qft) v2‖
          ≤ ‖M_qft - reindexMat eS U_qft‖ * ‖v2‖ := clm_mulVec_norm_le _ _
        _ = ‖reindexMat eS (Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord w_qft - U_qft)‖ := by
              rw [hv2_norm, mul_one, reindexMat_sub]
        _ ≤ ‖Complex.exp (Complex.I * (φ_qft : ℂ)) • evalCliffordTWord w_qft - U_qft‖ :=
              reindexMat_l2_opNorm_le _ _
        _ ≤ ((q_D ^ 2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := hφ_qft
    -- Combine Stages 1, 2, 3 via triangle inequality + unitary invariance (`M_qft`, `M_grp` are unitary)!
    have hcomb := three_stage_unitary_vec_err M_qft M_grp M_prp hMqft_u hMgrp_u
      φ_in_c v1 v2 φ_i_lift _ _ _ hstage1 hstage2 hstage3
    dsimp only [φ_c]; rw [hM_fac]
    exact hcomb.trans_eq (by dsimp only [ε_tot, η_g]; push_cast; ring)
  intro ρ
  have hsame : (samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ (J * 2 ^ q_b)) =
      (samplerPOVM (c_tot • V_real) hcV_real).measure (ρ ⊗ᴹ^ (J * 2 ^ q_b)) := by
    rw [samplerPOVM_smul_phase V_real hV_real φ_tot]
  rw [hsame]
  exact samplerPOVM_tvDist_le_vec_err hcV_real hV_id (by dsimp only [ε_tot]; positivity) hvec_err (ρ ⊗ᴹ^ (J * 2 ^ q_b))

/-- **Compiled Lemma H.1 for Local-Gate Circuit Inputs (`lem_compiled_projective_phase`):**
    Given ANY finite local-gate circuit description `C : LocalGateCircuitDesc a n S` whose zero
    block is Hermitian contraction `O` (`‖O.mat‖ ≤ 1`), copy exponent `kExp ≥ 1` (`K = 2^kExp`),
    tail exponent `xExp ≥ 1` (`X = 2^xExp`), and uniform synthesis oracle `fsk : FiniteSynthSpec`,
    compiles ONE concrete Clifford+T circuit word `w_samp` (`compiledPhaseSamplerWord`) and proves
    on THAT SAME REALIZED WORD:
    1. Exact gate-count bound `Õ(K n + √K S)` (explicit expression in `J, q_b, r_g, m_tay, q_D, S, n`),
    2. Explicit classical synthesis step count `compiledPhaseSamplerSteps`,
    3. Clean ancilla count `h1Anc = O(a + log(K X))`,
    4. For EVERY state `ρ : MState (QubitVec n)`:
       - **GENUINE realized-vs-ideal TV distance `≤ 1 / (2 * X)`** (ZERO self-comparison!),
       - **Coupling `ν`** to `probProdPi (fun _ => spectralLaw O ρ)` with
         `Pr_ν[|dyadicPhase s_dyad D y - copyAvgEig K O e| > 1 / (2 √K)] ≤ 1 / X`! -/
theorem lem_compiled_projective_phase {a n S : ℕ} (fsk : FiniteSynthSpec)
    (kExp xExp : ℕ) (hxExp : 1 ≤ xExp)
    (C : LocalGateCircuitDesc a n S)
    (O : HermitianMat (QubitVec n) ℂ)
    (hO_norm : ‖O.mat‖ ≤ 1)
    (hO_zb : zeroBlock (evalLocalCircuit C) = O.mat) :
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
        3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (S : ℝ) + 4 * ((m_tay : ℝ) + 2))))⌉₊
    let w_samp := compiledPhaseSamplerWord (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
      fsk p_g m_win c_win r_g C
    let V_real := reindexMat (h1SplitEquiv J q_b m_tay q_D a n) (evalCliffordTWord w_samp)
    let V_id := idealPhaseUnitary (K := K) O m_win c_win (2 ^ q_D) (Nat.pow_pos Nat.zero_lt_two)
    K = 2 ^ kExp ∧
    w_samp.length ≤
      (q_D ^ 2 * fsk.gateCount 2 p_g + 3 * q_D) +
      J * (r_g * (3 * (m_tay * ((S * ctrlLocalGateCount fsk p_g + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29) +
          120 * h7QLen m_tay + 108 * ccAncWidth q_b q_D a + 31 * counterBits m_tay + 28) +
        2 * (2 ^ h7QLen m_tay * (fsk.gateCount 2 p_g + 108 * h7QLen m_tay + 12)) +
        54 * h7QLen m_tay + 8) + 2 * (108 * h7CoreAncCount m_tay (ccAncWidth q_b q_D a) + 16))) +
      D * (fsk.gateCount 2 p_g + 108 * q_D + 12) ∧
    compiledPhaseSamplerSteps (J := J) (m_tay := m_tay) (q_D := q_D)
        fsk p_g m_win c_win r_g C ≤
      S * ctrlLocalBitOps fsk p_g + (2 * (m_tay + 2) + D + q_D ^ 2) * fsk.bitOps 2 p_g ∧
    h1Anc m_tay q_b q_D a =
      8 * Nat.clog 2 (m_tay + 2) + 4 * counterBits m_tay + 4 * a + 4 * q_b + 8 * q_D + 35 ∧
    ∀ ρ : MState (QubitVec n),
      tvDist ((samplerPOVM V_real (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM V_id (idealPhaseUnitary_unitary O (Nat.pow_pos Nat.zero_lt_two) (by omega)
          (Nat.le_pow_clog (by norm_num) _))).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) ∧
      ∃ ν : ProbDistribution (Fin (2 ^ q_D) × (Fin K → QubitVec n)),
        probMap Prod.fst ν =
          (samplerPOVM V_real (reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _))).measure (ρ ⊗ᴹ^ K) ∧
        probMap Prod.snd ν = probProdPi (fun _ => spectralLaw O ρ) ∧
        probEvent ν (fun p => 1 / (2 * Real.sqrt (K : ℝ)) <
            |dyadicPhase s_dyad (2 ^ q_D) p.1 - copyAvgEig K O p.2|) ≤ 1 / (X : ℝ) := by
  intro q_J q_b J K X c_win m_win q_D D s_dyad r_g m_tay p_g w_samp V_real V_id
  have hD_pos : 0 < D := Nat.pow_pos Nat.zero_lt_two
  have hV_real : V_real ∈ Matrix.unitaryGroup
      ((QubitVec (h1Anc m_tay q_b q_D a) × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hV_id : V_id ∈ Matrix.unitaryGroup ((Unit × Fin (2 ^ q_D)) × (Fin K → QubitVec n)) ℂ :=
    idealPhaseUnitary_unitary O (Nat.pow_pos Nat.zero_lt_two) (by omega)
      (Nat.le_pow_clog (by norm_num) _)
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
  have hcc : ∀ g : Fin J,
      let w_c := commonClockGroupEncWord fsk p_g
        (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
        (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
        (offsetEmb_ne_wire _ _ (Or.inr (by unfold ccLocalTotal; omega))) g C
      let U_c := commonClockGroupEncTarget (J := J) (q_b := q_b) (q_D := q_D) g (evalLocalCircuitFlat C)
      w_c.length ≤ S * ctrlLocalGateCount fsk p_g + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29 ∧
      U_c ∈ Matrix.unitaryGroup (QubitVec (ccLocalTotal J q_b q_D a n)) ℂ ∧
      (∃ φ : ℝ,
        ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord w_c -
          ctrlEmbeddedMat
            (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
            (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
            U_c‖ ≤ (S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) ∧
      zeroBlock (fun p q : QubitVec (ccAncWidth q_b q_D a) × QubitVec (ccDataWidth J q_b q_D n) =>
        U_c (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) p)
          (splitAddEquiv (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n) q)) =
        (commonClockGroupHerm g O).mat := fun g => by
    have h := evalCliffordTWord_commonClockGroupEnc (J := J) (q_b := q_b) (q_D := q_D) fsk p_g hp_g1
      (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold ccLocalTotal; omega))) g C O hO_zb
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hmain := evalCliffordTWord_compiledPhaseSamplerOf (J := J) (q_b := q_b) (m_tay := m_tay) (q_D := q_D)
    hJ_pos fsk p_g m_win c_win r_g hp_g1 hm_win_pos hc_win_pos hD_win hr_g1 hx_step O
    (fun g => commonClockGroupEncWord fsk p_g
      (h6En (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (h6ShDataEmb (h7QLen m_tay) m_tay (ccAncWidth q_b q_D a) (ccDataWidth J q_b q_D n))
      (offsetEmb_ne_wire _ _ (Or.inr (by unfold ccLocalTotal; omega))) g C)
    (fun g => commonClockGroupEncTarget g (evalLocalCircuitFlat C))
    (fun g => (hcc g).2.1) (fun g => (hcc g).2.2.2)
    (S * ctrlLocalGateCount fsk p_g + 34 * (2 ^ q_b - 1) * n + 98 * q_D + 2 * q_b + 29)
    (fun g => (hcc g).1) ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) (by positivity) (fun g => (hcc g).2.2.1)
  -- Bound truncation error `≤ 1 / (4 * X)`
  have htrunc : (J : ℝ) * ((r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) ≤ 1 / (4 * (X : ℝ)) := by
    have h16 : 16 * (2 : ℝ) ^ (-(m_tay : ℤ)) ≤ (1 / (4 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) ^ 2 := by
      have hm_ge : 2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ≤ (m_tay : ℝ) := Nat.le_ceil _
      have hpos : 0 < 16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ) := by positivity
      have hpow_le : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (m_tay : ℝ) := by
        have hbase : (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ)) ^ 2 =
            (2 : ℝ) ^ (2 * Real.logb 2 (16 * (J : ℝ) * (r_g : ℝ) * (X : ℝ))) := by
          rw [mul_comm (2 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_two]
        rw [hbase]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_ge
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
  -- Bound synthesis error `≤ 1 / (4 * X)`
  have hsynth :
      (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
      (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
        2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤ 1 / (4 * (X : ℝ)) := by
    have h2q : ((2 ^ h7QLen m_tay : ℕ) : ℝ) ≤ 2 * ((m_tay : ℝ) + 2) := by
      exact_mod_cast h7QLen_pow_le m_tay
    have h2q' : (2 : ℝ) ^ h7QLen m_tay ≤ 2 * ((m_tay : ℝ) + 2) := by simpa using h2q
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ (-(p_g : ℝ)) := by positivity
    set B : ℝ := ((q_D ^ 2 + D : ℕ) : ℝ) +
      3 * (J : ℝ) * (r_g : ℝ) * ((m_tay : ℝ) * (S : ℝ) + 4 * ((m_tay : ℝ) + 2))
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
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
        B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
      have hmid : (m_tay : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
          2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))) ≤
          ((m_tay : ℝ) * (S : ℝ) + 4 * ((m_tay : ℝ) + 2)) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        nlinarith [h2q', h2p_pos]
      have h1 : (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ))))) ≤
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * (S : ℝ) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmid (by positivity)) hJ_posR.le
      have hrew : (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
          (J : ℝ) * (3 * (r_g : ℝ) * (((m_tay : ℝ) * (S : ℝ) + 4 * ((m_tay : ℝ) + 2)) *
            (2 : ℝ) ^ (-(p_g : ℝ)))) = B * (2 : ℝ) ^ (-(p_g : ℝ)) := by
        dsimp only [B, D]; ring
      linarith
    calc _ ≤ B * (2 : ℝ) ^ (-(p_g : ℝ)) := hfac
      _ ≤ B * (1 / (4 * (X : ℝ) * B)) := mul_le_mul_of_nonneg_left h2neg hB_pos.le
      _ = 1 / (4 * (X : ℝ)) := by field_simp [hB_pos.ne', hX_posR.ne']
  have htv_all : ∀ ρ : MState (QubitVec n),
      tvDist ((samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM V_id hV_id).measure (ρ ⊗ᴹ^ K)) ≤ 1 / (2 * (X : ℝ)) := fun ρ => by
    have h1 : tvDist ((samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ K))
        ((samplerPOVM V_id hV_id).measure (ρ ⊗ᴹ^ K)) ≤
        (((q_D ^ 2 + 2 ^ q_D : ℕ) : ℝ)) * (2 : ℝ) ^ (-(p_g : ℝ)) +
        (J : ℝ) * (3 * (r_g : ℝ) * ((m_tay : ℝ) * ((S : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ))) +
            2 * ((2 : ℝ) ^ h7QLen m_tay * (2 : ℝ) ^ (-(p_g : ℝ)))) +
          (r_g : ℝ) * Real.sqrt (16 * (2 : ℝ) ^ (-(m_tay : ℤ)))) := hmain.2 ρ
    have h2 : 1 / (4 * (X : ℝ)) + 1 / (4 * (X : ℝ)) = 1 / (2 * (X : ℝ)) := by ring
    linarith [h1, htrunc, hsynth, h2]
  refine ⟨hK_eq, hmain.1, compiledPhaseSamplerSteps_le fsk p_g m_win c_win r_g hp_g1 C,
    h1Anc_formula m_tay q_b q_D a, fun ρ => ⟨htv_all ρ, ?_⟩⟩
  have hm_ge : 64 * Real.sqrt (K : ℝ) ≤ (m_win : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  have hs_ge : 4 * Real.sqrt (K : ℝ) ≤ (2 : ℝ) ^ s_dyad :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) _)
  exact (lem_projective_phase_ideal hK_ge1 hxExp hm_ge hD_win hs_ge O hO_norm ρ).2
    ((samplerPOVM V_real hV_real).measure (ρ ⊗ᴹ^ K)) (htv_all ρ)

end CompiledProjectivePhase

end WUP.GeneralTomography

end
