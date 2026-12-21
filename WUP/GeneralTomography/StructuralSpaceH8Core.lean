/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

WUP.GeneralTomography.StructuralSpaceH8Core:
Tight-Width (`O(S + n log^2 M / (ε^2 log q))`, ZERO `+ M` term) Compiled Clifford+T Circuit Core
for Theorem H.8 (`thm:probe-space`, arbitrary power of two `2 ≤ q ≤ M`) and Main Theorem 2
Fresh Branch (`q = 2`):
- Section 1: Controlled Clifford+T word compilation (`compiledCtrlCliffordTWord`, 0 extra ancillas,
  global-phase-tracked), exact `10k`-gate bin-basis rotation (`binBasisCliffordTWord`), and exact
  slot Stinespring wrapper (`slotWrapCliffordTWord`) matching `compSlotIso` with `TV = 0`.
- Section 2: Compiled padded uniform LCU of `C = 1 - P` (`compiledPaddedLCUWord`) built directly
  from `coherentIndexedEffectWord(false)` + `binaryTreePrepWord` on `paddedUniformVec M q_M`:
  exact Hermitian `0 ≤ zeroBlock U_C ≤ 1`, ZERO global phase, `‖zeroBlock U_C - (1 - P)‖ ≤ 2^{q_M + 1} 2^{-p_prep}`,
  only 2 calls to shared `w_idx`, and `O(S + log(M/ε))` ancillas (ZERO `+ M` qubits).
-/

import WUP.GeneralTomography.IndexedCoherentEffect
import WUP.GeneralTomography.ExactPilotAndSpace
import WUP.GeneralTomography.CompiledSpace
import WUP.GeneralTomography.CompiledMain

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open WUP.Foundations WUP.WeakMeasurement WUP.BlockEncoding

namespace WUP.GeneralTomography

noncomputable section

private lemma ite_pos_sh {P : Prop} [Decidable P] {α : Type} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp [h]

private lemma ite_neg_sh {P : Prop} [Decidable P] {α : Type} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  simp [h]

private lemma dite_pos_sh {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : P) :
    (if hp : P then a hp else b hp) = a h := by
  simp [h]

private lemma dite_neg_sh {P : Prop} [Decidable P] {α : Type} {a : P → α} {b : ¬ P → α} (h : ¬ P) :
    (if hp : P then a hp else b hp) = b h := by
  simp [h]

private lemma qbit_cases_sh (x : Qubit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Section 1: Controlled Clifford+T Compilation & Exact Bin-Basis Slot Wrapper -/

section ControlledCliffordTAndBinBasis

open scoped Matrix.Norms.L2Operator

private lemma hadamard1Mat_mem_unitary_sh : hadamard1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
    have hr : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using hc
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, hadamard1Mat, Fin.sum_univ_two] <;>
    linear_combination 2 * h2

private lemma tGate1Mat_mem_unitary_sh : tGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * Real.pi / 4)) * Complex.exp (Complex.I * Real.pi / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (Complex.I * ↑Real.pi / 4) = -(Complex.I * ↑Real.pi / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tGate1Mat, Fin.sum_univ_two, hexp]

private lemma tDagGate1Mat_mem_unitary_sh : tDagGate1Mat ∈ Matrix.unitaryGroup Qubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  have hexp : starRingEnd ℂ (Complex.exp (-(Complex.I * Real.pi) / 4)) * Complex.exp (-(Complex.I * Real.pi) / 4) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    have hconj : starRingEnd ℂ (-(Complex.I * ↑Real.pi) / 4) = -(-(Complex.I * ↑Real.pi) / 4) := by
      simp [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, neg_div]
    rw [hconj, neg_add_cancel, Complex.exp_zero]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, tDagGate1Mat, Fin.sum_univ_two, hexp]

private lemma liftSingleQubitGate_eq_liftSubsetMat {d : ℕ} (i : Fin d) (G : Matrix Qubit Qubit ℂ) :
    liftSingleQubitGate i G = liftSubsetMat (singleEmb i) (mat1OfQubit G) := by
  ext x y
  simp only [liftSingleQubitGate, liftSubsetMat, mat1OfQubit]
  have hiff : (∀ j : Fin d, j ≠ i → x j = y j) ↔ (∀ j : Fin d, j ∉ Set.range (singleEmb i) → x j = y j) := by
    constructor
    · intro h j hj; exact h j (fun heq => hj ⟨0, heq.symm⟩)
    · intro h j hne; exact h j (by rintro ⟨_, rfl⟩; exact hne rfl)
  by_cases hc : ∀ j : Fin d, j ≠ i → x j = y j
  · rw [ite_pos_sh hc, ite_pos_sh (hiff.mp hc)]; rfl
  · rw [ite_neg_sh hc, ite_neg_sh (mt hiff.mpr hc)]

/-- Compile a single elementary `CliffordTGate d` controlled by `ctrl : Fin N` (disjoint from
    `emb : Fin d ↪ Fin N`) into a `CliffordTGate N` word using **0 extra ancillas**:
    `CNOT` compiles to an exact `15`-gate `toffoliWord`, while `H`, `T`, `T†` compile via
    `compiledCtrlLocalGateWord` on their exact dyadic-rounded `LocalGate`. -/
def compiledCtrlCliffordTGateWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    CliffordTGate d → List (CliffordTGate N)
  | .H i =>
      compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl
        (.one i (mat1OfQubit hadamard1Mat) (mat1OfQubit_mem_unitary hadamard1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit hadamard1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit hadamard1Mat)))
  | .T i =>
      compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl
        (.one i (mat1OfQubit tGate1Mat) (mat1OfQubit_mem_unitary tGate1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit tGate1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit tGate1Mat)))
  | .Tdag i =>
      compiledCtrlLocalGateWord fsk p_g ctrl emb hctrl
        (.one i (mat1OfQubit tDagGate1Mat) (mat1OfQubit_mem_unitary tDagGate1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit tDagGate1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit tDagGate1Mat)))
  | .CNOT a b hab =>
      toffoliWord ctrl (emb a) (emb b) (hctrl a) (hctrl b) (emb.injective.ne hab)

/-- Per-gate length upper bound for `compiledCtrlCliffordTGateWord`. -/
abbrev ctrlCTGateMaxLen (fsk : FiniteSynthSpec) (p_g : ℕ) : ℕ :=
  max 15 (ctrlLocalGateCount fsk p_g)

lemma evalCliffordTWord_compiledCtrlCliffordTGate {d N : ℕ} (fsk : FiniteSynthSpec)
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (g : CliffordTGate d) :
    (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl g).length ≤ ctrlCTGateMaxLen fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl g) -
        ctrlEmbeddedMat ctrl emb (evalCliffordTGate g)‖ ≤ (2 : ℝ) ^ (-(p_g : ℝ)) := by
  cases g with
  | H i =>
      have h := evalCliffordTWord_compiledCtrlLocalGate fsk p_g hp_g ctrl emb hctrl
        (.one i (mat1OfQubit hadamard1Mat) (mat1OfQubit_mem_unitary hadamard1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit hadamard1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit hadamard1Mat)))
      refine ⟨h.1.trans (le_max_right _ _), ?_⟩
      dsimp only [compiledCtrlCliffordTGateWord, evalCliffordTGate]
      rw [liftSingleQubitGate_eq_liftSubsetMat]
      exact h.2.2
  | T i =>
      have h := evalCliffordTWord_compiledCtrlLocalGate fsk p_g hp_g ctrl emb hctrl
        (.one i (mat1OfQubit tGate1Mat) (mat1OfQubit_mem_unitary tGate1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit tGate1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit tGate1Mat)))
      refine ⟨h.1.trans (le_max_right _ _), ?_⟩
      dsimp only [compiledCtrlCliffordTGateWord, evalCliffordTGate]
      rw [liftSingleQubitGate_eq_liftSubsetMat]
      exact h.2.2
  | Tdag i =>
      have h := evalCliffordTWord_compiledCtrlLocalGate fsk p_g hp_g ctrl emb hctrl
        (.one i (mat1OfQubit tDagGate1Mat) (mat1OfQubit_mem_unitary tDagGate1Mat_mem_unitary_sh)
          (fun b => roundNearestMat b (mat1OfQubit tDagGate1Mat))
          (fun b => decodeDyadicMat_roundNearest_err b (mat1OfQubit tDagGate1Mat)))
      refine ⟨h.1.trans (le_max_right _ _), ?_⟩
      dsimp only [compiledCtrlCliffordTGateWord, evalCliffordTGate]
      rw [liftSingleQubitGate_eq_liftSubsetMat]
      exact h.2.2
  | CNOT a b hab =>
      refine ⟨by simp [compiledCtrlCliffordTGateWord, toffoliWord_length, ctrlCTGateMaxLen], 0, ?_⟩
      have hev : evalCliffordTWord (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl (.CNOT a b hab)) =
          ctrlEmbeddedMat ctrl emb (evalCliffordTGate (.CNOT a b hab)) := by
        dsimp only [compiledCtrlCliffordTGateWord]
        rw [evalCliffordTWord_toffoli]
        ext x y
        simp only [permMat, toffoliEquiv, Equiv.coe_fn_mk, ctrlEmbeddedMat, liftSubsetMat,
          evalCliffordTGate, cnotQubitGate]
        let y_tof : QubitVec N := fun j =>
          if j = emb b then (if y ctrl = 1 ∧ y (emb a) = 1 then 1 - y (emb b) else y (emb b)) else y j
        change (if x = y_tof then (1 : ℂ) else 0) = _
        by_cases hc : x ctrl = 1 ∧ y ctrl = 1
        · rw [ite_pos_sh hc]
          have hxy : x = y_tof ↔
              ((∀ j : Fin N, j ∉ Set.range emb → x j = y j) ∧
               (∀ j : Fin d, j ≠ b → x (emb j) = y (emb j)) ∧
               x (emb b) = (if y (emb a) = 1 then 1 - y (emb b) else y (emb b))) := by
            constructor
            · intro h; subst h
              refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
              · dsimp only [y_tof]; rw [ite_neg_sh (fun heq => hj ⟨b, heq.symm⟩)]
              · dsimp only [y_tof]; rw [ite_neg_sh (emb.injective.ne hj)]
              · dsimp only [y_tof]; rw [ite_pos_sh rfl, hc.2]; simp
            · rintro ⟨hout, hin, hb⟩
              funext j; dsimp only [y_tof]
              by_cases hjb : j = emb b
              · subst hjb; rw [ite_pos_sh rfl, hb, hc.2]; simp
              · rw [ite_neg_sh hjb]
                by_cases hmem : j ∈ Set.range emb
                · obtain ⟨r, rfl⟩ := hmem
                  exact hin r (fun hr => hjb (congrArg emb hr))
                · exact hout j hmem
          by_cases hcond : x = y_tof
          · have hr := hxy.mp hcond
            rw [ite_pos_sh hcond, ite_pos_sh hr.1, ite_pos_sh ⟨hr.2.1, hr.2.2⟩]
          · rw [ite_neg_sh hcond]
            by_cases hout : ∀ j : Fin N, j ∉ Set.range emb → x j = y j
            · rw [ite_pos_sh hout]
              have hnot : ¬ ((∀ j : Fin d, j ≠ b → x (emb j) = y (emb j)) ∧
                  x (emb b) = if y (emb a) = 1 then 1 - y (emb b) else y (emb b)) := fun h =>
                hcond (hxy.mpr ⟨hout, h.1, h.2⟩)
              rw [ite_neg_sh hnot]
            · rw [ite_neg_sh hout]
        · rw [ite_neg_sh hc]
          by_cases hy1 : y ctrl = 1
          · have hx0 : x ctrl ≠ 1 := fun hx1 => hc ⟨hx1, hy1⟩
            have hne1 : x ≠ y_tof := by
              intro h; apply hx0
              have := congrFun h ctrl
              dsimp only [y_tof] at this
              rw [ite_neg_sh (hctrl b)] at this
              exact this.trans hy1
            have hne2 : x ≠ y := fun h => hx0 (h ▸ hy1)
            rw [ite_neg_sh hne1, ite_neg_sh hne2]
          · have hy_eq : y_tof = y := funext fun j => by
              dsimp only [y_tof]
              by_cases hjb : j = emb b
              · subst hjb; simp [hy1]
              · simp [hjb]
            rw [hy_eq]
      rw [hev]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, sub_self, norm_zero]
      positivity

/-- Controlled compilation of ANY Clifford+T gate word `w : List (CliffordTGate d)` controlled by
    `ctrl : Fin N` (disjoint from `emb : Fin d ↪ Fin N`), using **0 extra ancillas**. -/
def compiledCtrlCliffordTWord {d N : ℕ} (fsk : FiniteSynthSpec) (p_g : ℕ)
    (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (w : List (CliffordTGate d)) : List (CliffordTGate N) :=
  w.flatMap (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl)

lemma compiledCtrlCliffordTWord_length_le {d N : ℕ} (fsk : FiniteSynthSpec)
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r) :
    ∀ w : List (CliffordTGate d),
      (compiledCtrlCliffordTWord fsk p_g ctrl emb hctrl w).length ≤ w.length * ctrlCTGateMaxLen fsk p_g
  | [] => by simp [compiledCtrlCliffordTWord]
  | g :: rest => by
      simp only [compiledCtrlCliffordTWord, List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := (evalCliffordTWord_compiledCtrlCliffordTGate fsk p_g hp_g ctrl emb hctrl g).1
      have h2 := compiledCtrlCliffordTWord_length_le fsk p_g hp_g ctrl emb hctrl rest
      calc (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl g).length +
            (compiledCtrlCliffordTWord fsk p_g ctrl emb hctrl rest).length
          ≤ ctrlCTGateMaxLen fsk p_g + rest.length * ctrlCTGateMaxLen fsk p_g := Nat.add_le_add h1 h2
        _ = (rest.length + 1) * ctrlCTGateMaxLen fsk p_g := by ring

/-- **Controlled Clifford+T Word Compilation Theorem (`evalCliffordTWord_compiledCtrlCliffordTWord`):**
    Compiles ANY Clifford+T word `w : List (CliffordTGate d)` controlled by `ctrl` into a word of
    length `≤ w.length * max 15 (ctrlLocalGateCount fsk p_g)` using **0 extra ancillas**,
    approximating `ctrlEmbeddedMat ctrl emb (evalCliffordTWord w)` to L2 operator norm
    `≤ w.length * 2^{-p_g}` up to a single circuit-wide global phase `φ`. -/
theorem evalCliffordTWord_compiledCtrlCliffordTWord {d N : ℕ} (fsk : FiniteSynthSpec)
    (p_g : ℕ) (hp_g : 1 ≤ p_g) (ctrl : Fin N) (emb : Fin d ↪ Fin N) (hctrl : ∀ r, ctrl ≠ emb r)
    (w : List (CliffordTGate d)) :
    (compiledCtrlCliffordTWord fsk p_g ctrl emb hctrl w).length ≤ w.length * ctrlCTGateMaxLen fsk p_g ∧
    ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) •
          evalCliffordTWord (compiledCtrlCliffordTWord fsk p_g ctrl emb hctrl w) -
        ctrlEmbeddedMat ctrl emb (evalCliffordTWord w)‖ ≤
        (w.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
  refine ⟨compiledCtrlCliffordTWord_length_le fsk p_g hp_g ctrl emb hctrl w, ?_⟩
  let steps : List (List (CliffordTGate N) × Matrix (QubitVec N) (QubitVec N) ℂ × ℝ) :=
    w.map fun g =>
      (compiledCtrlCliffordTGateWord fsk p_g ctrl emb hctrl g,
       ctrlEmbeddedMat ctrl emb (evalCliffordTGate g),
       (2 : ℝ) ^ (-(p_g : ℝ)))
  have htel := list_word_compile_telescope steps (fun s hs => by
    simp only [steps, List.mem_map] at hs
    obtain ⟨g, _, rfl⟩ := hs
    refine ⟨ctrlEmbeddedMat_mem_unitary ctrl emb hctrl ?_,
      (evalCliffordTWord_compiledCtrlCliffordTGate fsk p_g hp_g ctrl emb hctrl g).2⟩
    simpa [evalCliffordTWord] using evalCliffordTWord_mem_unitary [g])
  have hword_eq : steps.flatMap Prod.fst = compiledCtrlCliffordTWord fsk p_g ctrl emb hctrl w := by
    simp [steps, compiledCtrlCliffordTWord, List.flatMap_map]
  have hprod_eq : (steps.map fun s => s.2.1).prod = ctrlEmbeddedMat ctrl emb (evalCliffordTWord w) := by
    have hgen : ∀ u : List (CliffordTGate d),
        (u.map fun g => ctrlEmbeddedMat ctrl emb (evalCliffordTGate g)).prod =
          ctrlEmbeddedMat ctrl emb (evalCliffordTWord u) := by
      intro u
      induction u with
      | nil => simp [evalCliffordTWord, ctrlEmbeddedMat_one]
      | cons g rest ih =>
          simp only [List.map_cons, List.prod_cons, evalCliffordTWord, ih,
            ctrlEmbeddedMat_mul ctrl emb hctrl]
    simpa [steps, List.map_map, Function.comp_def] using hgen w
  have hsum_eq : (steps.map fun s => s.2.2).sum = (w.length : ℝ) * (2 : ℝ) ^ (-(p_g : ℝ)) := by
    simp [steps, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, nsmul_eq_mul]
  obtain ⟨φ, hφ⟩ := htel.2
  rw [hword_eq, hprod_eq, hsum_eq] at hφ
  exact ⟨φ, hφ⟩

/-! ### Exact `10k`-Gate Clifford+T Bin-Basis Rotation & Slot Stinespring Wrapper -/

/-- Exact single-wire `Y`-basis or `X`-basis rotation word (`H T† T†` for `c < 3k`, `H` for `c ≥ 3k`). -/
def binBasisGateWord (k : ℕ) (c : Fin (4 * k)) : List (CliffordTGate (4 * k)) :=
  if c.val < 3 * k then [.H c, .Tdag c, .Tdag c] else [.H c]

/-- Exact `10k`-gate Clifford+T circuit realizing `binBasisUnitary k` on `4 * k` probe qubits
    with **0 error** and **0 extra ancillas**. -/
def binBasisCliffordTWord (k : ℕ) : List (CliffordTGate (4 * k)) :=
  (List.finRange (4 * k)).flatMap (binBasisGateWord k)

lemma binBasisCliffordTWord_length_le (k : ℕ) :
    (binBasisCliffordTWord k).length ≤ 12 * k := by
  have hgen : ∀ L : List (Fin (4 * k)), (L.flatMap (binBasisGateWord k)).length ≤ L.length * 3 := by
    intro L; induction L with
    | nil => simp
    | cons c rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hc : (binBasisGateWord k c).length ≤ 3 := by
          dsimp only [binBasisGateWord]; split_ifs <;> simp
        omega
  have h := hgen (List.finRange (4 * k))
  rw [List.length_finRange] at h
  dsimp only [binBasisCliffordTWord]; omega

private lemma h_mul_tdag_tdag_eq_star_ketY1 (o z : Qubit) :
    (hadamard1Mat * (tDagGate1Mat * tDagGate1Mat)) o z = star (ketY1 o z) := by
  have ht2 : Complex.exp (-(Complex.I * ↑Real.pi) / 4) * Complex.exp (-(Complex.I * ↑Real.pi) / 4) =
      -Complex.I := by
    rw [← Complex.exp_add]
    have harg : -(Complex.I * ↑Real.pi) / 4 + -(Complex.I * ↑Real.pi) / 4 = -(↑Real.pi / 2 * Complex.I) := by
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  fin_cases o <;> fin_cases z <;>
    simp [Matrix.mul_apply, hadamard1Mat, tDagGate1Mat, Fin.sum_univ_two, ketY1, one_div]
  · calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.exp (-(Complex.I * ↑Real.pi) / 4) * Complex.exp (-(Complex.I * ↑Real.pi) / 4))
        = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-Complex.I) := by rw [ht2]
      _ = -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
  · calc -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (Complex.exp (-(Complex.I * ↑Real.pi) / 4) * Complex.exp (-(Complex.I * ↑Real.pi) / 4)))
        = -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-Complex.I)) := by rw [ht2]
      _ = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by ring

private lemma hadamard1Mat_eq_star_ketX1 (o z : Qubit) :
    hadamard1Mat o z = star (ketX1 o z) := by
  fin_cases o <;> fin_cases z <;>
    simp [hadamard1Mat, ketX1, one_div]

private lemma evalCliffordTWord_binBasisGateWord (k : ℕ) (c : Fin (4 * k)) :
    evalCliffordTWord (binBasisGateWord k c) =
      liftSingleQubitGate c (Matrix.of fun o z =>
        if c.val < 3 * k then star (ketY1 o z) else star (ketX1 o z)) := by
  dsimp only [binBasisGateWord]
  by_cases hc : c.val < 3 * k
  · rw [ite_pos_sh hc]
    ext x y
    simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate,
      Matrix.mul_apply, Matrix.of_apply, hc, ↓reduceIte]
    have hmul : liftSingleQubitGate c hadamard1Mat *
        (liftSingleQubitGate c tDagGate1Mat * liftSingleQubitGate c tDagGate1Mat) =
        liftSingleQubitGate c (hadamard1Mat * (tDagGate1Mat * tDagGate1Mat)) := by
      rw [← liftSingleQubitGate_mul, ← liftSingleQubitGate_mul]
    change (liftSingleQubitGate c hadamard1Mat *
        (liftSingleQubitGate c tDagGate1Mat * liftSingleQubitGate c tDagGate1Mat)) x y = _
    rw [hmul]
    simp only [liftSingleQubitGate, h_mul_tdag_tdag_eq_star_ketY1]
  · rw [ite_neg_sh hc]
    ext x y
    simp only [evalCliffordTWord, evalCliffordTGate, Matrix.mul_one, liftSingleQubitGate,
      Matrix.of_apply, hc, ↓reduceIte, hadamard1Mat_eq_star_ketX1]

/-- Exact matrix identity: `evalCliffordTWord (binBasisCliffordTWord k) = binBasisUnitary k`. -/
theorem evalCliffordTWord_binBasisCliffordTWord (k : ℕ) :
    evalCliffordTWord (binBasisCliffordTWord k) = binBasisUnitary k := by
  have hlist : ∀ (L : List (Fin (4 * k))), L.Nodup →
      ∀ o z : QubitVec (4 * k),
        evalCliffordTWord (L.flatMap (binBasisGateWord k)) o z =
          if ∀ c : Fin (4 * k), c ∉ L → o c = z c then
            ∏ c ∈ L.toFinset, if c.val < 3 * k then star (ketY1 (o c) (z c)) else star (ketX1 (o c) (z c))
          else 0 := by
    intro L hnd
    induction L with
    | nil =>
        intro o z
        simp only [List.flatMap_nil, evalCliffordTWord, List.not_mem_nil, not_false_eq_true,
          forall_true_left, List.toFinset_nil, Finset.prod_empty, Matrix.one_apply]
        by_cases hoz : o = z
        · subst hoz; simp
        · have hne : ¬ ∀ c : Fin (4 * k), o c = z c := fun h => hoz (funext h)
          rw [ite_neg_sh hoz, ite_neg_sh hne]
    | cons c rest ih =>
        obtain ⟨hc_not, hnd_rest⟩ := List.nodup_cons.mp hnd
        intro o z
        rw [List.flatMap_cons, evalCliffordTWord_append, evalCliffordTWord_binBasisGateWord,
          Matrix.mul_apply]
        let w0 : QubitVec (4 * k) := Function.update o c (z c)
        rw [Finset.sum_eq_single w0]
        · rw [ih hnd_rest w0 z]
          have hc_out : ∀ j : Fin (4 * k), j ≠ c → o j = w0 j := fun j hj => by simp [w0, hj]
          have hlift_c : liftSingleQubitGate c
              (Matrix.of fun o_1 z_1 => if c.val < 3 * k then star (ketY1 o_1 z_1) else star (ketX1 o_1 z_1)) o w0 =
              if c.val < 3 * k then star (ketY1 (o c) (z c)) else star (ketX1 (o c) (z c)) := by
            simp only [liftSingleQubitGate, ite_pos_sh hc_out, Matrix.of_apply, show w0 c = z c by simp [w0]]
          rw [hlift_c]
          have hcond_iff : (∀ j : Fin (4 * k), j ∉ rest → w0 j = z j) ↔
              (∀ j : Fin (4 * k), j ∉ c :: rest → o j = z j) := by
            constructor
            · intro h j hj
              have h1 : j ≠ c := fun heq => hj (List.mem_cons.mpr (Or.inl heq))
              have h2 : j ∉ rest := fun hmem => hj (List.mem_cons.mpr (Or.inr hmem))
              simpa [w0, h1] using h j h2
            · intro h j hj
              by_cases hjc : j = c
              · subst hjc; simp [w0]
              · simp only [w0, Function.update_of_ne hjc]
                exact h j (fun hmem => by rcases List.mem_cons.mp hmem with rfl | hmem; exact hjc rfl; exact hj hmem)
          by_cases hout : ∀ j : Fin (4 * k), j ∉ c :: rest → o j = z j
          · have hc_nmem : c ∉ rest.toFinset := by simpa using hc_not
            rw [ite_pos_sh (hcond_iff.mpr hout), ite_pos_sh hout,
              List.toFinset_cons, Finset.prod_insert hc_nmem]
            refine congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => ?_)
            have hjne : j ≠ c := fun heq => hc_not (heq ▸ List.mem_toFinset.mp hj)
            simp [w0, hjne]
          · rw [ite_neg_sh (mt hcond_iff.mp hout), ite_neg_sh hout, mul_zero]
        · intro w _ hne
          by_cases h1 : ∀ j : Fin (4 * k), j ≠ c → o j = w j
          · have hwc : w c ≠ z c := fun heq => hne (funext fun j => by
              by_cases hjc : j = c
              · subst hjc; simp [w0, heq]
              · simp [w0, hjc, (h1 j hjc).symm])
            rw [ih hnd_rest w z]
            have hnot_out : ¬ ∀ j : Fin (4 * k), j ∉ rest → w j = z j := fun h => hwc (h c hc_not)
            rw [ite_neg_sh hnot_out, mul_zero]
          · simp [liftSingleQubitGate, h1]
        · simp
  ext o z
  dsimp only [binBasisCliffordTWord]
  rw [hlist (List.finRange (4 * k)) (List.nodup_finRange _) o z]
  have hmem : ∀ c : Fin (4 * k), c ∈ List.finRange (4 * k) := fun c => List.mem_finRange c
  have hfin : (List.finRange (4 * k)).toFinset = Finset.univ := by ext c; simp
  simp only [hmem, not_true_eq_false, false_implies, implies_true, ↓reduceIte, hfin,
    binBasisUnitary, binMeasKet, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun c _ => by split_ifs <;> rfl

lemma evalCliffordTWord_hadamardAll_col0 (q : ℕ) (z : QubitVec q) :
    evalCliffordTWord (hadamardLayerWord (Function.Embedding.refl (Fin q))) z 0 =
      (ketPlusAll q).vec z := by
  rw [evalCliffordTWord_hadamardLayer _ (Function.Embedding.refl (Fin q)).injective]
  have hout : ∀ u : Fin q, u ∉ Set.range (Function.Embedding.refl (Fin q)) → z u = (0 : QubitVec q) u :=
    fun u hu => False.elim (hu ⟨u, rfl⟩)
  rw [ite_pos_sh hout]
  have hsum0 : ∑ i : Fin q, (z (Function.Embedding.refl (Fin q) i)).val *
      ((0 : QubitVec q) (Function.Embedding.refl (Fin q) i)).val = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  rw [hsum0, pow_zero, mul_one]
  dsimp only [ketPlusAll]
  congr 1
  have hsq : ∀ k : ℕ, Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [one_div, inv_pow, hsq q]

/-- Exact slot-wrapped Clifford+T circuit on `q_work + (4 * k + d)` qubits:
    applies `H^{⊗ 4k}` on the `4k` probe qubits, runs `w_sim`, then applies `binBasisCliffordTWord k`
    on the `4k` probe qubits. -/
def slotWrapCliffordTWord {q_work k d : ℕ}
    (w_sim : List (CliffordTGate (q_work + (4 * k + d)))) :
    List (CliffordTGate (q_work + (4 * k + d))) :=
  let probeEmb : Fin (4 * k) ↪ Fin (q_work + (4 * k + d)) :=
    offsetEmb (q_work + (4 * k + d)) q_work (4 * k) (by omega)
  embedCliffordTWord probeEmb (binBasisCliffordTWord k) ++
    w_sim ++
    embedCliffordTWord probeEmb (hadamardLayerWord (Function.Embedding.refl (Fin (4 * k))))

lemma slotWrapCliffordTWord_length_le {q_work k d : ℕ}
    (w_sim : List (CliffordTGate (q_work + (4 * k + d)))) :
    (slotWrapCliffordTWord w_sim).length ≤ w_sim.length + 16 * k := by
  dsimp only [slotWrapCliffordTWord]
  simp only [List.length_append, embedCliffordTWord_length, hadamardLayerWord_length]
  have h1 := binBasisCliffordTWord_length_le k
  omega

/-- Canonical layout equivalence splitting `q_work + (4 * k + d)` into
    `((QubitVec q_work × QubitVec (4 * k)) × QubitVec d)`. -/
def slotLayoutEquiv (q_work k d : ℕ) :
    (QubitVec q_work × QubitVec (4 * k)) × QubitVec d ≃ QubitVec (q_work + (4 * k + d)) :=
  (Equiv.prodAssoc (QubitVec q_work) (QubitVec (4 * k)) (QubitVec d)).trans
    ((Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans
      (splitAddEquiv q_work (4 * k + d)))

/-- Exact Stinespring isometry equivalence: preparing `|0^{q_work}, 0^{4k}⟩` and applying
    `slotWrapCliffordTWord w_sim` produces the **EXACT SAME** isometry as `compSlotIso k V_sim`! -/
theorem slotWrapCliffordTWord_iso_eq_compSlotIso {q_work k d : ℕ}
    (w_sim : List (CliffordTGate (q_work + (4 * k + d)))) :
    let e_sim : QubitVec q_work × (QubitVec (4 * k) × QubitVec d) ≃ QubitVec (q_work + (4 * k + d)) :=
      (Equiv.prodCongr (Equiv.refl _) (splitAddEquiv (4 * k) d)).trans (splitAddEquiv q_work (4 * k + d))
    let V_sim := reindexMat e_sim (evalCliffordTWord w_sim)
    let U_wrap := reindexMat (slotLayoutEquiv q_work k d) (evalCliffordTWord (slotWrapCliffordTWord w_sim))
    (Matrix.of fun (p : (QubitVec q_work × QubitVec (4 * k)) × QubitVec d) (y : QubitVec d) =>
      U_wrap p ((0, 0), y)) = compSlotIso k V_sim := by
  intro e_sim V_sim U_wrap
  let probeEmb : Fin (4 * k) ↪ Fin (q_work + (4 * k + d)) :=
    offsetEmb (q_work + (4 * k + d)) q_work (4 * k) (by omega)
  have hprobe_val : ∀ r : Fin (4 * k), (probeEmb r).val = q_work + r.val := fun r =>
    offsetEmb_apply _ _ _ _ r
  have hlift_apply : ∀ (M : Matrix (QubitVec (4 * k)) (QubitVec (4 * k)) ℂ)
      (w₁ w₂ : QubitVec q_work) (z₁ z₂ : QubitVec (4 * k)) (x₁ x₂ : QubitVec d),
      liftSubsetMat probeEmb M (slotLayoutEquiv q_work k d ((w₁, z₁), x₁))
        (slotLayoutEquiv q_work k d ((w₂, z₂), x₂)) =
      if w₁ = w₂ ∧ x₁ = x₂ then M z₁ z₂ else 0 := by
    intro M w₁ w₂ z₁ z₂ x₁ x₂
    simp only [liftSubsetMat]
    have hget : ∀ (w : QubitVec q_work) (z : QubitVec (4 * k)) (x : QubitVec d) (u : Fin (q_work + (4 * k + d))),
        slotLayoutEquiv q_work k d ((w, z), x) u =
          if h1 : u.val < q_work then w ⟨u.val, h1⟩
          else if h2 : u.val - q_work < 4 * k then z ⟨u.val - q_work, h2⟩
          else x ⟨u.val - q_work - 4 * k, by have := u.isLt; omega⟩ := by
      intro w z x u
      dsimp only [slotLayoutEquiv, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map]
      change (if h1 : u.val < q_work then w ⟨u.val, h1⟩
        else (if h2 : u.val - q_work < 4 * k then z ⟨u.val - q_work, h2⟩
          else x ⟨u.val - q_work - 4 * k, _⟩)) = _
      rfl
    have hproj : ∀ (w : QubitVec q_work) (z : QubitVec (4 * k)) (x : QubitVec d),
        (fun r => slotLayoutEquiv q_work k d ((w, z), x) (probeEmb r)) = z := fun w z x => funext fun r => by
      rw [hget]
      have h1 : ¬ (probeEmb r).val < q_work := by rw [hprobe_val]; omega
      have h2 : (probeEmb r).val - q_work < 4 * k := by rw [hprobe_val]; have := r.isLt; omega
      rw [dite_neg_sh h1, dite_pos_sh h2]
      refine congrArg z (Fin.ext ?_)
      change (probeEmb r).val - q_work = r.val
      rw [hprobe_val]; omega
    have hout_iff : (∀ u : Fin (q_work + (4 * k + d)), u ∉ Set.range probeEmb →
        slotLayoutEquiv q_work k d ((w₁, z₁), x₁) u = slotLayoutEquiv q_work k d ((w₂, z₂), x₂) u) ↔
        (w₁ = w₂ ∧ x₁ = x₂) := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have hu : (⟨i.val, by have := i.isLt; omega⟩ : Fin (q_work + (4 * k + d))) ∉ Set.range probeEmb := by
            rintro ⟨r, hr⟩
            have hv := congrArg Fin.val hr
            dsimp only at hv; rw [hprobe_val] at hv
            have := i.isLt; omega
          have h1 := h _ hu
          rw [hget, hget, dite_pos_sh i.isLt, dite_pos_sh i.isLt] at h1
          exact h1
        · have hu : (⟨q_work + 4 * k + i.val, by have := i.isLt; omega⟩ : Fin (q_work + (4 * k + d))) ∉ Set.range probeEmb := by
            rintro ⟨r, hr⟩
            have hv := congrArg Fin.val hr
            dsimp only at hv; rw [hprobe_val] at hv
            have := r.isLt; omega
          have h1 := h _ hu
          have hlt1 : ¬ q_work + 4 * k + i.val < q_work := by omega
          have hlt2 : ¬ (q_work + 4 * k + i.val) - q_work < 4 * k := by omega
          rw [hget, hget, dite_neg_sh hlt1, dite_neg_sh hlt1, dite_neg_sh hlt2, dite_neg_sh hlt2] at h1
          simpa only [show q_work + 4 * k + i.val - q_work - 4 * k = i.val by omega] using h1
      · rintro ⟨rfl, rfl⟩ u hu
        rw [hget, hget]
        by_cases h1 : u.val < q_work
        · rw [dite_pos_sh h1, dite_pos_sh h1]
        · have h2 : ¬ u.val - q_work < 4 * k := fun hlt =>
            hu ⟨⟨u.val - q_work, hlt⟩, Fin.ext (by rw [hprobe_val]; dsimp only; omega)⟩
          rw [dite_neg_sh h1, dite_neg_sh h1, dite_neg_sh h2, dite_neg_sh h2]
    by_cases hwx : w₁ = w₂ ∧ x₁ = x₂
    · rw [ite_pos_sh (hout_iff.mpr hwx), ite_pos_sh hwx, hproj, hproj]
    · rw [ite_neg_sh (mt hout_iff.mp hwx), ite_neg_sh hwx]
  ext ⟨⟨w_out, o⟩, x_out⟩ y
  dsimp only [Matrix.of_apply, compSlotIso, U_wrap, reindexMat, slotWrapCliffordTWord]
  rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_embed,
    evalCliffordTWord_embed, evalCliffordTWord_binBasisCliffordTWord]
  rw [Matrix.mul_apply, ← Equiv.sum_comp (slotLayoutEquiv q_work k d)]
  simp only [Fintype.sum_prod_type]
  have houter : ∀ (w₁ : QubitVec q_work) (z₁ : QubitVec (4 * k)) (x₁ : QubitVec d),
      (liftSubsetMat probeEmb (binBasisUnitary k) * evalCliffordTWord w_sim)
        (slotLayoutEquiv q_work k d ((w_out, o), x_out))
        (slotLayoutEquiv q_work k d ((w₁, z₁), x₁)) =
      ∑ z_mid : QubitVec (4 * k),
        binBasisUnitary k o z_mid *
          V_sim (w_out, (z_mid, x_out)) (w₁, (z₁, x₁)) := fun w₁ z₁ x₁ => by
    rw [Matrix.mul_apply, ← Equiv.sum_comp (slotLayoutEquiv q_work k d)]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w_out]
    · refine Finset.sum_congr rfl fun z_mid _ => ?_
      rw [Finset.sum_eq_single x_out]
      · rw [hlift_apply, ite_pos_sh ⟨rfl, rfl⟩]; rfl
      · intro x' _ hx'; rw [hlift_apply, ite_neg_sh (fun h => hx' h.2.symm), zero_mul]
      · simp
    · intro w' _ hw'; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      rw [hlift_apply, ite_neg_sh (fun h => hw' h.1.symm), zero_mul]
    · simp
  rw [Finset.sum_eq_single (0 : QubitVec q_work)]
  · calc (∑ z₂ : QubitVec (4 * k), ∑ x₁ : QubitVec d,
            (liftSubsetMat probeEmb (binBasisUnitary k) * evalCliffordTWord w_sim)
              (slotLayoutEquiv q_work k d ((w_out, o), x_out))
              (slotLayoutEquiv q_work k d ((0, z₂), x₁)) *
            liftSubsetMat probeEmb (evalCliffordTWord (hadamardLayerWord (Function.Embedding.refl (Fin (4 * k)))))
              (slotLayoutEquiv q_work k d ((0, z₂), x₁))
              (slotLayoutEquiv q_work k d ((0, 0), y)))
        = ∑ z₂ : QubitVec (4 * k),
            (∑ z₁ : QubitVec (4 * k), binBasisUnitary k o z₁ * V_sim (w_out, (z₁, x_out)) (0, (z₂, y))) *
              (ketPlusAll (4 * k)).vec z₂ := by
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [Finset.sum_eq_single y]
          · rw [houter 0 z₂ y, hlift_apply, ite_pos_sh ⟨rfl, rfl⟩,
              evalCliffordTWord_hadamardAll_col0 (4 * k) z₂]
          · intro x' _ hx'; rw [hlift_apply, ite_neg_sh (fun h => hx' h.2), mul_zero]
          · simp
      _ = ∑ z₁ : QubitVec (4 * k), ∑ z₂ : QubitVec (4 * k),
            star (binMeasKet k o z₁) * V_sim (w_out, (z₁, x_out)) (0, (z₂, y)) *
              (ketPlusAll (4 * k)).vec z₂ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          simp [binBasisUnitary, Matrix.of_apply]
  · intro w₁ _ hw₁
    refine Finset.sum_eq_zero fun z₂ _ => Finset.sum_eq_zero fun x₁ _ => ?_
    rw [hlift_apply, ite_neg_sh (fun h => hw₁ h.1), mul_zero]
  · simp

end ControlledCliffordTAndBinBasis

/-! ## Section 2: Compiled Padded Uniform LCU of `C = 1 - P` (ZERO `+ M` Qubits, Exact Hermitian) -/

section CompiledPaddedLCU

open scoped Matrix.Norms.L2Operator

/-- Total wire count of `compiledPaddedLCUWord`: `cohEffTotal N_s q_M q_D b_acc + (q_M + 1)`. -/
abbrev lcuTotal (N_s q_M q_D b_acc : ℕ) : ℕ :=
  cohEffTotal N_s q_M q_D b_acc + (q_M + 1)

/-- Embedding of the coherent effect circuit into `lcuTotal`. -/
abbrev lcuCohEmb (N_s q_M q_D b_acc : ℕ) :
    Fin (cohEffTotal N_s q_M q_D b_acc) ↪ Fin (lcuTotal N_s q_M q_D b_acc) :=
  offsetEmb (lcuTotal N_s q_M q_D b_acc) 0 (cohEffTotal N_s q_M q_D b_acc) (by unfold lcuTotal; omega)

/-- Binary-tree state-preparation ancilla wires inside `lcuTotal`. -/
abbrev lcuPrepAncEmb (N_s q_M q_D b_acc : ℕ) : Fin q_M ↪ Fin (lcuTotal N_s q_M q_D b_acc) :=
  offsetEmb (lcuTotal N_s q_M q_D b_acc) (cohEffTotal N_s q_M q_D b_acc) q_M (by unfold lcuTotal; omega)

/-- Binary-tree state-preparation flag wire inside `lcuTotal`. -/
abbrev lcuPrepFlag (N_s q_M q_D b_acc : ℕ) : Fin (lcuTotal N_s q_M q_D b_acc) :=
  ⟨cohEffTotal N_s q_M q_D b_acc + q_M, by unfold lcuTotal; omega⟩

/-- The `q_M`-qubit coherent label register embedded into `lcuTotal` (target of `binaryTreePrepWord`). -/
abbrev lcuSelEmb (N_s q_M q_D b_acc : ℕ) : Fin q_M ↪ Fin (lcuTotal N_s q_M q_D b_acc) :=
  ((cohIdxInEmb N_s q_M).trans (effSampEmb (N_s + q_M) (q_M + q_D) b_acc)).trans
    (lcuCohEmb N_s q_M q_D b_acc)

private lemma lcuSel_disj_prepAnc (N_s q_M q_D b_acc : ℕ) (r s : Fin q_M) :
    lcuSelEmb N_s q_M q_D b_acc r ≠ lcuPrepAncEmb N_s q_M q_D b_acc s := by
  intro h; have hv := congrArg Fin.val h
  simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
  have hr := r.isLt
  unfold cohEffTotal effTotal at hv; omega

private lemma lcuPrepFlag_ne_sel (N_s q_M q_D b_acc : ℕ) (r : Fin q_M) :
    lcuPrepFlag N_s q_M q_D b_acc ≠ lcuSelEmb N_s q_M q_D b_acc r := by
  intro h; have hv := congrArg Fin.val h
  simp only [Function.Embedding.trans_apply, offsetEmb_apply] at hv
  have hr := r.isLt
  unfold cohEffTotal effTotal at hv; omega

private lemma lcuPrepFlag_ne_prepAnc (N_s q_M q_D b_acc : ℕ) (s : Fin q_M) :
    lcuPrepFlag N_s q_M q_D b_acc ≠ lcuPrepAncEmb N_s q_M q_D b_acc s := by
  intro h; have hv := congrArg Fin.val h
  rw [offsetEmb_apply] at hv; dsimp only at hv
  have := s.isLt; omega

/-- Total ancilla qubit width of `compiledPaddedLCUWord`:
    `w_anc + q_D + effExtraWidth (q_M + q_D) b_acc + q_M + (q_M + 1)` (**ZERO `+ M` qubits**). -/
abbrev lcuAncWidth (w_anc q_M q_D b_acc : ℕ) : ℕ :=
  ((w_anc + q_D) + effExtraWidth (q_M + q_D) b_acc) + q_M + (q_M + 1)

/-- Structured ancilla type of `compiledPaddedLCUWord`. -/
abbrev LcuAnc (w_anc q_M q_D b_acc : ℕ) : Type :=
  (((QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc)) ×
    Fin (2 ^ q_M)) × QubitVec (q_M + 1)

/-- Zero-preserving bijection flattening `LcuAnc` onto `QubitVec (lcuAncWidth ...)`. -/
def lcuAncVecEquiv (w_anc q_M q_D b_acc : ℕ) :
    LcuAnc w_anc q_M q_D b_acc ≃ QubitVec (lcuAncWidth w_anc q_M q_D b_acc) :=
  let e1 : QubitVec w_anc × Fin (2 ^ q_D) ≃ QubitVec (w_anc + q_D) :=
    (Equiv.prodCongr (Equiv.refl _) (qubitVecEquivFin q_D).symm).trans (splitAddEquiv w_anc q_D)
  let e2 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc) ≃
      QubitVec ((w_anc + q_D) + effExtraWidth (q_M + q_D) b_acc) :=
    (Equiv.prodCongr e1 (Equiv.refl _)).trans (splitAddEquiv (w_anc + q_D) (effExtraWidth (q_M + q_D) b_acc))
  let e3 : ((QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc)) × Fin (2 ^ q_M) ≃
      QubitVec (((w_anc + q_D) + effExtraWidth (q_M + q_D) b_acc) + q_M) :=
    (Equiv.prodCongr e2 (qubitVecEquivFin q_M).symm).trans
      (splitAddEquiv ((w_anc + q_D) + effExtraWidth (q_M + q_D) b_acc) q_M)
  (Equiv.prodCongr e3 (Equiv.refl _)).trans
    (splitAddEquiv (((w_anc + q_D) + effExtraWidth (q_M + q_D) b_acc) + q_M) (q_M + 1))

private lemma natToQubitVec_zero : ∀ (k : ℕ) (r : Fin k), natToQubitVec k 0 r = 0
  | 0, r => r.elim0
  | k + 1, r => by
      refine Fin.cases ?_ ?_ r
      · rfl
      · intro j; exact natToQubitVec_zero k j

private lemma pilotQubitVecToNat_eq_qubitVecToNat : ∀ {r : ℕ} (q : QubitVec r),
    pilotQubitVecToNat q = qubitVecToNat q
  | 0, _ => by simp [pilotQubitVecToNat, qubitVecToNat]
  | r + 1, q => by
      unfold pilotQubitVecToNat
      rw [Fin.sum_univ_succ, qubitVecToNat]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have ih := pilotQubitVecToNat_eq_qubitVecToNat (fun i : Fin r => q i.succ)
      unfold pilotQubitVecToNat at ih
      have h2 : ∑ i : Fin r, (q i.succ).val * 2 ^ (i.val + 1) =
          2 * ∑ i : Fin r, (q i.succ).val * 2 ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
      rw [h2, ih]

private lemma lcuAncVecEquiv_zero (w_anc q_M q_D b_acc : ℕ) :
    lcuAncVecEquiv w_anc q_M q_D b_acc 0 = 0 := by
  have hfin0 : ∀ k : ℕ, (qubitVecEquivFin k).symm 0 = (0 : QubitVec k) := fun k => funext fun r => by
    exact natToQubitVec_zero k r
  have hsp0 : ∀ a b : ℕ, splitAddEquiv a b (0, 0) = (0 : QubitVec (a + b)) := fun a b => funext fun r => by
    dsimp only [splitAddEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl
  change splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (splitAddEquiv _ _ (0, (qubitVecEquivFin q_D).symm 0), 0),
    (qubitVecEquivFin q_M).symm 0), 0) = 0
  rw [hfin0, hfin0, hsp0, hsp0, hsp0, hsp0]

/-- Equivalence splitting `QubitVec (lcuTotal N_s q_M q_D b_acc)` into `LcuAnc × d_sys`. -/
def lcuSplitEquiv {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s) :
    LcuAnc w_anc q_M q_D b_acc × d_sys ≃ QubitVec (lcuTotal N_s q_M q_D b_acc) where
  toFun p :=
    splitAddEquiv (cohEffTotal N_s q_M q_D b_acc) (q_M + 1)
      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (p.1.1.1, (p.1.1.2, p.2)), p.1.2)
  invFun v :=
    let sv := (splitAddEquiv (cohEffTotal N_s q_M q_D b_acc) (q_M + 1)).symm v
    let sc := (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s).symm sv.1
    (((sc.1, sc.2.1), sv.2), sc.2.2)
  left_inv p := by
    rcases p with ⟨⟨⟨coh_anc, a⟩, prep_anc⟩, x⟩
    simp only [Equiv.symm_apply_apply]
  right_inv v := by
    have h1 := (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s).apply_symm_apply
      ((splitAddEquiv (cohEffTotal N_s q_M q_D b_acc) (q_M + 1)).symm v).1
    dsimp only at h1 ⊢
    rw [h1]
    exact (splitAddEquiv (cohEffTotal N_s q_M q_D b_acc) (q_M + 1)).apply_symm_apply v

private lemma lcuSplitEquiv_apply {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)) :
    lcuSplitEquiv e_s (((coh, a), p), x) u =
      if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
        if h2 : u.val < N_s + q_M then
          if h3 : u.val < N_s then e_s (coh.1, x) ⟨u.val, h3⟩
          else (qubitVecEquivFin q_M).symm a ⟨u.val - N_s, by omega⟩
        else coh.2 ⟨u.val - (N_s + q_M), by unfold cohEffTotal effTotal at h1; omega⟩
      else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := rfl

private lemma lcuSplitEquiv_apply_coh {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)) :
    lcuSplitEquiv e_s (((coh, a), p), x) u =
      if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
        cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh, (a, x)) ⟨u.val, h1⟩
      else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := rfl

/-- Flat qubit-register equivalence splitting `QubitVec (lcuTotal N_s q_M q_D b_acc)` into
    `QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys`, preserving `0` on the ancilla side. -/
def lcuSplitVecEquiv {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s) :
    QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys ≃ QubitVec (lcuTotal N_s q_M q_D b_acc) :=
  (Equiv.prodCongr (lcuAncVecEquiv w_anc q_M q_D b_acc).symm (Equiv.refl _)).trans
    (lcuSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)

/-- **Compiled Padded Uniform LCU of `C = 1 - P` (`compiledPaddedLCUWord`):**
    Calls `binaryTreePrepWord` for `paddedUniformVec M q_M` on the `q_M`-qubit label register,
    applies our coherent address-indexed effect `coherentIndexedEffectWord(false)` ONCE (using only
    2 calls to shared `w_idx`!), and uncomputes `binaryTreePrepWord`. Uses **ZERO `+ M` qubits**! -/
def compiledPaddedLCUWord {M N_s q_M q_D b_acc : ℕ} (hqM : M ≤ 2 ^ q_M)
    (fsk : FiniteSynthSpec) (p_prep : ℕ)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) :
    List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
  let w_prep : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
    binaryTreePrepWord fsk p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (paddedUniformVec M q_M)
  let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  adjointCliffordTWord w_prep ++ embedCliffordTWord (lcuCohEmb N_s q_M q_D b_acc) w_coh ++ w_prep

lemma compiledPaddedLCUWord_length_le {M N_s q_M q_D b_acc : ℕ} (hqM : M ≤ 2 ^ q_M)
    (fsk : FiniteSynthSpec) (p_prep : ℕ) (hp_prep : 1 ≤ p_prep)
    (addrEmb : Fin q_M ↪ Fin N_s) (yEmb : Fin q_D ↪ Fin N_s)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) :
    (compiledPaddedLCUWord (b_acc := b_acc) hqM fsk p_prep addrEmb yEmb w_idx acc).length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) +
        2 * (2 ^ q_M * (fsk.gateCount 2 p_prep + 108 * q_M + 12)) := by
  dsimp only [compiledPaddedLCUWord]
  simp only [List.length_append, adjointCliffordTWord_length, embedCliffordTWord_length]
  have h1 := coherentIndexedEffectWord_length_le (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  have h2 := binaryTreePrepWord_length_le (N := lcuTotal N_s q_M q_D b_acc) fsk p_prep hp_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (paddedUniformVec M q_M)
  omega

/-- Embedding of the `(2 * q_M + 1)` state-preparation wires `(sel, prepAnc, prepFlag)` into `lcuTotal`. -/
private def lcuPrepRegEmb (N_s q_M q_D b_acc : ℕ) :
    Fin (q_M + (q_M + 1)) ↪ Fin (lcuTotal N_s q_M q_D b_acc) where
  toFun r :=
    if h : r.val < q_M then
      lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h⟩
    else if h2 : r.val - q_M < q_M then
      lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩
    else
      lcuPrepFlag N_s q_M q_D b_acc
  inj' r₁ r₂ h := by
    dsimp only at h
    by_cases h1 : r₁.val < q_M <;> by_cases h2 : r₂.val < q_M
    · rw [dite_pos_sh h1, dite_pos_sh h2] at h
      have hv := congrArg Fin.val ((lcuSelEmb N_s q_M q_D b_acc).injective h)
      exact Fin.ext hv
    · rw [dite_pos_sh h1, dite_neg_sh h2] at h
      split_ifs at h with h2'
      · exact False.elim (lcuSel_disj_prepAnc N_s q_M q_D b_acc _ _ h)
      · exact False.elim (lcuPrepFlag_ne_sel N_s q_M q_D b_acc _ h.symm)
    · rw [dite_neg_sh h1, dite_pos_sh h2] at h
      split_ifs at h with h1'
      · exact False.elim (lcuSel_disj_prepAnc N_s q_M q_D b_acc _ _ h.symm)
      · exact False.elim (lcuPrepFlag_ne_sel N_s q_M q_D b_acc _ h)
    · rw [dite_neg_sh h1, dite_neg_sh h2] at h
      by_cases h1' : r₁.val - q_M < q_M <;> by_cases h2' : r₂.val - q_M < q_M
      · rw [dite_pos_sh h1', dite_pos_sh h2'] at h
        have hv := congrArg Fin.val ((lcuPrepAncEmb N_s q_M q_D b_acc).injective h)
        exact Fin.ext (by dsimp only at hv; omega)
      · rw [dite_pos_sh h1', dite_neg_sh h2'] at h
        exact False.elim (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc _ h.symm)
      · rw [dite_neg_sh h1', dite_pos_sh h2'] at h
        exact False.elim (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc _ h)
      · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)

private lemma lcuPrepRegEmb_apply (N_s q_M q_D b_acc : ℕ) (r : Fin (q_M + (q_M + 1))) :
    lcuPrepRegEmb N_s q_M q_D b_acc r =
      if h : r.val < q_M then
        lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h⟩
      else if h2 : r.val - q_M < q_M then
        lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩
      else
        lcuPrepFlag N_s q_M q_D b_acc := rfl

private lemma lcuPrep_spectator_gate {N_s q_M q_D b_acc : ℕ}
    (g : CliffordTGate (lcuTotal N_s q_M q_D b_acc))
    (hg : ∀ w : Fin (lcuTotal N_s q_M q_D b_acc),
      (match g with
       | .H i => w = i
       | .T i => w = i
       | .Tdag i => w = i
       | .CNOT a b _ => w = a ∨ w = b) →
      w ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) :
    ∀ x y : QubitVec (lcuTotal N_s q_M q_D b_acc),
      (∃ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) ∧ x u ≠ y u) →
      evalCliffordTGate g x y = 0 := by
  intro x y ⟨u, hu_out, hxy⟩
  cases g with
  | H i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | T i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | Tdag i =>
      have hne : u ≠ i := fun h => hu_out (h ▸ hg i rfl)
      simp [evalCliffordTGate, liftSingleQubitGate, show ¬ ∀ j, j ≠ i → x j = y j from fun h => hxy (h u hne)]
  | CNOT a b hab =>
      have hne : u ≠ b := fun h => hu_out (h ▸ hg b (Or.inr rfl))
      simp [evalCliffordTGate, cnotQubitGate, show ¬ ∀ j, j ≠ b → x j = y j from fun h => hxy (h u hne)]

private lemma lcuPrep_spectator_word {N_s q_M q_D b_acc : ℕ} :
    ∀ (w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc))),
      (∀ g ∈ w, ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
        (match g with
         | .H i => u = i
         | .T i => u = i
         | .Tdag i => u = i
         | .CNOT a b _ => u = a ∨ u = b) →
        u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      ∀ x y : QubitVec (lcuTotal N_s q_M q_D b_acc),
        evalCliffordTWord w x y ≠ 0 →
        ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
          u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x u = y u
  | [], _, x, y, hne, u, _ => by
      simp only [evalCliffordTWord, Matrix.one_apply] at hne
      have hxy : x = y := by by_contra h; exact hne (ite_neg_sh h)
      exact congrFun hxy u
  | g :: rest, hmem, x, y, hne, u, hu => by
      simp only [evalCliffordTWord, Matrix.mul_apply] at hne
      have hex : ∃ z, evalCliffordTGate g x z ≠ 0 ∧ evalCliffordTWord rest z y ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; refine Finset.sum_eq_zero fun z _ => ?_
        by_cases h1 : evalCliffordTGate g x z = 0
        · rw [h1, zero_mul]
        · rw [hall z h1, mul_zero]
      obtain ⟨z, hxz, hzy⟩ := hex
      have h1 : x u = z u := by
        by_contra hne_u
        exact hxz (lcuPrep_spectator_gate g (hmem g List.mem_cons_self) x z ⟨u, hu, hne_u⟩)
      have h2 : z u = y u :=
        lcuPrep_spectator_word rest (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) z y hzy u hu
      exact h1.trans h2

/-- Helper: `lcuSplitEquiv` writes `(0, 0, x)` onto wires outside `lcuPrepRegEmb` independently
    of `(a, prep_anc)`. -/
private lemma lcuSplitEquiv_outside_prep {w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (coh₁ coh₂ : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
    (a₁ a₂ : Fin (2 ^ q_M)) (p₁ p₂ : QubitVec (q_M + 1)) (x₁ x₂ : d_sys) :
    (∀ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁) u = lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂) u) ↔
    (coh₁ = coh₂ ∧ x₁ = x₂) := by
  have hget : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
      (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys) (u : Fin (lcuTotal N_s q_M q_D b_acc)),
      lcuSplitEquiv e_s (((coh, a), p), x) u =
        if h1 : u.val < cohEffTotal N_s q_M q_D b_acc then
          if h2 : u.val < N_s + q_M then
            if h3 : u.val < N_s then e_s (coh.1, x) ⟨u.val, h3⟩
            else (qubitVecEquivFin q_M).symm a ⟨u.val - N_s, by omega⟩
          else coh.2 ⟨u.val - (N_s + q_M), by unfold cohEffTotal effTotal at h1; omega⟩
        else p ⟨u.val - cohEffTotal N_s q_M q_D b_acc, by have := u.isLt; unfold lcuTotal at this; omega⟩ := by
    intro coh a p x u
    rfl
  have hmem_iff : ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) ↔
        (N_s ≤ u.val ∧ u.val < N_s + q_M) ∨ cohEffTotal N_s q_M q_D b_acc ≤ u.val := by
    intro u
    constructor
    · rintro ⟨r, rfl⟩
      rw [lcuPrepRegEmb_apply]
      by_cases h1 : r.val < q_M
      · rw [dite_pos_sh h1]
        left
        have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
          simp [lcuSelEmb, offsetEmb_apply]
        rw [hv]; omega
      · rw [dite_neg_sh h1]
        by_cases h2 : r.val - q_M < q_M
        · rw [dite_pos_sh h2]; right
          rw [offsetEmb_apply]; omega
        · rw [dite_neg_sh h2]; right; dsimp only; omega
    · rintro (⟨hlo, hhi⟩ | hge)
      · refine ⟨⟨u.val - N_s, by omega⟩, Fin.ext ?_⟩
        rw [lcuPrepRegEmb_apply]
        rw [dite_pos_sh (show u.val - N_s < q_M by omega)]
        simp [lcuSelEmb, offsetEmb_apply]; omega
      · by_cases hlt : u.val - cohEffTotal N_s q_M q_D b_acc < q_M
        · refine ⟨⟨q_M + (u.val - cohEffTotal N_s q_M q_D b_acc), by omega⟩, Fin.ext ?_⟩
          rw [lcuPrepRegEmb_apply]
          have h1 : ¬ q_M + (u.val - cohEffTotal N_s q_M q_D b_acc) < q_M := by omega
          have h2 : q_M + (u.val - cohEffTotal N_s q_M q_D b_acc) - q_M < q_M := by omega
          rw [dite_neg_sh h1, dite_pos_sh h2]
          rw [offsetEmb_apply]; dsimp only; omega
        · have hu_lt := u.isLt; unfold lcuTotal at hu_lt
          refine ⟨⟨q_M + q_M, by omega⟩, Fin.ext ?_⟩
          rw [lcuPrepRegEmb_apply]
          have h1 : ¬ q_M + q_M < q_M := by omega
          have h2 : ¬ q_M + q_M - q_M < q_M := by omega
          rw [dite_neg_sh h1, dite_neg_sh h2]
          dsimp only; omega
  constructor
  · intro h
    have h1 : e_s (coh₁.1, x₁) = e_s (coh₂.1, x₂) := funext fun r => by
      have hu : (⟨r.val, by unfold lcuTotal cohEffTotal effTotal; have := r.isLt; omega⟩ :
          Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
        rw [hmem_iff]; dsimp only; unfold cohEffTotal effTotal; have := r.isLt; omega
      have heq := h _ hu
      rw [hget, hget] at heq
      have ha : r.val < cohEffTotal N_s q_M q_D b_acc := by unfold cohEffTotal effTotal; have := r.isLt; omega
      have hb : r.val < N_s + q_M := by have := r.isLt; omega
      rw [dite_pos_sh ha, dite_pos_sh hb, dite_pos_sh r.isLt,
        dite_pos_sh ha, dite_pos_sh hb, dite_pos_sh r.isLt] at heq
      exact heq
    have h1' := e_s.injective h1
    have h2 : coh₁.2 = coh₂.2 := funext fun r => by
      have htot : (N_s + q_M) + r.val < cohEffTotal N_s q_M q_D b_acc := by
        unfold cohEffTotal effTotal; have := r.isLt; omega
      have hu : (⟨(N_s + q_M) + r.val, by unfold lcuTotal; omega⟩ :
          Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
        rw [hmem_iff]; dsimp only; omega
      have heq := h _ hu
      rw [hget, hget] at heq
      have hnl : ¬ (N_s + q_M) + r.val < N_s + q_M := by omega
      rw [dite_pos_sh htot, dite_neg_sh hnl, dite_pos_sh htot, dite_neg_sh hnl] at heq
      simpa only [show N_s + q_M + r.val - (N_s + q_M) = r.val by omega] using heq
    have h1a : coh₁.1 = coh₂.1 := (Prod.ext_iff.mp h1').1
    have h1b : x₁ = x₂ := (Prod.ext_iff.mp h1').2
    exact ⟨Prod.ext h1a h2, h1b⟩
  · rintro ⟨rfl, rfl⟩ u hu
    rw [hmem_iff] at hu
    have h1 : u.val < cohEffTotal N_s q_M q_D b_acc := by omega
    rw [hget, hget, dite_pos_sh h1, dite_pos_sh h1]
    by_cases h2 : u.val < N_s + q_M
    · have h3 : u.val < N_s := by omega
      rw [dite_pos_sh h2, dite_pos_sh h2, dite_pos_sh h3, dite_pos_sh h3]
    · rw [dite_neg_sh h2, dite_neg_sh h2]

private lemma lcuPrep_entry_indep_data {N_s q_M q_D b_acc : ℕ}
    (w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)))
    (hmem : ∀ g ∈ w, ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
      (match g with
       | .H i => u = i
       | .T i => u = i
       | .Tdag i => u = i
       | .CNOT a b _ => u = a ∨ u = b) →
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) :
    ∀ (x₁ y₁ x₂ y₂ : QubitVec (lcuTotal N_s q_M q_D b_acc)),
      (∀ r, x₁ (lcuPrepRegEmb N_s q_M q_D b_acc r) = x₂ (lcuPrepRegEmb N_s q_M q_D b_acc r)) →
      (∀ r, y₁ (lcuPrepRegEmb N_s q_M q_D b_acc r) = y₂ (lcuPrepRegEmb N_s q_M q_D b_acc r)) →
      (∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x₁ u = y₁ u) →
      (∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → x₂ u = y₂ u) →
      evalCliffordTWord w x₁ y₁ = evalCliffordTWord w x₂ y₂ := by
  induction w with
  | nil =>
      intro x₁ y₁ x₂ y₂ hx hy h1 h2
      simp only [evalCliffordTWord, Matrix.one_apply]
      have hiff : x₁ = y₁ ↔ x₂ = y₂ := by
        constructor <;> intro h <;> funext u <;> by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
        · obtain ⟨r, rfl⟩ := hm; rw [← hx r, ← hy r, h]
        · exact h2 u hm
        · obtain ⟨r, rfl⟩ := hm; rw [hx r, hy r, h]
        · exact h1 u hm
      by_cases hxy : x₁ = y₁
      · rw [ite_pos_sh hxy, ite_pos_sh (hiff.mp hxy)]
      · rw [ite_neg_sh hxy, ite_neg_sh (mt hiff.mpr hxy)]
  | cons g rest ih =>
      intro x₁ y₁ x₂ y₂ hx hy h1 h2
      simp only [evalCliffordTWord, Matrix.mul_apply]
      let swapOut : QubitVec (lcuTotal N_s q_M q_D b_acc) ≃ QubitVec (lcuTotal N_s q_M q_D b_acc) :=
        { toFun := fun z u =>
            if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u
          invFun := fun z u =>
            if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u
          left_inv := fun z => funext fun u => by
            by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              by_cases hzx1 : z u = x₁ u
              · by_cases hx12 : x₁ u = x₂ u <;> simp [hzx1, hx12]
              · by_cases hzx2 : z u = x₂ u
                · simp [hzx2]
                · simp [hzx1, hzx2]
          right_inv := fun z => funext fun u => by
            by_cases hm : u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              by_cases hzx1 : z u = x₁ u
              · by_cases hx12 : x₁ u = x₂ u <;> simp [hzx1, hx12]
              · by_cases hzx2 : z u = x₂ u
                · simp [hzx2]
                · simp [hzx1, hzx2] }
      rw [← Equiv.sum_comp swapOut.symm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hg_in := hmem g List.mem_cons_self
      have hrest_in := fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')
      by_cases hz : ∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → z u = x₂ u
      · have hsz_out : ∀ u, u ∉ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) → swapOut.symm z u = x₁ u := fun u hu => by
          change (if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u) = x₁ u
          rw [ite_neg_sh hu, hz u hu]
          by_cases heq : x₂ u = x₁ u
          · rw [ite_pos_sh heq, heq]
          · rw [ite_neg_sh heq, ite_pos_sh rfl]
        have hsz_in : ∀ r, swapOut.symm z (lcuPrepRegEmb N_s q_M q_D b_acc r) =
            z (lcuPrepRegEmb N_s q_M q_D b_acc r) := fun r => by
          change (if _ ∈ Set.range _ then _ else _) = _
          rw [ite_pos_sh ⟨r, rfl⟩]
        have h2' : evalCliffordTWord rest (swapOut.symm z) y₁ = evalCliffordTWord rest z y₂ :=
          ih hrest_in (swapOut.symm z) y₁ z y₂ hsz_in hy
            (fun u hu => (hsz_out u hu).trans (h1 u hu))
            (fun u hu => (hz u hu).trans (h2 u hu))
        have h1' : evalCliffordTGate g x₁ (swapOut.symm z) = evalCliffordTGate g x₂ z := by
          have hall : ∀ (i : Fin (lcuTotal N_s q_M q_D b_acc)),
              i ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
              ((∀ j, j ≠ i → x₁ j = swapOut.symm z j) ↔ (∀ j, j ≠ i → x₂ j = z j)) := fun i _ => by
            constructor <;> intro hc j hj <;> by_cases hm : j ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
            · obtain ⟨r, rfl⟩ := hm; rw [← hx r, ← hsz_in r]; exact hc _ hj
            · exact (hz j hm).symm
            · obtain ⟨r, rfl⟩ := hm; rw [hx r, hsz_in r]; exact hc _ hj
            · exact (hsz_out j hm).symm
          cases g with
          | H i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | T i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | Tdag i =>
              obtain ⟨r, hr⟩ := hg_in i rfl
              simp only [evalCliffordTGate, liftSingleQubitGate]
              by_cases hc : ∀ j, j ≠ i → x₁ j = swapOut.symm z j
              · rw [ite_pos_sh hc, ite_pos_sh ((hall i ⟨r, hr⟩).mp hc), ← hr, hx r, hsz_in r]
              · rw [ite_neg_sh hc, ite_neg_sh (mt (hall i ⟨r, hr⟩).mpr hc)]
          | CNOT a b hab =>
              obtain ⟨ra, hra⟩ := hg_in a (Or.inl rfl)
              obtain ⟨rb, hrb⟩ := hg_in b (Or.inr rfl)
              simp only [evalCliffordTGate, cnotQubitGate]
              have heq_b : (x₁ b = if swapOut.symm z a = 1 then 1 - swapOut.symm z b else swapOut.symm z b) ↔
                  (x₂ b = if z a = 1 then 1 - z b else z b) := by
                rw [← hra, ← hrb, hx rb, hsz_in ra, hsz_in rb]
              by_cases hc : (∀ j, j ≠ b → x₁ j = swapOut.symm z j) ∧
                  x₁ b = if swapOut.symm z a = 1 then 1 - swapOut.symm z b else swapOut.symm z b
              · rw [ite_pos_sh hc, ite_pos_sh ⟨(hall b ⟨rb, hrb⟩).mp hc.1, heq_b.mp hc.2⟩]
              · rw [ite_neg_sh hc, ite_neg_sh (fun h => hc ⟨(hall b ⟨rb, hrb⟩).mpr h.1, heq_b.mpr h.2⟩)]
        rw [h1', h2']
      · push Not at hz
        obtain ⟨u, hu_out, hzu⟩ := hz
        have hR0 : evalCliffordTGate g x₂ z = 0 :=
          lcuPrep_spectator_gate g hg_in x₂ z ⟨u, hu_out, hzu.symm⟩
        have hL0 : evalCliffordTGate g x₁ (swapOut.symm z) = 0 := by
          apply lcuPrep_spectator_gate g hg_in x₁ (swapOut.symm z)
          refine ⟨u, hu_out, ?_⟩
          change x₁ u ≠ (if u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) then z u
            else if z u = x₁ u then x₂ u else if z u = x₂ u then x₁ u else z u)
          rw [ite_neg_sh hu_out]
          by_cases hzx1 : z u = x₁ u
          · rw [ite_pos_sh hzx1]; exact fun h => hzu (hzx1.trans h)
          · rw [ite_neg_sh hzx1, ite_neg_sh hzu]; exact fun h => hzx1 h.symm
        rw [hL0, hR0, zero_mul, zero_mul]

private lemma binaryTreePrep_wires_in_prepReg {M N_s q_M q_D b_acc : ℕ}
    (fsk : FiniteSynthSpec) (p_prep : ℕ) :
    ∀ g ∈ binaryTreePrepWord fsk p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (paddedUniformVec M q_M),
      ∀ u : Fin (lcuTotal N_s q_M q_D b_acc),
        (match g with
         | .H i => u = i
         | .T i => u = i
         | .Tdag i => u = i
         | .CNOT a b _ => u = a ∨ u = b) →
        u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) := by
  have hsel_mem : ∀ r : Fin q_M, lcuSelEmb N_s q_M q_D b_acc r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    fun r => ⟨⟨r.val, by have := r.isLt; omega⟩, by
      rw [lcuPrepRegEmb_apply]; rw [dite_pos_sh r.isLt]⟩
  have hanc_mem : ∀ r : Fin q_M, lcuPrepAncEmb N_s q_M q_D b_acc r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    fun r => ⟨⟨q_M + r.val, by have := r.isLt; omega⟩, by
      rw [lcuPrepRegEmb_apply]
      rw [dite_neg_sh (by dsimp only; omega), dite_pos_sh (by dsimp only; have := r.isLt; omega)]
      congr 1; exact Fin.ext (by dsimp only; omega)⟩
  have hflag_mem : lcuPrepFlag N_s q_M q_D b_acc ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) :=
    ⟨⟨q_M + q_M, by omega⟩, by
      rw [lcuPrepRegEmb_apply]
      rw [dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)]⟩
  let good : CliffordTGate (lcuTotal N_s q_M q_D b_acc) → Prop := fun g =>
    ∀ u, (match g with | .H i => u = i | .T i => u = i | .Tdag i => u = i | .CNOT a b _ => u = a ∨ u = b) →
      u ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)
  have hgood_embed : ∀ {k : ℕ} (emb : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
      (hemb : Function.Injective emb) (w : List (CliffordTGate k)),
      (∀ r, emb r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      ∀ g ∈ embedCliffordTWord ⟨emb, hemb⟩ w, good g := by
    intro k emb hemb w hm g hg
    simp only [embedCliffordTWord, List.mem_map] at hg
    obtain ⟨g0, _, rfl⟩ := hg
    cases g0 with
    | H i => intro u hu; subst hu; exact hm i
    | T i => intro u hu; subst hu; exact hm i
    | Tdag i => intro u hu; subst hu; exact hm i
    | CNOT a b hab => intro u hu; rcases hu with rfl | rfl; exact hm a; exact hm b
  have hgood_adj : ∀ w : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)),
      (∀ g ∈ w, good g) → ∀ g ∈ adjointCliffordTWord w, good g := by
    intro w hw g hg
    simp only [adjointCliffordTWord, List.mem_map, List.mem_reverse] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have hg0' := hw g0 hg0
    cases g0 with
    | H i => exact hg0'
    | T i => exact hg0'
    | Tdag i => exact hg0'
    | CNOT a b hab => exact hg0'
  have hgood_pauliX : ∀ i, i ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ pauliXWord i, good g := by
    intro i hi g hg
    simp only [pauliXWord, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> intro u hu <;> subst hu <;> exact hi
  have hgood_toff : ∀ a b c (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      a ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      b ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      c ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ toffoliWord a b c hab hac hbc, good g := by
    intro a b c hab hac hbc ha hb hc
    refine hgood_embed _ _ toffoli3Word fun r => ?_
    fin_cases r <;> assumption
  have hgood_mcx : ∀ (k : ℕ) (ctrls ancs : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
      (tgt : Fin (lcuTotal N_s q_M q_D b_acc))
      (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
      (ht_anc : ∀ s, tgt ≠ ancs s) (pat : QubitVec k),
      (∀ r, ctrls r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      (∀ s, ancs s ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
      tgt ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc) →
      ∀ g ∈ mcxPatternWord k ctrls ancs tgt hdisj hanc_inj ht_anc pat, good g := by
    intro k ctrls ancs tgt hdisj hanc_inj ht_anc pat hc ha ht
    have hcomp : ∀ (k : ℕ) (ctrls ancs : Fin k → Fin (lcuTotal N_s q_M q_D b_acc))
        (hdisj : ∀ r s, ctrls r ≠ ancs s) (hanc_inj : Function.Injective ancs)
        (pat : QubitVec k),
        (∀ r, ctrls r ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
        (∀ s, ancs s ∈ Set.range (lcuPrepRegEmb N_s q_M q_D b_acc)) →
        ∀ g ∈ prefixMatchCompute k ctrls ancs hdisj hanc_inj pat, good g := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _ g hg; simp [prefixMatchCompute] at hg
      | succ m ih =>
          cases m with
          | zero =>
              intro ctrls ancs hdisj hanc_inj pat hc ha g hg
              dsimp only [prefixMatchCompute] at hg
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with (hg | hg) | hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · subst hg; intro u hu; rcases hu with rfl | rfl; exact hc _; exact ha _
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
          | succ m' =>
              intro ctrls ancs hdisj hanc_inj pat hc ha g hg
              dsimp only [prefixMatchCompute] at hg
              simp only [List.mem_append] at hg
              rcases hg with ((hg | hg) | hg) | hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · exact hgood_toff _ _ _ _ _ _ (ha _) (hc _) (ha _) g hg
              · split_ifs at hg
                · exact hgood_pauliX _ (hc _) g hg
                · simp at hg
              · exact ih _ _ _ _ _ (fun r => hc r.castSucc) (fun s => ha s.castSucc) g hg
    cases k with
    | zero => exact hgood_pauliX tgt ht
    | succ k' =>
        intro g hg; dsimp only [mcxPatternWord] at hg
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with (hg | hg) | hg
        · exact hgood_adj _ (hcomp (k' + 1) ctrls ancs hdisj hanc_inj pat hc ha) g hg
        · subst hg; intro u hu; rcases hu with rfl | rfl; exact ha _; exact ht
        · exact hcomp (k' + 1) ctrls ancs hdisj hanc_inj pat hc ha g hg
  have hall : ∀ (m : ℕ) (hm : m ≤ q_M),
      ∀ s ∈ binaryTreeAllSteps fsk p_prep
        (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
        (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
        (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
        (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
        (paddedUniformVec M q_M) m hm,
      ∀ g ∈ s.1, good g := by
    intro m hm
    induction m with
    | zero => intro _ hs; simp [binaryTreeAllSteps] at hs
    | succ m ih =>
        intro s hs
        simp only [binaryTreeAllSteps, List.mem_append] at hs
        rcases hs with hs | hs
        · simp only [treeLevelSteps, List.mem_map] at hs
          obtain ⟨j, _, rfl⟩ := hs
          intro g hg; dsimp only [treeBranchWord] at hg
          simp only [List.mem_append] at hg
          rcases hg with (hg | hg) | hg
          · exact hgood_adj _ (hgood_mcx m _ _ _ _ _ _ _ (fun r => hsel_mem _) (fun r => hanc_mem _) hflag_mem) g hg
          · refine hgood_embed _ _ _ (fun r => ?_) g hg
            fin_cases r
            · exact hflag_mem
            · exact hsel_mem _
          · exact hgood_mcx m _ _ _ _ _ _ _ (fun r => hsel_mem _) (fun r => hanc_mem _) hflag_mem g hg
        · exact ih (Nat.le_of_succ_le hm) s hs
  intro g hg u hu
  simp only [binaryTreePrepWord, List.mem_flatMap] at hg
  obtain ⟨s, hs, hgs⟩ := hg
  have hgood := hall q_M le_rfl s hs g hgs
  cases g with
  | H i => exact hgood u hu
  | T i => exact hgood u hu
  | Tdag i => exact hgood u hu
  | CNOT a b hab => exact hgood u hu

/-- **Compiled Padded Uniform LCU Theorem (`evalCliffordTWord_compiledPaddedLCU`):**
    For ANY `1 ≤ M ≤ 2 ^ q_M` (arbitrary non-power-of-two `M`!), ANY shared sampler word `w_idx`
    with `hAddrPerm`, `hAddrZero`, ANY dyadic acceptance table `acc`, and ANY `p_prep ≥ 1`:
    1. `U_C := reindexMat (lcuSplitVecEquiv e_s) (evalCliffordTWord (compiledPaddedLCUWord ...))` is
       unitary on `QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys`, with `w_C.length` using only
       2 calls to `w_idx` and **ZERO `+ M` qubits**,
    2. **`(zeroBlock U_C).IsHermitian`** EXACTLY (for EVERY `p_prep`!),
    3. **`‖zeroBlock U_C - (1 - P).mat‖ ≤ 2 * (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))`** (with
       exact global-phase cancellation!), where `P = (1/M) ∑_i E_i` for the **EXACT SAME** compiled
       effects `E_i` of `V_real i`! -/
theorem evalCliffordTWord_compiledPaddedLCU {M w_anc q_M q_D N_s b_acc : ℕ} {d_sys : Type}
    [Fintype d_sys] [DecidableEq d_sys]
    (hM : 1 ≤ M) (hqM : M ≤ 2 ^ q_M)
    (fsk : FiniteSynthSpec) (p_prep : ℕ) (hp_prep : 1 ≤ p_prep)
    (e_s : (QubitVec w_anc × Fin (2 ^ q_D)) × d_sys ≃ QubitVec N_s)
    (addrEmb : Fin q_M ↪ Fin N_s)
    (yEmb : Fin q_D ↪ Fin N_s)
    (hyEmb : ∀ av y x r, e_s ((av, y), x) (yEmb r) = (qubitVecEquivFin q_D).symm y r)
    (hAddrPerm : ∀ a : QubitVec q_M, ∃ σ_a : QubitVec w_anc ≃ QubitVec w_anc,
      ∀ av y x, xorPatternEquiv addrEmb a (e_s ((av, y), x)) = e_s ((σ_a av, y), x))
    (hAddrZero : ∀ x r, e_s ((0, 0), x) (addrEmb r) = 0)
    (w_idx : List (CliffordTGate N_s))
    (acc : Fin M → Fin (2 ^ q_D) → ℕ) (hacc : ∀ i y, acc i y ≤ 2 ^ b_acc) :
    let w_at : Fin M → List (CliffordTGate N_s) := fun i =>
      let w_x := xorPatternWord addrEmb (natToQubitVec q_M i.val)
      w_x ++ w_idx ++ w_x
    let V_real : Fin M → Matrix ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys)
        ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ := fun i =>
      reindexMat e_s (evalCliffordTWord (w_at i))
    have hV_real : ∀ i, V_real i ∈ Matrix.unitaryGroup ((QubitVec w_anc × Fin (2 ^ q_D)) × d_sys) ℂ :=
      fun i => reindexMat_mem_unitary e_s (evalCliffordTWord_mem_unitary (w_at i))
    let E : Fin M → HermitianMat d_sys ℂ := fun i => compiledEffect (b := b_acc) V_real hV_real acc i
    let P : HermitianMat d_sys ℂ := ((M : ℝ)⁻¹) • ∑ i : Fin M, E i
    let w_C := compiledPaddedLCUWord (b_acc := b_acc) hqM fsk p_prep addrEmb yEmb w_idx acc
    let U_C := reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C)
    w_C.length ≤
      2 * w_idx.length + 2 * q_M + 2 * b_acc +
        2 ^ q_M * 2 ^ q_D * (108 * (q_M + q_D) + 120 * b_acc + 51) +
        2 * (2 ^ q_M * (fsk.gateCount 2 p_prep + 108 * q_M + 12)) ∧
    U_C ∈ Matrix.unitaryGroup (QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys) ℂ ∧
    (zeroBlock U_C).IsHermitian ∧
    ‖zeroBlock U_C - (1 - P).mat‖ ≤ 2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
  intro w_at V_real hV_real E P w_C U_C
  have hlen := compiledPaddedLCUWord_length_le (b_acc := b_acc) hqM fsk p_prep hp_prep addrEmb yEmb w_idx acc
  have hUC_u : U_C ∈ Matrix.unitaryGroup (QubitVec (lcuAncWidth w_anc q_M q_D b_acc) × d_sys) ℂ :=
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _)
  have hzb_vec_eq : ∀ (M_raw : Matrix (QubitVec (lcuTotal N_s q_M q_D b_acc))
      (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ),
      zeroBlock (reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) M_raw) =
        zeroBlock (reindexMat (lcuSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s) M_raw) := fun M_raw => by
    have h0 : (lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0 = 0 := by
      have h := lcuAncVecEquiv_zero w_anc q_M q_D b_acc
      exact (Equiv.symm_apply_eq _).mpr h.symm
    ext x₁ x₂
    change M_raw (lcuSplitEquiv e_s ((lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0, x₁))
        (lcuSplitEquiv e_s ((lcuAncVecEquiv w_anc q_M q_D b_acc).symm 0, x₂)) =
      M_raw (lcuSplitEquiv e_s (0, x₁)) (lcuSplitEquiv e_s (0, x₂))
    rw [h0]
  let w_prep : List (CliffordTGate (lcuTotal N_s q_M q_D b_acc)) :=
    binaryTreePrepWord fsk p_prep
      (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
      (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
      (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
      (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
      (paddedUniformVec M q_M)
  let w_coh := coherentIndexedEffectWord (b_acc := b_acc) addrEmb yEmb w_idx (padAccTable M hqM acc) false
  let W_prep := evalCliffordTWord w_prep
  let W_coh_full := liftSubsetMat (lcuCohEmb N_s q_M q_D b_acc) (evalCliffordTWord w_coh)
  have hWC_eq : evalCliffordTWord w_C = W_prepᴴ * W_coh_full * W_prep := by
    dsimp only [w_C, compiledPaddedLCUWord, W_prep, W_coh_full, w_prep, w_coh]
    rw [evalCliffordTWord_append, evalCliffordTWord_append, evalCliffordTWord_adjoint,
      evalCliffordTWord_embed]
  have hcoh_spec := evalCliffordTWord_coherentIndexedEffectWord (b_acc := b_acc) hqM e_s addrEmb yEmb hyEmb
    hAddrPerm hAddrZero w_idx acc hacc false
  have hcoh_zb : zeroBlock (reindexMat (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s)
      (evalCliffordTWord w_coh)) =
      paddedIndexedBlockDiag M hqM (fun i => (1 - E i).mat) 1 := by
    have hbe := hcoh_spec.2.2.1.2
    have h0 := sub_eq_zero.mp (norm_le_zero_iff.mp hbe)
    simp only [Complex.ofReal_one, one_smul] at h0
    refine h0.symm.trans ?_
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [paddedIndexedBlockDiag, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : a₁ = a₂
    · rw [ite_pos_sh ha, ite_pos_sh ha]
      by_cases hlt : a₁.val < M
      · rw [dite_pos_sh hlt, dite_pos_sh hlt, HermitianMat.mat_sub, HermitianMat.mat_one]
      · rw [dite_neg_sh hlt, dite_neg_sh hlt]
    · rw [ite_neg_sh ha, ite_neg_sh ha]
  have hwprep_wires := binaryTreePrep_wires_in_prepReg (M := M) (N_s := N_s) (q_M := q_M)
    (q_D := q_D) (b_acc := b_acc) fsk p_prep
  -- Helper: `W_coh_full` fixes `prep_anc` and acts on the `cohEffTotal` coordinates by `evalCliffordTWord w_coh`
  have hWcoh_apply : ∀ (coh₁ coh₂ : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
      (a₁ a₂ : Fin (2 ^ q_M)) (p₁ p₂ : QubitVec (q_M + 1)) (x₁ x₂ : d_sys),
      W_coh_full (lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂)) =
        if p₁ = p₂ then
          (evalCliffordTWord w_coh)
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh₁, (a₁, x₁)))
            (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh₂, (a₂, x₂)))
        else 0 := by
    intro coh₁ coh₂ a₁ a₂ p₁ p₂ x₁ x₂
    dsimp only [W_coh_full, liftSubsetMat]
    have hproj : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
        (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x : d_sys),
        (fun r => lcuSplitEquiv e_s (((coh, a), p), x) (lcuCohEmb N_s q_M q_D b_acc r)) =
          cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (coh, (a, x)) := fun coh a p x => funext fun r => by
      have hv : (lcuCohEmb N_s q_M q_D b_acc r).val = r.val := by rw [offsetEmb_apply]; simp
      have hlt : (lcuCohEmb N_s q_M q_D b_acc r).val < cohEffTotal N_s q_M q_D b_acc := hv ▸ r.isLt
      rw [lcuSplitEquiv_apply_coh, dite_pos_sh hlt]
      exact congrArg _ (Fin.ext hv)
    have hout_iff : (∀ u : Fin (lcuTotal N_s q_M q_D b_acc), u ∉ Set.range (lcuCohEmb N_s q_M q_D b_acc) →
        lcuSplitEquiv e_s (((coh₁, a₁), p₁), x₁) u = lcuSplitEquiv e_s (((coh₂, a₂), p₂), x₂) u) ↔ p₁ = p₂ := by
      constructor
      · intro h; funext r
        have hu : (⟨cohEffTotal N_s q_M q_D b_acc + r.val, by unfold lcuTotal; have := r.isLt; omega⟩ :
            Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuCohEmb N_s q_M q_D b_acc) := by
          rintro ⟨s, hs⟩; have hv := congrArg Fin.val hs; rw [offsetEmb_apply] at hv; dsimp only at hv; have := s.isLt; omega
        have heq := h _ hu
        rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)] at heq
        simpa only [show cohEffTotal N_s q_M q_D b_acc + r.val - cohEffTotal N_s q_M q_D b_acc = r.val by omega] using heq
      · rintro rfl u hu
        have hge : ¬ u.val < cohEffTotal N_s q_M q_D b_acc := fun hlt =>
          hu ⟨⟨u.val, hlt⟩, Fin.ext (by rw [offsetEmb_apply]; simp)⟩
        rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hge, dite_neg_sh hge]
    by_cases hp : p₁ = p₂
    · rw [ite_pos_sh (hout_iff.mpr hp), ite_pos_sh hp, hproj, hproj]
    · rw [ite_neg_sh (mt hout_iff.mp hp), ite_neg_sh hp]
  -- (A) Exact Hermitian proof: `zeroBlock U_C = ∑ a p, |c(a,p)|^2 • block_a`
  have hzb_herm : (zeroBlock U_C).IsHermitian := by
    rw [hzb_vec_eq]
    have hcol : ∀ (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x₁ x₂ : d_sys),
        W_prep (lcuSplitEquiv e_s (((0, a), p), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁)) =
        W_prep (lcuSplitEquiv e_s (((0, a), p), x₂)) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) := by
      intro a p x₁ x₂
      refine lcuPrep_entry_indep_data w_prep hwprep_wires _ _ _ _ ?_ ?_ ?_ ?_
      · intro r
        rw [lcuPrepRegEmb_apply]
        by_cases h1 : r.val < q_M
        · rw [dite_pos_sh h1]
          have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
            simp [lcuSelEmb, offsetEmb_apply]
          have hlt1 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < cohEffTotal N_s q_M q_D b_acc := by
            rw [hv]; unfold cohEffTotal effTotal; omega
          have hlt2 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s + q_M := by rw [hv]; omega
          have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s := by rw [hv]; omega
          rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply,
            dite_pos_sh hlt1, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_pos_sh hlt2,
            dite_neg_sh hnl3, dite_neg_sh hnl3]
        · rw [dite_neg_sh h1]
          by_cases h2 : r.val - q_M < q_M
          · rw [dite_pos_sh h2]
            have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩).val < cohEffTotal N_s q_M q_D b_acc := by
              rw [offsetEmb_apply]; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
          · rw [dite_neg_sh h2]
            have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
              dsimp only; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
      · intro r
        rw [lcuPrepRegEmb_apply]
        by_cases h1 : r.val < q_M
        · rw [dite_pos_sh h1]
          have hv : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val = N_s + r.val := by
            simp [lcuSelEmb, offsetEmb_apply]
          have hlt1 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < cohEffTotal N_s q_M q_D b_acc := by
            rw [hv]; unfold cohEffTotal effTotal; omega
          have hlt2 : (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s + q_M := by rw [hv]; omega
          have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc ⟨r.val, h1⟩).val < N_s := by rw [hv]; omega
          rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply,
            dite_pos_sh hlt1, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_pos_sh hlt2,
            dite_neg_sh hnl3, dite_neg_sh hnl3]
        · rw [dite_neg_sh h1]
          by_cases h2 : r.val - q_M < q_M
          · rw [dite_pos_sh h2]
            have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc ⟨r.val - q_M, h2⟩).val < cohEffTotal N_s q_M q_D b_acc := by
              rw [offsetEmb_apply]; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
          · rw [dite_neg_sh h2]
            have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
              dsimp only; omega
            rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh hnl, dite_neg_sh hnl]
      · exact (lcuSplitEquiv_outside_prep e_s 0 0 a 0 p 0 x₁ x₁).mpr ⟨rfl, rfl⟩
      · exact (lcuSplitEquiv_outside_prep e_s 0 0 a 0 p 0 x₂ x₂).mpr ⟨rfl, rfl⟩
    have hzb_formula : ∀ x₁ x₂ : d_sys,
        zeroBlock (reindexMat (lcuSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C)) x₁ x₂ =
          ∑ a : Fin (2 ^ q_M), ∑ p : QubitVec (q_M + 1),
            ((‖W_prep (lcuSplitEquiv e_s (((0, a), p), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))‖ ^ 2 : ℝ) : ℂ) *
              (if h : a.val < M then (1 - E ⟨a.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) := by
      intro x₁ x₂
      change (evalCliffordTWord w_C) (lcuSplitEquiv e_s (((0, 0), 0), x₁))
        (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = _
      rw [hWC_eq, Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.sum_eq_single x₁]
        · rw [Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
          · rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single p₁]
              · rw [Finset.sum_eq_single x₂]
                · rw [Matrix.conjTranspose_apply, hWcoh_apply, ite_pos_sh rfl]
                  have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a₁, x₂)
                  change (evalCliffordTWord w_coh)
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₂))) = _ at hzb_entry
                  rw [hzb_entry, hcol a₁ p₁ x₂ x₁]
                  have hsq : star (W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))) *
                      W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁)) =
                      ((‖W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x₁)) (lcuSplitEquiv e_s (((0, 0), 0), x₁))‖ ^ 2 : ℝ) : ℂ) := by
                    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                  dsimp only [paddedIndexedBlockDiag]
                  rw [ite_pos_sh rfl, ← mul_assoc, mul_comm _ (W_prep _ _), ← mul_assoc, mul_comm (W_prep _ _), hsq]
                · intro x' _ hx'
                  have h0 : W_prep (lcuSplitEquiv e_s (((0, a₁), p₁), x')) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = 0 := by
                    by_contra hne
                    have := (lcuSplitEquiv_outside_prep e_s 0 0 a₁ 0 p₁ 0 x' x₂).mp
                      (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
                    exact hx' this.2
                  rw [h0, mul_zero]
                · simp
              · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => ?_
                rw [hWcoh_apply, ite_neg_sh hp'.symm, zero_mul]
              · simp
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
              by_cases hp' : p₁ = p'
              · subst hp'
                rw [hWcoh_apply, ite_pos_sh rfl]
                have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a', x')
                change (evalCliffordTWord w_coh)
                    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                    (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a', x'))) = _ at hzb_entry
                rw [hzb_entry]; simp [paddedIndexedBlockDiag, ha'.symm]
              · rw [hWcoh_apply, ite_neg_sh hp', zero_mul]
            · simp
          · intro coh' _ hcoh'
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
            have h0 : W_prep (lcuSplitEquiv e_s (((coh', a'), p'), x')) (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = 0 := by
              by_contra hne
              have := (lcuSplitEquiv_outside_prep e_s coh' 0 a' 0 p' 0 x' x₂).mp
                (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
              exact hcoh' this.1
            rw [h0, mul_zero]
          · simp
        · intro x' _ hx'
          have h0 : W_prepᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((0, a₁), p₁), x')) = 0 := by
            rw [Matrix.conjTranspose_apply, star_eq_zero]
            by_contra hne
            have := (lcuSplitEquiv_outside_prep e_s 0 0 a₁ 0 p₁ 0 x' x₁).mp
              (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
            exact hx' this.2
          rw [h0, zero_mul]
        · simp
      · intro coh₁ _ hcoh₁
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun x' _ => ?_
        have h0 : W_prepᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((coh₁, a₁), p₁), x')) = 0 := by
          rw [Matrix.conjTranspose_apply, star_eq_zero]
          by_contra hne
          have := (lcuSplitEquiv_outside_prep e_s coh₁ 0 a₁ 0 p₁ 0 x' x₁).mp
            (lcuPrep_spectator_word w_prep hwprep_wires _ _ hne)
          exact hcoh₁ this.1
        rw [h0, zero_mul]
      · simp
    ext x₁ x₂
    rw [Matrix.conjTranspose_apply, hzb_formula x₂ x₁, hzb_formula x₁ x₂, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, hcol a p x₂ x₁]
    congr 1
    by_cases hlt : a.val < M
    · rw [dite_pos_sh hlt, dite_pos_sh hlt]
      have hH := congrFun₂ (1 - E ⟨a.val, hlt⟩).H.eq x₁ x₂
      rw [Matrix.conjTranspose_apply, Complex.star_def] at hH
      exact hH
    · rw [dite_neg_sh hlt, dite_neg_sh hlt]
      simp [Matrix.one_apply, eq_comm]
  -- (B) Operator-norm error bound `‖zeroBlock U_C - (1 - P).mat‖ ≤ 2 * (2^{q_M} * 2^{-p_prep})`
  have hprep_spec := evalCliffordTWord_binaryTreePrep fsk p_prep hp_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (paddedUniformVec M q_M)
    (fun s => by dsimp only [paddedUniformVec]; split_ifs <;> positivity)
    (paddedUniformVec_norm_sq hM hqM)
  let U_prep_t := binaryTreePrepTarget fsk p_prep
    (lcuSelEmb N_s q_M q_D b_acc) (lcuPrepAncEmb N_s q_M q_D b_acc) (lcuPrepFlag N_s q_M q_D b_acc)
    (lcuSelEmb N_s q_M q_D b_acc).injective (lcuPrepAncEmb N_s q_M q_D b_acc).injective
    (lcuSel_disj_prepAnc N_s q_M q_D b_acc)
    (lcuPrepFlag_ne_sel N_s q_M q_D b_acc) (lcuPrepFlag_ne_prepAnc N_s q_M q_D b_acc)
    (paddedUniformVec M q_M)
  obtain ⟨φ_p, hφ_p⟩ := hprep_spec.2.1
  let U_C_ideal_raw := U_prep_tᴴ * W_coh_full * U_prep_t
  let U_C_ideal := reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) U_C_ideal_raw
  have hraw_err : ‖evalCliffordTWord w_C - U_C_ideal_raw‖ ≤
      2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
    let Wp := Complex.exp (Complex.I * (φ_p : ℂ)) • W_prep
    have hWp_u : Wp ∈ Matrix.unitaryGroup (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ := by
      have hu := evalCliffordTWord_mem_unitary w_prep
      rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hphase, one_smul]; exact hu
    have hphase_cancel : evalCliffordTWord w_C = Wpᴴ * W_coh_full * Wp := by
      rw [hWC_eq]
      dsimp only [Wp]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hphase : star (Complex.exp (Complex.I * (φ_p : ℂ))) * Complex.exp (Complex.I * (φ_p : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [hphase, one_smul]
    have hWcoh_norm : ‖W_coh_full‖ ≤ 1 := by
      have hu : W_coh_full ∈ Matrix.unitaryGroup (QubitVec (lcuTotal N_s q_M q_D b_acc)) ℂ := by
        dsimp only [W_coh_full]
        rw [← evalCliffordTWord_embed]
        exact evalCliffordTWord_mem_unitary _
      exact unitary_l2_opNorm_le_one hu
    have hWp_norm : ‖Wp‖ ≤ 1 := unitary_l2_opNorm_le_one hWp_u
    have hUt_norm : ‖U_prep_t‖ ≤ 1 := unitary_l2_opNorm_le_one hprep_spec.1
    have hsplit : Wpᴴ * W_coh_full * Wp - U_prep_tᴴ * W_coh_full * U_prep_t =
        (Wp - U_prep_t)ᴴ * W_coh_full * Wp + U_prep_tᴴ * W_coh_full * (Wp - U_prep_t) := by
      rw [Matrix.conjTranspose_sub]; noncomm_ring
    rw [hphase_cancel, hsplit]
    have ht1 : ‖(Wp - U_prep_t)ᴴ * W_coh_full * Wp‖ ≤ (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by
      calc ‖(Wp - U_prep_t)ᴴ * W_coh_full * Wp‖
          ≤ ‖(Wp - U_prep_t)ᴴ * W_coh_full‖ * ‖Wp‖ := norm_mul_le _ _
        _ ≤ (‖(Wp - U_prep_t)ᴴ‖ * ‖W_coh_full‖) * ‖Wp‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) * 1) * 1 := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hφ_p hWcoh_norm (norm_nonneg _) (by positivity))
              hWp_norm (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by ring
    have ht2 : ‖U_prep_tᴴ * W_coh_full * (Wp - U_prep_t)‖ ≤ (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by
      calc ‖U_prep_tᴴ * W_coh_full * (Wp - U_prep_t)‖
          ≤ ‖U_prep_tᴴ * W_coh_full‖ * ‖Wp - U_prep_t‖ := norm_mul_le _ _
        _ ≤ (‖U_prep_tᴴ‖ * ‖W_coh_full‖) * ‖Wp - U_prep_t‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := by
            rw [Matrix.l2_opNorm_conjTranspose]
            exact mul_le_mul (mul_le_mul hUt_norm hWcoh_norm (norm_nonneg _) zero_le_one)
              hφ_p (norm_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ)) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hideal_zb : zeroBlock U_C_ideal = (1 - P).mat := by
    rw [hzb_vec_eq]
    have hUpt_col0 : ∀ (x : d_sys) (v : QubitVec (lcuTotal N_s q_M q_D b_acc)),
        U_prep_t v (lcuSplitEquiv e_s (((0, 0), 0), x)) =
          if ∀ u, u ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) → v u = lcuSplitEquiv e_s (((0, 0), 0), x) u then
            (paddedUniformVec M q_M (fun i => v (lcuSelEmb N_s q_M q_D b_acc i)) : ℂ)
          else 0 := by
      intro x v
      refine hprep_spec.2.2 (lcuSplitEquiv e_s (((0, 0), 0), x)) v ?_ ?_ ?_
      · intro i
        have hv : (lcuSelEmb N_s q_M q_D b_acc i).val = N_s + i.val := by simp [lcuSelEmb, offsetEmb_apply]
        have hlt1 : (lcuSelEmb N_s q_M q_D b_acc i).val < cohEffTotal N_s q_M q_D b_acc := by
          rw [hv]; unfold cohEffTotal effTotal; have := i.isLt; omega
        have hlt2 : (lcuSelEmb N_s q_M q_D b_acc i).val < N_s + q_M := by rw [hv]; have := i.isLt; omega
        have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc i).val < N_s := by rw [hv]; omega
        rw [lcuSplitEquiv_apply, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_neg_sh hnl3]
        exact natToQubitVec_zero q_M _
      · intro r
        have hnl : ¬ (lcuPrepAncEmb N_s q_M q_D b_acc r).val < cohEffTotal N_s q_M q_D b_acc := by
          rw [offsetEmb_apply]; omega
        rw [lcuSplitEquiv_apply_coh, dite_neg_sh hnl]; rfl
      · have hnl : ¬ (lcuPrepFlag N_s q_M q_D b_acc).val < cohEffTotal N_s q_M q_D b_acc := by
          dsimp only; omega
        rw [lcuSplitEquiv_apply_coh, dite_neg_sh hnl]; rfl
    have hout_sel_iff : ∀ (coh : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))
        (a : Fin (2 ^ q_M)) (p : QubitVec (q_M + 1)) (x y : d_sys),
        (∀ u, u ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) →
          lcuSplitEquiv e_s (((coh, a), p), x) u = lcuSplitEquiv e_s (((0, 0), 0), y) u) ↔
        (coh = 0 ∧ p = 0 ∧ x = y) := by
      intro coh a p x y
      constructor
      · intro h
        have h12 := (lcuSplitEquiv_outside_prep e_s coh 0 a 0 p 0 x y).mp (fun u hu =>
          h u fun ⟨r, hr⟩ => hu ⟨⟨r.val, by have := r.isLt; omega⟩, by
            rw [lcuPrepRegEmb_apply]
            rw [dite_pos_sh r.isLt]; exact hr⟩)
        have hp0 : p = 0 := funext fun r => by
          have hu : (⟨cohEffTotal N_s q_M q_D b_acc + r.val, by unfold lcuTotal; have := r.isLt; omega⟩ :
              Fin (lcuTotal N_s q_M q_D b_acc)) ∉ Set.range (lcuSelEmb N_s q_M q_D b_acc) := by
            rintro ⟨s, hs⟩; have hv := congrArg Fin.val hs
            simp only [lcuSelEmb, Function.Embedding.trans_apply, offsetEmb_apply] at hv
            unfold cohEffTotal effTotal at hv; have := s.isLt; omega
          have heq := h _ hu
          rw [lcuSplitEquiv_apply_coh, lcuSplitEquiv_apply_coh, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)] at heq
          dsimp only at heq
          exact (congrArg p (Fin.ext (by dsimp only; omega))).symm.trans heq
        exact ⟨h12.1, hp0, h12.2⟩
      · rintro ⟨rfl, rfl, rfl⟩ u hu
        rw [lcuSplitEquiv_apply, lcuSplitEquiv_apply]
        by_cases h1 : u.val < cohEffTotal N_s q_M q_D b_acc
        · rw [dite_pos_sh h1, dite_pos_sh h1]
          by_cases h2 : u.val < N_s + q_M
          · rw [dite_pos_sh h2, dite_pos_sh h2]
            have h3 : u.val < N_s := by
              by_contra hnl
              exact hu ⟨⟨u.val - N_s, by omega⟩, Fin.ext (by simp [lcuSelEmb, offsetEmb_apply]; omega)⟩
            rw [dite_pos_sh h3, dite_pos_sh h3]
          · rw [dite_neg_sh h2, dite_neg_sh h2]
        · rw [dite_neg_sh h1, dite_neg_sh h1]
    have hsel_proj : ∀ (a : Fin (2 ^ q_M)) (x : d_sys),
        (fun i => lcuSplitEquiv e_s (((0, a), 0), x) (lcuSelEmb N_s q_M q_D b_acc i)) =
          (qubitVecEquivFin q_M).symm a := fun a x => funext fun i => by
      have hv : (lcuSelEmb N_s q_M q_D b_acc i).val = N_s + i.val := by simp [lcuSelEmb, offsetEmb_apply]
      have hlt1 : (lcuSelEmb N_s q_M q_D b_acc i).val < cohEffTotal N_s q_M q_D b_acc := by
        rw [hv]; unfold cohEffTotal effTotal; have := i.isLt; omega
      have hlt2 : (lcuSelEmb N_s q_M q_D b_acc i).val < N_s + q_M := by rw [hv]; have := i.isLt; omega
      have hnl3 : ¬ (lcuSelEmb N_s q_M q_D b_acc i).val < N_s := by rw [hv]; omega
      rw [lcuSplitEquiv_apply, dite_pos_sh hlt1, dite_pos_sh hlt2, dite_neg_sh hnl3]
      exact congrArg ((qubitVecEquivFin q_M).symm a) (Fin.ext (by dsimp only; rw [hv]; omega))
    ext x₁ x₂
    change (U_prep_tᴴ * W_coh_full * U_prep_t) (lcuSplitEquiv e_s (((0, 0), 0), x₁))
      (lcuSplitEquiv e_s (((0, 0), 0), x₂)) = (1 - P).mat x₁ x₂
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
    · have hsum_a :
          (∑ a₁ : Fin (2 ^ q_M), ∑ p₁ : QubitVec (q_M + 1), ∑ x' : d_sys,
            U_prep_tᴴ (lcuSplitEquiv e_s (((0, 0), 0), x₁)) (lcuSplitEquiv e_s (((0, a₁), p₁), x')) *
              (W_coh_full * U_prep_t) (lcuSplitEquiv e_s (((0, a₁), p₁), x'))
                (lcuSplitEquiv e_s (((0, 0), 0), x₂))) =
          ∑ a₁ : Fin (2 ^ q_M),
            ((paddedUniformVec M q_M ((qubitVecEquivFin q_M).symm a₁) ^ 2 : ℝ) : ℂ) *
              (if h : a₁.val < M then (1 - E ⟨a₁.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single (0 : QubitVec (q_M + 1))]
        · rw [Finset.sum_eq_single x₁]
          · rw [Matrix.conjTranspose_apply, hUpt_col0, ite_pos_sh ((hout_sel_iff 0 a₁ 0 x₁ x₁).mpr ⟨rfl, rfl, rfl⟩),
              hsel_proj]
            rw [Matrix.mul_apply, ← Equiv.sum_comp (lcuSplitEquiv e_s)]
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single (0 : (QubitVec w_anc × Fin (2 ^ q_D)) × QubitVec (effExtraWidth (q_M + q_D) b_acc))]
            · rw [Finset.sum_eq_single a₁]
              · rw [Finset.sum_eq_single (0 : QubitVec (q_M + 1))]
                · rw [Finset.sum_eq_single x₂]
                  · rw [hWcoh_apply, ite_pos_sh rfl, hUpt_col0,
                      ite_pos_sh ((hout_sel_iff 0 a₁ 0 x₂ x₂).mpr ⟨rfl, rfl, rfl⟩), hsel_proj]
                    have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a₁, x₂)
                    change (evalCliffordTWord w_coh)
                        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                        (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₂))) = _ at hzb_entry
                    rw [hzb_entry]
                    dsimp only [paddedIndexedBlockDiag]
                    rw [ite_pos_sh rfl, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
                    ring
                  · intro x' _ hx'
                    rw [hUpt_col0, ite_neg_sh (fun h => hx' ((hout_sel_iff 0 a₁ 0 x' x₂).mp h).2.2), mul_zero]
                  · simp
                · intro p' _ hp'; refine Finset.sum_eq_zero fun _ _ => ?_
                  rw [hWcoh_apply, ite_neg_sh hp'.symm, zero_mul]
                · simp
              · intro a' _ ha'
                refine Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
                by_cases hp' : (0 : QubitVec (q_M + 1)) = p'
                · subst hp'
                  rw [hWcoh_apply, ite_pos_sh rfl]
                  have hzb_entry := congrFun₂ hcoh_zb (a₁, x₁) (a', x')
                  change (evalCliffordTWord w_coh)
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a₁, x₁)))
                      (cohEffSplitEquiv (q_M := q_M) (b_acc := b_acc) e_s (0, (a', x'))) = _ at hzb_entry
                  rw [hzb_entry]; simp [paddedIndexedBlockDiag, ha'.symm]
                · rw [hWcoh_apply, ite_neg_sh hp', zero_mul]
              · simp
            · intro coh' _ hcoh'
              refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun p' _ => Finset.sum_eq_zero fun x' _ => ?_
              rw [hUpt_col0, ite_neg_sh (fun h => hcoh' ((hout_sel_iff coh' a' p' x' x₂).mp h).1), mul_zero]
            · simp
          · intro x' _ hx'
            rw [Matrix.conjTranspose_apply, hUpt_col0,
              ite_neg_sh (fun h => hx' ((hout_sel_iff 0 a₁ 0 x' x₁).mp h).2.2), star_zero, zero_mul]
          · simp
        · intro p₁ _ hp₁; refine Finset.sum_eq_zero fun x' _ => ?_
          rw [Matrix.conjTranspose_apply, hUpt_col0,
            ite_neg_sh (fun h => hp₁ ((hout_sel_iff 0 a₁ p₁ x' x₁).mp h).2.1), star_zero, zero_mul]
        · simp
      rw [hsum_a]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hval_eq : ∀ a₁ : Fin (2 ^ q_M),
          pilotQubitVecToNat ((qubitVecEquivFin q_M).symm a₁) = a₁.val := fun a₁ => by
        rw [pilotQubitVecToNat_eq_qubitVecToNat]
        change qubitVecToNat (natToQubitVec q_M a₁.val) = a₁.val
        rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt a₁.isLt]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a₁ : Fin (2 ^ q_M) => a₁.val < M)]
      have hge0 : ∑ a₁ ∈ Finset.univ.filter (fun a₁ : Fin (2 ^ q_M) => ¬ a₁.val < M),
          ((paddedUniformVec M q_M ((qubitVecEquivFin q_M).symm a₁) ^ 2 : ℝ) : ℂ) *
            (if h : a₁.val < M then (1 - E ⟨a₁.val, h⟩).mat x₁ x₂ else (1 : Matrix d_sys d_sys ℂ) x₁ x₂) = 0 :=
        Finset.sum_eq_zero fun a₁ ha₁ => by
          have hnl : ¬ a₁.val < M := (Finset.mem_filter.mp ha₁).2
          simp [paddedUniformVec, hval_eq, hnl]
      rw [hge0, add_zero]
      have h1P : (1 - P).mat x₁ x₂ = (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin M, (1 - E i).mat x₁ x₂ := by
        dsimp only [P]
        rw [HermitianMat.mat_sub, HermitianMat.mat_one, HermitianMat.mat_smul,
          HermitianMat.mat_finset_sum, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Complex.real_smul]
        have hsub : ∑ i : Fin M, (1 - E i).mat x₁ x₂ = ∑ i : Fin M, ((1 : Matrix d_sys d_sys ℂ) x₁ x₂ - (E i).mat x₁ x₂) :=
          Finset.sum_congr rfl fun i _ => by rw [HermitianMat.mat_sub, HermitianMat.mat_one, Matrix.sub_apply]
        rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast,
          inv_mul_cancel₀ (by positivity : (M : ℂ) ≠ 0), one_mul]
      rw [h1P, Finset.mul_sum]
      refine Finset.sum_bij (fun a₁ ha₁ => (⟨a₁.val, (Finset.mem_filter.mp ha₁).2⟩ : Fin M))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
      · intro i _
        exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hqM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro a₁ ha₁
        have hlt : a₁.val < M := (Finset.mem_filter.mp ha₁).2
        rw [dite_pos_sh hlt]
        simp only [paddedUniformVec, hval_eq, hlt, ↓reduceIte, inv_pow, Real.sq_sqrt hMpos.le]
    · intro coh₁ _ hcoh₁
      refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun p₁ _ => Finset.sum_eq_zero fun x' _ => ?_
      rw [Matrix.conjTranspose_apply, hUpt_col0,
        ite_neg_sh (fun h => hcoh₁ ((hout_sel_iff coh₁ a₁ p₁ x' x₁).mp h).1), star_zero, zero_mul]
    · simp
  refine ⟨hlen, hUC_u, hzb_herm, ?_⟩
  rw [← hideal_zb]
  have hzb_sub : zeroBlock U_C - zeroBlock U_C_ideal = zeroBlock (U_C - U_C_ideal) := by
    ext x y; rfl
  rw [hzb_sub]
  have hre : U_C - U_C_ideal = reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C - U_C_ideal_raw) := by
    ext p q; rfl
  calc ‖zeroBlock (U_C - U_C_ideal)‖
      ≤ ‖U_C - U_C_ideal‖ := zeroBlock_norm_le _
    _ = ‖reindexMat (lcuSplitVecEquiv (q_M := q_M) (b_acc := b_acc) e_s) (evalCliffordTWord w_C - U_C_ideal_raw)‖ := by rw [hre]
    _ ≤ ‖evalCliffordTWord w_C - U_C_ideal_raw‖ := reindexMat_l2_opNorm_le _ _
    _ ≤ 2 * ((2 : ℝ) ^ q_M * (2 : ℝ) ^ (-(p_prep : ℝ))) := hraw_err

end CompiledPaddedLCU

/-! ## Section 3: Wire-Bijection Relabelling & Single-Shot Counter-Guarded Pilot Circuit (`ZERO + X, ZERO + M`) -/

section WireBijectionRelabel

open scoped Matrix.Norms.L2Operator

/-- Qubit-state equivalence induced by a wire bijection `π : Fin N₁ ≃ Fin N₂`. -/
def wireRelabelEquiv {N₁ N₂ : ℕ} (π : Fin N₁ ≃ Fin N₂) : QubitVec N₁ ≃ QubitVec N₂ where
  toFun x u := x (π.symm u)
  invFun y v := y (π v)
  left_inv x := funext fun v => by simp
  right_inv y := funext fun u => by simp

lemma wireRelabelEquiv_zero {N₁ N₂ : ℕ} (π : Fin N₁ ≃ Fin N₂) :
    wireRelabelEquiv π 0 = 0 :=
  funext fun _ => rfl

/-- Relabelling a Clifford+T circuit by ANY wire bijection `π : Fin N₁ ≃ Fin N₂` costs **0 extra gates**,
    **0 extra qubits**, and **0 error**, implementing exact conjugation `reindexMat (wireRelabelEquiv π).symm`. -/
lemma evalCliffordTWord_relabelEquiv {N₁ N₂ : ℕ} (π : Fin N₁ ≃ Fin N₂)
    (w : List (CliffordTGate N₁)) :
    evalCliffordTWord (embedCliffordTWord π.toEmbedding w) =
      reindexMat (wireRelabelEquiv π).symm (evalCliffordTWord w) := by
  rw [evalCliffordTWord_embed]
  ext x y
  simp only [liftSubsetMat, reindexMat, wireRelabelEquiv]
  have hall : ∀ u : Fin N₂, u ∉ Set.range π.toEmbedding → x u = y u := fun u hu =>
    False.elim (hu ⟨π.symm u, by simp⟩)
  rw [ite_pos_sh hall]
  rfl

/-- Helper: wire bijection swapping the two blocks `Fin a` and `Fin b` (`Fin (a + b) ≃ Fin (b + a)`). -/
def swapAddWireEquiv (a b : ℕ) : Fin (a + b) ≃ Fin (b + a) where
  toFun r := if h : r.val < a then ⟨b + r.val, by omega⟩ else ⟨r.val - a, by have := r.isLt; omega⟩
  invFun s := if h : s.val < b then ⟨a + s.val, by omega⟩ else ⟨s.val - b, by have := s.isLt; omega⟩
  left_inv r := by
    let inv : Fin (b + a) → Fin (a + b) := fun s =>
      if h : s.val < b then ⟨a + s.val, by omega⟩ else ⟨s.val - b, by have := s.isLt; omega⟩
    change inv (if h : r.val < a then ⟨b + r.val, by omega⟩ else ⟨r.val - a, by have := r.isLt; omega⟩) = r
    apply Fin.ext
    by_cases h : r.val < a
    · rw [dite_pos_sh h]; dsimp only [inv]; rw [dite_neg_sh (by omega)]; dsimp only; omega
    · rw [dite_neg_sh h]; dsimp only [inv]; rw [dite_pos_sh (by have := r.isLt; omega)]; dsimp only; omega
  right_inv s := by
    let fwd : Fin (a + b) → Fin (b + a) := fun r =>
      if h : r.val < a then ⟨b + r.val, by omega⟩ else ⟨r.val - a, by have := r.isLt; omega⟩
    change fwd (if h : s.val < b then ⟨a + s.val, by omega⟩ else ⟨s.val - b, by have := s.isLt; omega⟩) = s
    apply Fin.ext
    by_cases h : s.val < b
    · rw [dite_pos_sh h]; dsimp only [fwd]; rw [dite_neg_sh (by omega)]; dsimp only; omega
    · rw [dite_neg_sh h]; dsimp only [fwd]; rw [dite_pos_sh (by have := s.isLt; omega)]; dsimp only; omega

lemma swapAddWireEquiv_apply {a b : ℕ} (r : Fin (a + b)) :
    (swapAddWireEquiv a b r).val = if r.val < a then b + r.val else r.val - a := by
  dsimp only [swapAddWireEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

end WireBijectionRelabel

section CompiledPilotStep

open scoped Matrix.Norms.L2Operator

/-- Number of ancilla qubits in the single-shot counter-guarded survival-time pilot:
    `2 * a_C + 3 * counterBits (X - 1) + 2` — **ZERO `+ X` term, ZERO `+ M` term!** -/
def pilotAncWidth (X a_C : ℕ) : ℕ :=
  a_C + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1) + 2

/-- Total wire count of the single-shot counter-guarded survival-time pilot circuit. -/
def pilotTotal (X a_C d : ℕ) : ℕ :=
  a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1) + 2

lemma pilotTotal_eq (X a_C d : ℕ) : pilotTotal X a_C d = d + pilotAncWidth X a_C := by
  unfold pilotTotal pilotAncWidth; omega

def pilotShAncEmb (X a_C d : ℕ) : Fin a_C ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) 0 a_C (by unfold pilotTotal; omega)

def pilotDataEmb (X a_C d : ℕ) : Fin d ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) a_C d (by unfold pilotTotal; omega)

def pilotShDataEmb (X a_C d : ℕ) : Fin (a_C + d) ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) 0 (a_C + d) (by unfold pilotTotal; omega)

def pilotCntEmb (X a_C d : ℕ) : Fin (counterBits (X - 1)) ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) (a_C + d) (counterBits (X - 1)) (by unfold pilotTotal; omega)

def pilotAnyAncEmb (X a_C d : ℕ) : Fin a_C ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) (a_C + d + counterBits (X - 1)) a_C (by unfold pilotTotal; omega)

def pilotCarryEmb (X a_C d : ℕ) : Fin (counterBits (X - 1)) ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) (a_C + d + counterBits (X - 1) + a_C) (counterBits (X - 1))
    (by unfold pilotTotal; omega)

def pilotMcxAncEmb (X a_C d : ℕ) : Fin (counterBits (X - 1)) ↪ Fin (pilotTotal X a_C d) :=
  offsetEmb (pilotTotal X a_C d) (a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1))
    (counterBits (X - 1)) (by unfold pilotTotal; omega)

def pilotEn (X a_C d : ℕ) : Fin (pilotTotal X a_C d) :=
  ⟨a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1),
    by unfold pilotTotal; omega⟩

def pilotNz (X a_C d : ℕ) : Fin (pilotTotal X a_C d) :=
  ⟨a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1) + 1,
    by unfold pilotTotal; omega⟩

/-- Check `cnt == 0` into `pilotEn` via exact `mcxPatternWord`. -/
def pilotZeroCheckWord (X a_C d : ℕ) : List (CliffordTGate (pilotTotal X a_C d)) :=
  mcxPatternWord (counterBits (X - 1)) (pilotCntEmb X a_C d) (pilotMcxAncEmb X a_C d) (pilotEn X a_C d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (pilotMcxAncEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (0 : QubitVec (counterBits (X - 1)))

/-- Counter-guard word incrementing `pilotCnt` mod `2^{counterBits (X - 1)}` iff `pilotShAnc ≠ 0`. -/
def pilotCounterGuardWord (X a_C d : ℕ) : List (CliffordTGate (pilotTotal X a_C d)) :=
  counterGuardWord a_C (counterBits (X - 1))
    (pilotShAncEmb X a_C d) (pilotAnyAncEmb X a_C d)
    (pilotCntEmb X a_C d) (pilotCarryEmb X a_C d) (pilotNz X a_C d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (pilotAnyAncEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (pilotCntEmb X a_C d).injective
    (pilotCarryEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))

/-- Single counter-guarded survival-time step:
    `en := (cnt == 0); if en then U_C(shAnc, data); uncompute en; if shAnc ≠ 0 then cnt := cnt + 1`. -/
def pilotOneStepWord {X a_C d : ℕ} (fsk : FiniteSynthSpec) (p_ctrl : ℕ)
    (w_C : List (CliffordTGate (a_C + d))) : List (CliffordTGate (pilotTotal X a_C d)) :=
  let w_z := pilotZeroCheckWord X a_C d
  let w_ctrl := compiledCtrlCliffordTWord fsk p_ctrl (pilotEn X a_C d) (pilotShDataEmb X a_C d)
    (offsetEmb_ne_wire _ _ (Or.inr (by omega))) w_C
  pilotCounterGuardWord X a_C d ++ adjointCliffordTWord w_z ++ w_ctrl ++ w_z

/-- **Single-Shot Counter-Guarded Survival-Time Pilot Circuit (`compiledPilotStepWord`):**
    Runs `X - 1` steps of `pilotOneStepWord` using ONLY ONE shared `a_C`-qubit ancilla register
    and a `counterBits (X - 1)`-qubit failure counter (`ZERO + X, ZERO + M` qubits!). -/
def compiledPilotStepWord {X a_C d : ℕ} (fsk : FiniteSynthSpec) (p_ctrl : ℕ)
    (w_C : List (CliffordTGate (a_C + d))) : List (CliffordTGate (pilotTotal X a_C d)) :=
  (List.replicate (X - 1) (pilotOneStepWord (X := X) fsk p_ctrl w_C)).flatten

lemma compiledPilotStepWord_length_le {X a_C d : ℕ} (fsk : FiniteSynthSpec) (p_ctrl : ℕ)
    (hp_ctrl : 1 ≤ p_ctrl) (w_C : List (CliffordTGate (a_C + d))) :
    (compiledPilotStepWord (X := X) fsk p_ctrl w_C).length ≤
      (X - 1) * (w_C.length * max 15 (ctrlLocalGateCount fsk p_ctrl) +
        108 * a_C + 139 * counterBits (X - 1) + 36) := by
  have h1 : (pilotOneStepWord (X := X) fsk p_ctrl w_C).length ≤
      w_C.length * max 15 (ctrlLocalGateCount fsk p_ctrl) + 108 * a_C + 139 * counterBits (X - 1) + 36 := by
    have hz : (pilotZeroCheckWord X a_C d).length ≤ 54 * counterBits (X - 1) + 6 :=
      mcxPatternWord_length_le _ _ _ _ _ _ _ _
    have hcg : (pilotCounterGuardWord X a_C d).length ≤ 108 * a_C + 31 * counterBits (X - 1) + 24 :=
      counterGuardWord_length_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have hctrl := compiledCtrlCliffordTWord_length_le fsk p_ctrl hp_ctrl (pilotEn X a_C d)
      (pilotShDataEmb X a_C d) (offsetEmb_ne_wire _ _ (Or.inr (by omega))) w_C
    dsimp only [ctrlCTGateMaxLen] at hctrl
    simp only [pilotOneStepWord, List.length_append, adjointCliffordTWord_length]
    omega
  have hflat : (compiledPilotStepWord (X := X) fsk p_ctrl w_C).length =
      (X - 1) * (pilotOneStepWord (X := X) fsk p_ctrl w_C).length := by
    simp [compiledPilotStepWord]
  rw [hflat]
  exact Nat.mul_le_mul_left _ h1

/-- Classical decoder turning a computational-basis readout `y : QubitVec (pilotTotal X a_C d)`
    into the survival-time outcome `Fin X`: if `1 ≤ cnt ≤ X - 1`, returns `X - 1 - cnt`;
    otherwise (including `cnt = 0`), returns `X - 1`. -/
def pilotDecodeOutcome {X a_C d : ℕ} (hX : 1 ≤ X) (y : QubitVec (pilotTotal X a_C d)) : Fin X :=
  let c := qubitVecToNat (fun r => y (pilotCntEmb X a_C d r))
  if h : 1 ≤ c ∧ c ≤ X - 1 then ⟨X - 1 - c, by omega⟩ else ⟨X - 1, by omega⟩

/-- Clean initialization vector on `pilotTotal X a_C d` carrying `x_d` on `pilotDataEmb` and `0` elsewhere. -/
def pilotInitVec (X a_C d : ℕ) (x_d : QubitVec d) : QubitVec (pilotTotal X a_C d) :=
  fun u => if h : a_C ≤ u.val ∧ u.val < a_C + d then x_d ⟨u.val - a_C, by omega⟩ else 0

/-- Clean ancilla-embedding isometry `|x_d⟩ ↦ |pilotInitVec X a_C d x_d⟩`. -/
def pilotAncEmbed (X a_C d : ℕ) : Matrix (QubitVec (pilotTotal X a_C d)) (QubitVec d) ℂ :=
  Matrix.of fun y x => if y = pilotInitVec X a_C d x then 1 else 0

lemma pilotInitVec_injective (X a_C d : ℕ) : Function.Injective (pilotInitVec X a_C d) := by
  intro x₁ x₂ h
  funext r
  have h1 := congrFun h (pilotDataEmb X a_C d r)
  have hv : (pilotDataEmb X a_C d r).val = a_C + r.val := by rw [pilotDataEmb, offsetEmb_apply]
  have hr : a_C ≤ (pilotDataEmb X a_C d r).val ∧ (pilotDataEmb X a_C d r).val < a_C + d := by
    rw [hv]; have := r.isLt; omega
  dsimp only [pilotInitVec] at h1
  rw [dite_pos_sh hr, dite_pos_sh hr] at h1
  have hfin : (⟨(pilotDataEmb X a_C d r).val - a_C, by omega⟩ : Fin d) = r :=
    Fin.ext (by dsimp only; rw [hv]; omega)
  rwa [hfin] at h1

lemma pilotAncEmbed_isometry (X a_C d : ℕ) :
    (pilotAncEmbed X a_C d)ᴴ * pilotAncEmbed X a_C d = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pilotAncEmbed, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pilotInitVec X a_C d x₁)]
  · by_cases h : x₁ = x₂
    · subst h; simp
    · have hne : pilotInitVec X a_C d x₁ ≠ pilotInitVec X a_C d x₂ :=
        fun heq => h (pilotInitVec_injective X a_C d heq)
      simp [h, hne]
  · intro y _ hy; simp [hy]
  · simp

/-- Wire bijection putting `data` FIRST (`Fin (d + pilotAncWidth X a_C) ≃ Fin (pilotTotal X a_C d)`),
    matching `RealizedQuantumStep`'s `[data | ancilla]` wire layout! -/
def pilotDataFirstWireEquiv (X a_C d : ℕ) :
    Fin (d + pilotAncWidth X a_C) ≃ Fin (pilotTotal X a_C d) where
  toFun r :=
    if h : r.val < d then pilotDataEmb X a_C d ⟨r.val, h⟩
    else if h2 : r.val - d < a_C then pilotShAncEmb X a_C d ⟨r.val - d, h2⟩
    else ⟨a_C + d + (r.val - d - a_C), by have := r.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩
  invFun u :=
    if h1 : u.val < a_C then ⟨d + u.val, by unfold pilotAncWidth; omega⟩
    else if h2 : u.val < a_C + d then ⟨u.val - a_C, by omega⟩
    else ⟨d + a_C + (u.val - (a_C + d)), by have := u.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩
  left_inv r := by
    let inv : Fin (pilotTotal X a_C d) → Fin (d + pilotAncWidth X a_C) := fun u =>
      if h1 : u.val < a_C then ⟨d + u.val, by unfold pilotAncWidth; omega⟩
      else if h2 : u.val < a_C + d then ⟨u.val - a_C, by omega⟩
      else ⟨d + a_C + (u.val - (a_C + d)), by have := u.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩
    change inv (if h : r.val < d then pilotDataEmb X a_C d ⟨r.val, h⟩
      else if h2 : r.val - d < a_C then pilotShAncEmb X a_C d ⟨r.val - d, h2⟩
      else ⟨a_C + d + (r.val - d - a_C), by have := r.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩) = r
    apply Fin.ext
    by_cases h : r.val < d
    · rw [dite_pos_sh h]; dsimp only [inv]
      have hv : (pilotDataEmb X a_C d ⟨r.val, h⟩).val = a_C + r.val := by rw [pilotDataEmb, offsetEmb_apply]
      rw [dite_neg_sh (by omega), dite_pos_sh (by omega)]; dsimp only; omega
    · rw [dite_neg_sh h]
      by_cases h2 : r.val - d < a_C
      · rw [dite_pos_sh h2]; dsimp only [inv]
        have hv : (pilotShAncEmb X a_C d ⟨r.val - d, h2⟩).val = r.val - d := by rw [pilotShAncEmb, offsetEmb_apply]; simp
        rw [dite_pos_sh (by omega)]; dsimp only; omega
      · rw [dite_neg_sh h2]; dsimp only [inv]
        rw [dite_neg_sh (by omega), dite_neg_sh (by omega)]; dsimp only; omega
  right_inv u := by
    let fwd : Fin (d + pilotAncWidth X a_C) → Fin (pilotTotal X a_C d) := fun r =>
      if h : r.val < d then pilotDataEmb X a_C d ⟨r.val, h⟩
      else if h2 : r.val - d < a_C then pilotShAncEmb X a_C d ⟨r.val - d, h2⟩
      else ⟨a_C + d + (r.val - d - a_C), by have := r.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩
    change fwd (if h1 : u.val < a_C then ⟨d + u.val, by unfold pilotAncWidth; omega⟩
      else if h2 : u.val < a_C + d then ⟨u.val - a_C, by omega⟩
      else ⟨d + a_C + (u.val - (a_C + d)), by have := u.isLt; unfold pilotAncWidth pilotTotal at *; omega⟩) = u
    apply Fin.ext
    by_cases h1 : u.val < a_C
    · rw [dite_pos_sh h1]; dsimp only [fwd]
      rw [dite_neg_sh (by omega), dite_pos_sh (by omega), pilotShAncEmb, offsetEmb_apply]
      dsimp only; omega
    · rw [dite_neg_sh h1]
      by_cases h2 : u.val < a_C + d
      · rw [dite_pos_sh h2]; dsimp only [fwd]
        rw [dite_pos_sh (by omega), pilotDataEmb, offsetEmb_apply]; dsimp only; omega
      · rw [dite_neg_sh h2]; dsimp only [fwd]
        rw [dite_neg_sh (by omega), dite_neg_sh (by omega)]; dsimp only; omega

lemma pilotDataFirstWireEquiv_init (X a_C d : ℕ) (x_d : QubitVec d) :
    wireRelabelEquiv (pilotDataFirstWireEquiv X a_C d) (splitAddEquiv d (pilotAncWidth X a_C) (x_d, 0)) =
      pilotInitVec X a_C d x_d := by
  funext u
  change splitAddEquiv d (pilotAncWidth X a_C) (x_d, 0) ((pilotDataFirstWireEquiv X a_C d).symm u) =
    pilotInitVec X a_C d x_d u
  dsimp only [pilotDataFirstWireEquiv, Equiv.coe_fn_symm_mk, splitAddEquiv, Equiv.coe_fn_mk, pilotInitVec]
  by_cases h1 : u.val < a_C
  · rw [dite_pos_sh h1, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by omega)]; rfl
  · rw [dite_neg_sh h1]
    by_cases h2 : u.val < a_C + d
    · rw [dite_pos_sh h2, dite_pos_sh (by dsimp only; omega), dite_pos_sh (by omega)]
    · rw [dite_neg_sh h2, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by omega)]; rfl

private def pilotScratchClean {X a_C d : ℕ} (y : QubitVec (pilotTotal X a_C d)) : Prop :=
  (∀ r, y (pilotAnyAncEmb X a_C d r) = 0) ∧
  (∀ r, y (pilotCarryEmb X a_C d r) = 0) ∧
  (∀ r, y (pilotMcxAncEmb X a_C d r) = 0) ∧
  y (pilotEn X a_C d) = 0 ∧
  y (pilotNz X a_C d) = 0

private lemma pilot_wire_cases {X a_C d : ℕ} (u : Fin (pilotTotal X a_C d)) :
    (∃ r, u = pilotShAncEmb X a_C d r) ∨
    (∃ r, u = pilotDataEmb X a_C d r) ∨
    (∃ r, u = pilotCntEmb X a_C d r) ∨
    (∃ r, u = pilotAnyAncEmb X a_C d r) ∨
    (∃ r, u = pilotCarryEmb X a_C d r) ∨
    (∃ r, u = pilotMcxAncEmb X a_C d r) ∨
    u = pilotEn X a_C d ∨ u = pilotNz X a_C d := by
  have hu := u.isLt; unfold pilotTotal at hu
  by_cases h1 : u.val < a_C
  · left; exact ⟨⟨u.val, h1⟩, Fin.ext (by rw [pilotShAncEmb, offsetEmb_apply]; simp)⟩
  · right; by_cases h2 : u.val < a_C + d
    · left; exact ⟨⟨u.val - a_C, by omega⟩, Fin.ext (by rw [pilotDataEmb, offsetEmb_apply]; simp; omega)⟩
    · right; by_cases h3 : u.val < a_C + d + counterBits (X - 1)
      · left; exact ⟨⟨u.val - (a_C + d), by omega⟩, Fin.ext (by rw [pilotCntEmb, offsetEmb_apply]; simp; omega)⟩
      · right; by_cases h4 : u.val < a_C + d + counterBits (X - 1) + a_C
        · left; exact ⟨⟨u.val - (a_C + d + counterBits (X - 1)), by omega⟩,
            Fin.ext (by rw [pilotAnyAncEmb, offsetEmb_apply]; simp; omega)⟩
        · right; by_cases h5 : u.val < a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1)
          · left; exact ⟨⟨u.val - (a_C + d + counterBits (X - 1) + a_C), by omega⟩,
              Fin.ext (by rw [pilotCarryEmb, offsetEmb_apply]; simp; omega)⟩
          · right; by_cases h6 : u.val < a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1)
            · left; exact ⟨⟨u.val - (a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1)), by omega⟩,
                Fin.ext (by rw [pilotMcxAncEmb, offsetEmb_apply]; simp; omega)⟩
            · right; by_cases h7 : u.val = a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + counterBits (X - 1)
              · left; exact Fin.ext h7
              · right; exact Fin.ext (by dsimp only [pilotNz]; omega)

private lemma pilot_shData_split {X a_C d : ℕ} (y : QubitVec (pilotTotal X a_C d)) :
    (fun r : Fin (a_C + d) => y (pilotShDataEmb X a_C d r)) =
      splitAddEquiv a_C d (fun r => y (pilotShAncEmb X a_C d r), fun r => y (pilotDataEmb X a_C d r)) := by
  funext r
  dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
  by_cases h : r.val < a_C
  · rw [dite_pos_sh h]; rfl
  · rw [dite_neg_sh h]; congr 1; apply Fin.ext
    rw [pilotShDataEmb, pilotDataEmb, offsetEmb_apply, offsetEmb_apply]; dsimp only; omega

private lemma pilot_zeroCheck_eval (X a_C d : ℕ) :
    ∃ π : QubitVec (pilotTotal X a_C d) ≃ QubitVec (pilotTotal X a_C d),
      evalCliffordTWord (pilotZeroCheckWord X a_C d) = permMat π ∧
      ∀ x : QubitVec (pilotTotal X a_C d),
        (∀ r, x (pilotMcxAncEmb X a_C d r) = 0) →
        π x = Function.update x (pilotEn X a_C d)
          (if ∀ r, x (pilotCntEmb X a_C d r) = 0 then 1 - x (pilotEn X a_C d) else x (pilotEn X a_C d)) :=
  evalCliffordTWord_mcxPattern (counterBits (X - 1))
    (pilotCntEmb X a_C d) (pilotMcxAncEmb X a_C d) (pilotEn X a_C d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (pilotMcxAncEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (0 : QubitVec (counterBits (X - 1)))

private lemma pilot_counterGuard_eval (X a_C d : ℕ) :
    ∃ π : QubitVec (pilotTotal X a_C d) ≃ QubitVec (pilotTotal X a_C d),
      evalCliffordTWord (pilotCounterGuardWord X a_C d) = permMat π ∧
      ∀ x : QubitVec (pilotTotal X a_C d),
        (∀ r, x (pilotAnyAncEmb X a_C d r) = 0) →
        (∀ r, x (pilotCarryEmb X a_C d r) = 0) →
        x (pilotNz X a_C d) = 0 →
        (∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → π x u = x u) ∧
        qubitVecToNat (fun r => π x (pilotCntEmb X a_C d r)) =
          (qubitVecToNat (fun r => x (pilotCntEmb X a_C d r)) +
            if ∀ r, x (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) :=
  evalCliffordTWord_counterGuard a_C (counterBits (X - 1))
    (pilotShAncEmb X a_C d) (pilotAnyAncEmb X a_C d)
    (pilotCntEmb X a_C d) (pilotCarryEmb X a_C d) (pilotNz X a_C d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (pilotAnyAncEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (pilotCntEmb X a_C d).injective
    (pilotCarryEmb X a_C d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))

private def pilotMkClean {X a_C d : ℕ}
    (a : QubitVec a_C) (da : QubitVec d) (c : Fin (2 ^ counterBits (X - 1))) :
    QubitVec (pilotTotal X a_C d) :=
  fun u =>
    if h1 : u.val < a_C then a ⟨u.val, h1⟩
    else if h2 : u.val < a_C + d then da ⟨u.val - a_C, by omega⟩
    else if h3 : u.val < a_C + d + counterBits (X - 1) then
      natToQubitVec (counterBits (X - 1)) c.val ⟨u.val - (a_C + d), by omega⟩
    else 0

private lemma pilotMkClean_clean {X a_C d : ℕ}
    (a : QubitVec a_C) (da : QubitVec d) (c : Fin (2 ^ counterBits (X - 1))) :
    pilotScratchClean (pilotMkClean (X := X) a da c) :=
  ⟨fun r => by
      dsimp only [pilotMkClean]
      have hv : (pilotAnyAncEmb X a_C d r).val = a_C + d + counterBits (X - 1) + r.val := by
        rw [pilotAnyAncEmb, offsetEmb_apply]
      rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_neg_sh (by omega)],
   fun r => by
      dsimp only [pilotMkClean]
      have hv : (pilotCarryEmb X a_C d r).val = a_C + d + counterBits (X - 1) + a_C + r.val := by
        rw [pilotCarryEmb, offsetEmb_apply]
      rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_neg_sh (by omega)],
   fun r => by
      dsimp only [pilotMkClean]
      have hv : (pilotMcxAncEmb X a_C d r).val = a_C + d + counterBits (X - 1) + a_C + counterBits (X - 1) + r.val := by
        rw [pilotMcxAncEmb, offsetEmb_apply]
      rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_neg_sh (by omega)],
   by dsimp only [pilotMkClean, pilotEn]; rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_neg_sh (by omega)],
   by dsimp only [pilotMkClean, pilotNz]; rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_neg_sh (by omega)]⟩

private lemma pilotMkClean_sh {X a_C d : ℕ}
    (a : QubitVec a_C) (da : QubitVec d) (c : Fin (2 ^ counterBits (X - 1))) :
    (fun r => pilotMkClean (X := X) a da c (pilotShAncEmb X a_C d r)) = a := funext fun r => by
  dsimp only [pilotMkClean]
  have hv : (pilotShAncEmb X a_C d r).val = r.val := by rw [pilotShAncEmb, offsetEmb_apply]; simp
  rw [dite_pos_sh (hv ▸ r.isLt)]; exact congrArg a (Fin.ext hv)

private lemma pilotMkClean_da {X a_C d : ℕ}
    (a : QubitVec a_C) (da : QubitVec d) (c : Fin (2 ^ counterBits (X - 1))) :
    (fun r => pilotMkClean (X := X) a da c (pilotDataEmb X a_C d r)) = da := funext fun r => by
  dsimp only [pilotMkClean]
  have hv : (pilotDataEmb X a_C d r).val = a_C + r.val := by rw [pilotDataEmb, offsetEmb_apply]
  rw [dite_neg_sh (by omega), dite_pos_sh (by have := r.isLt; omega)]
  exact congrArg da (Fin.ext (by dsimp only; rw [hv]; omega))

private lemma pilotMkClean_cnt {X a_C d : ℕ}
    (a : QubitVec a_C) (da : QubitVec d) (c : Fin (2 ^ counterBits (X - 1))) :
    qubitVecToNat (fun r => pilotMkClean (X := X) a da c (pilotCntEmb X a_C d r)) = c.val := by
  have hv : (fun r => pilotMkClean (X := X) a da c (pilotCntEmb X a_C d r)) =
      natToQubitVec (counterBits (X - 1)) c.val := funext fun r => by
    dsimp only [pilotMkClean]
    have hr : (pilotCntEmb X a_C d r).val = a_C + d + r.val := by rw [pilotCntEmb, offsetEmb_apply]
    rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_pos_sh (by have := r.isLt; omega)]
    exact congrArg (natToQubitVec (counterBits (X - 1)) c.val) (Fin.ext (by dsimp only; rw [hr]; omega))
  rw [hv, qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt c.isLt]

private lemma pilotMkClean_eq_of_clean {X a_C d : ℕ}
    (y : QubitVec (pilotTotal X a_C d)) (hy : pilotScratchClean y) :
    y = pilotMkClean (X := X) (fun r => y (pilotShAncEmb X a_C d r)) (fun r => y (pilotDataEmb X a_C d r))
      ⟨qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ := by
  funext u
  rcases pilot_wire_cases u with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl
  · exact (congrFun (pilotMkClean_sh (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _) r).symm
  · exact (congrFun (pilotMkClean_da (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _) r).symm
  · have h1 := natToQubitVec_qubitVecToNat (fun s => y (pilotCntEmb X a_C d s))
    have h2 : pilotMkClean (X := X) (fun s => y (pilotShAncEmb X a_C d s)) (fun s => y (pilotDataEmb X a_C d s))
        ⟨qubitVecToNat (fun s => y (pilotCntEmb X a_C d s)), qubitVecToNat_lt _⟩ (pilotCntEmb X a_C d r) =
        natToQubitVec (counterBits (X - 1)) (qubitVecToNat (fun s => y (pilotCntEmb X a_C d s))) r := by
      dsimp only [pilotMkClean]
      have hr : (pilotCntEmb X a_C d r).val = a_C + d + r.val := by rw [pilotCntEmb, offsetEmb_apply]
      rw [dite_neg_sh (by omega), dite_neg_sh (by omega), dite_pos_sh (by have := r.isLt; omega)]
      exact congrArg (natToQubitVec (counterBits (X - 1)) _) (Fin.ext (by dsimp only; rw [hr]; omega))
    rw [h2, congrFun h1 r]
  · rw [hy.1 r, (pilotMkClean_clean (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _).1 r]
  · rw [hy.2.1 r, (pilotMkClean_clean (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _).2.1 r]
  · rw [hy.2.2.1 r, (pilotMkClean_clean (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _).2.2.1 r]
  · rw [hy.2.2.2.1, (pilotMkClean_clean (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _).2.2.2.1]
  · rw [hy.2.2.2.2, (pilotMkClean_clean (X := X) (fun s => y (pilotShAncEmb X a_C d s))
      (fun s => y (pilotDataEmb X a_C d s)) _).2.2.2.2]

open Classical in
private lemma pilot_oneStep_apply {X a_C d : ℕ}
    (U_C_raw : Matrix (QubitVec (a_C + d)) (QubitVec (a_C + d)) ℂ)
    (π_z π_cg : QubitVec (pilotTotal X a_C d) ≃ QubitVec (pilotTotal X a_C d))
    (hπz_cl : ∀ x : QubitVec (pilotTotal X a_C d),
      (∀ r, x (pilotMcxAncEmb X a_C d r) = 0) →
      π_z x = Function.update x (pilotEn X a_C d)
        (if ∀ r, x (pilotCntEmb X a_C d r) = 0 then 1 - x (pilotEn X a_C d) else x (pilotEn X a_C d)))
    (hπcg_cl : ∀ x : QubitVec (pilotTotal X a_C d),
      (∀ r, x (pilotAnyAncEmb X a_C d r) = 0) →
      (∀ r, x (pilotCarryEmb X a_C d r) = 0) →
      x (pilotNz X a_C d) = 0 →
      (∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → π_cg x u = x u) ∧
      qubitVecToNat (fun r => π_cg x (pilotCntEmb X a_C d r)) =
        (qubitVecToNat (fun r => x (pilotCntEmb X a_C d r)) +
          if ∀ r, x (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1))
    (y z : QubitVec (pilotTotal X a_C d)) (hz : pilotScratchClean z) :
    let U_C_prod : Matrix (QubitVec a_C × QubitVec d) (QubitVec a_C × QubitVec d) ℂ :=
      reindexMat (splitAddEquiv a_C d) U_C_raw
    let U_ctrl_t := ctrlEmbeddedMat (pilotEn X a_C d) (pilotShDataEmb X a_C d) U_C_raw
    let U_step_t := permMat π_cg * ((permMat π_z)ᴴ * U_ctrl_t * permMat π_z)
    U_step_t y z =
      if pilotScratchClean y ∧
          qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) =
            (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
              if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) then
        if ∀ r, z (pilotCntEmb X a_C d r) = 0 then
          U_C_prod (fun r => y (pilotShAncEmb X a_C d r), fun r => y (pilotDataEmb X a_C d r))
                   (fun r => z (pilotShAncEmb X a_C d r), fun r => z (pilotDataEmb X a_C d r))
        else if (∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
                (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r)) then 1 else 0
      else 0 := by
  classical
  intro U_C_prod U_ctrl_t U_step_t
  have hcg_pres_clean : ∀ v : QubitVec (pilotTotal X a_C d),
      pilotScratchClean v → pilotScratchClean (π_cg v) := by
    intro v hv
    have hsp := (hπcg_cl v hv.1 hv.2.1 hv.2.2.2.2).1
    refine ⟨fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.1 r,
      fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.2.1 r,
      fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.2.2.1 r,
      by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hv.2.2.2.1,
      by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hv.2.2.2.2⟩
  have hcg_inv_clean : ∀ v : QubitVec (pilotTotal X a_C d),
      pilotScratchClean (π_cg v) → pilotScratchClean v := by
    intro v hv
    let S : Finset (QubitVec (pilotTotal X a_C d)) := Finset.univ.filter (fun u => pilotScratchClean u)
    have hsub : S.image π_cg ⊆ S := by
      intro u hu; rw [Finset.mem_image] at hu; obtain ⟨w0, hw0, rfl⟩ := hu
      rw [Finset.mem_filter] at hw0 ⊢; exact ⟨Finset.mem_univ _, hcg_pres_clean w0 hw0.2⟩
    have heq : S.image π_cg = S := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective S π_cg.injective).ge
    have hmem : π_cg v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [← heq, Finset.mem_image] at hmem
    obtain ⟨w0, hw0, hweq⟩ := hmem
    have hvw : w0 = v := π_cg.injective hweq
    subst hvw; exact (Finset.mem_filter.mp hw0).2
  let w := π_cg.symm y
  have hy_eq : y = π_cg w := (π_cg.apply_symm_apply y).symm
  have hstep_w : U_step_t y z = U_ctrl_t (π_z w) (π_z z) := by
    dsimp only [U_step_t]
    rw [Matrix.mul_apply, Finset.sum_eq_single w]
    · simp only [permMat, hy_eq, ↓reduceIte, one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (π_z w)]
      · simp only [Matrix.conjTranspose_apply, permMat, ↓reduceIte, star_one, one_mul]
        rw [Matrix.mul_apply, Finset.sum_eq_single (π_z z)]
        · simp [permMat]
        · intro u _ hu; simp [permMat, hu]
        · simp
      · intro u _ hu; simp [Matrix.conjTranspose_apply, permMat, hu]
      · simp
    · intro u _ hu; simp [permMat, hy_eq, show π_cg w ≠ π_cg u from fun h => hu (π_cg.injective h).symm]
    · simp
  rw [hstep_w]
  have hπz_z : π_z z = Function.update z (pilotEn X a_C d) (if ∀ r, z (pilotCntEmb X a_C d r) = 0 then 1 else 0) := by
    rw [hπz_cl z hz.2.2.1, hz.2.2.2.1]; rfl
  have hout_w : (∀ u : Fin (pilotTotal X a_C d), u ∉ Set.range (pilotShDataEmb X a_C d) → w u = z u) ↔
      (pilotScratchClean w ∧ ∀ r, w (pilotCntEmb X a_C d r) = z (pilotCntEmb X a_C d r)) := by
    constructor
    · intro h
      have hnot : ∀ u : Fin (pilotTotal X a_C d), a_C + d ≤ u.val → w u = z u := fun u hu =>
        h u (fun ⟨s, hs⟩ => by have hv := congrArg Fin.val hs; rw [pilotShDataEmb, offsetEmb_apply] at hv; have := s.isLt; omega)
      refine ⟨⟨fun r => by rw [hnot _ (by rw [pilotAnyAncEmb, offsetEmb_apply]; omega)]; exact hz.1 r,
        fun r => by rw [hnot _ (by rw [pilotCarryEmb, offsetEmb_apply]; omega)]; exact hz.2.1 r,
        fun r => by rw [hnot _ (by rw [pilotMcxAncEmb, offsetEmb_apply]; omega)]; exact hz.2.2.1 r,
        by rw [hnot _ (by dsimp only [pilotEn]; omega)]; exact hz.2.2.2.1,
        by rw [hnot _ (by dsimp only [pilotNz]; omega)]; exact hz.2.2.2.2⟩,
        fun r => hnot _ (by rw [pilotCntEmb, offsetEmb_apply]; omega)⟩
    · rintro ⟨hw, hcnt⟩ u hu
      rcases pilot_wire_cases u with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl
      · exact False.elim (hu ⟨⟨r.val, by have := r.isLt; omega⟩,
          Fin.ext (by rw [pilotShDataEmb, pilotShAncEmb, offsetEmb_apply, offsetEmb_apply])⟩)
      · exact False.elim (hu ⟨⟨a_C + r.val, by have := r.isLt; omega⟩,
          Fin.ext (by rw [pilotShDataEmb, pilotDataEmb, offsetEmb_apply, offsetEmb_apply]; dsimp only; omega)⟩)
      · exact hcnt r
      · rw [hw.1, hz.1]
      · rw [hw.2.1, hz.2.1]
      · rw [hw.2.2.1, hz.2.2.1]
      · rw [hw.2.2.2.1, hz.2.2.2.1]
      · rw [hw.2.2.2.2, hz.2.2.2.2]
  have hy_iff_w :
      (pilotScratchClean y ∧
        qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) =
          (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
            if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) ↔
      (pilotScratchClean w ∧ ∀ r, w (pilotCntEmb X a_C d r) = z (pilotCntEmb X a_C d r)) := by
    constructor
    · rintro ⟨hy_cl, hy_cnt⟩
      have hw_cl : pilotScratchClean w := hcg_inv_clean w (hy_eq ▸ hy_cl)
      have hsp := hπcg_cl w hw_cl.1 hw_cl.2.1 hw_cl.2.2.2.2
      have hnot_cnt : ∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → y u = w u := fun u hu => by rw [hy_eq]; exact hsp.1 u hu
      have hw_sh : ∀ r, w (pilotShAncEmb X a_C d r) = y (pilotShAncEmb X a_C d r) := fun r =>
        (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
      have hw_cnt_nat : qubitVecToNat (fun r => w (pilotCntEmb X a_C d r)) =
          qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) := by
        have h1 := hsp.2; rw [← hy_eq] at h1; simp_rw [hw_sh] at h1; rw [hy_cnt] at h1
        set A := qubitVecToNat (fun r => z (pilotCntEmb X a_C d r))
        set B := qubitVecToNat (fun r => w (pilotCntEmb X a_C d r))
        set c := if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1
        have hA : A < 2 ^ counterBits (X - 1) := qubitVecToNat_lt _
        have hB : B < 2 ^ counterBits (X - 1) := qubitVecToNat_lt _
        have h2p : 1 ≤ 2 ^ counterBits (X - 1) := Nat.one_le_pow _ 2 (by norm_num)
        by_cases hc0 : c = 0
        · rw [hc0, add_zero, add_zero, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; exact h1.symm
        · have hc1 : c = 1 := by dsimp only [c] at hc0 ⊢; split_ifs at hc0 ⊢ <;> omega
          rw [hc1] at h1
          by_cases hA1 : A + 1 < 2 ^ counterBits (X - 1) <;> by_cases hB1 : B + 1 < 2 ^ counterBits (X - 1)
          · rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hB1] at h1; omega
          · have hBe : B + 1 = 2 ^ counterBits (X - 1) := by omega
            rw [Nat.mod_eq_of_lt hA1, hBe, Nat.mod_self] at h1; omega
          · have hAe : A + 1 = 2 ^ counterBits (X - 1) := by omega
            rw [hAe, Nat.mod_self, Nat.mod_eq_of_lt hB1] at h1; omega
          · omega
      refine ⟨hw_cl, fun r => ?_⟩
      have h1 := natToQubitVec_qubitVecToNat (fun s => w (pilotCntEmb X a_C d s))
      have h2 := natToQubitVec_qubitVecToNat (fun s => z (pilotCntEmb X a_C d s))
      rw [hw_cnt_nat] at h1; exact congrFun (h1.symm.trans h2) r
    · rintro ⟨hw_cl, hw_cnt⟩
      have hsp := hπcg_cl w hw_cl.1 hw_cl.2.1 hw_cl.2.2.2.2
      have hnot_cnt : ∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → y u = w u := fun u hu => by rw [hy_eq]; exact hsp.1 u hu
      have hy_sh : ∀ r, y (pilotShAncEmb X a_C d r) = w (pilotShAncEmb X a_C d r) := fun r =>
        hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
      refine ⟨hy_eq ▸ hcg_pres_clean w hw_cl, ?_⟩
      have h2 := hsp.2; rw [← hy_eq] at h2; simp_rw [← hy_sh, hw_cnt] at h2; exact h2
  by_cases hcond : pilotScratchClean y ∧
      qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) =
        (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
          if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)
  · rw [ite_pos_sh hcond]
    obtain ⟨hw_cl, hw_cnt⟩ := hy_iff_w.mp hcond
    have hsp := hπcg_cl w hw_cl.1 hw_cl.2.1 hw_cl.2.2.2.2
    have hnot_cnt : ∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → y u = w u := fun u hu => by rw [hy_eq]; exact hsp.1 u hu
    have hw_sh : ∀ r, w (pilotShAncEmb X a_C d r) = y (pilotShAncEmb X a_C d r) := fun r =>
      (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
    have hw_da : ∀ r, w (pilotDataEmb X a_C d r) = y (pilotDataEmb X a_C d r) := fun r =>
      (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
    have hπz_w : π_z w = Function.update w (pilotEn X a_C d) (if ∀ r, z (pilotCntEmb X a_C d r) = 0 then 1 else 0) := by
      rw [hπz_cl w hw_cl.2.2.1, hw_cl.2.2.2.1]; simp_rw [hw_cnt]; rfl
    have ho_w := hout_w.mpr ⟨hw_cl, hw_cnt⟩
    have ho_lt : ∀ u, u ∉ Set.range (pilotShDataEmb X a_C d) → π_z w u = π_z z u := fun u hu => by
      rw [hπz_w, hπz_z]
      by_cases huen : u = pilotEn X a_C d
      · subst huen; simp
      · rw [Function.update_of_ne huen, Function.update_of_ne huen, ho_w u hu]
    have hen_ne : ∀ r, pilotEn X a_C d ≠ pilotShDataEmb X a_C d r :=
      offsetEmb_ne_wire _ _ (Or.inr (by omega))
    dsimp only [U_ctrl_t, ctrlEmbeddedMat]
    rw [hπz_w, hπz_z, Function.update_self, Function.update_self]
    by_cases hcz : ∀ r, z (pilotCntEmb X a_C d r) = 0
    · rw [ite_pos_sh hcz, ite_pos_sh hcz, ite_pos_sh ⟨rfl, rfl⟩]
      dsimp only [liftSubsetMat]
      have ho_lt' : ∀ u ∉ Set.range (pilotShDataEmb X a_C d),
          Function.update w (pilotEn X a_C d) 1 u = Function.update z (pilotEn X a_C d) 1 u := by
        simpa [hπz_w, hπz_z, hcz] using ho_lt
      rw [ite_pos_sh ho_lt']
      have h1 : (fun r => Function.update w (pilotEn X a_C d) 1 (pilotShDataEmb X a_C d r)) =
          splitAddEquiv a_C d (fun r => y (pilotShAncEmb X a_C d r), fun r => y (pilotDataEmb X a_C d r)) := by
        rw [← pilot_shData_split y]; funext r
        rw [Function.update_of_ne (hen_ne r).symm]
        exact (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
      have h2 : (fun r => Function.update z (pilotEn X a_C d) 1 (pilotShDataEmb X a_C d r)) =
          splitAddEquiv a_C d (fun r => z (pilotShAncEmb X a_C d r), fun r => z (pilotDataEmb X a_C d r)) := by
        rw [← pilot_shData_split z]; funext r; exact Function.update_of_ne (hen_ne r).symm 1 z
      rw [h1, h2]; rfl
    · rw [ite_neg_sh hcz, ite_neg_sh hcz, ite_neg_sh (by simp)]
      have heq_iff : (Function.update w (pilotEn X a_C d) 0 = Function.update z (pilotEn X a_C d) 0) ↔
          ((∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
           (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r))) := by
        constructor
        · intro h
          refine ⟨fun r => ?_, fun r => ?_⟩
          · have h1 := congrFun h (pilotShAncEmb X a_C d r)
            have hne' : pilotShAncEmb X a_C d r ≠ pilotEn X a_C d :=
              (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
            rw [Function.update_of_ne hne', Function.update_of_ne hne'] at h1
            rw [← hw_sh r, h1]
          · have h1 := congrFun h (pilotDataEmb X a_C d r)
            have hne' : pilotDataEmb X a_C d r ≠ pilotEn X a_C d :=
              (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
            rw [Function.update_of_ne hne', Function.update_of_ne hne'] at h1
            rw [← hw_da r, h1]
        · rintro ⟨hsh, hda⟩
          funext u
          by_cases hu : u ∈ Set.range (pilotShDataEmb X a_C d)
          · obtain ⟨r, rfl⟩ := hu
            rw [Function.update_of_ne (hen_ne r).symm, Function.update_of_ne (hen_ne r).symm]
            have h1 := congrFun (pilot_shData_split w) r
            have h2 := congrFun (pilot_shData_split z) r
            rw [h1, h2]
            exact congrFun (congrArg (splitAddEquiv a_C d)
              (Prod.ext (funext fun s => (hw_sh s).trans (hsh s)) (funext fun s => (hw_da s).trans (hda s)))) r
          · have h3 := ho_lt u hu; simpa [hπz_w, hπz_z, hcz] using h3
      by_cases hsd : (∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
          (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r))
      · rw [ite_pos_sh hsd, ite_pos_sh (heq_iff.mpr hsd)]
      · rw [ite_neg_sh hsd, ite_neg_sh (mt heq_iff.mp hsd)]
  · rw [ite_neg_sh hcond]
    have hnw : ¬ (pilotScratchClean w ∧ ∀ r, w (pilotCntEmb X a_C d r) = z (pilotCntEmb X a_C d r)) :=
      mt hy_iff_w.mpr hcond
    have hnot_w : ¬ ∀ u : Fin (pilotTotal X a_C d), u ∉ Set.range (pilotShDataEmb X a_C d) → w u = z u :=
      fun h => hnw (hout_w.mp h)
    have hπz_pres_mcx : ∀ v : QubitVec (pilotTotal X a_C d),
        (∀ r, v (pilotMcxAncEmb X a_C d r) = 0) → ∀ r, π_z v (pilotMcxAncEmb X a_C d r) = 0 := fun v hv r => by
      have hne' : pilotMcxAncEmb X a_C d r ≠ pilotEn X a_C d :=
        (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
      rw [hπz_cl v hv, Function.update_of_ne hne', hv r]
    have hπz_inv_mcx : ∀ v : QubitVec (pilotTotal X a_C d),
        (∀ r, π_z v (pilotMcxAncEmb X a_C d r) = 0) → ∀ r, v (pilotMcxAncEmb X a_C d r) = 0 := by
      intro v hv
      let S : Finset (QubitVec (pilotTotal X a_C d)) := Finset.univ.filter fun u => ∀ r, u (pilotMcxAncEmb X a_C d r) = 0
      have hsub : S.image π_z ⊆ S := by
        intro u hu; rw [Finset.mem_image] at hu; obtain ⟨u0, hu0, rfl⟩ := hu
        rw [Finset.mem_filter] at hu0 ⊢; exact ⟨Finset.mem_univ _, hπz_pres_mcx u0 hu0.2⟩
      have heq : S.image π_z = S := Finset.eq_of_subset_of_card_le hsub
        (Finset.card_image_of_injective S π_z.injective).ge
      have hmem : π_z v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [← heq, Finset.mem_image] at hmem
      obtain ⟨u0, hu0, hu0eq⟩ := hmem
      have hvu : u0 = v := π_z.injective hu0eq
      subst hvu; exact (Finset.mem_filter.mp hu0).2
    dsimp only [U_ctrl_t, ctrlEmbeddedMat]
    by_cases hen1 : π_z w (pilotEn X a_C d) = 1 ∧ π_z z (pilotEn X a_C d) = 1
    · rw [ite_pos_sh hen1, liftSubsetMat]
      have hnot_z : ¬ ∀ u : Fin (pilotTotal X a_C d), u ∉ Set.range (pilotShDataEmb X a_C d) → π_z w u = π_z z u := by
        intro ho_z
        have hmcx_πw : ∀ r, π_z w (pilotMcxAncEmb X a_C d r) = 0 := fun r => by
          have hne' : pilotMcxAncEmb X a_C d r ≠ pilotEn X a_C d :=
            (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
          rw [ho_z _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs),
            hπz_z, Function.update_of_ne hne', hz.2.2.1 r]
        have hmcx_w := hπz_inv_mcx w hmcx_πw
        have hπz_w := hπz_cl w hmcx_w
        have hw_ne_en : ∀ u, u ≠ pilotEn X a_C d → u ∉ Set.range (pilotShDataEmb X a_C d) → w u = z u :=
          fun u huen hu => by
            have h1 := ho_z u hu
            rw [hπz_w, hπz_z, Function.update_of_ne huen, Function.update_of_ne huen] at h1
            exact h1
        have hw_cnt : ∀ r, w (pilotCntEmb X a_C d r) = z (pilotCntEmb X a_C d r) := fun r =>
          hw_ne_en _ (offsetEmb_ne_wire _ _ (Or.inr (by omega)) r).symm
            (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)
        have hcz_true : ∀ r, z (pilotCntEmb X a_C d r) = 0 := by
          have h1 := hen1.2
          rw [hπz_z, Function.update_self] at h1
          by_contra hnf; rw [ite_neg_sh hnf] at h1; exact absurd h1 (by decide)
        have hw_en0 : w (pilotEn X a_C d) = 0 := by
          have h1 := hen1.1
          rw [hπz_w, Function.update_self] at h1
          simp_rw [hw_cnt] at h1
          rw [ite_pos_sh hcz_true] at h1
          rcases qbit_cases_sh (w (pilotEn X a_C d)) with h0 | h1'
          · exact h0
          · rw [h1'] at h1; exact absurd h1 (by decide)
        apply hnot_w; intro u hu
        by_cases huen : u = pilotEn X a_C d
        · subst huen; rw [hw_en0, hz.2.2.2.1]
        · exact hw_ne_en u huen hu
      rw [ite_neg_sh hnot_z]
    · rw [ite_neg_sh hen1]
      have hne : π_z w ≠ π_z z := fun h => hnot_w (fun u _ => congrFun (π_z.injective h) u)
      rw [ite_neg_sh hne]

open Classical in
private lemma pilot_pow_col {X a_C d : ℕ} (hX : 1 ≤ X)
    (U_C_raw : Matrix (QubitVec (a_C + d)) (QubitVec (a_C + d)) ℂ)
    (π_z π_cg : QubitVec (pilotTotal X a_C d) ≃ QubitVec (pilotTotal X a_C d))
    (hπz_cl : ∀ x : QubitVec (pilotTotal X a_C d),
      (∀ r, x (pilotMcxAncEmb X a_C d r) = 0) →
      π_z x = Function.update x (pilotEn X a_C d)
        (if ∀ r, x (pilotCntEmb X a_C d r) = 0 then 1 - x (pilotEn X a_C d) else x (pilotEn X a_C d)))
    (hπcg_cl : ∀ x : QubitVec (pilotTotal X a_C d),
      (∀ r, x (pilotAnyAncEmb X a_C d r) = 0) →
      (∀ r, x (pilotCarryEmb X a_C d r) = 0) →
      x (pilotNz X a_C d) = 0 →
      (∀ u, u ∉ Set.range (pilotCntEmb X a_C d) → π_cg x u = x u) ∧
      qubitVecToNat (fun r => π_cg x (pilotCntEmb X a_C d r)) =
        (qubitVecToNat (fun r => x (pilotCntEmb X a_C d r)) +
          if ∀ r, x (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) :
    let U_C_prod : Matrix (QubitVec a_C × QubitVec d) (QubitVec a_C × QubitVec d) ℂ :=
      reindexMat (splitAddEquiv a_C d) U_C_raw
    let U_ctrl_t := ctrlEmbeddedMat (pilotEn X a_C d) (pilotShDataEmb X a_C d) U_C_raw
    let U_step_t := permMat π_cg * ((permMat π_z)ᴴ * U_ctrl_t * permMat π_z)
    ∀ (t : ℕ), t ≤ X - 1 → ∀ (x_d : QubitVec d) (y : QubitVec (pilotTotal X a_C d)),
      (U_step_t ^ t) y (pilotInitVec X a_C d x_d) =
        let c := qubitVecToNat (fun r => y (pilotCntEmb X a_C d r))
        let a := fun r => y (pilotShAncEmb X a_C d r)
        let da := fun r => y (pilotDataEmb X a_C d r)
        if pilotScratchClean y then
          if c = 0 ∧ a = 0 then ((zeroBlock U_C_prod) ^ t) da x_d
          else if 1 ≤ c ∧ c ≤ t ∧ a ≠ 0 then
            (blockEncKraus U_C_prod a * (zeroBlock U_C_prod) ^ (t - c)) da x_d
          else 0
        else 0 := by
  classical
  intro U_C_prod U_ctrl_t U_step_t
  have hX_lt_pow : X ≤ 2 ^ counterBits (X - 1) := by
    unfold counterBits
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (X - 1 + 1)
    have h2 : Nat.clog 2 (X - 1 + 1) ≤ max 1 (Nat.clog 2 (X - 1 + 1)) := le_max_right _ _
    have h3 : 2 ^ Nat.clog 2 (X - 1 + 1) ≤ 2 ^ max 1 (Nat.clog 2 (X - 1 + 1)) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hstep_apply : ∀ y z, pilotScratchClean z →
      U_step_t y z =
        if pilotScratchClean y ∧
            qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) =
              (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) then
          if ∀ r, z (pilotCntEmb X a_C d r) = 0 then
            U_C_prod (fun r => y (pilotShAncEmb X a_C d r), fun r => y (pilotDataEmb X a_C d r))
                     (fun r => z (pilotShAncEmb X a_C d r), fun r => z (pilotDataEmb X a_C d r))
          else if (∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
                  (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r)) then 1 else 0
        else 0 := fun y z hz => pilot_oneStep_apply U_C_raw π_z π_cg hπz_cl hπcg_cl y z hz
  have hinit_clean : ∀ x_d : QubitVec d, pilotScratchClean (pilotInitVec X a_C d x_d) := fun x_d =>
    ⟨fun r => by dsimp only [pilotInitVec]; rw [dite_neg_sh (by rw [pilotAnyAncEmb, offsetEmb_apply]; omega)],
     fun r => by dsimp only [pilotInitVec]; rw [dite_neg_sh (by rw [pilotCarryEmb, offsetEmb_apply]; omega)],
     fun r => by dsimp only [pilotInitVec]; rw [dite_neg_sh (by rw [pilotMcxAncEmb, offsetEmb_apply]; omega)],
     by dsimp only [pilotInitVec, pilotEn]; rw [dite_neg_sh (by omega)],
     by dsimp only [pilotInitVec, pilotNz]; rw [dite_neg_sh (by omega)]⟩
  have hinit_sh : ∀ x_d r, pilotInitVec X a_C d x_d (pilotShAncEmb X a_C d r) = 0 := fun x_d r => by
    dsimp only [pilotInitVec]; rw [dite_neg_sh (by rw [pilotShAncEmb, offsetEmb_apply]; have := r.isLt; omega)]
  have hinit_cnt : ∀ x_d r, pilotInitVec X a_C d x_d (pilotCntEmb X a_C d r) = 0 := fun x_d r => by
    dsimp only [pilotInitVec]; rw [dite_neg_sh (by rw [pilotCntEmb, offsetEmb_apply]; omega)]
  have hinit_data : ∀ x_d, (fun r => pilotInitVec X a_C d x_d (pilotDataEmb X a_C d r)) = x_d := fun x_d => funext fun r => by
    dsimp only [pilotInitVec]
    have hv : (pilotDataEmb X a_C d r).val = a_C + r.val := by rw [pilotDataEmb, offsetEmb_apply]
    have hr : a_C ≤ (pilotDataEmb X a_C d r).val ∧ (pilotDataEmb X a_C d r).val < a_C + d := by
      rw [hv]; have := r.isLt; omega
    rw [dite_pos_sh hr]; exact congrArg x_d (Fin.ext (by dsimp only; rw [hv]; omega))
  have hzero_vec_iff : ∀ v : QubitVec (counterBits (X - 1)), (∀ r, v r = 0) ↔ qubitVecToNat v = 0 := fun v => by
    constructor
    · intro h
      have h0 : v = natToQubitVec (counterBits (X - 1)) 0 := funext fun r => by rw [h r, natToQubitVec_zero]
      rw [h0, qubitVecToNat_natToQubitVec, Nat.zero_mod]
    · intro h r
      have h1 := natToQubitVec_qubitVecToNat v
      rw [h] at h1; rw [← h1, natToQubitVec_zero]
  intro t
  induction t with
  | zero =>
      intro _ x_d y
      simp only [pow_zero, Matrix.one_apply]
      by_cases hyx : y = pilotInitVec X a_C d x_d
      · subst hyx
        have hcl := hinit_clean x_d
        have hc0 : qubitVecToNat (fun r => pilotInitVec X a_C d x_d (pilotCntEmb X a_C d r)) = 0 :=
          (hzero_vec_iff _).mp (hinit_cnt x_d)
        have ha0 : (fun r => pilotInitVec X a_C d x_d (pilotShAncEmb X a_C d r)) = 0 :=
          funext (hinit_sh x_d)
        rw [ite_pos_sh rfl, ite_pos_sh hcl, ite_pos_sh ⟨hc0, ha0⟩, hinit_data]
        simp
      · rw [ite_neg_sh hyx]
        by_cases hcl : pilotScratchClean y
        · rw [ite_pos_sh hcl]
          by_cases h00 : qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) = 0 ∧
              (fun r => y (pilotShAncEmb X a_C d r)) = 0
          · rw [ite_pos_sh h00]
            have hda_ne : (fun r => y (pilotDataEmb X a_C d r)) ≠ x_d := by
              intro hda_eq
              apply hyx
              rw [pilotMkClean_eq_of_clean y hcl, pilotMkClean_eq_of_clean (pilotInitVec X a_C d x_d) (hinit_clean x_d)]
              have ha_eq : (fun r => y (pilotShAncEmb X a_C d r)) = fun r => pilotInitVec X a_C d x_d (pilotShAncEmb X a_C d r) := by
                rw [h00.2]; exact (funext (hinit_sh x_d)).symm
              have hda_eq' : (fun r => y (pilotDataEmb X a_C d r)) = fun r => pilotInitVec X a_C d x_d (pilotDataEmb X a_C d r) := by
                rw [hda_eq, hinit_data]
              have hc_eq : (⟨qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ : Fin (2 ^ counterBits (X - 1))) =
                  ⟨qubitVecToNat (fun r => pilotInitVec X a_C d x_d (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ :=
                Fin.ext (by dsimp only; rw [h00.1, (hzero_vec_iff _).mp (hinit_cnt x_d)])
              rw [ha_eq, hda_eq', hc_eq]
            simp [hda_ne]
          · rw [ite_neg_sh h00, ite_neg_sh (by omega)]
        · rw [ite_neg_sh hcl]
  | succ t ih =>
      intro ht x_d y
      rw [pow_succ', Matrix.mul_apply]
      have iht := ih (by omega) x_d
      have hsum_clean :
          ∑ z : QubitVec (pilotTotal X a_C d), U_step_t y z * (U_step_t ^ t) z (pilotInitVec X a_C d x_d) =
          ∑ z ∈ Finset.univ.filter (fun z => pilotScratchClean z),
            U_step_t y z * (U_step_t ^ t) z (pilotInitVec X a_C d x_d) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hnz => ?_
        have hnc : ¬ pilotScratchClean z := fun h => hnz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [iht z, ite_neg_sh hnc, mul_zero]
      rw [hsum_clean]
      by_cases hycl : pilotScratchClean y
      · rw [ite_pos_sh hycl]
        set cy := qubitVecToNat (fun r => y (pilotCntEmb X a_C d r))
        set ay := fun r => y (pilotShAncEmb X a_C d r)
        set day := fun r => y (pilotDataEmb X a_C d r)
        have hcy_lt : cy < 2 ^ counterBits (X - 1) := qubitVecToNat_lt _
        by_cases hay0 : ay = 0
        · by_cases hcy0 : cy = 0
          · rw [ite_pos_sh ⟨hcy0, hay0⟩]
            have honly : ∀ z ∈ Finset.univ.filter (fun z => pilotScratchClean z),
                U_step_t y z * (U_step_t ^ t) z (pilotInitVec X a_C d x_d) =
                if qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                   (fun r => z (pilotShAncEmb X a_C d r)) = 0 then
                  zeroBlock U_C_prod day (fun r => z (pilotDataEmb X a_C d r)) *
                    ((zeroBlock U_C_prod) ^ t) (fun r => z (pilotDataEmb X a_C d r)) x_d
                else 0 := by
              intro z hz
              have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
              rw [iht z, ite_pos_sh hzcl]
              by_cases hzz : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                  (fun r => z (pilotShAncEmb X a_C d r)) = 0
              · rw [ite_pos_sh hzz, ite_pos_sh hzz, hstep_apply y z hzcl]
                have hay_all : ∀ r, y (pilotShAncEmb X a_C d r) = 0 := fun r => congrFun hay0 r
                have hcond_step : pilotScratchClean y ∧
                    cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                      if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) := by
                  refine ⟨hycl, ?_⟩
                  rw [hcy0, hzz.1, ite_pos_sh hay_all, add_zero, Nat.zero_mod]
                rw [ite_pos_sh hcond_step, ite_pos_sh ((hzero_vec_iff _).mpr hzz.1)]
                have hzb : U_C_prod (ay, day) (fun r => z (pilotShAncEmb X a_C d r), fun r => z (pilotDataEmb X a_C d r)) =
                    zeroBlock U_C_prod day (fun r => z (pilotDataEmb X a_C d r)) := by
                  rw [hay0, hzz.2]; rfl
                exact congrArg (· * _) hzb
              · rw [ite_neg_sh hzz, ite_neg_sh hzz]
                by_cases hmid : 1 ≤ qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ∧
                    qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ≤ t ∧
                    (fun r => z (pilotShAncEmb X a_C d r)) ≠ 0
                · rw [ite_pos_sh hmid, hstep_apply y z hzcl]
                  have hay_all : ∀ r, y (pilotShAncEmb X a_C d r) = 0 := fun r => congrFun hay0 r
                  have hcz_lt : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) < 2 ^ counterBits (X - 1) := qubitVecToNat_lt _
                  have hnc : ¬ (pilotScratchClean y ∧
                      cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                        if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                    intro hc; have h2 := hc.2
                    rw [hcy0, ite_pos_sh hay_all, add_zero, Nat.mod_eq_of_lt hcz_lt] at h2; omega
                  rw [ite_neg_sh hnc, zero_mul]
                · rw [ite_neg_sh hmid, mul_zero]
            rw [Finset.sum_congr rfl honly, ← Finset.sum_filter, pow_succ', Matrix.mul_apply]
            refine Finset.sum_bij (fun z _ => fun r => z (pilotDataEmb X a_C d r))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro z₁ hz₁ z₂ hz₂ hda
              have h1 := Finset.mem_filter.mp hz₁; have h2 := Finset.mem_filter.mp hz₂
              have hcl1 := (Finset.mem_filter.mp h1.1).2; have hcl2 := (Finset.mem_filter.mp h2.1).2
              rw [pilotMkClean_eq_of_clean z₁ hcl1, pilotMkClean_eq_of_clean z₂ hcl2, h1.2.2, h2.2.2, hda]
              congr 1; exact Fin.ext (by dsimp only; rw [h1.2.1, h2.2.1])
            · intro dz _
              refine ⟨pilotMkClean (X := X) 0 dz ⟨0, Nat.pow_pos Nat.zero_lt_two⟩, ?_, pilotMkClean_da 0 dz _⟩
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, pilotMkClean_clean 0 dz _⟩, pilotMkClean_cnt 0 dz _, pilotMkClean_sh 0 dz _⟩
            · intro _ _; rfl
          · rw [ite_neg_sh (fun h => hcy0 h.1), ite_neg_sh (fun h => h.2.2 hay0)]
            refine Finset.sum_eq_zero fun z hz => ?_
            have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
            rw [iht z, ite_pos_sh hzcl]
            by_cases hzz : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                (fun r => z (pilotShAncEmb X a_C d r)) = 0
            · rw [ite_pos_sh hzz, hstep_apply y z hzcl]
              have hay_all : ∀ r, y (pilotShAncEmb X a_C d r) = 0 := fun r => congrFun hay0 r
              have hnc : ¬ (pilotScratchClean y ∧
                  cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                    if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                intro hc; have h2 := hc.2
                rw [hzz.1, ite_pos_sh hay_all, add_zero, Nat.zero_mod] at h2; exact hcy0 h2
              rw [ite_neg_sh hnc, zero_mul]
            · rw [ite_neg_sh hzz]
              by_cases hmid : 1 ≤ qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ∧
                  qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ≤ t ∧
                  (fun r => z (pilotShAncEmb X a_C d r)) ≠ 0
              · rw [ite_pos_sh hmid, hstep_apply y z hzcl]
                by_cases hstepc : pilotScratchClean y ∧
                    cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                      if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)
                · rw [ite_pos_sh hstepc]
                  have hnz_c : ¬ ∀ r, z (pilotCntEmb X a_C d r) = 0 := fun h => by
                    have := (hzero_vec_iff _).mp h; omega
                  rw [ite_neg_sh hnz_c]
                  have hne_sh : ¬ ((∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
                      (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r))) := by
                    intro h; apply hmid.2.2; funext r; rw [← h.1 r]; exact congrFun hay0 r
                  rw [ite_neg_sh hne_sh, zero_mul]
                · rw [ite_neg_sh hstepc, zero_mul]
              · rw [ite_neg_sh hmid, mul_zero]
        · have hay_notall : ¬ ∀ r, y (pilotShAncEmb X a_C d r) = 0 := fun h => hay0 (funext h)
          rw [ite_neg_sh (fun h => hay0 h.2)]
          by_cases hcy1 : cy = 1
          · have hrange : 1 ≤ cy ∧ cy ≤ t + 1 ∧ ay ≠ 0 := ⟨by omega, by omega, hay0⟩
            rw [ite_pos_sh hrange, show t + 1 - cy = t by omega]
            have honly : ∀ z ∈ Finset.univ.filter (fun z => pilotScratchClean z),
                U_step_t y z * (U_step_t ^ t) z (pilotInitVec X a_C d x_d) =
                if qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                   (fun r => z (pilotShAncEmb X a_C d r)) = 0 then
                  blockEncKraus U_C_prod ay day (fun r => z (pilotDataEmb X a_C d r)) *
                    ((zeroBlock U_C_prod) ^ t) (fun r => z (pilotDataEmb X a_C d r)) x_d
                else 0 := by
              intro z hz
              have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
              rw [iht z, ite_pos_sh hzcl]
              by_cases hzz : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                  (fun r => z (pilotShAncEmb X a_C d r)) = 0
              · rw [ite_pos_sh hzz, ite_pos_sh hzz, hstep_apply y z hzcl]
                have hcond_step : pilotScratchClean y ∧
                    cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                      if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) := by
                  refine ⟨hycl, ?_⟩
                  rw [hcy1, hzz.1, ite_neg_sh hay_notall, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ counterBits (X - 1))]
                rw [ite_pos_sh hcond_step, ite_pos_sh ((hzero_vec_iff _).mpr hzz.1)]
                have hkr : U_C_prod (ay, day) (fun r => z (pilotShAncEmb X a_C d r), fun r => z (pilotDataEmb X a_C d r)) =
                    blockEncKraus U_C_prod ay day (fun r => z (pilotDataEmb X a_C d r)) := by
                  rw [hzz.2]; rfl
                exact congrArg (· * _) hkr
              · rw [ite_neg_sh hzz, ite_neg_sh hzz]
                by_cases hmid : 1 ≤ qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ∧
                    qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ≤ t ∧
                    (fun r => z (pilotShAncEmb X a_C d r)) ≠ 0
                · rw [ite_pos_sh hmid, hstep_apply y z hzcl]
                  have hnc : ¬ (pilotScratchClean y ∧
                      cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                        if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                    intro hc; have h2 := hc.2
                    rw [hcy1, ite_neg_sh hay_notall, Nat.mod_eq_of_lt (by omega)] at h2; omega
                  rw [ite_neg_sh hnc, zero_mul]
                · rw [ite_neg_sh hmid, mul_zero]
            rw [Finset.sum_congr rfl honly, ← Finset.sum_filter, Matrix.mul_apply]
            refine Finset.sum_bij (fun z _ => fun r => z (pilotDataEmb X a_C d r))
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro z₁ hz₁ z₂ hz₂ hda
              have h1 := Finset.mem_filter.mp hz₁; have h2 := Finset.mem_filter.mp hz₂
              have hcl1 := (Finset.mem_filter.mp h1.1).2; have hcl2 := (Finset.mem_filter.mp h2.1).2
              rw [pilotMkClean_eq_of_clean z₁ hcl1, pilotMkClean_eq_of_clean z₂ hcl2, h1.2.2, h2.2.2, hda]
              congr 1; exact Fin.ext (by dsimp only; rw [h1.2.1, h2.2.1])
            · intro dz _
              refine ⟨pilotMkClean (X := X) 0 dz ⟨0, Nat.pow_pos Nat.zero_lt_two⟩, ?_, pilotMkClean_da 0 dz _⟩
              rw [Finset.mem_filter, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, pilotMkClean_clean 0 dz _⟩, pilotMkClean_cnt 0 dz _, pilotMkClean_sh 0 dz _⟩
            · intro _ _; rfl
          · by_cases hcy_mid : 2 ≤ cy ∧ cy ≤ t + 1
            · have hrange : 1 ≤ cy ∧ cy ≤ t + 1 ∧ ay ≠ 0 := ⟨by omega, hcy_mid.2, hay0⟩
              rw [ite_pos_sh hrange]
              let z0 := pilotMkClean (X := X) ay day ⟨cy - 1, by omega⟩
              have hz0_mem : z0 ∈ Finset.univ.filter (fun z => pilotScratchClean z) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, pilotMkClean_clean _ _ _⟩
              rw [Finset.sum_eq_single z0]
              · have hz0_cl := pilotMkClean_clean (X := X) ay day ⟨cy - 1, by omega⟩
                rw [hstep_apply y z0 hz0_cl, iht z0, ite_pos_sh hz0_cl]
                have hcnt0 : qubitVecToNat (fun r => z0 (pilotCntEmb X a_C d r)) = cy - 1 := pilotMkClean_cnt _ _ _
                have hsh0 : (fun r => z0 (pilotShAncEmb X a_C d r)) = ay := pilotMkClean_sh _ _ _
                have hda0 : (fun r => z0 (pilotDataEmb X a_C d r)) = day := pilotMkClean_da _ _ _
                have hcond_step : pilotScratchClean y ∧
                    cy = (qubitVecToNat (fun r => z0 (pilotCntEmb X a_C d r)) +
                      if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1) := by
                  refine ⟨hycl, ?_⟩
                  rw [hcnt0, ite_neg_sh hay_notall, show cy - 1 + 1 = cy by omega, Nat.mod_eq_of_lt hcy_lt]
                rw [ite_pos_sh hcond_step]
                have hnz0 : ¬ ∀ r, z0 (pilotCntEmb X a_C d r) = 0 := fun h => by
                  have := (hzero_vec_iff _).mp h; rw [hcnt0] at this; omega
                rw [ite_neg_sh hnz0, ite_pos_sh ⟨fun r => (congrFun hsh0 r).symm, fun r => (congrFun hda0 r).symm⟩, one_mul]
                rw [ite_neg_sh (fun h => by rw [hcnt0] at h; omega),
                  ite_pos_sh (show 1 ≤ qubitVecToNat (fun r => z0 (pilotCntEmb X a_C d r)) ∧
                    qubitVecToNat (fun r => z0 (pilotCntEmb X a_C d r)) ≤ t ∧
                    (fun r => z0 (pilotShAncEmb X a_C d r)) ≠ 0 by rw [hcnt0, hsh0]; exact ⟨by omega, by omega, hay0⟩)]
                rw [hsh0, hda0, hcnt0, show t - (cy - 1) = t + 1 - cy by omega]
              · intro z hz hne
                have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
                rw [iht z, ite_pos_sh hzcl]
                by_cases hzz : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                    (fun r => z (pilotShAncEmb X a_C d r)) = 0
                · rw [ite_pos_sh hzz, hstep_apply y z hzcl]
                  have hnc : ¬ (pilotScratchClean y ∧
                      cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                        if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                    intro hc; have h2 := hc.2
                    rw [hzz.1, ite_neg_sh hay_notall, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ counterBits (X - 1))] at h2; omega
                  rw [ite_neg_sh hnc, zero_mul]
                · rw [ite_neg_sh hzz]
                  by_cases hmid : 1 ≤ qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ∧
                      qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ≤ t ∧
                      (fun r => z (pilotShAncEmb X a_C d r)) ≠ 0
                  · rw [ite_pos_sh hmid, hstep_apply y z hzcl]
                    by_cases hstepc : pilotScratchClean y ∧
                        cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                          if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)
                    · rw [ite_pos_sh hstepc]
                      have hnz_c : ¬ ∀ r, z (pilotCntEmb X a_C d r) = 0 := fun h => by
                        have := (hzero_vec_iff _).mp h; omega
                      rw [ite_neg_sh hnz_c]
                      have hne_sd : ¬ ((∀ r, y (pilotShAncEmb X a_C d r) = z (pilotShAncEmb X a_C d r)) ∧
                          (∀ r, y (pilotDataEmb X a_C d r) = z (pilotDataEmb X a_C d r))) := by
                        intro hsd
                        apply hne
                        rw [pilotMkClean_eq_of_clean z hzcl]
                        have hcz_eq : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = cy - 1 := by
                          have h2 := hstepc.2
                          rw [ite_neg_sh hay_notall, Nat.mod_eq_of_lt (by omega)] at h2; omega
                        have ha_eq : (fun r => z (pilotShAncEmb X a_C d r)) = ay := (funext hsd.1).symm
                        have hda_eq : (fun r => z (pilotDataEmb X a_C d r)) = day := (funext hsd.2).symm
                        have hc_eq : (⟨qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ :
                            Fin (2 ^ counterBits (X - 1))) = ⟨cy - 1, by omega⟩ := Fin.ext hcz_eq
                        rw [ha_eq, hda_eq, hc_eq]
                      rw [ite_neg_sh hne_sd, zero_mul]
                    · rw [ite_neg_sh hstepc, zero_mul]
                  · rw [ite_neg_sh hmid, mul_zero]
              · intro hnm; exact False.elim (hnm hz0_mem)
            · rw [ite_neg_sh (by omega)]
              refine Finset.sum_eq_zero fun z hz => ?_
              have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
              rw [iht z, ite_pos_sh hzcl]
              by_cases hzz : qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) = 0 ∧
                  (fun r => z (pilotShAncEmb X a_C d r)) = 0
              · rw [ite_pos_sh hzz, hstep_apply y z hzcl]
                have hnc : ¬ (pilotScratchClean y ∧
                    cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                      if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                  intro hc; have h2 := hc.2
                  rw [hzz.1, ite_neg_sh hay_notall, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ counterBits (X - 1))] at h2; omega
                rw [ite_neg_sh hnc, zero_mul]
              · rw [ite_neg_sh hzz]
                by_cases hmid : 1 ≤ qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ∧
                    qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) ≤ t ∧
                    (fun r => z (pilotShAncEmb X a_C d r)) ≠ 0
                · rw [ite_pos_sh hmid, hstep_apply y z hzcl]
                  have hnc : ¬ (pilotScratchClean y ∧
                      cy = (qubitVecToNat (fun r => z (pilotCntEmb X a_C d r)) +
                        if ∀ r, y (pilotShAncEmb X a_C d r) = 0 then 0 else 1) % 2 ^ counterBits (X - 1)) := by
                    intro hc; have h2 := hc.2
                    rw [ite_neg_sh hay_notall, Nat.mod_eq_of_lt (by omega)] at h2; omega
                  rw [ite_neg_sh hnc, zero_mul]
                · rw [ite_neg_sh hmid, mul_zero]
      · rw [ite_neg_sh hycl]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hzcl : pilotScratchClean z := (Finset.mem_filter.mp hz).2
        rw [hstep_apply y z hzcl, ite_neg_sh (fun h => hycl h.1), zero_mul]

/-- **Compiled Single-Shot Survival-Time Pilot Theorem (`evalCliffordTWord_compiledPilotStep`):**
    For ANY `1 ≤ X` and ANY Clifford+T block-encoding word `w_C : List (CliffordTGate (a_C + d))`
    with `U_C := reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)`:
    1. `compiledPilotStepWord` has length `≤ (X - 1) * (w_C.length * max 15 (ctrlLocalGateCount fsk p_ctrl) + 108 * a_C + 139 * counterBits (X - 1) + 36)` and width `d + 2 * a_C + 3 * counterBits (X - 1) + 2` (**ZERO `+ X`, ZERO `+ M`!**),
    2. Computational-basis measurement of `compiledPilotStepWord` on `|0⟩ ⊗ ω` followed by classical
       decoding `pilotDecodeOutcome hX` approximates `(seqZeroCheckPOVM U_C hUC hX).measure ω`
       within TV **`≤ (X - 1) * w_C.length * 2 ^ (-p_ctrl)`** UNIFORMLY for EVERY `ω : MState (QubitVec d)`! -/
theorem evalCliffordTWord_compiledPilotStep {X a_C d : ℕ} (hX : 1 ≤ X)
    (fsk : FiniteSynthSpec) (p_ctrl : ℕ) (hp_ctrl : 1 ≤ p_ctrl)
    (w_C : List (CliffordTGate (a_C + d))) :
    let U_C_prod : Matrix (QubitVec a_C × QubitVec d) (QubitVec a_C × QubitVec d) ℂ :=
      reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)
    have hUC : U_C_prod ∈ Matrix.unitaryGroup (QubitVec a_C × QubitVec d) ℂ :=
      reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary w_C)
    let w_pil := compiledPilotStepWord (X := X) fsk p_ctrl w_C
    let V_pil := evalCliffordTWord w_pil * pilotAncEmbed X a_C d
    have hV_iso : V_pilᴴ * V_pil = 1 := by
      have hu := (Matrix.mem_unitaryGroup_iff').mp (evalCliffordTWord_mem_unitary w_pil)
      rw [Matrix.star_eq_conjTranspose] at hu
      calc V_pilᴴ * V_pil = (pilotAncEmbed X a_C d)ᴴ * ((evalCliffordTWord w_pil)ᴴ * evalCliffordTWord w_pil) *
              pilotAncEmbed X a_C d := by dsimp only [V_pil]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu, Matrix.mul_one, pilotAncEmbed_isometry]
    w_pil.length ≤
      (X - 1) * (w_C.length * max 15 (ctrlLocalGateCount fsk p_ctrl) +
        108 * a_C + 139 * counterBits (X - 1) + 36) ∧
    ∀ ω : MState (QubitVec d),
      tvDist (probMap (pilotDecodeOutcome (a_C := a_C) (d := d) hX)
          ((isoPullbackPOVM V_pil hV_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω))
        ((seqZeroCheckPOVM U_C_prod hUC hX).measure ω) ≤
      ((X - 1 : ℕ) : ℝ) * (w_C.length : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) := by
  classical
  intro U_C_prod hUC w_pil V_pil hV_iso
  refine ⟨compiledPilotStepWord_length_le fsk p_ctrl hp_ctrl w_C, ?_⟩
  let U_C_raw := evalCliffordTWord w_C
  have hUC_raw : U_C_raw ∈ Matrix.unitaryGroup (QubitVec (a_C + d)) ℂ :=
    evalCliffordTWord_mem_unitary w_C
  obtain ⟨π_z, hπz_ev, hπz_cl⟩ := pilot_zeroCheck_eval X a_C d
  obtain ⟨π_cg, hπcg_ev, hπcg_cl⟩ := pilot_counterGuard_eval X a_C d
  let U_ctrl_t := ctrlEmbeddedMat (pilotEn X a_C d) (pilotShDataEmb X a_C d) U_C_raw
  have hUctrl_u : U_ctrl_t ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    ctrlEmbeddedMat_mem_unitary _ _ (offsetEmb_ne_wire _ _ (Or.inr (by omega))) hUC_raw
  let U_step_t : Matrix (QubitVec (pilotTotal X a_C d)) (QubitVec (pilotTotal X a_C d)) ℂ :=
    permMat π_cg * ((permMat π_z)ᴴ * U_ctrl_t * permMat π_z)
  have hπz_u : permMat π_z ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    hπz_ev ▸ evalCliffordTWord_mem_unitary _
  have hπzH_u : (permMat π_z)ᴴ ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have h1 := (Matrix.mem_unitaryGroup_iff').mp hπz_u
    rwa [Matrix.star_eq_conjTranspose] at h1
  have hπcg_u : permMat π_cg ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    hπcg_ev ▸ evalCliffordTWord_mem_unitary _
  have hinner_u : (permMat π_z)ᴴ * U_ctrl_t * permMat π_z ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    mul_mem (mul_mem hπzH_u hUctrl_u) hπz_u
  have hstep_u : U_step_t ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    mul_mem hπcg_u hinner_u
  have hstep_err : ∃ φ : ℝ,
      ‖Complex.exp (Complex.I * (φ : ℂ)) • evalCliffordTWord (pilotOneStepWord (X := X) fsk p_ctrl w_C) -
        U_step_t‖ ≤ (w_C.length : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) := by
    obtain ⟨_, φ_c, hφ_c⟩ := evalCliffordTWord_compiledCtrlCliffordTWord fsk p_ctrl hp_ctrl
      (pilotEn X a_C d) (pilotShDataEmb X a_C d)
      (offsetEmb_ne_wire _ _ (Or.inr (by omega))) w_C
    refine ⟨0 + φ_c, ?_⟩
    have hword : pilotOneStepWord (X := X) fsk p_ctrl w_C =
        pilotCounterGuardWord X a_C d ++
        (adjointCliffordTWord (pilotZeroCheckWord X a_C d) ++
          compiledCtrlCliffordTWord fsk p_ctrl (pilotEn X a_C d) (pilotShDataEmb X a_C d)
            (offsetEmb_ne_wire _ _ (Or.inr (by omega))) w_C ++
          pilotZeroCheckWord X a_C d) := by
      simp [pilotOneStepWord, List.append_assoc]
    rw [hword]
    have hmul := phase_word_mul_sub_le (pilotCounterGuardWord X a_C d)
      (adjointCliffordTWord (pilotZeroCheckWord X a_C d) ++
        compiledCtrlCliffordTWord fsk p_ctrl (pilotEn X a_C d) (pilotShDataEmb X a_C d)
          (offsetEmb_ne_wire _ _ (Or.inr (by omega))) w_C ++
        pilotZeroCheckWord X a_C d)
      0 φ_c (U₁ := permMat π_cg) hinner_u
    have hcg0 : ‖Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) • evalCliffordTWord (pilotCounterGuardWord X a_C d) -
        permMat π_cg‖ = 0 := by rw [hπcg_ev]; simp
    have hconj := (permMat_conj_phase_sub_le π_z (pilotZeroCheckWord X a_C d) _ φ_c hπz_ev U_ctrl_t).trans hφ_c
    change ‖Complex.exp (Complex.I * ((0 + φ_c : ℝ) : ℂ)) • _ - permMat π_cg * _‖ ≤ _
    linarith [hmul, hcg0, hconj]
  obtain ⟨φ_s, hφ_s⟩ := hstep_err
  have hrep_err : ∀ t : ℕ, ∃ Φ : ℝ,
      ‖Complex.exp (Complex.I * (Φ : ℂ)) •
          evalCliffordTWord (List.replicate t (pilotOneStepWord (X := X) fsk p_ctrl w_C)).flatten -
        U_step_t ^ t‖ ≤ (t : ℝ) * ((w_C.length : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ))) := by
    intro t; induction t with
    | zero => exact ⟨0, by simp [evalCliffordTWord]⟩
    | succ k ih =>
        obtain ⟨Φ_k, hΦ_k⟩ := ih
        refine ⟨φ_s + Φ_k, ?_⟩
        rw [List.replicate_succ, List.flatten_cons, pow_succ']
        have hm := phase_word_mul_sub_le (U₁ := U_step_t) (U₂ := U_step_t ^ k)
          (pilotOneStepWord (X := X) fsk p_ctrl w_C)
          (List.replicate k (pilotOneStepWord (X := X) fsk p_ctrl w_C)).flatten
          φ_s Φ_k (Submonoid.pow_mem _ hstep_u k)
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]; linarith
  obtain ⟨Φ_pil, hΦ_pil⟩ := hrep_err (X - 1)
  have hX_lt_pow : X ≤ 2 ^ counterBits (X - 1) := by
    unfold counterBits
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (X - 1 + 1)
    have h2 : Nat.clog 2 (X - 1 + 1) ≤ max 1 (Nat.clog 2 (X - 1 + 1)) := le_max_right _ _
    have h3 : 2 ^ Nat.clog 2 (X - 1 + 1) ≤ 2 ^ max 1 (Nat.clog 2 (X - 1 + 1)) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  have hpow_col := pilot_pow_col hX U_C_raw π_z π_cg hπz_cl hπcg_cl
  have hinit_data : ∀ x_d, (fun r => pilotInitVec X a_C d x_d (pilotDataEmb X a_C d r)) = x_d := fun x_d => funext fun r => by
    dsimp only [pilotInitVec]
    have hv : (pilotDataEmb X a_C d r).val = a_C + r.val := by rw [pilotDataEmb, offsetEmb_apply]
    have hr : a_C ≤ (pilotDataEmb X a_C d r).val ∧ (pilotDataEmb X a_C d r).val < a_C + d := by
      rw [hv]; have := r.isLt; omega
    rw [dite_pos_sh hr]; exact congrArg x_d (Fin.ext (by dsimp only; rw [hv]; omega))
  -- Exact Born-rule equality between target unitary `U_step_t ^ (X - 1)` + `pilotDecodeOutcome` and `seqZeroCheckPOVM`!
  let U_pil_t := U_step_t ^ (X - 1)
  have hUpilt_u : U_pil_t ∈ Matrix.unitaryGroup (QubitVec (pilotTotal X a_C d)) ℂ :=
    Submonoid.pow_mem _ hstep_u (X - 1)
  let V_pil_t := U_pil_t * pilotAncEmbed X a_C d
  have hVt_iso : V_pil_tᴴ * V_pil_t = 1 := by
    have hu := (Matrix.mem_unitaryGroup_iff').mp hUpilt_u
    rw [Matrix.star_eq_conjTranspose] at hu
    calc V_pil_tᴴ * V_pil_t = (pilotAncEmbed X a_C d)ᴴ * (U_pil_tᴴ * U_pil_t) * pilotAncEmbed X a_C d := by
            dsimp only [V_pil_t]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, Matrix.mul_one, pilotAncEmbed_isometry]
  have hVt_entry : ∀ y x_d, V_pil_t y x_d = U_pil_t y (pilotInitVec X a_C d x_d) := fun y x_d => by
    dsimp only [V_pil_t]
    rw [Matrix.mul_apply, Finset.sum_eq_single (pilotInitVec X a_C d x_d)]
    · simp [pilotAncEmbed]
    · intro z _ hz; simp [pilotAncEmbed, hz]
    · simp
  intro ω
  have hexact : probMap (pilotDecodeOutcome (a_C := a_C) (d := d) hX)
      ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω) =
      (seqZeroCheckPOVM U_C_prod hUC hX).measure ω := by
    ext j
    rw [probMap_apply]
    have hprob_y : ∀ y : QubitVec (pilotTotal X a_C d),
        ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) =
        (∑ x₁ : QubitVec d, ∑ x₂ : QubitVec d,
          star (U_pil_t y (pilotInitVec X a_C d x₁)) * U_pil_t y (pilotInitVec X a_C d x₂) * ω.m x₂ x₁).re := by
      intro y
      change ((V_pil_tᴴ * ((stdBasisPOVM (QubitVec (pilotTotal X a_C d))).mats y).mat * V_pil_t) * ω.m).trace.re = _
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      congr 1
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single y]
        · have hdiag : ((stdBasisPOVM (QubitVec (pilotTotal X a_C d))).mats y).mat y y = 1 := by
            simp only [stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply, ↓reduceIte, map_one, mul_one]
          rw [hdiag, mul_one, hVt_entry, hVt_entry]
        · intro w _ hw
          have h0 : ((stdBasisPOVM (QubitVec (pilotTotal X a_C d))).mats y).mat w y = 0 := by
            simp only [stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply, hw, ↓reduceIte, zero_mul]
          rw [h0, mul_zero]
        · simp
      · intro z _ hz
        have h0 : ∑ w : QubitVec (pilotTotal X a_C d),
            star (V_pil_t w x₁) * ((stdBasisPOVM (QubitVec (pilotTotal X a_C d))).mats y).mat w z = 0 :=
          Finset.sum_eq_zero fun w _ => by
            have hz0 : ((stdBasisPOVM (QubitVec (pilotTotal X a_C d))).mats y).mat w z = 0 := by
              simp only [stdBasisPOVM, MState.mat_M, MState.pure_apply, stdBasisKet_apply, hz, ↓reduceIte, map_zero, mul_zero]
            rw [hz0, mul_zero]
        rw [h0, zero_mul]
      · simp
    have hsum_kraus : ∀ (K : Matrix (QubitVec d) (QubitVec d) ℂ),
        ∑ da : QubitVec d, (∑ x₁ : QubitVec d, ∑ x₂ : QubitVec d,
          star (K da x₁) * K da x₂ * ω.m x₂ x₁).re =
        ((Kᴴ * K) * ω.m).trace.re := fun K => by
      rw [← Complex.re_sum]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul]
    by_cases hj : j.val + 1 < X
    · have hfilt : ∑ y ∈ Finset.univ.filter (fun y => pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j),
            ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) =
          ∑ a ∈ Finset.univ.filter (fun a : QubitVec a_C => a ≠ 0),
            ∑ da : QubitVec d,
              (∑ x₁ : QubitVec d, ∑ x₂ : QubitVec d,
                star ((blockEncKraus U_C_prod a * (zeroBlock U_C_prod) ^ j.val) da x₁) *
                  (blockEncKraus U_C_prod a * (zeroBlock U_C_prod) ^ j.val) da x₂ * ω.m x₂ x₁).re := by
        let c_j : Fin (2 ^ counterBits (X - 1)) := ⟨X - 1 - j.val, by omega⟩
        have hsub : ∑ y ∈ Finset.univ.filter (fun y => pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j),
              ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) =
            ∑ y ∈ Finset.univ.filter (fun y => pilotScratchClean y ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) = c_j.val ∧
                (fun r => y (pilotShAncEmb X a_C d r)) ≠ 0),
              ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) := by
          refine Finset.sum_bij_ne_zero (fun y _ _ => y) ?_ ?_ ?_ (fun _ _ _ => rfl)
          · intro y hy hne
            have hdec : pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j := (Finset.mem_filter.mp hy).2
            have hy_nz : ∃ x_d, U_pil_t y (pilotInitVec X a_C d x_d) ≠ 0 := by
              by_contra hall; push Not at hall
              apply hne; rw [hprob_y y]; simp [hall]
            obtain ⟨x_d, hxd⟩ := hy_nz
            dsimp only [U_pil_t] at hxd
            rw [hpow_col (X - 1) le_rfl x_d y] at hxd
            have hycl : pilotScratchClean y := by by_contra h; rw [ite_neg_sh h] at hxd; exact hxd rfl
            rw [ite_pos_sh hycl] at hxd
            have hcnt_range : 1 ≤ qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ≤ X - 1 := by
              dsimp only [pilotDecodeOutcome] at hdec
              by_contra hnr; rw [dite_neg_sh hnr] at hdec
              have := congrArg Fin.val hdec; dsimp only at this; omega
            have hc_eq : qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) = c_j.val := by
              dsimp only [pilotDecodeOutcome] at hdec
              rw [dite_pos_sh hcnt_range] at hdec
              have := congrArg Fin.val hdec; dsimp only [c_j] at this ⊢; omega
            have ha_ne : (fun r => y (pilotShAncEmb X a_C d r)) ≠ 0 := by
              intro ha0
              rw [ite_neg_sh (by omega), ite_neg_sh (fun h => h.2.2 ha0)] at hxd
              exact hxd rfl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hycl, hc_eq, ha_ne⟩
          · intro _ _ _ _ _ _ h; exact h
          · intro y hy hne
            have h1 := (Finset.mem_filter.mp hy).2
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hne, rfl⟩
            dsimp only [pilotDecodeOutcome]
            have hr : 1 ≤ qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ≤ X - 1 := by rw [h1.2.1]; dsimp only [c_j]; omega
            rw [dite_pos_sh hr]; apply Fin.ext; dsimp only; rw [h1.2.1]; dsimp only [c_j]; omega
        rw [hsub, ← Finset.sum_product']
        refine Finset.sum_bij (fun y _ => (fun r => y (pilotShAncEmb X a_C d r), fun r => y (pilotDataEmb X a_C d r)))
          (fun y hy => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.2.2⟩, Finset.mem_univ _⟩)
          ?_ ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
          rw [pilotMkClean_eq_of_clean y₁ h1.1, pilotMkClean_eq_of_clean y₂ h2.1]
          have ha_eq : (fun r => y₁ (pilotShAncEmb X a_C d r)) = fun r => y₂ (pilotShAncEmb X a_C d r) := (Prod.ext_iff.mp heq).1
          have hda_eq : (fun r => y₁ (pilotDataEmb X a_C d r)) = fun r => y₂ (pilotDataEmb X a_C d r) := (Prod.ext_iff.mp heq).2
          have hc_eq : (⟨qubitVecToNat (fun r => y₁ (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ :
              Fin (2 ^ counterBits (X - 1))) = ⟨qubitVecToNat (fun r => y₂ (pilotCntEmb X a_C d r)), qubitVecToNat_lt _⟩ :=
            Fin.ext (by dsimp only; rw [h1.2.1, h2.2.1])
          rw [ha_eq, hda_eq, hc_eq]
        · intro p hp
          have ha_ne : p.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          refine ⟨pilotMkClean (X := X) p.1 p.2 c_j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, pilotMkClean_clean _ _ _, pilotMkClean_cnt _ _ _,
              by rw [pilotMkClean_sh]; exact ha_ne⟩,
            Prod.ext (pilotMkClean_sh _ _ _) (pilotMkClean_da _ _ _)⟩
        · intro y hy
          have h1 := (Finset.mem_filter.mp hy).2
          rw [hprob_y y]
          congr 1
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          have hval : ∀ x_d, U_pil_t y (pilotInitVec X a_C d x_d) =
              (blockEncKraus U_C_prod (fun r => y (pilotShAncEmb X a_C d r)) * (zeroBlock U_C_prod) ^ j.val)
                (fun r => y (pilotDataEmb X a_C d r)) x_d := fun x_d => by
            dsimp only [U_pil_t]
            rw [hpow_col (X - 1) le_rfl x_d y, ite_pos_sh h1.1,
              ite_neg_sh (fun h => h1.2.2 h.2),
              ite_pos_sh (show 1 ≤ qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ≤ X - 1 ∧
                (fun r => y (pilotShAncEmb X a_C d r)) ≠ 0 by rw [h1.2.1]; dsimp only [c_j]; exact ⟨by omega, by omega, h1.2.2⟩)]
            rw [h1.2.1, show X - 1 - c_j.val = j.val by dsimp only [c_j]; omega]
          rw [hval x₁, hval x₂]
      rw [hfilt]
      simp_rw [hsum_kraus]
      change _ = (((seqZeroCheckPOVM U_C_prod hUC hX).mats j).mat * ω.m).trace.re
      simp only [seqZeroCheckPOVM, hj, ↓reduceIte]
      dsimp only [HermitianMat.mat]
      rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    · have hj_eq : j.val = X - 1 := by have := j.isLt; omega
      have hfilt : ∑ y ∈ Finset.univ.filter (fun y => pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j),
            ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) =
          ∑ da : QubitVec d,
            (∑ x₁ : QubitVec d, ∑ x₂ : QubitVec d,
              star (((zeroBlock U_C_prod) ^ j.val) da x₁) *
                ((zeroBlock U_C_prod) ^ j.val) da x₂ * ω.m x₂ x₁).re := by
        have hsub : ∑ y ∈ Finset.univ.filter (fun y => pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j),
              ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) =
            ∑ y ∈ Finset.univ.filter (fun y => pilotScratchClean y ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) = 0 ∧
                (fun r => y (pilotShAncEmb X a_C d r)) = 0),
              ((isoPullbackPOVM V_pil_t hVt_iso (stdBasisPOVM (QubitVec (pilotTotal X a_C d)))).measure ω y : ℝ) := by
          refine Finset.sum_bij_ne_zero (fun y _ _ => y) ?_ ?_ ?_ (fun _ _ _ => rfl)
          · intro y hy hne
            have hdec : pilotDecodeOutcome (a_C := a_C) (d := d) hX y = j := (Finset.mem_filter.mp hy).2
            have hy_nz : ∃ x_d, U_pil_t y (pilotInitVec X a_C d x_d) ≠ 0 := by
              by_contra hall; push Not at hall
              apply hne; rw [hprob_y y]; simp [hall]
            obtain ⟨x_d, hxd⟩ := hy_nz
            dsimp only [U_pil_t] at hxd
            rw [hpow_col (X - 1) le_rfl x_d y] at hxd
            have hycl : pilotScratchClean y := by by_contra h; rw [ite_neg_sh h] at hxd; exact hxd rfl
            rw [ite_pos_sh hycl] at hxd
            have hcnt_not : ¬ (1 ≤ qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ≤ X - 1) := by
              intro hr
              dsimp only [pilotDecodeOutcome] at hdec
              rw [dite_pos_sh hr] at hdec
              have := congrArg Fin.val hdec; dsimp only at this; omega
            have h00 : qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) = 0 ∧
                (fun r => y (pilotShAncEmb X a_C d r)) = 0 := by
              by_contra hnot
              rw [ite_neg_sh hnot, ite_neg_sh (fun h => hcnt_not ⟨h.1, h.2.1⟩)] at hxd
              exact hxd rfl
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hycl, h00.1, h00.2⟩
          · intro _ _ _ _ _ _ h; exact h
          · intro y hy hne
            have h1 := (Finset.mem_filter.mp hy).2
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hne, rfl⟩
            dsimp only [pilotDecodeOutcome]
            have hnr : ¬ (1 ≤ qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ∧
                qubitVecToNat (fun r => y (pilotCntEmb X a_C d r)) ≤ X - 1) := by rw [h1.2.1]; omega
            rw [dite_neg_sh hnr]; exact Fin.ext hj_eq.symm
        rw [hsub]
        refine Finset.sum_bij (fun y _ => fun r => y (pilotDataEmb X a_C d r))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro y₁ hy₁ y₂ hy₂ hda
          have h1 := (Finset.mem_filter.mp hy₁).2; have h2 := (Finset.mem_filter.mp hy₂).2
          rw [pilotMkClean_eq_of_clean y₁ h1.1, pilotMkClean_eq_of_clean y₂ h2.1, h1.2.2, h2.2.2, hda]
          congr 1; exact Fin.ext (by dsimp only; rw [h1.2.1, h2.2.1])
        · intro da _
          refine ⟨pilotMkClean (X := X) 0 da ⟨0, Nat.pow_pos Nat.zero_lt_two⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, pilotMkClean_clean _ _ _, pilotMkClean_cnt _ _ _, pilotMkClean_sh _ _ _⟩,
            pilotMkClean_da _ _ _⟩
        · intro y hy
          have h1 := (Finset.mem_filter.mp hy).2
          rw [hprob_y y]
          congr 1
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          have hval : ∀ x_d, U_pil_t y (pilotInitVec X a_C d x_d) =
              ((zeroBlock U_C_prod) ^ j.val) (fun r => y (pilotDataEmb X a_C d r)) x_d := fun x_d => by
            dsimp only [U_pil_t]
            rw [hpow_col (X - 1) le_rfl x_d y, ite_pos_sh h1.1, ite_pos_sh ⟨h1.2.1, h1.2.2⟩, hj_eq]
          rw [hval x₁, hval x₂]
      rw [hfilt, hsum_kraus]
      change _ = (((seqZeroCheckPOVM U_C_prod hUC hX).mats j).mat * ω.m).trace.re
      simp [seqZeroCheckPOVM, hj]
  rw [← hexact]
  refine (tvDist_probMap_le _ _ _).trans ?_
  refine isoPullbackPOVM_tvDist_le_phase V_pil V_pil_t hV_iso hVt_iso
    (stdBasisPOVM (QubitVec (pilotTotal X a_C d))) Φ_pil
    (((X - 1 : ℕ) : ℝ) * (w_C.length : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ))) (fun ψ => ?_) ω
  let x : EuclideanSpace ℂ (QubitVec (pilotTotal X a_C d)) :=
    WithLp.toLp 2 (pilotAncEmbed X a_C d *ᵥ ψ.vec)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      have h1 : ‖x‖ ^ 2 = ∑ y : QubitVec (pilotTotal X a_C d), ‖(pilotAncEmbed X a_C d *ᵥ ψ.vec) y‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq x
      rw [h1]
      have h2 : ∑ y : QubitVec (pilotTotal X a_C d), ‖(pilotAncEmbed X a_C d *ᵥ ψ.vec) y‖ ^ 2 =
          ∑ x_d : QubitVec d, ‖ψ.vec x_d‖ ^ 2 := by
        refine Finset.sum_bij_ne_zero (fun y _ _ => fun r => y (pilotDataEmb X a_C d r))
          (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro y₁ _ hne₁ y₂ _ hne₂ hda
          have h1' : y₁ = pilotInitVec X a_C d (fun r => y₁ (pilotDataEmb X a_C d r)) := by
            by_contra hne
            apply hne₁
            have h0 : (pilotAncEmbed X a_C d *ᵥ ψ.vec) y₁ = 0 := by
              simp only [Matrix.mulVec, dotProduct, pilotAncEmbed, Matrix.of_apply]
              refine Finset.sum_eq_zero fun x_d _ => ?_
              have hne' : y₁ ≠ pilotInitVec X a_C d x_d := fun h => hne (by rw [h, hinit_data])
              simp [hne']
            simp [h0]
          have h2' : y₂ = pilotInitVec X a_C d (fun r => y₂ (pilotDataEmb X a_C d r)) := by
            by_contra hne
            apply hne₂
            have h0 : (pilotAncEmbed X a_C d *ᵥ ψ.vec) y₂ = 0 := by
              simp only [Matrix.mulVec, dotProduct, pilotAncEmbed, Matrix.of_apply]
              refine Finset.sum_eq_zero fun x_d _ => ?_
              have hne' : y₂ ≠ pilotInitVec X a_C d x_d := fun h => hne (by rw [h, hinit_data])
              simp [hne']
            simp [h0]
          rw [h1', h2', hda]
        · intro x_d _ hne
          refine ⟨pilotInitVec X a_C d x_d, Finset.mem_univ _, ?_, hinit_data x_d⟩
          have hev : (pilotAncEmbed X a_C d *ᵥ ψ.vec) (pilotInitVec X a_C d x_d) = ψ.vec x_d := by
            simp only [Matrix.mulVec, dotProduct, pilotAncEmbed, Matrix.of_apply]
            rw [Finset.sum_eq_single x_d]
            · simp
            · intro x' _ hx'; simp [show pilotInitVec X a_C d x_d ≠ pilotInitVec X a_C d x' from fun h => hx' (pilotInitVec_injective X a_C d h).symm]
            · simp
          rwa [hev]
        · intro y _ hne
          have h1' : y = pilotInitVec X a_C d (fun r => y (pilotDataEmb X a_C d r)) := by
            by_contra hne'
            apply hne
            have h0 : (pilotAncEmbed X a_C d *ᵥ ψ.vec) y = 0 := by
              simp only [Matrix.mulVec, dotProduct, pilotAncEmbed, Matrix.of_apply]
              refine Finset.sum_eq_zero fun x_d _ => ?_
              have hne'' : y ≠ pilotInitVec X a_C d x_d := fun h => hne' (by rw [h, hinit_data])
              simp [hne'']
            simp [h0]
          have hev : (pilotAncEmbed X a_C d *ᵥ ψ.vec) y = ψ.vec (fun r => y (pilotDataEmb X a_C d r)) := by
            conv_lhs => rw [h1']
            simp only [Matrix.mulVec, dotProduct, pilotAncEmbed, Matrix.of_apply]
            rw [Finset.sum_eq_single (fun r => y (pilotDataEmb X a_C d r))]
            · simp
            · intro x' _ hx'; simp [show pilotInitVec X a_C d _ ≠ pilotInitVec X a_C d x' from fun h => hx' (pilotInitVec_injective X a_C d h).symm]
            · simp
          rw [hev]
      rw [h2]
      have hψ := ψ.normalized
      exact (Finset.sum_congr rfl fun x_d _ => by rw [← Complex.normSq_eq_norm_sq]; rfl).trans hψ
    nlinarith [norm_nonneg x]
  have heq : Complex.exp (Complex.I * (Φ_pil : ℂ)) • WithLp.toLp 2 (V_pil *ᵥ ψ.vec) -
      WithLp.toLp 2 (V_pil_t *ᵥ ψ.vec) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (Complex.exp (Complex.I * (Φ_pil : ℂ)) • evalCliffordTWord w_pil - U_pil_t) x := by
    ext p
    simp [x, V_pil, V_pil_t, ← Matrix.mulVec_mulVec]
  rw [heq]
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Complex.exp (Complex.I * (Φ_pil : ℂ)) • evalCliffordTWord w_pil - U_pil_t) x‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (Complex.exp (Complex.I * (Φ_pil : ℂ)) • evalCliffordTWord w_pil - U_pil_t)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
    _ = ‖Complex.exp (Complex.I * (Φ_pil : ℂ)) • evalCliffordTWord w_pil - U_pil_t‖ := by
        rw [Matrix.l2_opNorm_toEuclideanCLM, hx_norm, mul_one]
    _ ≤ ((X - 1 : ℕ) : ℝ) * (w_C.length : ℝ) * (2 : ℝ) ^ (-(p_ctrl : ℝ)) := by
        dsimp only [w_pil, compiledPilotStepWord, U_pil_t]
        simpa only [mul_assoc] using hΦ_pil

end CompiledPilotStep

/-! ## Section 4A: Zero-Phase Exact Fixed-Length Reusable Product & Coherent Filtered Effect `⊕_i (Q E_i Q)` -/

section CompiledFilteredQEQ

open scoped Matrix.Norms.L2Operator

/-- Ancilla count of the fixed-length counter-guarded reusable product (`ZERO` controlled unitaries,
    `ZERO` synthesis error, `ZERO` global phase): `2 * a + 2 * counterBits m + 1`. -/
def fixProdAncWidth (m a : ℕ) : ℕ :=
  a + counterBits m + a + counterBits m + 1

/-- Total wire count of `compiledFixedReusableProdWord`. -/
def fixProdTotal (m a d : ℕ) : ℕ :=
  a + d + counterBits m + a + counterBits m + 1

def fixProdShAncEmb (m a d : ℕ) : Fin a ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) 0 a (by unfold fixProdTotal; omega)

def fixProdDataEmb (m a d : ℕ) : Fin d ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) a d (by unfold fixProdTotal; omega)

def fixProdShDataEmb (m a d : ℕ) : Fin (a + d) ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) 0 (a + d) (by unfold fixProdTotal; omega)

def fixProdCntEmb (m a d : ℕ) : Fin (counterBits m) ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) (a + d) (counterBits m) (by unfold fixProdTotal; omega)

def fixProdAnyAncEmb (m a d : ℕ) : Fin a ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) (a + d + counterBits m) a (by unfold fixProdTotal; omega)

def fixProdCarryEmb (m a d : ℕ) : Fin (counterBits m) ↪ Fin (fixProdTotal m a d) :=
  offsetEmb (fixProdTotal m a d) (a + d + counterBits m + a) (counterBits m)
    (by unfold fixProdTotal; omega)

def fixProdNz (m a d : ℕ) : Fin (fixProdTotal m a d) :=
  ⟨a + d + counterBits m + a + counterBits m, by unfold fixProdTotal; omega⟩

/-- Counter-guard word for `compiledFixedReusableProdWord`. -/
def fixProdCounterGuardWord (m a d : ℕ) : List (CliffordTGate (fixProdTotal m a d)) :=
  counterGuardWord a (counterBits m)
    (fixProdShAncEmb m a d) (fixProdAnyAncEmb m a d)
    (fixProdCntEmb m a d) (fixProdCarryEmb m a d) (fixProdNz m a d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (fixProdAnyAncEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (fixProdCntEmb m a d).injective
    (fixProdCarryEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))

/-- Single unconditional step `k : Fin m` of the zero-phase fixed-length reusable product:
    apply `w k` directly on `(shAnc, data)` (NO control qubit, NO `fsk.synth`!), then increment `cnt`
    modulo `2^{counterBits m}` iff `shAnc ≠ 0`. -/
def fixProdStepWord {m a d : ℕ} (w : Fin m → List (CliffordTGate (a + d))) (k : Fin m) :
    List (CliffordTGate (fixProdTotal m a d)) :=
  fixProdCounterGuardWord m a d ++ embedCliffordTWord (fixProdShDataEmb m a d) (w k)

/-- **Zero-Phase Exact Fixed-Length Counter-Guarded Reusable Product (`compiledFixedReusableProdWord`):**
    Steps `k = 0, 1, ..., m - 1` (step `0` applied first = rightmost). Zero controlled unitaries,
    zero synthesis error, zero global phase, exact zero-block product! -/
def compiledFixedReusableProdWord {m a d : ℕ} (w : Fin m → List (CliffordTGate (a + d))) :
    List (CliffordTGate (fixProdTotal m a d)) :=
  (List.finRange m).reverse.flatMap (fixProdStepWord w)

lemma compiledFixedReusableProdWord_length_le {m a d : ℕ}
    (w : Fin m → List (CliffordTGate (a + d))) :
    (compiledFixedReusableProdWord w).length ≤
      (∑ k : Fin m, (w k).length) + m * (108 * a + 31 * counterBits m + 24) := by
  have hsum : ∀ l : List (Fin m),
      (l.flatMap (fixProdStepWord w)).length ≤
        (l.map fun k => (w k).length).sum + l.length * (108 * a + 31 * counterBits m + 24) := by
    intro l; induction l with
    | nil => simp
    | cons k rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, List.length_cons]
        have hstep : (fixProdStepWord w k).length ≤ (w k).length + (108 * a + 31 * counterBits m + 24) := by
          have hcg : (fixProdCounterGuardWord m a d).length ≤ 108 * a + 31 * counterBits m + 24 :=
            counterGuardWord_length_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          simp only [fixProdStepWord, List.length_append, embedCliffordTWord_length]
          omega
        have hmul : (rest.length + 1) * (108 * a + 31 * counterBits m + 24) =
            rest.length * (108 * a + 31 * counterBits m + 24) + (108 * a + 31 * counterBits m + 24) := by ring
        omega
  have h1 := hsum (List.finRange m).reverse
  have hrev_len : (List.finRange m).reverse.length = m := by simp
  have hrev_sum : ((List.finRange m).reverse.map fun k => (w k).length).sum = ∑ k : Fin m, (w k).length := by
    rw [List.map_reverse, List.sum_reverse, ← Fin.sum_univ_def]
  rw [hrev_len, hrev_sum] at h1
  exact h1

/-- Wire bijection putting `[ancillas (fixProdAncWidth m a) | data (d)]` in canonical `splitAddEquiv` order! -/
def fixProdAncFirstWireEquiv (m a d : ℕ) :
    Fin (fixProdAncWidth m a + d) ≃ Fin (fixProdTotal m a d) where
  toFun r :=
    if h1 : r.val < a then fixProdShAncEmb m a d ⟨r.val, h1⟩
    else if h2 : r.val < fixProdAncWidth m a then
      ⟨a + d + (r.val - a), by unfold fixProdAncWidth fixProdTotal at *; omega⟩
    else fixProdDataEmb m a d ⟨r.val - fixProdAncWidth m a, by have := r.isLt; unfold fixProdAncWidth at *; omega⟩
  invFun u :=
    if h1 : u.val < a then ⟨u.val, by unfold fixProdAncWidth; omega⟩
    else if h2 : u.val < a + d then ⟨fixProdAncWidth m a + (u.val - a), by unfold fixProdAncWidth; omega⟩
    else ⟨a + (u.val - (a + d)), by have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega⟩
  left_inv r := by
    let inv : Fin (fixProdTotal m a d) → Fin (fixProdAncWidth m a + d) := fun u =>
      if h1 : u.val < a then ⟨u.val, by unfold fixProdAncWidth; omega⟩
      else if h2 : u.val < a + d then ⟨fixProdAncWidth m a + (u.val - a), by unfold fixProdAncWidth; omega⟩
      else ⟨a + (u.val - (a + d)), by have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega⟩
    change inv (if h1 : r.val < a then fixProdShAncEmb m a d ⟨r.val, h1⟩
      else if h2 : r.val < fixProdAncWidth m a then
        ⟨a + d + (r.val - a), by unfold fixProdAncWidth fixProdTotal at *; omega⟩
      else fixProdDataEmb m a d ⟨r.val - fixProdAncWidth m a, by have := r.isLt; unfold fixProdAncWidth at *; omega⟩) = r
    apply Fin.ext
    by_cases h1 : r.val < a
    · rw [dite_pos_sh h1]; dsimp only [inv]
      have hv : (fixProdShAncEmb m a d ⟨r.val, h1⟩).val = r.val := by rw [fixProdShAncEmb, offsetEmb_apply]; simp
      rw [dite_pos_sh (by omega)]; dsimp only; exact hv
    · rw [dite_neg_sh h1]
      by_cases h2 : r.val < fixProdAncWidth m a
      · rw [dite_pos_sh h2]; dsimp only [inv]
        rw [dite_neg_sh (by omega), dite_neg_sh (by omega)]; dsimp only; omega
      · rw [dite_neg_sh h2]; dsimp only [inv]
        have hv : (fixProdDataEmb m a d ⟨r.val - fixProdAncWidth m a, by have := r.isLt; unfold fixProdAncWidth at *; omega⟩).val =
            a + (r.val - fixProdAncWidth m a) := by rw [fixProdDataEmb, offsetEmb_apply]
        rw [dite_neg_sh (by omega), dite_pos_sh (by have := r.isLt; omega)]; dsimp only; omega
  right_inv u := by
    let fwd : Fin (fixProdAncWidth m a + d) → Fin (fixProdTotal m a d) := fun r =>
      if h1 : r.val < a then fixProdShAncEmb m a d ⟨r.val, h1⟩
      else if h2 : r.val < fixProdAncWidth m a then
        ⟨a + d + (r.val - a), by unfold fixProdAncWidth fixProdTotal at *; omega⟩
      else fixProdDataEmb m a d ⟨r.val - fixProdAncWidth m a, by have := r.isLt; unfold fixProdAncWidth at *; omega⟩
    change fwd (if h1 : u.val < a then ⟨u.val, by unfold fixProdAncWidth; omega⟩
      else if h2 : u.val < a + d then ⟨fixProdAncWidth m a + (u.val - a), by unfold fixProdAncWidth; omega⟩
      else ⟨a + (u.val - (a + d)), by have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega⟩) = u
    apply Fin.ext
    by_cases h1 : u.val < a
    · rw [dite_pos_sh h1]; dsimp only [fwd]
      rw [dite_pos_sh (by omega), fixProdShAncEmb, offsetEmb_apply]; dsimp only; omega
    · rw [dite_neg_sh h1]
      by_cases h2 : u.val < a + d
      · rw [dite_pos_sh h2]; dsimp only [fwd]
        rw [dite_neg_sh (by unfold fixProdAncWidth; omega),
          dite_neg_sh (by omega), fixProdDataEmb, offsetEmb_apply]; dsimp only; omega
      · rw [dite_neg_sh h2]; dsimp only [fwd]
        rw [dite_neg_sh (by omega),
          dite_pos_sh (by have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega)]
        dsimp only; omega

/-- Canonical ancilla-data split equivalence for `fixProdTotal m a d`. -/
def fixProdSplitEquiv (m a d : ℕ) :
    QubitVec (fixProdAncWidth m a) × QubitVec d ≃ QubitVec (fixProdTotal m a d) :=
  (splitAddEquiv (fixProdAncWidth m a) d).trans (wireRelabelEquiv (fixProdAncFirstWireEquiv m a d))

private lemma fixProdSplitEquiv_apply {m a d : ℕ} (av : QubitVec (fixProdAncWidth m a)) (da : QubitVec d)
    (u : Fin (fixProdTotal m a d)) :
    fixProdSplitEquiv m a d (av, da) u =
      if h1 : u.val < a then av ⟨u.val, by unfold fixProdAncWidth; omega⟩
      else if h2 : u.val < a + d then da ⟨u.val - a, by omega⟩
      else av ⟨a + (u.val - (a + d)), by have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega⟩ := by
  change splitAddEquiv (fixProdAncWidth m a) d (av, da) ((fixProdAncFirstWireEquiv m a d).symm u) = _
  dsimp only [fixProdAncFirstWireEquiv, Equiv.coe_fn_symm_mk, splitAddEquiv, Equiv.coe_fn_mk]
  by_cases h1 : u.val < a
  · rw [dite_pos_sh h1, dite_pos_sh h1, dite_pos_sh (by dsimp only; unfold fixProdAncWidth; omega)]
  · rw [dite_neg_sh h1, dite_neg_sh h1]
    by_cases h2 : u.val < a + d
    · rw [dite_pos_sh h2, dite_pos_sh h2, dite_neg_sh (by dsimp only; omega)]
      exact congrArg da (Fin.ext (by dsimp only; omega))
    · rw [dite_neg_sh h2, dite_neg_sh h2, dite_pos_sh (by dsimp only; have := u.isLt; unfold fixProdAncWidth fixProdTotal at *; omega)]

/-- **Exact Zero-Phase Fixed-Length Reusable Product Theorem (`evalCliffordTWord_compiledFixedReusableProd`):**
    For ANY `m` Clifford+T words `w : Fin m → List (CliffordTGate (a + d))`:
    1. `compiledFixedReusableProdWord w` uses ONLY `2 * a + 2 * counterBits m + 1` ancillas and
       `≤ (∑ k, (w k).length) + m * (108 * a + 31 * counterBits m + 24)` gates,
    2. Its zero block equals `matFinProd m (fun k => zeroBlock (reindexMat (splitAddEquiv a d) (evalCliffordTWord (w k))))`
       **EXACTLY** (0 error, 0 global phase)! -/
theorem evalCliffordTWord_compiledFixedReusableProd {m a d : ℕ}
    (w : Fin m → List (CliffordTGate (a + d))) :
    let w_prod := compiledFixedReusableProdWord w
    let U_prod := reindexMat (fixProdSplitEquiv m a d) (evalCliffordTWord w_prod)
    w_prod.length ≤ (∑ k : Fin m, (w k).length) + m * (108 * a + 31 * counterBits m + 24) ∧
    U_prod ∈ Matrix.unitaryGroup (QubitVec (fixProdAncWidth m a) × QubitVec d) ℂ ∧
    zeroBlock U_prod = matFinProd m (fun k =>
      zeroBlock (reindexMat (splitAddEquiv a d) (evalCliffordTWord (w k)))) := by
  intro w_prod U_prod
  refine ⟨compiledFixedReusableProdWord_length_le w,
    reindexMat_mem_unitary _ (evalCliffordTWord_mem_unitary _), ?_⟩
  have hm_lt : m < 2 ^ counterBits m := by
    unfold counterBits
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
    have h2 : Nat.clog 2 (m + 1) ≤ max 1 (Nat.clog 2 (m + 1)) := le_max_right _ _
    have h3 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ max 1 (Nat.clog 2 (m + 1)) := Nat.pow_le_pow_right (by norm_num) h2
    omega
  obtain ⟨π_cg, hπcg_ev, hπcg_cl⟩ := evalCliffordTWord_counterGuard a (counterBits m)
    (fixProdShAncEmb m a d) (fixProdAnyAncEmb m a d)
    (fixProdCntEmb m a d) (fixProdCarryEmb m a d) (fixProdNz m a d)
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (fixProdAnyAncEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (fixProdCntEmb m a d).injective
    (fixProdCarryEmb m a d).injective
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_ne_wire _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
    (offsetEmb_disj _ _ (Or.inr (by omega)))
    (offsetEmb_disj _ _ (Or.inl (by omega)))
  let clean3 : QubitVec (fixProdTotal m a d) → Prop := fun y =>
    (∀ r, y (fixProdAnyAncEmb m a d r) = 0) ∧
    (∀ r, y (fixProdCarryEmb m a d r) = 0) ∧
    y (fixProdNz m a d) = 0
  have hcg_pres : ∀ v, clean3 v → clean3 (π_cg v) := fun v hv => by
    have hsp := (hπcg_cl v hv.1 hv.2.1 hv.2.2).1
    refine ⟨fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.1 r,
      fun r => by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inl (by omega)) s r hs)]; exact hv.2.1 r,
      by rw [hsp _ (fun ⟨s, hs⟩ => offsetEmb_ne_wire _ _ (Or.inr (by omega)) s hs.symm)]; exact hv.2.2⟩
  have hcg_inv : ∀ v, clean3 (π_cg v) → clean3 v := by
    intro v hv
    let S : Finset (QubitVec (fixProdTotal m a d)) := Finset.univ.filter fun u => clean3 u
    have hsub : S.image π_cg ⊆ S := by
      intro u hu; rw [Finset.mem_image] at hu; obtain ⟨w0, hw0, rfl⟩ := hu
      rw [Finset.mem_filter] at hw0 ⊢; exact ⟨Finset.mem_univ _, hcg_pres w0 hw0.2⟩
    have heq : S.image π_cg = S := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective S π_cg.injective).ge
    have hmem : π_cg v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    rw [← heq, Finset.mem_image] at hmem
    obtain ⟨w0, hw0, hw0eq⟩ := hmem
    have hvw : w0 = v := π_cg.injective hw0eq
    subst hvw; exact (Finset.mem_filter.mp hw0).2
  let stepM : Fin m → Matrix (QubitVec (fixProdTotal m a d)) (QubitVec (fixProdTotal m a d)) ℂ :=
    fun k => evalCliffordTWord (fixProdStepWord w k)
  have hstep_eq : ∀ k, stepM k = permMat π_cg * liftSubsetMat (fixProdShDataEmb m a d) (evalCliffordTWord (w k)) :=
    fun k => by dsimp only [stepM, fixProdStepWord, fixProdCounterGuardWord]; rw [evalCliffordTWord_append, hπcg_ev, evalCliffordTWord_embed]
  have hshData_split : ∀ y : QubitVec (fixProdTotal m a d),
      (fun r : Fin (a + d) => y (fixProdShDataEmb m a d r)) =
        splitAddEquiv a d (fun r => y (fixProdShAncEmb m a d r), fun r => y (fixProdDataEmb m a d r)) := fun y => funext fun r => by
    dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
    by_cases h : r.val < a
    · rw [dite_pos_sh h]; rfl
    · rw [dite_neg_sh h]; congr 1; apply Fin.ext; rw [fixProdShDataEmb, fixProdDataEmb, offsetEmb_apply, offsetEmb_apply]; dsimp only; omega
  have hstep_apply : ∀ (k : Fin m) (y z : QubitVec (fixProdTotal m a d)), clean3 z →
      stepM k y z =
        if clean3 y ∧
            qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
              (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m then
          reindexMat (splitAddEquiv a d) (evalCliffordTWord (w k))
            (fun r => y (fixProdShAncEmb m a d r), fun r => y (fixProdDataEmb m a d r))
            (fun r => z (fixProdShAncEmb m a d r), fun r => z (fixProdDataEmb m a d r))
        else 0 := by
    intro k y z hz
    rw [hstep_eq k, Matrix.mul_apply, Finset.sum_eq_single (π_cg.symm y)]
    · have hy_eq : y = π_cg (π_cg.symm y) := (π_cg.apply_symm_apply y).symm
      have hpy : permMat π_cg y (π_cg.symm y) = 1 := by simp [permMat]
      rw [hpy, one_mul]
      dsimp only [liftSubsetMat]
      set v := π_cg.symm y
      have hout_v : (∀ u, u ∉ Set.range (fixProdShDataEmb m a d) → v u = z u) ↔
          (clean3 v ∧ ∀ r, v (fixProdCntEmb m a d r) = z (fixProdCntEmb m a d r)) := by
        constructor
        · intro h
          have hnot : ∀ u : Fin (fixProdTotal m a d), a + d ≤ u.val → v u = z u := fun u hu =>
            h u (fun ⟨s, hs⟩ => by have hv := congrArg Fin.val hs; rw [fixProdShDataEmb, offsetEmb_apply] at hv; have := s.isLt; omega)
          refine ⟨⟨fun r => by rw [hnot _ (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega)]; exact hz.1 r,
            fun r => by rw [hnot _ (by rw [fixProdCarryEmb, offsetEmb_apply]; omega)]; exact hz.2.1 r,
            by rw [hnot _ (by dsimp only [fixProdNz]; omega)]; exact hz.2.2⟩,
            fun r => hnot _ (by rw [fixProdCntEmb, offsetEmb_apply]; omega)⟩
        · rintro ⟨hv, hcnt⟩ u hu
          have hge : a + d ≤ u.val := by
            by_contra hlt; exact hu ⟨⟨u.val, by omega⟩, Fin.ext (by rw [fixProdShDataEmb, offsetEmb_apply]; simp)⟩
          have hu_lt := u.isLt; unfold fixProdTotal at hu_lt
          by_cases h1 : u.val < a + d + counterBits m
          · have hr : u = fixProdCntEmb m a d ⟨u.val - (a + d), by omega⟩ :=
              Fin.ext (by rw [fixProdCntEmb, offsetEmb_apply]; dsimp only; omega)
            rw [hr]; exact hcnt _
          · by_cases h2 : u.val < a + d + counterBits m + a
            · have hr : u = fixProdAnyAncEmb m a d ⟨u.val - (a + d + counterBits m), by omega⟩ :=
                Fin.ext (by rw [fixProdAnyAncEmb, offsetEmb_apply]; dsimp only; omega)
              rw [hr, hv.1, hz.1]
            · by_cases h3 : u.val < a + d + counterBits m + a + counterBits m
              · have hr : u = fixProdCarryEmb m a d ⟨u.val - (a + d + counterBits m + a), by omega⟩ :=
                  Fin.ext (by rw [fixProdCarryEmb, offsetEmb_apply]; dsimp only; omega)
                rw [hr, hv.2.1, hz.2.1]
              · have hr : u = fixProdNz m a d := Fin.ext (by dsimp only [fixProdNz]; omega)
                rw [hr, hv.2.2, hz.2.2]
      have hy_iff_v :
          (clean3 y ∧
            qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
              (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m) ↔
          (clean3 v ∧ ∀ r, v (fixProdCntEmb m a d r) = z (fixProdCntEmb m a d r)) := by
        constructor
        · rintro ⟨hy_cl, hy_cnt⟩
          have hv_cl : clean3 v := hcg_inv v (hy_eq ▸ hy_cl)
          have hsp := hπcg_cl v hv_cl.1 hv_cl.2.1 hv_cl.2.2
          have hnot_cnt : ∀ u, u ∉ Set.range (fixProdCntEmb m a d) → y u = v u := fun u hu => by rw [hy_eq]; exact hsp.1 u hu
          have hv_sh : ∀ r, v (fixProdShAncEmb m a d r) = y (fixProdShAncEmb m a d r) := fun r =>
            (hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
          have hv_cnt_nat : qubitVecToNat (fun r => v (fixProdCntEmb m a d r)) =
              qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) := by
            have h1 := hsp.2; rw [← hy_eq] at h1; simp_rw [hv_sh] at h1; rw [hy_cnt] at h1
            set A := qubitVecToNat (fun r => z (fixProdCntEmb m a d r))
            set B := qubitVecToNat (fun r => v (fixProdCntEmb m a d r))
            set c := if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1
            have hA : A < 2 ^ counterBits m := qubitVecToNat_lt _
            have hB : B < 2 ^ counterBits m := qubitVecToNat_lt _
            have h2p : 1 ≤ 2 ^ counterBits m := Nat.one_le_pow _ 2 (by norm_num)
            by_cases hc0 : c = 0
            · rw [hc0, add_zero, add_zero, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h1; exact h1.symm
            · have hc1 : c = 1 := by dsimp only [c] at hc0 ⊢; split_ifs at hc0 ⊢ <;> omega
              rw [hc1] at h1
              by_cases hA1 : A + 1 < 2 ^ counterBits m <;> by_cases hB1 : B + 1 < 2 ^ counterBits m
              · rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hB1] at h1; omega
              · have hBe : B + 1 = 2 ^ counterBits m := by omega
                rw [Nat.mod_eq_of_lt hA1, hBe, Nat.mod_self] at h1; omega
              · have hAe : A + 1 = 2 ^ counterBits m := by omega
                rw [hAe, Nat.mod_self, Nat.mod_eq_of_lt hB1] at h1; omega
              · omega
          refine ⟨hv_cl, fun r => ?_⟩
          have h1 := natToQubitVec_qubitVecToNat (fun s => v (fixProdCntEmb m a d s))
          have h2 := natToQubitVec_qubitVecToNat (fun s => z (fixProdCntEmb m a d s))
          rw [hv_cnt_nat] at h1; exact congrFun (h1.symm.trans h2) r
        · rintro ⟨hv_cl, hv_cnt⟩
          have hsp := hπcg_cl v hv_cl.1 hv_cl.2.1 hv_cl.2.2
          have hnot_cnt : ∀ u, u ∉ Set.range (fixProdCntEmb m a d) → y u = v u := fun u hu => by rw [hy_eq]; exact hsp.1 u hu
          have hy_sh : ∀ r, y (fixProdShAncEmb m a d r) = v (fixProdShAncEmb m a d r) := fun r =>
            hnot_cnt _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)
          refine ⟨hy_eq ▸ hcg_pres v hv_cl, ?_⟩
          have h2 := hsp.2; rw [← hy_eq] at h2; simp_rw [← hy_sh, hv_cnt] at h2; exact h2
      by_cases hcond : clean3 y ∧
          qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
            (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
              if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m
      · rw [ite_pos_sh hcond, ite_pos_sh (hout_v.mpr (hy_iff_v.mp hcond))]
        have hv_cl := (hy_iff_v.mp hcond).1
        have hsp := (hπcg_cl v hv_cl.1 hv_cl.2.1 hv_cl.2.2).1
        have hv_shData : (fun r => v (fixProdShDataEmb m a d r)) = fun r => y (fixProdShDataEmb m a d r) := funext fun r => by
          rw [hy_eq]; exact (hsp _ (fun ⟨s, hs⟩ => offsetEmb_disj _ _ (Or.inr (by omega)) s r hs)).symm
        rw [hv_shData, hshData_split y, hshData_split z]; rfl
      · rw [ite_neg_sh hcond, ite_neg_sh (fun h => hcond (hy_iff_v.mpr (hout_v.mp h)))]
    · intro u _ hu; simp [permMat, show y ≠ π_cg u from fun h => hu (by rw [h, Equiv.symm_apply_apply])]
    · simp
  -- Prefix product `prefixM t := stepM (t - 1) * ... * stepM 0`
  let prefixM : (t : ℕ) → t ≤ m → Matrix (QubitVec (fixProdTotal m a d)) (QubitVec (fixProdTotal m a d)) ℂ :=
    fun t ht => matFinProd t (fun i : Fin t => stepM ⟨i.val, lt_of_lt_of_le i.isLt ht⟩)
  have hfull_eq : evalCliffordTWord w_prod = prefixM m le_rfl := by
    dsimp only [w_prod, compiledFixedReusableProdWord, prefixM]
    have hgen : ∀ (k : ℕ) (hk : k ≤ m),
        evalCliffordTWord ((List.finRange k).reverse.flatMap fun i => fixProdStepWord w ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
          matFinProd k (fun i : Fin k => stepM ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
      intro k; induction k with
      | zero => intro _; simp [evalCliffordTWord, matFinProd]
      | succ k ih =>
          intro hk
          have hfin : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              by_cases hi : i < k
              · simp [List.getElem_append_left, hi]
              · have hik : i = k := by simp at h1; omega
                subst hik
                apply Fin.ext
                simp [List.getElem_append_right]
          rw [hfin, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.flatMap_cons, evalCliffordTWord_append, ← List.map_reverse, List.flatMap_map]
          have ih' := ih (by omega)
          simpa [matFinProd, stepM, Function.comp_def] using congrArg (stepM ⟨k, hk⟩ * ·) ih'
    simpa using hgen m le_rfl
  -- Inductive invariant on `prefixM t ht y (fixProdSplitEquiv m a d (0, x))`!
  have hinv : ∀ (t : ℕ) (ht : t ≤ m) (x : QubitVec d) (y : QubitVec (fixProdTotal m a d)),
      (¬ clean3 y → prefixM t ht y (fixProdSplitEquiv m a d (0, x)) = 0) ∧
      (t < qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) →
        prefixM t ht y (fixProdSplitEquiv m a d (0, x)) = 0) ∧
      (qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) = 0 →
        (∃ r, y (fixProdShAncEmb m a d r) ≠ 0) →
        prefixM t ht y (fixProdSplitEquiv m a d (0, x)) = 0) ∧
      (clean3 y → qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) = 0 →
        (∀ r, y (fixProdShAncEmb m a d r) = 0) →
        prefixM t ht y (fixProdSplitEquiv m a d (0, x)) =
          matFinProd t (fun i : Fin t =>
            zeroBlock (reindexMat (splitAddEquiv a d) (evalCliffordTWord (w ⟨i.val, lt_of_lt_of_le i.isLt ht⟩))))
            (fun r => y (fixProdDataEmb m a d r)) x) := by
    intro t; induction t with
    | zero =>
        intro _ x y
        have h0_cl : clean3 (fixProdSplitEquiv m a d (0, x)) :=
          ⟨fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega)]; rfl,
           fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega)]; rfl,
           by rw [fixProdSplitEquiv_apply, dite_neg_sh (by dsimp only [fixProdNz]; omega), dite_neg_sh (by dsimp only [fixProdNz]; omega)]; rfl⟩
        have h0_cnt : qubitVecToNat (fun r => fixProdSplitEquiv m a d (0, x) (fixProdCntEmb m a d r)) = 0 := by
          have hv : (fun r => fixProdSplitEquiv m a d (0, x) (fixProdCntEmb m a d r)) = natToQubitVec (counterBits m) 0 := funext fun r => by
            rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega),
              dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega), natToQubitVec_zero]; rfl
          rw [hv, qubitVecToNat_natToQubitVec, Nat.zero_mod]
        have h0_sh : ∀ r, fixProdSplitEquiv m a d (0, x) (fixProdShAncEmb m a d r) = 0 := fun r => by
          rw [fixProdSplitEquiv_apply, dite_pos_sh (by rw [fixProdShAncEmb, offsetEmb_apply]; have := r.isLt; omega)]; rfl
        have h0_da : (fun r => fixProdSplitEquiv m a d (0, x) (fixProdDataEmb m a d r)) = x := funext fun r => by
          rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdDataEmb, offsetEmb_apply]; omega),
            dite_pos_sh (by rw [fixProdDataEmb, offsetEmb_apply]; have := r.isLt; omega)]
          exact congrArg x (Fin.ext (by dsimp only; rw [fixProdDataEmb, offsetEmb_apply]; omega))
        simp only [prefixM, matFinProd, Matrix.one_apply]
        refine ⟨fun hnc => ite_neg_sh (fun h => hnc (h ▸ h0_cl)),
          fun hlt => ite_neg_sh (fun h => by rw [h, h0_cnt] at hlt; omega),
          fun _ ⟨r, hr⟩ => ite_neg_sh (fun h => hr (by rw [h]; exact h0_sh r)),
          fun hcl hc0 hsh0 => ?_⟩
        by_cases hda : (fun r => y (fixProdDataEmb m a d r)) = x
        · have hy_eq : y = fixProdSplitEquiv m a d (0, x) := by
            funext u
            rw [fixProdSplitEquiv_apply]
            by_cases h1 : u.val < a
            · rw [dite_pos_sh h1]
              have hu : u = fixProdShAncEmb m a d ⟨u.val, h1⟩ :=
                Fin.ext (by rw [fixProdShAncEmb, offsetEmb_apply]; simp)
              exact (congrArg y hu).trans (hsh0 ⟨u.val, h1⟩)
            · rw [dite_neg_sh h1]
              by_cases h2 : u.val < a + d
              · rw [dite_pos_sh h2]
                have hu : u = fixProdDataEmb m a d ⟨u.val - a, by omega⟩ :=
                  Fin.ext (by rw [fixProdDataEmb, offsetEmb_apply]; dsimp only; omega)
                rw [← congrFun hda ⟨u.val - a, by omega⟩]; exact congrArg y hu
              · rw [dite_neg_sh h2]
                have hu_lt := u.isLt; unfold fixProdTotal at hu_lt
                by_cases h3 : u.val < a + d + counterBits m
                · have hu : u = fixProdCntEmb m a d ⟨u.val - (a + d), by omega⟩ :=
                    Fin.ext (by rw [fixProdCntEmb, offsetEmb_apply]; dsimp only; omega)
                  have hvec0 : (fun r => y (fixProdCntEmb m a d r)) = natToQubitVec (counterBits m) 0 := by
                    have h := natToQubitVec_qubitVecToNat (fun r => y (fixProdCntEmb m a d r))
                    rw [hc0] at h; exact h.symm
                  exact (congrArg y hu).trans ((congrFun hvec0 _).trans (natToQubitVec_zero _ _))
                · by_cases h4 : u.val < a + d + counterBits m + a
                  · have hu : u = fixProdAnyAncEmb m a d ⟨u.val - (a + d + counterBits m), by omega⟩ :=
                      Fin.ext (by rw [fixProdAnyAncEmb, offsetEmb_apply]; dsimp only; omega)
                    exact (congrArg y hu).trans (hcl.1 _)
                  · by_cases h5 : u.val < a + d + counterBits m + a + counterBits m
                    · have hu : u = fixProdCarryEmb m a d ⟨u.val - (a + d + counterBits m + a), by omega⟩ :=
                        Fin.ext (by rw [fixProdCarryEmb, offsetEmb_apply]; dsimp only; omega)
                      exact (congrArg y hu).trans (hcl.2.1 _)
                    · have hu : u = fixProdNz m a d := Fin.ext (by dsimp only [fixProdNz]; omega)
                      exact (congrArg y hu).trans hcl.2.2
          rw [ite_pos_sh hy_eq, ite_pos_sh hda]
        · rw [ite_neg_sh hda, ite_neg_sh (fun h => hda (by rw [h, h0_da]))]
    | succ t ih =>
        intro ht x y
        have hstep_mul : prefixM (t + 1) ht y (fixProdSplitEquiv m a d (0, x)) =
            ∑ z : QubitVec (fixProdTotal m a d),
              stepM ⟨t, ht⟩ y z * prefixM t (by omega) z (fixProdSplitEquiv m a d (0, x)) := by
          dsimp only [prefixM, matFinProd]; rw [Matrix.mul_apply]; rfl
        have iht := ih (by omega) x
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hnc
          rw [hstep_mul]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hzcl : clean3 z
          · rw [hstep_apply ⟨t, ht⟩ y z hzcl, ite_neg_sh (fun h => hnc h.1), zero_mul]
          · rw [(iht z).1 hzcl, mul_zero]
        · intro hgt
          rw [hstep_mul]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hzcl : clean3 z
          · rw [hstep_apply ⟨t, ht⟩ y z hzcl]
            by_cases hcond : clean3 y ∧
                qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
                  (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                    if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m
            · have hcz_gt : t < qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) := by
                have h2 := hcond.2
                have hcz_lt : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) < 2 ^ counterBits m := qubitVecToNat_lt _
                have hinc_le : (if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) ≤ 1 := by split_ifs <;> omega
                by_cases hwrap : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                    (if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) < 2 ^ counterBits m
                · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
                · have hmod0 : (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                      (if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1)) % 2 ^ counterBits m = 0 := by
                    have heq : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                        (if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) = 2 ^ counterBits m := by omega
                    rw [heq, Nat.mod_self]
                  rw [hmod0] at h2; omega
              rw [(iht z).2.1 hcz_gt, mul_zero]
            · rw [ite_neg_sh hcond, zero_mul]
          · rw [(iht z).1 hzcl, mul_zero]
        · intro hc0 ⟨r₀, hr₀⟩
          rw [hstep_mul]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hzcl : clean3 z
          · rw [hstep_apply ⟨t, ht⟩ y z hzcl]
            by_cases hcond : clean3 y ∧
                qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
                  (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                    if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m
            · have hcz_gt : t < qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) := by
                have h2 := hcond.2
                have hnotall : ¬ ∀ r, y (fixProdShAncEmb m a d r) = 0 := fun h => hr₀ (h r₀)
                rw [hc0, ite_neg_sh hnotall] at h2
                have hcz_lt : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) < 2 ^ counterBits m := qubitVecToNat_lt _
                by_cases hlt1 : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) + 1 < 2 ^ counterBits m
                · rw [Nat.mod_eq_of_lt hlt1] at h2; omega
                · omega
              rw [(iht z).2.1 hcz_gt, mul_zero]
            · rw [ite_neg_sh hcond, zero_mul]
          · rw [(iht z).1 hzcl, mul_zero]
        · intro hycl hc0 hsh0
          rw [hstep_mul]
          dsimp only [matFinProd]
          rw [Matrix.mul_apply]
          -- Only `z` with `clean3 z`, `cnt_z = 0`, `shAnc_z = 0` survive!
          have hsub :
              ∑ z : QubitVec (fixProdTotal m a d),
                stepM ⟨t, ht⟩ y z * prefixM t (by omega) z (fixProdSplitEquiv m a d (0, x)) =
              ∑ z ∈ Finset.univ.filter (fun z => clean3 z ∧
                  qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) = 0 ∧
                  ∀ r, z (fixProdShAncEmb m a d r) = 0),
                stepM ⟨t, ht⟩ y z * prefixM t (by omega) z (fixProdSplitEquiv m a d (0, x)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hnz => ?_
            by_cases hzcl : clean3 z
            · by_cases hcz0 : qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) = 0
              · have hsh_ne : ∃ r, z (fixProdShAncEmb m a d r) ≠ 0 := by
                  by_contra hall; push Not at hall
                  exact hnz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzcl, hcz0, hall⟩)
                rw [(iht z).2.2.1 hcz0 hsh_ne, mul_zero]
              · rw [hstep_apply ⟨t, ht⟩ y z hzcl]
                have hnc : ¬ (clean3 y ∧
                    qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
                      (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                        if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m) := by
                  intro hc; have h2 := hc.2
                  rw [hc0, ite_pos_sh hsh0, add_zero, Nat.mod_eq_of_lt (qubitVecToNat_lt _)] at h2
                  exact hcz0 h2.symm
                rw [ite_neg_sh hnc, zero_mul]
            · rw [(iht z).1 hzcl, mul_zero]
          rw [hsub]
          refine Finset.sum_bij (fun z _ => fun r => z (fixProdDataEmb m a d r))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro z₁ hz₁ z₂ hz₂ hda
            have h1 := (Finset.mem_filter.mp hz₁).2; have h2 := (Finset.mem_filter.mp hz₂).2
            funext u
            by_cases hlt1 : u.val < a
            · have hu : u = fixProdShAncEmb m a d ⟨u.val, hlt1⟩ := Fin.ext (by rw [fixProdShAncEmb, offsetEmb_apply]; simp)
              rw [hu, h1.2.2, h2.2.2]
            · by_cases hlt2 : u.val < a + d
              · have hu : u = fixProdDataEmb m a d ⟨u.val - a, by omega⟩ := Fin.ext (by rw [fixProdDataEmb, offsetEmb_apply]; dsimp only; omega)
                rw [hu, congrFun hda ⟨u.val - a, by omega⟩]
              · have hu_lt := u.isLt; unfold fixProdTotal at hu_lt
                by_cases hlt3 : u.val < a + d + counterBits m
                · have hu : u = fixProdCntEmb m a d ⟨u.val - (a + d), by omega⟩ :=
                    Fin.ext (by rw [fixProdCntEmb, offsetEmb_apply]; dsimp only; omega)
                  have hv1 := natToQubitVec_qubitVecToNat (fun s => z₁ (fixProdCntEmb m a d s))
                  have hv2 := natToQubitVec_qubitVecToNat (fun s => z₂ (fixProdCntEmb m a d s))
                  rw [h1.2.1] at hv1; rw [h2.2.1] at hv2
                  exact (congrArg z₁ hu).trans ((congrFun hv1 _).symm.trans ((congrFun hv2 _).trans (congrArg z₂ hu).symm))
                · by_cases hlt4 : u.val < a + d + counterBits m + a
                  · have hu : u = fixProdAnyAncEmb m a d ⟨u.val - (a + d + counterBits m), by omega⟩ :=
                      Fin.ext (by rw [fixProdAnyAncEmb, offsetEmb_apply]; dsimp only; omega)
                    rw [hu, h1.1.1, h2.1.1]
                  · by_cases hlt5 : u.val < a + d + counterBits m + a + counterBits m
                    · have hu : u = fixProdCarryEmb m a d ⟨u.val - (a + d + counterBits m + a), by omega⟩ :=
                        Fin.ext (by rw [fixProdCarryEmb, offsetEmb_apply]; dsimp only; omega)
                      rw [hu, h1.1.2.1, h2.1.2.1]
                    · have hu : u = fixProdNz m a d := Fin.ext (by dsimp only [fixProdNz]; omega)
                      rw [hu, h1.1.2.2, h2.1.2.2]
          · intro dz _
            refine ⟨fixProdSplitEquiv m a d (0, dz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
            · exact ⟨fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega)]; rfl,
                fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega)]; rfl,
                by rw [fixProdSplitEquiv_apply, dite_neg_sh (by dsimp only [fixProdNz]; omega), dite_neg_sh (by dsimp only [fixProdNz]; omega)]; rfl⟩
            · have hv : (fun r => fixProdSplitEquiv m a d (0, dz) (fixProdCntEmb m a d r)) = natToQubitVec (counterBits m) 0 := funext fun r => by
                rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega),
                  dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega), natToQubitVec_zero]; rfl
              rw [hv, qubitVecToNat_natToQubitVec, Nat.zero_mod]
            · intro r; rw [fixProdSplitEquiv_apply, dite_pos_sh (by rw [fixProdShAncEmb, offsetEmb_apply]; have := r.isLt; omega)]; rfl
            · funext r
              rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdDataEmb, offsetEmb_apply]; omega),
                dite_pos_sh (by rw [fixProdDataEmb, offsetEmb_apply]; have := r.isLt; omega)]
              exact congrArg dz (Fin.ext (by dsimp only; rw [fixProdDataEmb, offsetEmb_apply]; omega))
          · intro z hz
            have h1 := (Finset.mem_filter.mp hz).2
            rw [hstep_apply ⟨t, ht⟩ y z h1.1]
            have hcond : clean3 y ∧
                qubitVecToNat (fun r => y (fixProdCntEmb m a d r)) =
                  (qubitVecToNat (fun r => z (fixProdCntEmb m a d r)) +
                    if ∀ r, y (fixProdShAncEmb m a d r) = 0 then 0 else 1) % 2 ^ counterBits m := by
              refine ⟨hycl, ?_⟩; rw [hc0, h1.2.1, ite_pos_sh hsh0, add_zero, Nat.zero_mod]
            rw [ite_pos_sh hcond, (iht z).2.2.2 h1.1 h1.2.1 h1.2.2]
            have hsh_y0 : (fun r => y (fixProdShAncEmb m a d r)) = 0 := funext hsh0
            have hsh_z0 : (fun r => z (fixProdShAncEmb m a d r)) = 0 := funext h1.2.2
            rw [hsh_y0, hsh_z0]; rfl
  -- Evaluate `hinv m le_rfl` at `y = fixProdSplitEquiv m a d (0, y_d)`!
  ext y_d x_d
  change evalCliffordTWord w_prod (fixProdSplitEquiv m a d (0, y_d)) (fixProdSplitEquiv m a d (0, x_d)) = _
  rw [hfull_eq]
  have hy_cl : clean3 (fixProdSplitEquiv m a d (0, y_d)) :=
    ⟨fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdAnyAncEmb, offsetEmb_apply]; omega)]; rfl,
     fun r => by rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega), dite_neg_sh (by rw [fixProdCarryEmb, offsetEmb_apply]; omega)]; rfl,
     by rw [fixProdSplitEquiv_apply, dite_neg_sh (by dsimp only [fixProdNz]; omega), dite_neg_sh (by dsimp only [fixProdNz]; omega)]; rfl⟩
  have hy_cnt : qubitVecToNat (fun r => fixProdSplitEquiv m a d (0, y_d) (fixProdCntEmb m a d r)) = 0 := by
    have hv : (fun r => fixProdSplitEquiv m a d (0, y_d) (fixProdCntEmb m a d r)) = natToQubitVec (counterBits m) 0 := funext fun r => by
      rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega),
        dite_neg_sh (by rw [fixProdCntEmb, offsetEmb_apply]; omega), natToQubitVec_zero]; rfl
    rw [hv, qubitVecToNat_natToQubitVec, Nat.zero_mod]
  have hy_sh : ∀ r, fixProdSplitEquiv m a d (0, y_d) (fixProdShAncEmb m a d r) = 0 := fun r => by
    rw [fixProdSplitEquiv_apply, dite_pos_sh (by rw [fixProdShAncEmb, offsetEmb_apply]; have := r.isLt; omega)]; rfl
  have hy_da : (fun r => fixProdSplitEquiv m a d (0, y_d) (fixProdDataEmb m a d r)) = y_d := funext fun r => by
    rw [fixProdSplitEquiv_apply, dite_neg_sh (by rw [fixProdDataEmb, offsetEmb_apply]; omega),
      dite_pos_sh (by rw [fixProdDataEmb, offsetEmb_apply]; have := r.isLt; omega)]
    exact congrArg y_d (Fin.ext (by dsimp only; rw [fixProdDataEmb, offsetEmb_apply]; omega))
  rw [(hinv m le_rfl x_d (fixProdSplitEquiv m a d (0, y_d))).2.2.2 hy_cl hy_cnt hy_sh, hy_da]

/-- Lift `w_C : List (CliffordTGate (a_C + d))` into `a_C + (q_M + d)` leaving the `q_M` address wires untouched. -/
def qeqLiftCEmb (a_C q_M d : ℕ) : Fin (a_C + d) ↪ Fin (a_C + (q_M + d)) where
  toFun r := if r.val < a_C then ⟨r.val, by omega⟩ else ⟨q_M + r.val, by have := r.isLt; omega⟩
  inj' r₁ r₂ h := by
    apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv
    by_cases h1 : r₁.val < a_C <;> by_cases h2 : r₂.val < a_C
    · rw [ite_pos_sh h1, ite_pos_sh h2] at hv; exact hv
    · rw [ite_pos_sh h1, ite_neg_sh h2] at hv; dsimp only at hv; omega
    · rw [ite_neg_sh h1, ite_pos_sh h2] at hv; dsimp only at hv; omega
    · rw [ite_neg_sh h1, ite_neg_sh h2] at hv; dsimp only at hv; omega

private lemma qeqLiftCEmb_apply (a_C q_M d : ℕ) (r : Fin (a_C + d)) :
    qeqLiftCEmb a_C q_M d r = if r.val < a_C then ⟨r.val, by omega⟩ else ⟨q_M + r.val, by have := r.isLt; omega⟩ := rfl

/-- Lift `w_E : List (CliffordTGate (a_E + (q_M + d)))` into `a_C + (q_M + d)` (when `a_E ≤ a_C`),
    leaving the extra `a_C - a_E` ancillas untouched. -/
def qeqLiftEEmb (a_C a_E q_M d : ℕ) (haEC : a_E ≤ a_C) :
    Fin (a_E + (q_M + d)) ↪ Fin (a_C + (q_M + d)) where
  toFun r := if h : r.val < a_E then ⟨r.val, by omega⟩ else ⟨a_C + (r.val - a_E), by have := r.isLt; omega⟩
  inj' r₁ r₂ h := by
    apply Fin.ext; have hv := congrArg Fin.val h; dsimp only at hv
    by_cases h1 : r₁.val < a_E <;> by_cases h2 : r₂.val < a_E
    · rw [dite_pos_sh h1, dite_pos_sh h2] at hv; exact hv
    · rw [dite_pos_sh h1, dite_neg_sh h2] at hv; dsimp only at hv; omega
    · rw [dite_neg_sh h1, dite_pos_sh h2] at hv; dsimp only at hv; omega
    · rw [dite_neg_sh h1, dite_neg_sh h2] at hv; dsimp only at hv; omega

private lemma qeqLiftEEmb_apply (a_C a_E q_M d : ℕ) (haEC : a_E ≤ a_C) (r : Fin (a_E + (q_M + d))) :
    qeqLiftEEmb a_C a_E q_M d haEC r =
      if h : r.val < a_E then ⟨r.val, by omega⟩ else ⟨a_C + (r.val - a_E), by have := r.isLt; omega⟩ := rfl

/-- **Coherent Filtered Effect Circuit `⊕_{i < M} (Q E_i Q) ⊕_{a ≥ M} 0` (`compiledFilteredQEQWord`):**
    Interleaves `2 * j_t` calls to `w_C` and **EXACTLY ONE** call to `w_E` (`coherentIndexedEffectWord(true)`),
    using ONLY `fixProdAncWidth (2 * j_t + 1) a_C = 2 * a_C + 2 * counterBits (2 * j_t + 1) + 1` ancillas
    (**ZERO `+ M` qubits, ZERO synthesis error, ZERO global phase!**). -/
def compiledFilteredQEQWord {j_t a_C a_E q_M d : ℕ} (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d)))) :
    List (CliffordTGate (fixProdTotal (2 * j_t + 1) a_C (q_M + d))) :=
  compiledFixedReusableProdWord (m := 2 * j_t + 1) (a := a_C) (d := q_M + d)
    (fun k =>
      if k.val = j_t then embedCliffordTWord (qeqLiftEEmb a_C a_E q_M d haEC) w_E
      else embedCliffordTWord (qeqLiftCEmb a_C q_M d) w_C)

/-- **Coherent Filtered Effect Theorem (`evalCliffordTWord_compiledFilteredQEQ`):**
    For ANY `j_t`, ANY `w_C` (with `U_C := reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)`),
    and ANY `w_E` (with `U_E := reindexMat (splitAddEquiv a_E (q_M + d)) (evalCliffordTWord w_E)`
    whose zero block equals `paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0` on `(Fin (2^q_M) × QubitVec d)`):
    1. Gate length `≤ 2 * j_t * w_C.length + w_E.length + (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24)` (ONE call to `w_E`!),
    2. Exact zero block equals `paddedIndexedBlockDiag M hqM (fun i => (zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t) 0`
       (**0 error, 0 global phase, and exact Hermitian** whenever `zeroBlock U_C` is Hermitian!). -/
theorem evalCliffordTWord_compiledFilteredQEQ {M j_t a_C a_E q_M d : ℕ}
    (hqM : M ≤ 2 ^ q_M) (haEC : a_E ≤ a_C)
    (w_C : List (CliffordTGate (a_C + d)))
    (w_E : List (CliffordTGate (a_E + (q_M + d))))
    (E : Fin M → HermitianMat (QubitVec d) ℂ)
    (hUE_zb :
      let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
        (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
      reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_E (q_M + d)) (evalCliffordTWord w_E))) =
        paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0) :
    let eAD : Fin (2 ^ q_M) × QubitVec d ≃ QubitVec (q_M + d) :=
      (Equiv.prodCongr (qubitVecEquivFin q_M).symm (Equiv.refl _)).trans (splitAddEquiv q_M d)
    let U_C := reindexMat (splitAddEquiv a_C d) (evalCliffordTWord w_C)
    let w_qeq := compiledFilteredQEQWord (j_t := j_t) haEC w_C w_E
    let U_qeq := reindexMat (fixProdSplitEquiv (2 * j_t + 1) a_C (q_M + d)) (evalCliffordTWord w_qeq)
    w_qeq.length ≤
      2 * j_t * w_C.length + w_E.length +
        (2 * j_t + 1) * (108 * a_C + 31 * counterBits (2 * j_t + 1) + 24) ∧
    U_qeq ∈ Matrix.unitaryGroup (QubitVec (fixProdAncWidth (2 * j_t + 1) a_C) × QubitVec (q_M + d)) ℂ ∧
    reindexMat eAD (zeroBlock U_qeq) =
      paddedIndexedBlockDiag M hqM (fun i => (zeroBlock U_C) ^ j_t * (E i).mat * (zeroBlock U_C) ^ j_t) 0 := by
  intro eAD U_C w_qeq U_qeq
  let w_k : Fin (2 * j_t + 1) → List (CliffordTGate (a_C + (q_M + d))) := fun k =>
    if k.val = j_t then embedCliffordTWord (qeqLiftEEmb a_C a_E q_M d haEC) w_E
    else embedCliffordTWord (qeqLiftCEmb a_C q_M d) w_C
  have hbase := evalCliffordTWord_compiledFixedReusableProd w_k
  have hlen_sum : ∑ k : Fin (2 * j_t + 1), (w_k k).length = 2 * j_t * w_C.length + w_E.length := by
    let k0 : Fin (2 * j_t + 1) := ⟨j_t, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ (fun k => (w_k k).length) (Finset.mem_univ k0)]
    have hk0 : (w_k k0).length = w_E.length := by simp [w_k, k0, embedCliffordTWord_length]
    have hrest : ∑ k ∈ Finset.univ.erase k0, (w_k k).length = 2 * j_t * w_C.length := by
      have hcongr : ∑ k ∈ Finset.univ.erase k0, (w_k k).length = ∑ _k ∈ Finset.univ.erase k0, w_C.length :=
        Finset.sum_congr rfl fun k hk => by
          have hne : k.val ≠ j_t := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp [w_k, hne, embedCliffordTWord_length]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, show 2 * j_t + 1 - 1 = 2 * j_t by omega]
    rw [hk0, hrest]; omega
  refine ⟨by have := hbase.1; rw [hlen_sum] at this; exact this, hbase.2.1, ?_⟩
  -- Helper: `reindexMat eAD` distributes over `matFinProd`!
  have hre_mul : ∀ (A B : Matrix (QubitVec (q_M + d)) (QubitVec (q_M + d)) ℂ),
      reindexMat eAD (A * B) = reindexMat eAD A * reindexMat eAD B := fun A B => by
    ext p q; simp only [reindexMat, Matrix.mul_apply, ← Equiv.sum_comp eAD]
  have hre_one : reindexMat eAD (1 : Matrix (QubitVec (q_M + d)) (QubitVec (q_M + d)) ℂ) = 1 := by
    ext p q; simp [reindexMat, Matrix.one_apply]
  have hre_finProd : ∀ (m : ℕ) (F : Fin m → Matrix (QubitVec (q_M + d)) (QubitVec (q_M + d)) ℂ),
      reindexMat eAD (matFinProd m F) = matFinProd m (fun k => reindexMat eAD (F k)) := by
    intro m; induction m with
    | zero => intro _; exact hre_one
    | succ m ih => intro F; dsimp only [matFinProd]; rw [hre_mul, ih]
  dsimp only [U_qeq, w_qeq, compiledFilteredQEQWord]
  rw [hbase.2.2, hre_finProd]
  -- Compute zero blocks of lifted `w_C` and lifted `w_E`!
  have hzb_C : reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_C (q_M + d))
      (evalCliffordTWord (embedCliffordTWord (qeqLiftCEmb a_C q_M d) w_C)))) =
      Matrix.of fun (p q : Fin (2 ^ q_M) × QubitVec d) =>
        if p.1 = q.1 then zeroBlock U_C p.2 q.2 else 0 := by
    rw [evalCliffordTWord_embed]
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [reindexMat, zeroBlock_apply, liftSubsetMat, Matrix.of_apply]
    have hsplit_eq : ∀ (a : Fin (2 ^ q_M)) (x : QubitVec d) (u : Fin (a_C + (q_M + d))),
        splitAddEquiv a_C (q_M + d) (0, eAD (a, x)) u =
          if h1 : u.val < a_C then 0
          else if h2 : u.val < a_C + q_M then (qubitVecEquivFin q_M).symm a ⟨u.val - a_C, by omega⟩
          else x ⟨u.val - (a_C + q_M), by have := u.isLt; omega⟩ := fun a x u => by
      dsimp only [eAD, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
        splitAddEquiv, Equiv.coe_fn_mk]
      by_cases h1 : u.val < a_C
      · rw [dite_pos_sh h1, dite_pos_sh h1]; rfl
      · rw [dite_neg_sh h1, dite_neg_sh h1]
        by_cases h2 : u.val < a_C + q_M
        · rw [dite_pos_sh h2, dite_pos_sh (show (⟨u.val - a_C, by have := u.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega)]; rfl
        · rw [dite_neg_sh h2, dite_neg_sh (show ¬ (⟨u.val - a_C, by have := u.isLt; omega⟩ : Fin (q_M + d)).val < q_M by dsimp only; omega)]
          change x _ = x _; congr 1; apply Fin.ext; change u.val - a_C - q_M = u.val - (a_C + q_M); omega
    have hout : (∀ u, u ∉ Set.range (qeqLiftCEmb a_C q_M d) →
        splitAddEquiv a_C (q_M + d) (0, eAD (a₁, x₁)) u = splitAddEquiv a_C (q_M + d) (0, eAD (a₂, x₂)) u) ↔
        a₁ = a₂ := by
      constructor
      · intro h
        apply (qubitVecEquivFin q_M).symm.injective
        funext r
        have hu : (⟨a_C + r.val, by have := r.isLt; omega⟩ : Fin (a_C + (q_M + d))) ∉
            Set.range (qeqLiftCEmb a_C q_M d) := by
          rintro ⟨s, hs⟩; rw [qeqLiftCEmb_apply] at hs; have hv := congrArg Fin.val hs
          by_cases hsc : s.val < a_C
          · rw [ite_pos_sh hsc] at hv; dsimp only at hv; omega
          · rw [ite_neg_sh hsc] at hv; dsimp only at hv; have := r.isLt; omega
        have heq := h _ hu
        have h1 : ¬ (⟨a_C + r.val, by have := r.isLt; omega⟩ : Fin (a_C + (q_M + d))).val < a_C := by dsimp only; omega
        have h2 : (⟨a_C + r.val, by have := r.isLt; omega⟩ : Fin (a_C + (q_M + d))).val < a_C + q_M := by dsimp only; have := r.isLt; omega
        rw [hsplit_eq, hsplit_eq, dite_neg_sh h1, dite_neg_sh h1, dite_pos_sh h2, dite_pos_sh h2] at heq
        have hfin : (⟨(⟨a_C + r.val, by have := r.isLt; omega⟩ : Fin (a_C + (q_M + d))).val - a_C, by dsimp only; have := r.isLt; omega⟩ : Fin q_M) = r :=
          Fin.ext (by dsimp only; omega)
        rwa [hfin] at heq
      · rintro rfl u hu
        rw [hsplit_eq, hsplit_eq]
        have hlt : u.val < a_C + q_M := by
          by_contra hge
          exact hu ⟨⟨u.val - q_M, by have := u.isLt; omega⟩, Fin.ext (by
            rw [qeqLiftCEmb_apply, ite_neg_sh (by dsimp only; omega)]; dsimp only; omega)⟩
        by_cases h1 : u.val < a_C
        · rw [dite_pos_sh h1, dite_pos_sh h1]
        · rw [dite_neg_sh h1, dite_neg_sh h1, dite_pos_sh hlt, dite_pos_sh hlt]
    by_cases ha : a₁ = a₂
    · rw [ite_pos_sh (hout.mpr ha), ite_pos_sh ha]
      have hproj : ∀ (a : Fin (2 ^ q_M)) (x : QubitVec d),
          (fun r => splitAddEquiv a_C (q_M + d) (0, eAD (a, x)) (qeqLiftCEmb a_C q_M d r)) =
            splitAddEquiv a_C d (0, x) := fun a x => funext fun r => by
        rw [hsplit_eq, qeqLiftCEmb_apply]
        dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
        by_cases hr : r.val < a_C
        · rw [ite_pos_sh hr, dite_pos_sh hr, dite_pos_sh hr]; rfl
        · rw [ite_neg_sh hr, dite_neg_sh hr, dite_neg_sh (by dsimp only; omega), dite_neg_sh (by dsimp only; omega)]
          congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hproj, hproj]; rfl
    · rw [ite_neg_sh (mt hout.mp ha), ite_neg_sh ha]
  have hzb_E : reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_C (q_M + d))
      (evalCliffordTWord (embedCliffordTWord (qeqLiftEEmb a_C a_E q_M d haEC) w_E)))) =
      paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0 := by
    rw [← hUE_zb, evalCliffordTWord_embed]
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    simp only [reindexMat, zeroBlock_apply, liftSubsetMat]
    have hout : ∀ u, u ∉ Set.range (qeqLiftEEmb a_C a_E q_M d haEC) →
        splitAddEquiv a_C (q_M + d) (0, eAD (a₁, x₁)) u = splitAddEquiv a_C (q_M + d) (0, eAD (a₂, x₂)) u := by
      intro u hu
      have hlt : u.val < a_C := by
        by_contra hge
        exact hu ⟨⟨a_E + (u.val - a_C), by have := u.isLt; omega⟩, Fin.ext (by
          rw [qeqLiftEEmb_apply, dite_neg_sh (by dsimp only; omega)]; dsimp only; omega)⟩
      dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
      rw [dite_pos_sh hlt, dite_pos_sh hlt]
    rw [ite_pos_sh hout]
    have hproj : ∀ (v : QubitVec (q_M + d)),
        (fun r => splitAddEquiv a_C (q_M + d) (0, v) (qeqLiftEEmb a_C a_E q_M d haEC r)) =
          splitAddEquiv a_E (q_M + d) (0, v) := fun v => funext fun r => by
      rw [qeqLiftEEmb_apply]
      dsimp only [splitAddEquiv, Equiv.coe_fn_mk]
      by_cases hr : r.val < a_E
      · rw [dite_pos_sh hr, dite_pos_sh (by dsimp only; omega), dite_pos_sh hr]; rfl
      · rw [dite_neg_sh hr, dite_neg_sh (by dsimp only; omega), dite_neg_sh hr]
        congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hproj, hproj]
  -- Apply `matFinProd_middle_factor`!
  let A_blk : Matrix (Fin (2 ^ q_M) × QubitVec d) (Fin (2 ^ q_M) × QubitVec d) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then zeroBlock U_C p.2 q.2 else 0
  let B_blk : Matrix (Fin (2 ^ q_M) × QubitVec d) (Fin (2 ^ q_M) × QubitVec d) ℂ :=
    paddedIndexedBlockDiag M hqM (fun i => (E i).mat) 0
  have hmid : matFinProd (2 * j_t + 1) (fun k : Fin (2 * j_t + 1) =>
        reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_C (q_M + d)) (evalCliffordTWord (w_k k))))) =
      A_blk ^ j_t * B_blk * A_blk ^ j_t := by
    have hmf : ∀ (m : ℕ) (F : Fin m → Matrix (Fin (2 ^ q_M) × QubitVec d) (Fin (2 ^ q_M) × QubitVec d) ℂ)
        (k0 : ℕ) (hk0 : k0 < m),
        (∀ j : Fin m, j.val ≠ k0 → F j = A_blk) → F ⟨k0, hk0⟩ = B_blk →
        matFinProd m F = A_blk ^ (m - 1 - k0) * B_blk * A_blk ^ k0 := by
      intro m; induction m with
      | zero => intro _ _ hk0; omega
      | succ n ih =>
          intro F k0 hk0 hA hB
          dsimp only [matFinProd]
          by_cases hkn : k0 = n
          · subst hkn
            rw [show k0 + 1 - 1 - k0 = 0 by omega, pow_zero, Matrix.one_mul]
            have hinit : matFinProd k0 (fun j => F j.castSucc) = A_blk ^ k0 := by
              have hc : (fun j : Fin k0 => F j.castSucc) = fun _ => A_blk :=
                funext fun j => hA j.castSucc (Nat.ne_of_lt j.isLt)
              rw [hc, matFinProd_const]
            rw [hinit, show Fin.last k0 = ⟨k0, hk0⟩ from rfl, hB]
          · have hlt : k0 < n := by omega
            have hlast : F (Fin.last n) = A_blk := hA (Fin.last n) (by simp; omega)
            rw [hlast, ih (fun j => F j.castSucc) k0 hlt (fun j hj => hA j.castSucc hj) hB]
            rw [show n + 1 - 1 - k0 = (n - 1 - k0) + 1 by omega, pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have h1 := hmf (2 * j_t + 1)
      (fun k : Fin (2 * j_t + 1) =>
        reindexMat eAD (zeroBlock (reindexMat (splitAddEquiv a_C (q_M + d)) (evalCliffordTWord (w_k k)))))
      j_t (by omega)
      (fun k hk => by dsimp only [w_k]; rw [ite_neg_sh hk]; exact hzb_C)
      (by dsimp only [w_k]; rw [ite_pos_sh rfl]; exact hzb_E)
    simpa only [show 2 * j_t + 1 - 1 - j_t = j_t by omega] using h1
  rw [hmid]
  have hApow : ∀ t : ℕ, A_blk ^ t =
      Matrix.of fun (p q : Fin (2 ^ q_M) × QubitVec d) =>
        if p.1 = q.1 then ((zeroBlock U_C) ^ t) p.2 q.2 else 0 := by
    intro t; induction t with
    | zero =>
        ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        simp only [pow_zero, Matrix.one_apply, Matrix.of_apply]
        by_cases ha : a₁ = a₂
        · subst ha; simp
        · simp [ha]
    | succ t ih =>
        rw [pow_succ', ih]
        ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, A_blk, Matrix.of_apply, pow_succ']
        rw [Finset.sum_eq_single a₁]
        · by_cases ha : a₁ = a₂
          · subst ha; simp
          · simp [ha]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
        · simp
  rw [hApow j_t]
  ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, B_blk, paddedIndexedBlockDiag]
  rw [Finset.sum_eq_single a₁]
  · by_cases ha : a₁ = a₂
    · subst ha
      rw [ite_pos_sh rfl]
      by_cases hlt : a₁.val < M
      · rw [dite_pos_sh hlt]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · simp only [↓reduceIte, dite_pos_sh hlt, Finset.sum_mul]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
        · simp
      · rw [dite_neg_sh hlt]
        refine Finset.sum_eq_zero fun y₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · simp [hlt]
        · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
        · simp
    · rw [ite_neg_sh ha]
      refine Finset.sum_eq_zero fun y₁ _ => by simp [ha]
  · intro a' _ ha'; refine Finset.sum_eq_zero fun _ _ => by simp [ha'.symm]
  · simp

end CompiledFilteredQEQ

end

end WUP.GeneralTomography
